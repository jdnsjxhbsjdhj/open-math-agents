import OMAStatements.S_mo_33173
import Mathlib

namespace MO33173Koszul

open MvPolynomial TensorProduct

abbrev T := MvPolynomial (Fin 3) ℚ

private noncomputable def s0 : Fin 3 →₀ ℕ := Finsupp.single 0 1
private noncomputable def s1 : Fin 3 →₀ ℕ := Finsupp.single 1 1
private noncomputable def s2 : Fin 3 →₀ ℕ := Finsupp.single 2 1

lemma coeff_X_mul (i : Fin 3) (f : T) (e : Fin 3 →₀ ℕ) :
    ((X i : T) * f).coeff e = if 0 < e i then f.coeff (e - Finsupp.single i 1) else 0 := by
  rw [X, coeff_monomial_mul']
  split_ifs with h1 h2 h2
  · rw [one_mul]
  · exfalso; apply h2; exact Finsupp.single_le_iff.mp h1
  · exfalso; apply h1; exact Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt h2)
  · rfl

noncomputable def q0Fun (f : T) : T :=
  ∑ d ∈ f.support.filter (fun d => 0 < d 0), monomial (d - s0) (f.coeff d)

noncomputable def r0Fun (f : T) : T :=
  ∑ d ∈ f.support.filter (fun d => d 0 = 0), monomial d (f.coeff d)

noncomputable def q1Fun (f : T) : T :=
  ∑ d ∈ f.support.filter (fun d => d 0 = 0 ∧ 0 < d 1), monomial (d - s1) (f.coeff d)

noncomputable def r1Fun (f : T) : T :=
  ∑ d ∈ f.support.filter (fun d => d 0 = 0 ∧ d 1 = 0), monomial d (f.coeff d)

noncomputable def q2Fun (f : T) : T :=
  ∑ d ∈ f.support.filter (fun d => d 0 = 0 ∧ d 1 = 0 ∧ 0 < d 2), monomial (d - s2) (f.coeff d)

lemma coeff_q0Fun (f : T) (e : Fin 3 →₀ ℕ) : (q0Fun f).coeff e = f.coeff (e + s0) := by
  rw [q0Fun, coeff_sum]
  simp only [coeff_monomial]
  by_cases hmem : e + s0 ∈ f.support
  · rw [Finset.sum_eq_single (e + s0)]
    · rw [if_pos (add_tsub_cancel_right e s0)]
    · intro d hd hne
      rw [if_neg]
      intro heq
      apply hne
      have hpos : 0 < d 0 := (Finset.mem_filter.mp hd).2
      rw [← heq]
      ext j; by_cases hj : j = 0
      · subst hj; simp [s0]; omega
      · simp [s0, hj]
    · intro hnot
      exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨hmem, by simp [s0]⟩
  · rw [notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [if_neg]
    intro heq
    apply hmem
    have hpos : 0 < d 0 := (Finset.mem_filter.mp hd).2
    have hdeq : e + s0 = d := by
      rw [← heq]
      ext j; by_cases hj : j = 0
      · subst hj; simp [s0]; omega
      · simp [s0, hj]
    rw [hdeq]
    exact (Finset.mem_filter.mp hd).1

lemma coeff_r0Fun (f : T) (e : Fin 3 →₀ ℕ) :
    (r0Fun f).coeff e = if e 0 = 0 then f.coeff e else 0 := by
  rw [r0Fun, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with he
  · by_cases hmem : e ∈ f.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro d _ hne; exact if_neg hne
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨hmem, he⟩)
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd => ?_
      exact if_neg (fun (h : d = e) => hmem (h ▸ (Finset.mem_filter.mp hd).1))
  · refine Finset.sum_eq_zero fun d hd => ?_
    exact if_neg (fun (h : d = e) => he (h ▸ (Finset.mem_filter.mp hd).2))

lemma coeff_q1Fun (f : T) (e : Fin 3 →₀ ℕ) :
    (q1Fun f).coeff e = if e 0 = 0 then f.coeff (e + s1) else 0 := by
  rw [q1Fun, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with he
  · by_cases hmem : e + s1 ∈ f.support
    · rw [Finset.sum_eq_single (e + s1)]
      · rw [if_pos (add_tsub_cancel_right e s1)]
      · intro d hd hne
        rw [if_neg]
        intro heq
        apply hne
        have hpos : 0 < d 1 := (Finset.mem_filter.mp hd).2.2
        rw [← heq]
        ext j; by_cases hj : j = 1
        · subst hj; simp [s1]; omega
        · simp [s1, hj]
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_filter.mpr ⟨hmem, by simp [s1, he], by simp [s1]⟩
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [if_neg]
      intro heq
      apply hmem
      have hpos : 0 < d 1 := (Finset.mem_filter.mp hd).2.2
      have hdeq : e + s1 = d := by
        rw [← heq]
        ext j; by_cases hj : j = 1
        · subst hj; simp [s1]; omega
        · simp [s1, hj]
      rw [hdeq]
      exact (Finset.mem_filter.mp hd).1
  · refine Finset.sum_eq_zero fun d hd => ?_
    rw [if_neg]
    intro heq
    apply he
    have hd0 : d 0 = 0 := (Finset.mem_filter.mp hd).2.1
    rw [← heq]; simp [s1, hd0]

lemma coeff_r1Fun (f : T) (e : Fin 3 →₀ ℕ) :
    (r1Fun f).coeff e = if e 0 = 0 ∧ e 1 = 0 then f.coeff e else 0 := by
  rw [r1Fun, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with he
  · by_cases hmem : e ∈ f.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro d _ hne; exact if_neg hne
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨hmem, he⟩)
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd => ?_
      exact if_neg (fun (h : d = e) => hmem (h ▸ (Finset.mem_filter.mp hd).1))
  · refine Finset.sum_eq_zero fun d hd => ?_
    exact if_neg (fun (h : d = e) => he (h ▸ (Finset.mem_filter.mp hd).2))

lemma coeff_q2Fun (f : T) (e : Fin 3 →₀ ℕ) :
    (q2Fun f).coeff e = if e 0 = 0 ∧ e 1 = 0 then f.coeff (e + s2) else 0 := by
  rw [q2Fun, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with he
  · by_cases hmem : e + s2 ∈ f.support
    · rw [Finset.sum_eq_single (e + s2)]
      · rw [if_pos (add_tsub_cancel_right e s2)]
      · intro d hd hne
        rw [if_neg]
        intro heq
        apply hne
        have hpos : 0 < d 2 := (Finset.mem_filter.mp hd).2.2.2
        rw [← heq]
        ext j; by_cases hj : j = 2
        · subst hj; simp [s2]; omega
        · simp [s2, hj]
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_filter.mpr ⟨hmem, by simp [s2, he.1], by simp [s2, he.2], by simp [s2]⟩
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [if_neg]
      intro heq
      apply hmem
      have hpos : 0 < d 2 := (Finset.mem_filter.mp hd).2.2.2
      have hdeq : e + s2 = d := by
        rw [← heq]
        ext j; by_cases hj : j = 2
        · subst hj; simp [s2]; omega
        · simp [s2, hj]
      rw [hdeq]
      exact (Finset.mem_filter.mp hd).1
  · refine Finset.sum_eq_zero fun d hd => ?_
    rw [if_neg]
    intro heq
    apply he
    have hd01 := (Finset.mem_filter.mp hd).2
    rw [← heq]; simp [s2, hd01.1, hd01.2.1]

noncomputable def q0 : T →ₗ[ℚ] T where
  toFun := q0Fun
  map_add' f g := by ext e; simp [coeff_q0Fun]
  map_smul' c f := by ext e; simp [coeff_q0Fun]

noncomputable def r0Lin : T →ₗ[ℚ] T where
  toFun := r0Fun
  map_add' f g := by ext e; simp [coeff_r0Fun]; split_ifs <;> simp
  map_smul' c f := by ext e; simp [coeff_r0Fun]

noncomputable def q1 : T →ₗ[ℚ] T where
  toFun := q1Fun
  map_add' f g := by ext e; simp [coeff_q1Fun]; split_ifs <;> simp
  map_smul' c f := by ext e; simp [coeff_q1Fun]

noncomputable def r1Lin : T →ₗ[ℚ] T where
  toFun := r1Fun
  map_add' f g := by ext e; simp [coeff_r1Fun]; split_ifs <;> simp
  map_smul' c f := by ext e; simp [coeff_r1Fun]

noncomputable def q2 : T →ₗ[ℚ] T where
  toFun := q2Fun
  map_add' f g := by ext e; simp [coeff_q2Fun]; split_ifs <;> simp
  map_smul' c f := by ext e; simp [coeff_q2Fun]

lemma q0_X0_mul (f : T) : q0 ((X 0 : T) * f) = f := by
  ext e; simp [q0, coeff_q0Fun, coeff_X_mul, s0]

lemma q0_X1_mul (f : T) : q0 ((X 1 : T) * f) = (X 1 : T) * q0 f := by
  ext e
  simp only [q0, LinearMap.coe_mk, AddHom.coe_mk, coeff_q0Fun, coeff_X_mul, s0,
    Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, add_zero]
  split_ifs with h1
  · congr 1
    ext j; fin_cases j <;> simp
  · rfl

lemma q0_X2_mul (f : T) : q0 ((X 2 : T) * f) = (X 2 : T) * q0 f := by
  ext e
  simp only [q0, LinearMap.coe_mk, AddHom.coe_mk, coeff_q0Fun, coeff_X_mul, s0,
    Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_false, add_zero]
  split_ifs with h1
  · congr 1
    ext j; fin_cases j <;> simp
  · rfl

lemma q1_X0_mul (f : T) : q1 ((X 0 : T) * f) = 0 := by
  ext e
  simp only [q1, LinearMap.coe_mk, AddHom.coe_mk, coeff_q1Fun, coeff_X_mul, coeff_zero, s1]
  split_ifs with h0 h1
  · simp [h0] at h1
  · rfl
  · rfl

lemma q1_X1_mul (f : T) : q1 ((X 1 : T) * f) = r0Lin f := by
  ext e
  simp only [q1, r0Lin, LinearMap.coe_mk, AddHom.coe_mk, coeff_q1Fun, coeff_X_mul, coeff_r0Fun, s1]
  split_ifs with h0 h1
  · simp
  · exfalso; apply h1; simp
  · rfl

lemma q1_X2_mul (f : T) : q1 ((X 2 : T) * f) = (X 2 : T) * q1 f := by
  ext e
  simp only [q1, LinearMap.coe_mk, AddHom.coe_mk, coeff_q1Fun, coeff_X_mul]
  change (if e 0 = 0 then if 0 < (e + s1) 2 then f.coeff (e + s1 - s2) else 0 else 0) =
    if 0 < e 2 then if (e - s2) 0 = 0 then f.coeff (e - s2 + s1) else 0 else 0
  have h2' : (e + s1) 2 = e 2 := by simp [s1]
  have h0' : (e - s2) 0 = e 0 := by simp [s2]
  rw [h2', h0']
  by_cases h0 : e 0 = 0 <;> by_cases h2 : 0 < e 2
  · rw [if_pos h0, if_pos h2, if_pos h2, if_pos h0]
    congr 1; ext j; fin_cases j <;> simp [s1, s2]
  · rw [if_pos h0, if_neg h2, if_neg h2]
  · rw [if_neg h0, if_pos h2, if_neg h0]
  · rw [if_neg h0, if_neg h2]

lemma q2_X0_mul (f : T) : q2 ((X 0 : T) * f) = 0 := by
  ext e
  simp only [q2, LinearMap.coe_mk, AddHom.coe_mk, coeff_q2Fun, coeff_X_mul, coeff_zero, s2]
  split_ifs with h01 h0
  · simp [h01.1] at h0
  · rfl
  · rfl

lemma q2_X1_mul (f : T) : q2 ((X 1 : T) * f) = 0 := by
  ext e
  simp only [q2, LinearMap.coe_mk, AddHom.coe_mk, coeff_q2Fun, coeff_X_mul, coeff_zero, s2]
  split_ifs with h01 h1
  · simp [h01.2] at h1
  · rfl
  · rfl

lemma q2_X2_mul (f : T) : q2 ((X 2 : T) * f) = r1Lin f := by
  ext e
  simp only [q2, r1Lin, LinearMap.coe_mk, AddHom.coe_mk, coeff_q2Fun, coeff_X_mul, coeff_r1Fun, s2]
  split_ifs with h01 h2
  · simp
  · exfalso; apply h2; simp
  · rfl

lemma r0_add_X0_q0 (f : T) : r0Lin f + (X 0 : T) * q0 f = f := by
  ext e
  simp only [coeff_add, r0Lin, q0, LinearMap.coe_mk, AddHom.coe_mk, coeff_r0Fun, coeff_X_mul,
    coeff_q0Fun]
  change (if e 0 = 0 then f.coeff e else 0) +
    (if 0 < e 0 then f.coeff (e - s0 + s0) else 0) = f.coeff e
  by_cases h0 : e 0 = 0
  · rw [if_pos h0, if_neg (by omega), add_zero]
  · rw [if_neg h0, if_pos (by omega), zero_add]
    congr 1; ext j; by_cases hj : j = 0
    · subst hj; simp [s0]; omega
    · simp [s0, hj]

lemma r1_add_X0_q0_X1_q1 (f : T) :
    r1Lin f + (X 0 : T) * q0 f + (X 1 : T) * q1 f = f := by
  ext e
  simp only [coeff_add, r1Lin, q0, q1, LinearMap.coe_mk, AddHom.coe_mk, coeff_r1Fun, coeff_X_mul,
    coeff_q0Fun, coeff_q1Fun]
  change (if e 0 = 0 ∧ e 1 = 0 then f.coeff e else 0) +
    (if 0 < e 0 then f.coeff (e - s0 + s0) else 0) +
    (if 0 < e 1 then if (e - s1) 0 = 0 then f.coeff (e - s1 + s1) else 0 else 0) = f.coeff e
  have h10 : (e - s1) 0 = e 0 := by simp [s1]
  rw [h10]
  by_cases h0 : e 0 = 0
  · by_cases h1 : e 1 = 0
    · rw [if_pos ⟨h0, h1⟩, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · rw [if_neg (fun h => h1 h.2), if_neg (by omega), if_pos (by omega), if_pos h0,
        zero_add, zero_add]
      congr 1; ext j; by_cases hj : j = 1
      · subst hj; simp [s1]; omega
      · simp [s1, hj]
  · rw [if_neg (fun h => h0 h.1), if_pos (by omega), zero_add, if_neg h0]
    simp only [ite_self, add_zero]
    congr 1; ext j; by_cases hj : j = 0
    · subst hj; simp [s0]; omega
    · simp [s0, hj]

lemma C_add_X_q (f : T) :
    C (f.coeff 0) + (X 0 : T) * q0 f + (X 1 : T) * q1 f + (X 2 : T) * q2 f = f := by
  ext e
  simp only [coeff_add, coeff_C, coeff_X_mul, q0, q1, q2, LinearMap.coe_mk, AddHom.coe_mk,
    coeff_q0Fun, coeff_q1Fun, coeff_q2Fun]
  change (if 0 = e then f.coeff 0 else 0) +
    (if 0 < e 0 then f.coeff (e - s0 + s0) else 0) +
    (if 0 < e 1 then if (e - s1) 0 = 0 then f.coeff (e - s1 + s1) else 0 else 0) +
    (if 0 < e 2 then if (e - s2) 0 = 0 ∧ (e - s2) 1 = 0 then f.coeff (e - s2 + s2) else 0 else 0) =
    f.coeff e
  have h10 : (e - s1) 0 = e 0 := by simp [s1]
  have h20 : (e - s2) 0 = e 0 := by simp [s2]
  have h21 : (e - s2) 1 = e 1 := by simp [s2]
  rw [h10, h20, h21]
  by_cases h0 : e 0 = 0
  · by_cases h1 : e 1 = 0
    · by_cases h2 : e 2 = 0
      · have he0 : e = 0 := by ext j; fin_cases j <;> simp [h0, h1, h2]
        subst he0; simp
      · have hene : 0 ≠ e := fun h => h2 (by rw [← h]; simp)
        rw [if_neg hene, if_neg (by omega), if_neg (by omega), if_pos (by omega),
          if_pos ⟨h0, h1⟩, zero_add, zero_add, zero_add]
        congr 1; ext j; by_cases hj : j = 2
        · subst hj; simp [s2]; omega
        · simp [s2, hj]
    · have hene : 0 ≠ e := fun h => h1 (by rw [← h]; simp)
      have hz2 : (if 0 < e 2 then if e 0 = 0 ∧ e 1 = 0 then f.coeff (e - s2 + s2) else 0 else 0) =
          0 := by simp [h1]
      rw [if_neg hene, if_neg (by omega), if_pos (by omega), if_pos h0, hz2,
        zero_add, zero_add, add_zero]
      congr 1; ext j; by_cases hj : j = 1
      · subst hj; simp [s1]; omega
      · simp [s1, hj]
  · have hene : 0 ≠ e := fun h => h0 (by rw [← h]; simp)
    have hz1 : (if 0 < e 1 then if e 0 = 0 then f.coeff (e - s1 + s1) else 0 else 0) = 0 := by
      simp [h0]
    have hz2 : (if 0 < e 2 then if e 0 = 0 ∧ e 1 = 0 then f.coeff (e - s2 + s2) else 0 else 0) =
        0 := by simp [h0]
    rw [if_neg hene, if_pos (by omega), hz1, hz2, zero_add, add_zero, add_zero]
    congr 1; ext j; by_cases hj : j = 0
    · subst hj; simp [s0]; omega
    · simp [s0, hj]

section DiagKoszul

variable (W : Type*) [AddCommGroup W] [Module T W] [Module ℚ W] [IsScalarTower ℚ T W]

noncomputable def LOp (i : Fin 3) : Module.End ℚ (T ⊗[ℚ] W) :=
  LinearMap.rTensor W (Algebra.lmul ℚ T (X i : T))

noncomputable def ROp (i : Fin 3) : Module.End ℚ (T ⊗[ℚ] W) :=
  LinearMap.lTensor T (DistribSMul.toLinearMap ℚ W (X i : T))

omit [Module T W] [IsScalarTower ℚ T W] in
lemma LOp_tmul (i : Fin 3) (f : T) (w : W) :
    LOp W i (f ⊗ₜ w) = ((X i : T) * f) ⊗ₜ w := rfl

omit [IsScalarTower ℚ T W] in
lemma ROp_tmul (i : Fin 3) (f : T) (w : W) :
    ROp W i (f ⊗ₜ w) = f ⊗ₜ ((X i : T) • w) := rfl

noncomputable def AOp (s : ℚ) (i : Fin 3) : Module.End ℚ (T ⊗[ℚ] W) :=
  LOp W i + s • ROp W i

omit [IsScalarTower ℚ T W] in
lemma AOp_comm (s : ℚ) (i j : Fin 3) : AOp W s i * AOp W s j = AOp W s j * AOp W s i := by
  apply TensorProduct.ext'; intro f w
  simp only [AOp, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LOp_tmul, ROp_tmul, map_add, smul_tmul', smul_smul, mul_smul_comm,
    mul_left_comm, mul_comm (X i : T) (X j : T)]
  abel

omit [IsScalarTower ℚ T W] in
lemma AOp_ROp_comm (s : ℚ) (i j : Fin 3) : AOp W s i * ROp W j = ROp W j * AOp W s i := by
  apply TensorProduct.ext'; intro f w
  simp only [AOp, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LOp_tmul, ROp_tmul, map_add, map_smul, smul_smul, mul_comm (X i : T) (X j : T)]

noncomputable def shiftBilin (s : ℚ) : T →ₗ[ℚ] W →ₗ[ℚ] T ⊗[ℚ] W where
  toFun f :=
    ∑ d ∈ f.support, (f.coeff d) •
      (((AOp W s 0 ^ d 0 * AOp W s 1 ^ d 1 * AOp W s 2 ^ d 2 :
          Module.End ℚ (T ⊗[ℚ] W))).comp (TensorProduct.mk ℚ T W 1))
  map_add' f g := by
    ext w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, LinearMap.add_apply]
    have hsub1 : f.support ⊆ f.support ∪ g.support := Finset.subset_union_left
    have hsub2 : g.support ⊆ f.support ∪ g.support := Finset.subset_union_right
    have hsub3 : (f + g).support ⊆ f.support ∪ g.support := support_add
    rw [Finset.sum_subset hsub3 (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_smul]),
      Finset.sum_subset hsub1 (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_smul]),
      Finset.sum_subset hsub2 (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_add, add_smul]
  map_smul' c f := by
    ext w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • f).support ⊆ f.support := by
      intro d hd
      rw [mem_support_iff, coeff_smul] at hd
      rw [mem_support_iff]
      exact fun h => hd (by rw [h, smul_zero])
    rw [Finset.sum_subset hsub (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_smul])]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_smul]

noncomputable def Phi (s : ℚ) : T ⊗[ℚ] W →ₗ[ℚ] T ⊗[ℚ] W :=
  TensorProduct.lift (shiftBilin W s)

omit [IsScalarTower ℚ T W] in
lemma Phi_monomial_tmul (s : ℚ) (d : Fin 3 →₀ ℕ) (c : ℚ) (w : W) :
    Phi W s (monomial d c ⊗ₜ w) =
      c • ((AOp W s 0 ^ d 0 * AOp W s 1 ^ d 1 * AOp W s 2 ^ d 2 :
        Module.End ℚ (T ⊗[ℚ] W)) (1 ⊗ₜ[ℚ] w)) := by
  simp only [Phi, TensorProduct.lift.tmul, shiftBilin, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

omit [IsScalarTower ℚ T W] in
lemma Phi_one_tmul (s : ℚ) (w : W) : Phi W s ((1 : T) ⊗ₜ w) = (1 : T) ⊗ₜ w := by
  have h1 : (1 : T) = monomial 0 1 := rfl
  rw [h1, Phi_monomial_tmul]
  simp

omit [IsScalarTower ℚ T W] in
lemma Phi_LOp (s : ℚ) (i : Fin 3) : (Phi W s).comp (LOp W i) = (AOp W s i).comp (Phi W s) := by
  apply TensorProduct.ext'; intro f w
  change Phi W s (((X i : T) * f) ⊗ₜ w) = AOp W s i (Phi W s (f ⊗ₜ w))
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [X, monomial_mul, one_mul, Phi_monomial_tmul, Phi_monomial_tmul, map_smul]
    congr 1
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨iv, hiv⟩
      have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    rcases hcases with rfl | rfl | rfl
    · simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
        zero_add]
      have hcomm : AOp W s 0 ^ (1 + d 0) = AOp W s 0 * AOp W s 0 ^ d 0 := by
        rw [add_comm, pow_succ']
      rw [hcomm, mul_assoc, mul_assoc]; rfl
    · simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
        zero_add]
      have h1 : AOp W s 1 ^ (1 + d 1) = AOp W s 1 * AOp W s 1 ^ d 1 := by
        rw [add_comm, pow_succ']
      have hc01 : AOp W s 0 ^ d 0 * AOp W s 1 = AOp W s 1 * AOp W s 0 ^ d 0 := by
        induction d 0 with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, mul_assoc, AOp_comm W s 0 1, ← mul_assoc, ih, mul_assoc]
      rw [h1, ← mul_assoc, hc01, mul_assoc, mul_assoc]; rfl
    · simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
        zero_add]
      have h2 : AOp W s 2 ^ (1 + d 2) = AOp W s 2 * AOp W s 2 ^ d 2 := by
        rw [add_comm, pow_succ']
      have hc02 : AOp W s 0 ^ d 0 * AOp W s 2 = AOp W s 2 * AOp W s 0 ^ d 0 := by
        induction d 0 with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, mul_assoc, AOp_comm W s 0 2, ← mul_assoc, ih, mul_assoc]
      have hc12 : AOp W s 1 ^ d 1 * AOp W s 2 = AOp W s 2 * AOp W s 1 ^ d 1 := by
        induction d 1 with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, mul_assoc, AOp_comm W s 1 2, ← mul_assoc, ih, mul_assoc]
      rw [h2, mul_assoc (AOp W s 0 ^ d 0), ← mul_assoc (AOp W s 1 ^ d 1), hc12,
        mul_assoc (AOp W s 2), ← mul_assoc (AOp W s 0 ^ d 0), hc02, mul_assoc, mul_assoc]; rfl
  | add f g ihf ihg =>
    rw [mul_add, add_tmul, add_tmul, map_add, map_add, map_add, ihf, ihg]

omit [IsScalarTower ℚ T W] in
lemma Phi_ROp (s : ℚ) (i : Fin 3) : (Phi W s).comp (ROp W i) = (ROp W i).comp (Phi W s) := by
  apply TensorProduct.ext'; intro f w
  change Phi W s (f ⊗ₜ ((X i : T) • w)) = ROp W i (Phi W s (f ⊗ₜ w))
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [Phi_monomial_tmul, Phi_monomial_tmul, map_smul]
    congr 1
    have hcomm : ∀ (j : Fin 3) (k : ℕ), AOp W s j ^ k * ROp W i = ROp W i * AOp W s j ^ k := by
      intro j k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, AOp_ROp_comm, ← mul_assoc, ih, mul_assoc]
    have h1 : (1 : T) ⊗ₜ[ℚ] ((X i : T) • w) = ROp W i ((1 : T) ⊗ₜ[ℚ] w) := rfl
    rw [h1]
    change ((AOp W s 0 ^ d 0 * AOp W s 1 ^ d 1 * AOp W s 2 ^ d 2) * ROp W i) ((1 : T) ⊗ₜ[ℚ] w) =
      (ROp W i * (AOp W s 0 ^ d 0 * AOp W s 1 ^ d 1 * AOp W s 2 ^ d 2)) ((1 : T) ⊗ₜ[ℚ] w)
    rw [mul_assoc, hcomm 2 (d 2), ← mul_assoc, mul_assoc (AOp W s 0 ^ d 0), hcomm 1 (d 1),
      ← mul_assoc (AOp W s 0 ^ d 0), hcomm 0 (d 0), mul_assoc, mul_assoc,
      ← mul_assoc (AOp W s 0 ^ d 0)]
  | add f g ihf ihg =>
    rw [add_tmul, add_tmul, map_add, map_add, map_add, ihf, ihg]

omit [IsScalarTower ℚ T W] in
lemma Phi_comp_Phi (s t : ℚ) : (Phi W s).comp (Phi W t) = Phi W (s + t) := by
  apply TensorProduct.ext'; intro f w
  change Phi W s (Phi W t (f ⊗ₜ w)) = Phi W (s + t) (f ⊗ₜ w)
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = c • (1 : T) by simp [Algebra.smul_def], ← TensorProduct.smul_tmul',
      map_smul, map_smul, map_smul, Phi_one_tmul, Phi_one_tmul, Phi_one_tmul]
  | add f g ihf ihg =>
    rw [add_tmul, map_add, map_add, map_add, ihf, ihg]
  | mul_X f i ih =>
    rw [mul_comm f (X i)]
    have hL : ((X i : T) * f) ⊗ₜ[ℚ] w = LOp W i (f ⊗ₜ[ℚ] w) := rfl
    have h1 := LinearMap.congr_fun (Phi_LOp W t i) (f ⊗ₜ[ℚ] w)
    have h2 := LinearMap.congr_fun (Phi_LOp W (s + t) i) (f ⊗ₜ[ℚ] w)
    have h3 := LinearMap.congr_fun (Phi_LOp W s i) (Phi W t (f ⊗ₜ[ℚ] w))
    have h4 := LinearMap.congr_fun (Phi_ROp W s i) (Phi W t (f ⊗ₜ[ℚ] w))
    simp only [LinearMap.comp_apply] at h1 h2 h3 h4
    rw [hL, h1, h2]
    change Phi W s (LOp W i (Phi W t (f ⊗ₜ[ℚ] w)) + t • ROp W i (Phi W t (f ⊗ₜ[ℚ] w))) = _
    rw [map_add, map_smul, h3, h4, ih]
    simp only [AOp, LinearMap.add_apply, LinearMap.smul_apply, add_smul, add_assoc]

omit [IsScalarTower ℚ T W] in
lemma Phi_zero : Phi W 0 = LinearMap.id := by
  apply TensorProduct.ext'; intro f w
  change Phi W 0 (f ⊗ₜ w) = f ⊗ₜ w
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = c • (1 : T) by simp [Algebra.smul_def], ← TensorProduct.smul_tmul',
      map_smul, Phi_one_tmul]
  | add f g ihf ihg =>
    rw [add_tmul, map_add, ihf, ihg]
  | mul_X f i ih =>
    rw [mul_comm f (X i)]
    have hL : ((X i : T) * f) ⊗ₜ[ℚ] w = LOp W i (f ⊗ₜ[ℚ] w) := rfl
    have h1 := LinearMap.congr_fun (Phi_LOp W 0 i) (f ⊗ₜ[ℚ] w)
    simp only [LinearMap.comp_apply, AOp, zero_smul, add_zero] at h1
    rw [hL, h1, ih]

noncomputable def muT : T ⊗[ℚ] W →ₗ[ℚ] W :=
  TensorProduct.lift
    { toFun := fun f => DistribSMul.toLinearMap ℚ W f
      map_add' := fun f g => by ext w; exact add_smul f g w
      map_smul' := fun c f => by ext w; exact smul_assoc c f w }

lemma muT_tmul (f : T) (w : W) : muT W (f ⊗ₜ w) = f • w := rfl

lemma muT_comp_Phi_neg_one :
    (muT W).comp (Phi W (-1)) =
      (TensorProduct.lid ℚ W).toLinearMap.comp
        (LinearMap.rTensor W (MvPolynomial.aeval (0 : Fin 3 → ℚ)).toLinearMap) := by
  apply TensorProduct.ext'; intro f w
  change muT W (Phi W (-1) (f ⊗ₜ w)) = (MvPolynomial.aeval (0 : Fin 3 → ℚ) f) • w
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show C c = c • (1 : T) by simp [Algebra.smul_def], ← TensorProduct.smul_tmul',
      map_smul, map_smul, Phi_one_tmul, muT_tmul, one_smul, map_smul, map_one,
      smul_eq_mul, mul_one]
  | add f g ihf ihg =>
    rw [add_tmul, map_add, map_add, map_add, add_smul, ihf, ihg]
  | mul_X f i ih =>
    rw [mul_comm f (X i), map_mul, aeval_X, Pi.zero_apply, zero_mul, zero_smul]
    have hL : ((X i : T) * f) ⊗ₜ[ℚ] w = LOp W i (f ⊗ₜ[ℚ] w) := rfl
    have h1 := LinearMap.congr_fun (Phi_LOp W (-1) i) (f ⊗ₜ[ℚ] w)
    simp only [LinearMap.comp_apply] at h1
    rw [hL, h1]
    have hmu_A : ∀ z : T ⊗[ℚ] W, muT W (AOp W (-1) i z) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul g v =>
        simp only [AOp, LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul,
          LOp_tmul, ROp_tmul, map_add, map_neg, muT_tmul]
        rw [← mul_smul, mul_comm (X i : T) g, add_neg_cancel]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    exact hmu_A _

noncomputable abbrev DOp (i : Fin 3) : Module.End ℚ (T ⊗[ℚ] W) := AOp W (-1) i

noncomputable def d3T : T ⊗[ℚ] W →ₗ[ℚ] (Fin 3 → T ⊗[ℚ] W) :=
  LinearMap.pi fun j =>
    match j with
    | 0 => DOp W 2
    | 1 => -DOp W 1
    | 2 => DOp W 0

noncomputable def d2T : (Fin 3 → T ⊗[ℚ] W) →ₗ[ℚ] (Fin 3 → T ⊗[ℚ] W) :=
  LinearMap.pi fun j =>
    match j with
    | 0 => (DOp W 1).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 0) +
        (DOp W 2).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 1)
    | 1 => -(DOp W 0).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 0) +
        (DOp W 2).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 2)
    | 2 => -(DOp W 0).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 1) -
        (DOp W 1).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 2)

noncomputable def d1T : (Fin 3 → T ⊗[ℚ] W) →ₗ[ℚ] T ⊗[ℚ] W :=
  (DOp W 0).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 0) +
    (DOp W 1).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 1) +
    (DOp W 2).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => T ⊗[ℚ] W) 2)

noncomputable def QOp (q : T →ₗ[ℚ] T) : Module.End ℚ (T ⊗[ℚ] W) :=
  (Phi W (-1)).comp ((LinearMap.rTensor W q).comp (Phi W 1))

omit [IsScalarTower ℚ T W] in
lemma QOp_DOp (q : T →ₗ[ℚ] T) (i : Fin 3) (r : T →ₗ[ℚ] T)
    (h : ∀ f : T, q ((X i : T) * f) = r f) :
    (QOp W q).comp (DOp W i) = (Phi W (-1)).comp ((LinearMap.rTensor W r).comp (Phi W 1)) := by
  have h1 : ∀ z : T ⊗[ℚ] W, Phi W 1 (DOp W i z) = LOp W i (Phi W 1 z) := by
    intro z
    have hcomp1 : ∀ x : T ⊗[ℚ] W, Phi W 1 (Phi W (-1) x) = x := fun x => by
      have := LinearMap.congr_fun (Phi_comp_Phi W 1 (-1)) x
      rw [add_neg_cancel, Phi_zero] at this; exact this
    have hcomp2 : ∀ x : T ⊗[ℚ] W, Phi W (-1) (Phi W 1 x) = x := fun x => by
      have := LinearMap.congr_fun (Phi_comp_Phi W (-1) 1) x
      rw [neg_add_cancel, Phi_zero] at this; exact this
    have hL := LinearMap.congr_fun (Phi_LOp W (-1) i) (Phi W 1 z)
    simp only [LinearMap.comp_apply, hcomp2] at hL
    have := congr_arg (Phi W 1) hL.symm
    rwa [hcomp1] at this
  have h2 : (LinearMap.rTensor W q).comp (LOp W i) = LinearMap.rTensor W r := by
    apply TensorProduct.ext'; intro f w
    change q ((X i : T) * f) ⊗ₜ w = r f ⊗ₜ w
    rw [h f]
  apply LinearMap.ext; intro z
  simp only [QOp, LinearMap.comp_apply]
  rw [h1 z]
  exact congr_arg (Phi W (-1)) (LinearMap.congr_fun h2 (Phi W 1 z))

omit [IsScalarTower ℚ T W] in
lemma DOp_QOp (i : Fin 3) (q : T →ₗ[ℚ] T) :
    (DOp W i).comp (QOp W q) =
      (Phi W (-1)).comp
        ((LinearMap.rTensor W ((Algebra.lmul ℚ T (X i : T)).comp q)).comp (Phi W 1)) := by
  have h2 : (LOp W i).comp (LinearMap.rTensor W q) =
      LinearMap.rTensor W ((Algebra.lmul ℚ T (X i : T)).comp q) := by
    rw [LOp, LinearMap.rTensor_comp]
  apply LinearMap.ext; intro z
  simp only [QOp, LinearMap.comp_apply]
  have hL := LinearMap.congr_fun (Phi_LOp W (-1) i) (LinearMap.rTensor W q (Phi W 1 z))
  simp only [LinearMap.comp_apply] at hL
  rw [← hL]
  exact congr_arg (Phi W (-1)) (LinearMap.congr_fun h2 (Phi W 1 z))

omit [IsScalarTower ℚ T W] in
lemma d3T_injective : Function.Injective (d3T W) := by
  intro x y hxy
  have h2 : DOp W 0 x = DOp W 0 y := congr_fun hxy 2
  have hq := QOp_DOp W q0 0 LinearMap.id q0_X0_mul
  have hx : QOp W q0 (DOp W 0 x) = x := by
    have := LinearMap.congr_fun hq x
    simp only [LinearMap.comp_apply, LinearMap.rTensor_id, LinearMap.id_apply] at this
    rw [this]
    have h0 := LinearMap.congr_fun (Phi_comp_Phi W (-1) 1) x
    rw [neg_add_cancel, Phi_zero] at h0
    exact h0
  have hy : QOp W q0 (DOp W 0 y) = y := by
    have := LinearMap.congr_fun hq y
    simp only [LinearMap.comp_apply, LinearMap.rTensor_id, LinearMap.id_apply] at this
    rw [this]
    have h0 := LinearMap.congr_fun (Phi_comp_Phi W (-1) 1) y
    rw [neg_add_cancel, Phi_zero] at h0
    exact h0
  rw [← hx, ← hy, h2]

omit [IsScalarTower ℚ T W] in
lemma exact_d3T_d2T : Function.Exact (d3T W) (d2T W) := by
  intro g
  constructor
  · intro hg
    refine ⟨QOp W q0 (g 2), ?_⟩
    have hg1 : -(DOp W 0 (g 0)) + DOp W 2 (g 2) = 0 := congr_fun hg 1
    have hg2 : -(DOp W 0 (g 1)) - DOp W 1 (g 2) = 0 := congr_fun hg 2
    have hphi : ∀ z : T ⊗[ℚ] W, Phi W (-1) (Phi W 1 z) = z := fun z => by
      have h0 := LinearMap.congr_fun (Phi_comp_Phi W (-1) 1) z
      rw [neg_add_cancel, Phi_zero] at h0; exact h0
    have hq0_0 := QOp_DOp W q0 0 LinearMap.id q0_X0_mul
    have hq0_1 := QOp_DOp W q0 1 ((Algebra.lmul ℚ T (X 1 : T)).comp q0) q0_X1_mul
    have hq0_2 := QOp_DOp W q0 2 ((Algebra.lmul ℚ T (X 2 : T)).comp q0) q0_X2_mul
    have hq1_0 := QOp_DOp W q1 0 0 q1_X0_mul
    have hq1_1 := QOp_DOp W q1 1 r0Lin q1_X1_mul
    ext j
    fin_cases j
    · have h := congr_arg (QOp W q0) hg1
      rw [map_add, map_neg, map_zero] at h
      have h0 : QOp W q0 (DOp W 0 (g 0)) = g 0 := by
        simpa [hphi] using LinearMap.congr_fun hq0_0 (g 0)
      have h2 : QOp W q0 (DOp W 2 (g 2)) = DOp W 2 (QOp W q0 (g 2)) :=
        (LinearMap.congr_fun hq0_2 (g 2)).trans (LinearMap.congr_fun (DOp_QOp W 2 q0) (g 2)).symm
      rw [h0, h2] at h
      change DOp W 2 (QOp W q0 (g 2)) = g 0
      exact eq_of_sub_eq_zero (by rw [sub_eq_neg_add]; exact h)
    · have h := congr_arg (QOp W q0) hg2
      rw [map_sub, map_neg, map_zero] at h
      have h0 : QOp W q0 (DOp W 0 (g 1)) = g 1 := by
        simpa [hphi] using LinearMap.congr_fun hq0_0 (g 1)
      have h1 : QOp W q0 (DOp W 1 (g 2)) = DOp W 1 (QOp W q0 (g 2)) :=
        (LinearMap.congr_fun hq0_1 (g 2)).trans (LinearMap.congr_fun (DOp_QOp W 1 q0) (g 2)).symm
      rw [h0, h1] at h
      change -(DOp W 1 (QOp W q0 (g 2))) = g 1
      have hadd : g 1 + DOp W 1 (QOp W q0 (g 2)) = 0 := by
        have : -(g 1 + DOp W 1 (QOp W q0 (g 2))) = 0 := by
          rw [neg_add, ← sub_eq_add_neg]; exact h
        exact neg_eq_zero.mp this
      exact (eq_neg_of_add_eq_zero_left hadd).symm
    · have h := congr_arg (QOp W q1) hg2
      rw [map_sub, map_neg, map_zero] at h
      have h0 : QOp W q1 (DOp W 0 (g 1)) = 0 := by
        simpa using LinearMap.congr_fun hq1_0 (g 1)
      rw [h0, neg_zero, zero_sub, neg_eq_zero] at h
      have hsum : QOp W q1 (DOp W 1 (g 2)) + DOp W 0 (QOp W q0 (g 2)) = g 2 := by
        have hA := LinearMap.congr_fun hq1_1 (g 2)
        have hB := LinearMap.congr_fun (DOp_QOp W 0 q0) (g 2)
        simp only [LinearMap.comp_apply] at hA hB
        rw [hA, hB, ← map_add, ← LinearMap.add_apply, ← LinearMap.rTensor_add]
        have hid : r0Lin + (Algebra.lmul ℚ T (X 0 : T)).comp q0 = LinearMap.id := by
          apply LinearMap.ext; intro f; exact r0_add_X0_q0 f
        rw [hid, LinearMap.rTensor_id, LinearMap.id_apply, hphi]
      rw [h, zero_add] at hsum
      exact hsum
  · rintro ⟨x, rfl⟩
    ext j
    fin_cases j
    · change DOp W 1 (DOp W 2 x) + DOp W 2 (-(DOp W 1 x)) = 0
      rw [map_neg, ← Module.End.mul_apply, ← Module.End.mul_apply, AOp_comm W (-1) 1 2,
        add_neg_cancel]
    · change -(DOp W 0 (DOp W 2 x)) + DOp W 2 (DOp W 0 x) = 0
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, AOp_comm W (-1) 0 2, neg_add_cancel]
    · change -(DOp W 0 (-(DOp W 1 x))) - DOp W 1 (DOp W 0 x) = 0
      rw [map_neg, neg_neg, ← Module.End.mul_apply, ← Module.End.mul_apply, AOp_comm W (-1) 0 1,
        sub_self]

omit [IsScalarTower ℚ T W] in
lemma exact_d2T_d1T : Function.Exact (d2T W) (d1T W) := by
  intro h
  constructor
  · intro hh
    have hphi : ∀ z : T ⊗[ℚ] W, Phi W (-1) (Phi W 1 z) = z := fun z => by
      have h0 := LinearMap.congr_fun (Phi_comp_Phi W (-1) 1) z
      rw [neg_add_cancel, Phi_zero] at h0; exact h0
    let g : Fin 3 → T ⊗[ℚ] W := fun j =>
      match j with
      | 0 => -(QOp W q0 (h 1))
      | 1 => -(QOp W q0 (h 2))
      | 2 => -(QOp W q1 (h 2))
    refine ⟨g, ?_⟩
    have hh' : DOp W 0 (h 0) + DOp W 1 (h 1) + DOp W 2 (h 2) = 0 := hh
    have hq0_0 := QOp_DOp W q0 0 LinearMap.id q0_X0_mul
    have hq0_1 := QOp_DOp W q0 1 ((Algebra.lmul ℚ T (X 1 : T)).comp q0) q0_X1_mul
    have hq0_2 := QOp_DOp W q0 2 ((Algebra.lmul ℚ T (X 2 : T)).comp q0) q0_X2_mul
    have hq1_0 := QOp_DOp W q1 0 0 q1_X0_mul
    have hq1_1 := QOp_DOp W q1 1 r0Lin q1_X1_mul
    have hq1_2 := QOp_DOp W q1 2 ((Algebra.lmul ℚ T (X 2 : T)).comp q1) q1_X2_mul
    have hq2_0 := QOp_DOp W q2 0 0 q2_X0_mul
    have hq2_1 := QOp_DOp W q2 1 0 q2_X1_mul
    have hq2_2 := QOp_DOp W q2 2 r1Lin q2_X2_mul
    ext j
    fin_cases j
    · have h0 := congr_arg (QOp W q0) hh'
      rw [map_add, map_add, map_zero] at h0
      have c0 : QOp W q0 (DOp W 0 (h 0)) = h 0 := by
        simpa [hphi] using LinearMap.congr_fun hq0_0 (h 0)
      have c1 : QOp W q0 (DOp W 1 (h 1)) = DOp W 1 (QOp W q0 (h 1)) :=
        (LinearMap.congr_fun hq0_1 (h 1)).trans (LinearMap.congr_fun (DOp_QOp W 1 q0) (h 1)).symm
      have c2 : QOp W q0 (DOp W 2 (h 2)) = DOp W 2 (QOp W q0 (h 2)) :=
        (LinearMap.congr_fun hq0_2 (h 2)).trans (LinearMap.congr_fun (DOp_QOp W 2 q0) (h 2)).symm
      rw [c0, c1, c2] at h0
      change DOp W 1 (-(QOp W q0 (h 1))) + DOp W 2 (-(QOp W q0 (h 2))) = h 0
      rw [map_neg, map_neg]
      have : h 0 + (DOp W 1 (QOp W q0 (h 1)) + DOp W 2 (QOp W q0 (h 2))) = 0 := by
        rw [← add_assoc]; exact h0
      have hneg := eq_neg_of_add_eq_zero_left this
      rw [hneg, neg_add]
    · have h1 := congr_arg (QOp W q1) hh'
      rw [map_add, map_add, map_zero] at h1
      have c0 : QOp W q1 (DOp W 0 (h 0)) = 0 := by simpa using LinearMap.congr_fun hq1_0 (h 0)
      have c2 : QOp W q1 (DOp W 2 (h 2)) = DOp W 2 (QOp W q1 (h 2)) :=
        (LinearMap.congr_fun hq1_2 (h 2)).trans (LinearMap.congr_fun (DOp_QOp W 2 q1) (h 2)).symm
      rw [c0, zero_add, c2] at h1
      have hsum : QOp W q1 (DOp W 1 (h 1)) + DOp W 0 (QOp W q0 (h 1)) = h 1 := by
        have hA := LinearMap.congr_fun hq1_1 (h 1)
        have hB := LinearMap.congr_fun (DOp_QOp W 0 q0) (h 1)
        simp only [LinearMap.comp_apply] at hA hB
        rw [hA, hB, ← map_add, ← LinearMap.add_apply, ← LinearMap.rTensor_add]
        have hid : r0Lin + (Algebra.lmul ℚ T (X 0 : T)).comp q0 = LinearMap.id := by
          apply LinearMap.ext; intro f; exact r0_add_X0_q0 f
        rw [hid, LinearMap.rTensor_id, LinearMap.id_apply, hphi]
      change -(DOp W 0 (-(QOp W q0 (h 1)))) + DOp W 2 (-(QOp W q1 (h 2))) = h 1
      rw [map_neg, neg_neg, map_neg]
      have hneg : QOp W q1 (DOp W 1 (h 1)) = -(DOp W 2 (QOp W q1 (h 2))) :=
        eq_neg_of_add_eq_zero_left h1
      rw [← hneg, add_comm]; exact hsum
    · have h2 := congr_arg (QOp W q2) hh'
      rw [map_add, map_add, map_zero] at h2
      have c0 : QOp W q2 (DOp W 0 (h 0)) = 0 := by simpa using LinearMap.congr_fun hq2_0 (h 0)
      have c1 : QOp W q2 (DOp W 1 (h 1)) = 0 := by simpa using LinearMap.congr_fun hq2_1 (h 1)
      rw [c0, c1, add_zero, zero_add] at h2
      have hsum : QOp W q2 (DOp W 2 (h 2)) + DOp W 0 (QOp W q0 (h 2)) +
          DOp W 1 (QOp W q1 (h 2)) = h 2 := by
        have hA := LinearMap.congr_fun hq2_2 (h 2)
        have hB := LinearMap.congr_fun (DOp_QOp W 0 q0) (h 2)
        have hC := LinearMap.congr_fun (DOp_QOp W 1 q1) (h 2)
        simp only [LinearMap.comp_apply] at hA hB hC
        rw [hA, hB, hC, ← map_add, ← map_add, ← LinearMap.add_apply, ← LinearMap.add_apply,
          ← LinearMap.rTensor_add, ← LinearMap.rTensor_add]
        have hid : r1Lin + (Algebra.lmul ℚ T (X 0 : T)).comp q0 +
            (Algebra.lmul ℚ T (X 1 : T)).comp q1 = LinearMap.id := by
          apply LinearMap.ext; intro f; exact r1_add_X0_q0_X1_q1 f
        rw [hid, LinearMap.rTensor_id, LinearMap.id_apply, hphi]
      rw [h2, zero_add] at hsum
      change -(DOp W 0 (-(QOp W q0 (h 2)))) - DOp W 1 (-(QOp W q1 (h 2))) = h 2
      rw [map_neg, neg_neg, map_neg, sub_neg_eq_add]
      exact hsum
  · rintro ⟨g, rfl⟩
    change DOp W 0 (DOp W 1 (g 0) + DOp W 2 (g 1)) +
        DOp W 1 (-(DOp W 0 (g 0)) + DOp W 2 (g 2)) +
        DOp W 2 (-(DOp W 0 (g 1)) - DOp W 1 (g 2)) = 0
    simp only [map_add, map_sub, map_neg, ← Module.End.mul_apply]
    rw [AOp_comm W (-1) 1 0, AOp_comm W (-1) 2 0, AOp_comm W (-1) 2 1]
    abel

lemma exact_d1T_muT : Function.Exact (d1T W) (muT W) := by
  intro z
  constructor
  · intro hz
    have hphi : ∀ x : T ⊗[ℚ] W, Phi W (-1) (Phi W 1 x) = x := fun x => by
      have h0 := LinearMap.congr_fun (Phi_comp_Phi W (-1) 1) x
      rw [neg_add_cancel, Phi_zero] at h0; exact h0
    let h : Fin 3 → T ⊗[ℚ] W := fun j =>
      match j with
      | 0 => QOp W q0 z
      | 1 => QOp W q1 z
      | 2 => QOp W q2 z
    refine ⟨h, ?_⟩
    have heval : (LinearMap.rTensor W
        ((Algebra.linearMap ℚ T).comp (MvPolynomial.aeval (0 : Fin 3 → ℚ)).toLinearMap))
        (Phi W 1 z) = 0 := by
      have hmu := LinearMap.congr_fun (muT_comp_Phi_neg_one W) (Phi W 1 z)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hphi] at hmu
      have h0 : (TensorProduct.lid ℚ W)
          (LinearMap.rTensor W (MvPolynomial.aeval (0 : Fin 3 → ℚ)).toLinearMap (Phi W 1 z)) =
          0 := by
        rw [← hmu, hz]
      have h1 : LinearMap.rTensor W (MvPolynomial.aeval (0 : Fin 3 → ℚ)).toLinearMap
          (Phi W 1 z) = 0 :=
        (TensorProduct.lid ℚ W).injective (by simpa using h0)
      rw [LinearMap.rTensor_comp, LinearMap.comp_apply, h1, map_zero]
    change DOp W 0 (QOp W q0 z) + DOp W 1 (QOp W q1 z) + DOp W 2 (QOp W q2 z) = z
    have hA := LinearMap.congr_fun (DOp_QOp W 0 q0) z
    have hB := LinearMap.congr_fun (DOp_QOp W 1 q1) z
    have hC := LinearMap.congr_fun (DOp_QOp W 2 q2) z
    simp only [LinearMap.comp_apply] at hA hB hC
    rw [hA, hB, hC, ← zero_add (Phi W (-1) _ + _ + _), ← map_zero (Phi W (-1)), ← heval,
      ← map_add, ← map_add, ← map_add, ← LinearMap.add_apply, ← LinearMap.add_apply,
      ← LinearMap.add_apply, ← LinearMap.rTensor_add, ← LinearMap.rTensor_add,
      ← LinearMap.rTensor_add]
    have hid : (Algebra.linearMap ℚ T).comp (MvPolynomial.aeval (0 : Fin 3 → ℚ)).toLinearMap +
        ((Algebra.lmul ℚ T (X 0 : T)).comp q0 +
        (Algebra.lmul ℚ T (X 1 : T)).comp q1 +
        (Algebra.lmul ℚ T (X 2 : T)).comp q2) = LinearMap.id := by
      apply LinearMap.ext; intro f
      change C (MvPolynomial.aeval (0 : Fin 3 → ℚ) f) +
        ((X 0 : T) * q0 f + (X 1 : T) * q1 f + (X 2 : T) * q2 f) = f
      rw [← add_assoc, ← add_assoc, aeval_zero, constantCoeff_eq]
      exact C_add_X_q f
    rw [hid, LinearMap.rTensor_id, LinearMap.id_apply, hphi]
  · rintro ⟨h, rfl⟩
    have hmu_D : ∀ (i : Fin 3) (x : T ⊗[ℚ] W), muT W (DOp W i x) = 0 := by
      intro i x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul f v =>
        simp only [DOp, AOp, LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul,
          LOp_tmul, ROp_tmul, map_add, map_neg, muT_tmul]
        rw [← mul_smul, mul_comm (X i : T) f, add_neg_cancel]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    change muT W (DOp W 0 (h 0) + DOp W 1 (h 1) + DOp W 2 (h 2)) = 0
    rw [map_add, map_add, hmu_D, hmu_D, hmu_D, add_zero, add_zero]

lemma muT_surjective : Function.Surjective (muT W) := fun w =>
  ⟨(1 : T) ⊗ₜ w, by simp [muT_tmul]⟩

end DiagKoszul

end MO33173Koszul

namespace MO33173Work

open MvPolynomial

abbrev T := MvPolynomial (Fin 3) ℚ

def degMod (n : ℕ) (d : Fin 3 →₀ ℕ) : ZMod n :=
  ((d 0 + d 1 + d 2 : ℕ) : ZMod n)

lemma degMod_zero (n : ℕ) : degMod n 0 = 0 := by
  simp [degMod]

lemma degMod_add (n : ℕ) (d₁ d₂ : Fin 3 →₀ ℕ) :
    degMod n (d₁ + d₂) = degMod n d₁ + degMod n d₂ := by
  simp only [degMod, Finsupp.add_apply]
  push_cast
  ring

lemma degMod_single (n : ℕ) (i : Fin 3) (k : ℕ) :
    degMod n (Finsupp.single i k) = (k : ZMod n) := by
  fin_cases i <;> simp [degMod]

noncomputable def projT (n : ℕ) (a : ZMod n) (f : T) : T :=
  ∑ d ∈ f.support.filter (fun d => degMod n d = a), monomial d (f.coeff d)

lemma coeff_projT (n : ℕ) (a : ZMod n) (f : T) (d : Fin 3 →₀ ℕ) :
    (projT n a f).coeff d = if degMod n d = a then f.coeff d else 0 := by
  rw [projT, coeff_sum]
  simp only [coeff_monomial]
  by_cases h : degMod n d = a
  · rw [if_pos h]
    by_cases hs : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hs, h⟩)).elim
    · have hc0 : f.coeff d = 0 := notMem_support_iff.mp hs
      rw [hc0]
      refine Finset.sum_eq_zero fun b hb => ?_
      split_ifs with hbd
      · subst hbd; exact hc0
      · rfl
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with hbd
    · subst hbd; exact (h (Finset.mem_filter.mp hb).2).elim
    · rfl

lemma projT_add (n : ℕ) (a : ZMod n) (f g : T) :
    projT n a (f + g) = projT n a f + projT n a g := by
  ext d; simp only [coeff_projT, coeff_add]; split_ifs <;> ring

lemma projT_zero (n : ℕ) (a : ZMod n) : projT n a 0 = 0 := by
  ext d; simp [coeff_projT]

lemma projT_smul (n : ℕ) (a : ZMod n) (q : ℚ) (f : T) :
    projT n a (q • f) = q • projT n a f := by
  ext d; simp only [coeff_projT, coeff_smul]; split_ifs <;> simp

lemma projT_projT (n : ℕ) (a b : ZMod n) (f : T) :
    projT n a (projT n b f) = if a = b then projT n a f else 0 := by
  ext d
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, coeff_projT, coeff_projT]
    by_cases hd : degMod n d = a <;> simp [hd]
  · rw [if_neg hab, coeff_zero, coeff_projT, coeff_projT]
    split_ifs with h1 h2
    · exact (hab (h1.symm.trans h2)).elim
    · rfl
    · rfl

lemma sum_projT (n : ℕ) [NeZero n] (f : T) :
    ∑ a : ZMod n, projT n a f = f := by
  ext d
  simp [coeff_sum, coeff_projT]

lemma coeff_mul_projT (n : ℕ) [NeZero n] (a : ZMod n) (f g : T) :
    projT n a (f * g) = ∑ b : ZMod n, projT n b f * projT n (a - b) g := by
  ext d
  rw [coeff_projT, coeff_sum]
  simp only [coeff_mul, coeff_projT]
  by_cases hd : degMod n d = a
  · rw [if_pos hd, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = d := by simpa using hx
    have hdeg : degMod n x.1 + degMod n x.2 = a := by
      rw [← degMod_add, hsum, hd]
    rw [Finset.sum_eq_single (degMod n x.1)]
    · have h2 : degMod n x.2 = a - degMod n x.1 := by rw [← hdeg]; ring
      simp [h2]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = d := by simpa using hx
    by_cases h1 : degMod n x.1 = b
    · by_cases h2 : degMod n x.2 = a - b
      · exfalso; apply hd; rw [← hsum, degMod_add, h1, h2]; ring
      · simp [h1, h2]
    · simp [h1]

def T0 (n : ℕ) : Subalgebra ℚ T where
  carrier := { f : T | ∀ d, degMod n d ≠ 0 → f.coeff d = 0 }
  mul_mem' {f g} hf hg d hd := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = d := by simpa using hx
    by_cases h1 : degMod n x.1 = 0
    · have h2 : degMod n x.2 ≠ 0 := by
        intro h2; apply hd; rw [← hsum, degMod_add, h1, h2, add_zero]
      simp [hg x.2 h2]
    · simp [hf x.1 h1]
  one_mem' d hd := by
    rw [coeff_one]
    split_ifs with h
    · exfalso; exact hd (h ▸ degMod_zero n)
    · rfl
  add_mem' {f g} hf hg d hd := by
    rw [coeff_add, hf d hd, hg d hd, add_zero]
  zero_mem' d _ := by simp
  algebraMap_mem' q d hd := by
    rw [algebraMap_eq, coeff_C]
    split_ifs with h
    · exfalso; exact hd (h ▸ degMod_zero n)
    · rfl

lemma mem_T0_iff (n : ℕ) (f : T) : f ∈ T0 n ↔ projT n 0 f = f := by
  constructor
  · intro hf; ext d; rw [coeff_projT]; split_ifs with h
    · rfl
    · exact (hf d h).symm
  · intro hf d hd
    have := congr_arg (fun p : T => p.coeff d) hf
    rw [coeff_projT, if_neg hd] at this
    exact this.symm

lemma projT_mul_T0 (n : ℕ) [NeZero n] (a : ZMod n) (u : T0 n) (f : T) :
    projT n a ((u : T) * f) = (u : T) * projT n a f := by
  rw [coeff_mul_projT]
  rw [Finset.sum_eq_single (0 : ZMod n)]
  · rw [sub_zero, (mem_T0_iff n u).mp u.2]
  · intro b _ hb
    have : projT n b (u : T) = 0 := by
      ext d; rw [coeff_projT, coeff_zero]
      split_ifs with hd
      · exact u.2 d (hd ▸ hb)
      · rfl
    rw [this, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable def eval0T : T →+* ℚ := MvPolynomial.eval (0 : Fin 3 → ℚ)

noncomputable def eval0T0 (n : ℕ) : T0 n →+* ℚ :=
  eval0T.comp (T0 n).val.toRingHom

lemma eval0T_eq_coeff_zero (f : T) : eval0T f = f.coeff 0 := by
  change eval 0 f = coeff 0 f
  rw [eval_zero, constantCoeff_eq]

noncomputable def m0 (n : ℕ) : Ideal (T0 n) :=
  RingHom.ker (eval0T0 n)

instance m0_isPrime (n : ℕ) : (m0 n).IsPrime :=
  RingHom.ker_isPrime (eval0T0 n)

lemma mem_m0_iff (n : ℕ) (u : T0 n) : u ∈ m0 n ↔ (u : T).coeff 0 = 0 := by
  change eval0T (u : T) = 0 ↔ _
  rw [eval0T_eq_coeff_zero]

lemma mem_primeCompl_iff (n : ℕ) (u : T0 n) :
    u ∈ (m0 n).primeCompl ↔ (u : T).coeff 0 ≠ 0 := by
  simp [Ideal.primeCompl, mem_m0_iff]

structure R (n : ℕ) where
  ofLoc : Localization.AtPrime (m0 n)

def equivR (n : ℕ) : R n ≃ Localization.AtPrime (m0 n) :=
  { toFun := R.ofLoc
    invFun := R.mk
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable instance instCommRingR (n : ℕ) : CommRing (R n) :=
  (equivR n).commRing

noncomputable def RToLoc (n : ℕ) : R n ≃+* Localization.AtPrime (m0 n) :=
  (equivR n).ringEquiv

noncomputable def T0ToR (n : ℕ) : T0 n →+* R n :=
  (RToLoc n).symm.toRingHom.comp (algebraMap (T0 n) (Localization.AtPrime (m0 n)))

noncomputable instance instAlgebraT0R (n : ℕ) : Algebra (T0 n) (R n) :=
  (T0ToR n).toAlgebra

lemma RToLoc_algMap (n : ℕ) (x : T0 n) :
    RToLoc n (algebraMap (T0 n) (R n) x) =
      algebraMap (T0 n) (Localization.AtPrime (m0 n)) x :=
  (RToLoc n).apply_symm_apply _

instance instIsLocalizationR (n : ℕ) : IsLocalization (m0 n).primeCompl (R n) :=
  { map_units := fun y => by
      have hu := IsLocalization.map_units (Localization.AtPrime (m0 n)) y
      exact hu.map (RToLoc n).symm.toRingHom
    surj := fun z => by
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (m0 n).primeCompl (RToLoc n z)
      refine ⟨⟨a, s⟩, (RToLoc n).injective ?_⟩
      rw [map_mul, RToLoc_algMap, RToLoc_algMap]
      exact h
    exists_of_eq := fun {x y} h => by
      have h' : algebraMap (T0 n) (Localization.AtPrime (m0 n)) x =
          algebraMap (T0 n) (Localization.AtPrime (m0 n)) y := by
        rw [← RToLoc_algMap, ← RToLoc_algMap, h]
      exact IsLocalization.exists_of_eq (S := Localization.AtPrime (m0 n)) h' }

instance instIsLocalRingR (n : ℕ) : IsLocalRing (R n) :=
  IsLocalization.AtPrime.isLocalRing (R n) (m0 n)

noncomputable instance instAlgebraQR (n : ℕ) : Algebra ℚ (R n) :=
  ((algebraMap (T0 n) (R n)).comp (algebraMap ℚ (T0 n))).toAlgebra

instance instIsScalarTowerQT0R (n : ℕ) : IsScalarTower ℚ (T0 n) (R n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance isDomain_R (n : ℕ) : IsDomain (R n) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (R n) (by
    intro u hu
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 =>
      (mem_primeCompl_iff n u).mp hu
        (by rw [show (u : T) = 0 from congrArg Subtype.val h0, coeff_zero])))

noncomputable abbrev U (n : ℕ) : Submonoid T :=
  Algebra.algebraMapSubmonoid T (m0 n).primeCompl

structure S (n : ℕ) where
  ofLoc : Localization (U n)

def equivS (n : ℕ) : S n ≃ Localization (U n) :=
  { toFun := S.ofLoc
    invFun := S.mk
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable instance instCommRingS (n : ℕ) : CommRing (S n) :=
  (equivS n).commRing

noncomputable def SToLoc (n : ℕ) : S n ≃+* Localization (U n) :=
  (equivS n).ringEquiv

noncomputable def TToS (n : ℕ) : T →+* S n :=
  (SToLoc n).symm.toRingHom.comp (algebraMap T (Localization (U n)))

noncomputable instance instAlgebraTS (n : ℕ) : Algebra T (S n) :=
  (TToS n).toAlgebra

lemma SToLoc_algMap (n : ℕ) (x : T) :
    SToLoc n (algebraMap T (S n) x) = algebraMap T (Localization (U n)) x :=
  (SToLoc n).apply_symm_apply _

instance instIsLocalizationS (n : ℕ) : IsLocalization (U n) (S n) :=
  { map_units := fun y => by
      have hu := IsLocalization.map_units (Localization (U n)) y
      exact hu.map (SToLoc n).symm.toRingHom
    surj := fun z => by
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (U n) (SToLoc n z)
      refine ⟨⟨a, s⟩, (SToLoc n).injective ?_⟩
      rw [map_mul, SToLoc_algMap, SToLoc_algMap]
      exact h
    exists_of_eq := fun {x y} h => by
      have h' : algebraMap T (Localization (U n)) x =
          algebraMap T (Localization (U n)) y := by
        rw [← SToLoc_algMap, ← SToLoc_algMap, h]
      exact IsLocalization.exists_of_eq (S := Localization (U n)) h' }

noncomputable instance instAlgebraQS (n : ℕ) : Algebra ℚ (S n) :=
  ((algebraMap T (S n)).comp (algebraMap ℚ T)).toAlgebra

instance instIsScalarTowerQTS (n : ℕ) : IsScalarTower ℚ T (S n) :=
  IsScalarTower.of_algebraMap_eq' rfl

lemma mem_U_of_mem_primeCompl (n : ℕ) (u : T0 n) (hu : u ∈ (m0 n).primeCompl) :
    (u : T) ∈ U n :=
  Submonoid.mem_map_of_mem (algebraMap (T0 n) T) hu

lemma U_le_nonZeroDivisors (n : ℕ) : U n ≤ nonZeroDivisors T := by
  intro t ht
  rcases ht with ⟨u, hu, rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  have hne : (u : T).coeff 0 ≠ 0 := (mem_primeCompl_iff n u).mp hu
  exact hne (by rw [show (u : T) = 0 from h0, coeff_zero])

instance isDomain_S (n : ℕ) : IsDomain (S n) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (S n) (U_le_nonZeroDivisors n)

noncomputable def RToS (n : ℕ) : R n →+* S n :=
  IsLocalization.map (M := (m0 n).primeCompl) (T := U n) (S n) (algebraMap (T0 n) T)
    (fun _u hu => Submonoid.mem_map_of_mem (algebraMap (T0 n) T) hu)

noncomputable instance algebraRS (n : ℕ) : Algebra (R n) (S n) :=
  (RToS n).toAlgebra

lemma RToS_algMap (n : ℕ) (x : T0 n) :
    RToS n (algebraMap (T0 n) (R n) x) = algebraMap T (S n) (x : T) := by
  exact IsLocalization.map_eq _ x

lemma RToS_mk' (n : ℕ) (g : T0 n) (w : (m0 n).primeCompl) :
    RToS n (IsLocalization.mk' (R n) g w) =
      IsLocalization.mk' (S n) (g : T) ⟨(w : T), mem_U_of_mem_primeCompl n w.1 w.2⟩ := by
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  have h1 := congr_arg (RToS n) (IsLocalization.mk'_spec (R n) g w)
  rw [map_mul, RToS_algMap, RToS_algMap] at h1
  exact h1.symm

lemma monomial_mem_T0 (n : ℕ) (d : Fin 3 →₀ ℕ) (hd : n ∣ d 0 + d 1 + d 2) :
    (monomial d (1 : ℚ) : T) ∈ T0 n := by
  intro e he
  rw [coeff_monomial]
  split_ifs with h
  · subst h; exfalso; apply he
    simp only [degMod]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  · rfl

noncomputable def degNFinset (n : ℕ) : Finset (T0 n) :=
  (((Finset.Iic (Finsupp.single 0 n + Finsupp.single 1 n +
    Finsupp.single 2 n)).filter (fun e : Fin 3 →₀ ℕ => e 0 + e 1 + e 2 = n)).attach).image
    (fun e => ⟨monomial e.1 1, monomial_mem_T0 n e.1 ⟨1, by
      have := (Finset.mem_filter.mp e.2).2; omega⟩⟩)

lemma monomial_mem_adjoin_degN (n : ℕ) (d : Fin 3 →₀ ℕ)
    (hd : n ∣ d 0 + d 1 + d 2) :
    (⟨monomial d 1, monomial_mem_T0 n d hd⟩ : T0 n) ∈
      Algebra.adjoin ℚ (degNFinset n : Set (T0 n)) := by
  rcases hd with ⟨k, hk⟩
  induction k generalizing d with
  | zero =>
    have hd0 : d = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    subst hd0
    have h1 : (⟨monomial 0 1, monomial_mem_T0 n 0 ⟨0, rfl⟩⟩ : T0 n) = 1 :=
      Subtype.ext (by simp)
    rw [h1]
    exact Subalgebra.one_mem _
  | succ k ih =>
    have hnk : n * (k + 1) = n * k + n := by ring
    let e0 := min (d 0) n
    let e1 := min (d 1) (n - e0)
    let e2 := n - e0 - e1
    let e : Fin 3 →₀ ℕ := Finsupp.single 0 e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2
    have he0 : e 0 = e0 := by simp [e]
    have he1 : e 1 = e1 := by simp [e]
    have he2 : e 2 = e2 := by simp [e]
    have hle0 : e 0 ≤ d 0 := by rw [he0]; exact min_le_left _ _
    have hle1 : e 1 ≤ d 1 := by rw [he1]; exact min_le_left _ _
    have he0_le : e0 ≤ n := min_le_right _ _
    have he1_le : e1 ≤ n - e0 := min_le_right _ _
    have hsum_e : e 0 + e 1 + e 2 = n := by
      rw [he0, he1, he2]; dsimp only [e2]; omega
    have hle2 : e 2 ≤ d 2 := by
      rw [he2]
      have hcases0 : e0 = d 0 ∨ e0 = n := min_choice (d 0) n
      have hcases1 : e1 = d 1 ∨ e1 = n - e0 := min_choice (d 1) (n - e0)
      rcases hcases0 with h0 | h0 <;> rcases hcases1 with h1 | h1 <;> omega
    have hle : e ≤ d := fun i => by fin_cases i <;> assumption
    let d' := d - e
    have hd'_add : e + d' = d := add_tsub_cancel_of_le hle
    have hsum_d' : d' 0 + d' 1 + d' 2 = n * k := by
      have h0 : d' 0 = d 0 - e 0 := rfl
      have h1 : d' 1 = d 1 - e 1 := rfl
      have h2 : d' 2 = d 2 - e 2 := rfl
      rw [h0, h1, h2]; omega
    have hmul : (⟨monomial d 1, monomial_mem_T0 n d ⟨k + 1, hk⟩⟩ : T0 n) =
        (⟨monomial e 1, monomial_mem_T0 n e ⟨1, by omega⟩⟩ : T0 n) *
        (⟨monomial d' 1, monomial_mem_T0 n d' ⟨k, hsum_d'⟩⟩ : T0 n) := by
      apply Subtype.ext
      change monomial d 1 = monomial e 1 * monomial d' 1
      rw [monomial_mul, one_mul, hd'_add]
    rw [hmul]
    apply Subalgebra.mul_mem
    · apply Algebra.subset_adjoin
      rw [degNFinset, Finset.coe_image]
      refine ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, hsum_e⟩⟩,
        Finset.mem_coe.mpr (Finset.mem_attach _ _), rfl⟩
      intro i; fin_cases i <;> simp [e, he0_le] <;> omega
    · exact ih d' hsum_d'

lemma isNoetherianRing_T0 (n : ℕ) : IsNoetherianRing (T0 n) := by
  have hft : Algebra.FiniteType ℚ (T0 n) := by
    refine ⟨⟨degNFinset n, ?_⟩⟩
    rw [eq_top_iff]
    intro f _
    have hf : (f : T) = ∑ d ∈ (f : T).support, (f : T).coeff d • (monomial d (1 : ℚ) : T) := by
      conv_lhs => rw [MvPolynomial.as_sum (f : T)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hmem_each : ∀ d ∈ (f : T).support, n ∣ d 0 + d 1 + d 2 := by
      intro d hd
      have hdeg0 : degMod n d = 0 := by
        by_contra hne
        exact (mem_support_iff.mp hd) (f.2 d hne)
      exact (ZMod.natCast_eq_zero_iff _ _).mp hdeg0
    have hsum : f = ∑ d ∈ (f : T).support.attach,
        (f : T).coeff d.1 •
          (⟨monomial d.1 1, monomial_mem_T0 n d.1 (hmem_each d.1 d.2)⟩ : T0 n) := by
      apply Subtype.ext
      change (f : T) = (T0 n).val (∑ d ∈ (f : T).support.attach, _)
      rw [map_sum]
      have hrew : ∀ d ∈ (f : T).support.attach,
          (T0 n).val ((f : T).coeff d.1 •
            (⟨monomial d.1 (1 : ℚ), monomial_mem_T0 n d.1 (hmem_each d.1 d.2)⟩ : T0 n)) =
          (f : T).coeff d.1 • (monomial d.1 (1 : ℚ) : T) := fun d _ => by
        rw [map_smul]; rfl
      rw [Finset.sum_congr rfl hrew,
        Finset.sum_attach (f : T).support (fun d => (f : T).coeff d • (monomial d (1 : ℚ) : T))]
      exact hf
    rw [hsum]
    refine Subalgebra.sum_mem _ fun d _ => Subalgebra.smul_mem _ ?_ _
    exact monomial_mem_adjoin_degN n d.1 (hmem_each d.1 d.2)
  exact Algebra.FiniteType.isNoetherianRing ℚ (T0 n)

lemma isNoetherianRing_R (n : ℕ) : IsNoetherianRing (R n) := by
  have := isNoetherianRing_T0 n
  exact IsLocalization.isNoetherianRing (m0 n).primeCompl (R n) inferInstance

lemma isIntegrallyClosed_T0 (n : ℕ) [NeZero n] : IsIntegrallyClosed (T0 n) := by
  rw [isIntegrallyClosed_iff (FractionRing (T0 n))]
  intro x hx
  have hinj : Function.Injective (T0 n).val.toRingHom := Subtype.val_injective
  let ι : FractionRing (T0 n) →+* FractionRing T :=
    IsFractionRing.lift (g := (algebraMap T (FractionRing T)).comp (T0 n).val.toRingHom)
      (by
        intro u v huv
        exact hinj (IsFractionRing.injective T (FractionRing T) huv))
  have hxT : IsIntegral T (ι x) := by
    rcases hx with ⟨p, hp, hpeval⟩
    refine ⟨p.map (T0 n).val.toRingHom, hp.map _, ?_⟩
    have hcomp : (algebraMap T (FractionRing T)).comp (T0 n).val.toRingHom =
        ι.comp (algebraMap (T0 n) (FractionRing (T0 n))) := by
      ext u; simp [ι]
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpeval, map_zero]
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxT
  obtain ⟨⟨a, b⟩, hxab⟩ := IsLocalization.surj (nonZeroDivisors (T0 n)) x
  have hmul_frac : algebraMap T (FractionRing T) (t * (b.1 : T)) =
      algebraMap T (FractionRing T) (a : T) := by
    rw [map_mul, ht]
    have h1 := congr_arg ι hxab
    have h_lift : ∀ z : T0 n, ι (algebraMap (T0 n) (FractionRing (T0 n)) z) =
        algebraMap T (FractionRing T) (z : T) := fun z => by simp [ι]
    rw [map_mul, h_lift, h_lift] at h1
    exact h1
  have hmul : t * (b.1 : T) = (a : T) :=
    IsFractionRing.injective T (FractionRing T) hmul_frac
  have hb0 : (b.1 : T) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp b.2) (Subtype.ext h)
  have ht0 : t ∈ T0 n := by
    rw [mem_T0_iff]
    have hsum := sum_projT n t
    have hzero : ∀ r : ZMod n, r ≠ 0 → projT n r t = 0 := by
      intro r hr
      have hpr := projT_mul_T0 n r b.1 t
      rw [mul_comm (b.1 : T) t, hmul] at hpr
      have har : projT n r (a : T) = 0 := by
        ext d; rw [coeff_projT, coeff_zero]; split_ifs with hd
        · exact a.2 d (hd ▸ hr)
        · rfl
      rw [har] at hpr
      exact (mul_eq_zero.mp hpr.symm).resolve_left hb0
    conv_rhs => rw [← hsum]
    rw [Finset.sum_eq_single (0 : ZMod n)]
    · intro r _ hr; exact hzero r hr
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨⟨t, ht0⟩, ?_⟩
  apply RingHom.injective ι
  simpa [ι] using ht

lemma isIntegrallyClosed_R (n : ℕ) [NeZero n] : IsIntegrallyClosed (R n) := by
  have := isIntegrallyClosed_T0 n
  exact isIntegrallyClosed_of_isLocalization (R n) (m0 n).primeCompl (by
    intro u hu
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 =>
      (mem_primeCompl_iff n u).mp hu
        (by rw [show (u : T) = 0 from congrArg Subtype.val h0, coeff_zero])))

-- ============================================================================
-- PART 2: Grading on S, summands Sa, regular sequence, Krull dim = 3, Hom_R
-- ============================================================================

lemma mk'_add_self_S (n : ℕ) (f₁ f₂ : T) (u : U n) :
    IsLocalization.mk' (S n) f₁ u + IsLocalization.mk' (S n) f₂ u =
      IsLocalization.mk' (S n) (f₁ + f₂) u := by
  rw [← IsLocalization.mk'_add, IsLocalization.eq]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul]
  ring

lemma projS_well_def (n : ℕ) [NeZero n] (a : ZMod n) {f₁ f₂ : T} {u₁ u₂ : U n}
    (h : IsLocalization.mk' (S n) f₁ u₁ = IsLocalization.mk' (S n) f₂ u₂) :
    IsLocalization.mk' (S n) (projT n a f₁) u₁ = IsLocalization.mk' (S n) (projT n a f₂) u₂ := by
  rw [IsLocalization.eq] at h ⊢
  rcases h with ⟨c, hc⟩
  rcases u₁.2 with ⟨v₁, hv₁, huv₁⟩
  rcases u₂.2 with ⟨v₂, hv₂, huv₂⟩
  rcases c.2 with ⟨vc, hvc, huc⟩
  refine ⟨c, ?_⟩
  have h1 : (c : T) * ((u₂ : T) * projT n a f₁) = projT n a ((c : T) * ((u₂ : T) * f₁)) := by
    rw [← huc, ← huv₂]
    change (vc : T) * ((v₂ : T) * projT n a f₁) = projT n a ((vc : T) * ((v₂ : T) * f₁))
    rw [projT_mul_T0, projT_mul_T0]
  have h2 : (c : T) * ((u₁ : T) * projT n a f₂) = projT n a ((c : T) * ((u₁ : T) * f₂)) := by
    rw [← huc, ← huv₁]
    change (vc : T) * ((v₁ : T) * projT n a f₂) = projT n a ((vc : T) * ((v₁ : T) * f₂))
    rw [projT_mul_T0, projT_mul_T0]
  rw [h1, h2, hc]

noncomputable def projSFun (n : ℕ) [NeZero n] (a : ZMod n) (s : S n) : S n :=
  let p := Classical.choose (IsLocalization.mk'_surjective (U n) s)
  IsLocalization.mk' (S n) (projT n a p.1) p.2

lemma projSFun_mk' (n : ℕ) [NeZero n] (a : ZMod n) (f : T) (u : U n) :
    projSFun n a (IsLocalization.mk' (S n) f u) = IsLocalization.mk' (S n) (projT n a f) u := by
  unfold projSFun
  exact projS_well_def n a (Classical.choose_spec
    (IsLocalization.mk'_surjective (U n) (IsLocalization.mk' (S n) f u)))

noncomputable def projS (n : ℕ) [NeZero n] (a : ZMod n) : S n →ₗ[R n] S n :=
  { toFun := projSFun n a
    map_add' := fun s₁ s₂ => by
      obtain ⟨⟨f₁, u₁⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s₁
      obtain ⟨⟨f₂, u₂⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s₂
      rcases u₁.2 with ⟨v₁, hv₁, huv₁⟩
      rcases u₂.2 with ⟨v₂, hv₂, huv₂⟩
      rw [← IsLocalization.mk'_add, projSFun_mk', projSFun_mk', projSFun_mk',
        ← IsLocalization.mk'_add, projT_add]
      congr 1
      rw [← huv₁, ← huv₂, mul_comm f₁, mul_comm f₂,
        mul_comm (projT n a f₁), mul_comm (projT n a f₂)]
      change projT n a ((v₂ : T) * f₁) + projT n a ((v₁ : T) * f₂) =
        (v₂ : T) * projT n a f₁ + (v₁ : T) * projT n a f₂
      rw [projT_mul_T0, projT_mul_T0]
    map_smul' := fun r s => by
      obtain ⟨⟨g, w⟩, rfl⟩ := IsLocalization.mk'_surjective (m0 n).primeCompl r
      obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s
      dsimp only [RingHom.id_apply]
      change projSFun n a (RToS n (IsLocalization.mk' (R n) g w) * IsLocalization.mk' (S n) f u) =
        RToS n (IsLocalization.mk' (R n) g w) * projSFun n a (IsLocalization.mk' (S n) f u)
      rw [RToS_mk', ← IsLocalization.mk'_mul, projSFun_mk', projSFun_mk',
        ← IsLocalization.mk'_mul, projT_mul_T0] }

lemma projS_mk' (n : ℕ) [NeZero n] (a : ZMod n) (f : T) (u : U n) :
    projS n a (IsLocalization.mk' (S n) f u) = IsLocalization.mk' (S n) (projT n a f) u :=
  projSFun_mk' n a f u

lemma projS_projS (n : ℕ) [NeZero n] (a b : ZMod n) (s : S n) :
    projS n a (projS n b s) = if a = b then projS n a s else 0 := by
  obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s
  simp only [projS_mk', projT_projT]
  split_ifs
  · rfl
  · exact IsLocalization.mk'_zero u

lemma sum_projS (n : ℕ) [NeZero n] (s : S n) :
    ∑ a : ZMod n, projS n a s = s := by
  obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s
  have hfun : ∀ (F : Finset (ZMod n)),
      ∑ a ∈ F, IsLocalization.mk' (S n) (projT n a f) u =
        IsLocalization.mk' (S n) (∑ a ∈ F, projT n a f) u := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [IsLocalization.mk'_zero]
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mk'_add_self_S]
  simp only [projS_mk', hfun Finset.univ, sum_projT]

lemma projS_mul (n : ℕ) [NeZero n] (a : ZMod n) (s₁ s₂ : S n) :
    projS n a (s₁ * s₂) = ∑ b : ZMod n, projS n b s₁ * projS n (a - b) s₂ := by
  obtain ⟨⟨f₁, u₁⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s₁
  obtain ⟨⟨f₂, u₂⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s₂
  rw [← IsLocalization.mk'_mul, projS_mk']
  simp only [projS_mk', ← IsLocalization.mk'_mul]
  rw [coeff_mul_projT]
  have hfun : ∀ (F : Finset (ZMod n)),
      ∑ b ∈ F, IsLocalization.mk' (S n) (projT n b f₁ * projT n (a - b) f₂) (u₁ * u₂) =
        IsLocalization.mk' (S n) (∑ b ∈ F, projT n b f₁ * projT n (a - b) f₂) (u₁ * u₂) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [IsLocalization.mk'_zero]
    | insert b F hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, ih, mk'_add_self_S]
  exact (hfun Finset.univ).symm

noncomputable def Sa (n : ℕ) [NeZero n] (a : ZMod n) : Submodule (R n) (S n) :=
  LinearMap.range (projS n a)

lemma mem_Sa_iff (n : ℕ) [NeZero n] (a : ZMod n) (s : S n) :
    s ∈ Sa n a ↔ projS n a s = s := by
  constructor
  · rintro ⟨t, rfl⟩; simp [projS_projS]
  · intro h; exact ⟨s, h⟩

lemma mul_mem_Sa (n : ℕ) [NeZero n] {a b : ZMod n} {s₁ s₂ : S n}
    (h₁ : s₁ ∈ Sa n a) (h₂ : s₂ ∈ Sa n b) : s₁ * s₂ ∈ Sa n (a + b) := by
  rw [mem_Sa_iff] at h₁ h₂ ⊢
  rw [projS_mul, Finset.sum_eq_single a]
  · rw [add_sub_cancel_left, h₁, h₂]
  · intro c _ hc
    rw [← h₁, projS_projS, if_neg hc, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma one_mem_Sa_zero (n : ℕ) [NeZero n] : (1 : S n) ∈ Sa n 0 := by
  rw [mem_Sa_iff]
  have h1s : (1 : S n) = IsLocalization.mk' (S n) (1 : T) (1 : U n) := by
    rw [IsLocalization.mk'_one (M := U n), map_one]
  rw [h1s, projS_mk']
  have h1 : projT n 0 (1 : T) = 1 := (mem_T0_iff n 1).mp (T0 n).one_mem
  rw [h1]

lemma algMap_mem_Sa_zero (n : ℕ) [NeZero n] (r : R n) :
    algebraMap (R n) (S n) r ∈ Sa n 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_Sa_zero n)

noncomputable def RToSaZero (n : ℕ) [NeZero n] : R n ≃ₗ[R n] Sa n 0 :=
  LinearEquiv.ofBijective
    { toFun := fun r => ⟨algebraMap (R n) (S n) r, algMap_mem_Sa_zero n r⟩
      map_add' := fun r₁ r₂ => Subtype.ext (map_add _ r₁ r₂)
      map_smul' := fun r₁ r₂ => Subtype.ext (by simp [Algebra.smul_def]) }
    ⟨fun r₁ r₂ h => by
      have h' : RToS n r₁ = RToS n r₂ := congrArg Subtype.val h
      obtain ⟨⟨g₁, w₁⟩, rfl⟩ := IsLocalization.mk'_surjective (m0 n).primeCompl r₁
      obtain ⟨⟨g₂, w₂⟩, rfl⟩ := IsLocalization.mk'_surjective (m0 n).primeCompl r₂
      rw [RToS_mk', RToS_mk', IsLocalization.eq] at h'
      rcases h' with ⟨c, hc⟩
      rcases c.2 with ⟨vc, hvc, huc⟩
      rw [IsLocalization.eq]
      refine ⟨⟨vc, hvc⟩, ?_⟩
      apply Subtype.ext
      dsimp only at hc ⊢
      rw [← huc] at hc
      exact hc,
     fun s => by
      rcases s with ⟨s, hs⟩
      rw [mem_Sa_iff] at hs
      obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s
      dsimp only at hs
      rcases u.2 with ⟨v, hv, huv⟩
      refine ⟨IsLocalization.mk' (R n)
          ⟨projT n 0 f, (mem_T0_iff n _).mpr (by simp [projT_projT])⟩ ⟨v, hv⟩,
        Subtype.ext ?_⟩
      change RToS n _ = IsLocalization.mk' (S n) f u
      rw [RToS_mk', ← hs, projS_mk']
      congr 1
      exact Subtype.ext huv⟩

lemma isFinite_S (n : ℕ) (hn : 0 < n) : Module.Finite (R n) (S n) := by
  classical
  let B : Finset (S n) :=
    ((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).image
      (fun p => algebraMap T (S n) ((X 0 : T) ^ p.1.1 * (X 1 : T) ^ p.1.2 * (X 2 : T) ^ p.2))
  refine ⟨⟨B, ?_⟩⟩
  rw [eq_top_iff]
  intro s _
  obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s
  dsimp only
  rcases u.2 with ⟨v, hv, huv⟩
  have hmk : IsLocalization.mk' (S n) f u =
      (IsLocalization.mk' (R n) 1 ⟨v, hv⟩) • (algebraMap T (S n) f) := by
    rw [Algebra.smul_def]
    change IsLocalization.mk' (S n) f u =
      RToS n (IsLocalization.mk' (R n) 1 ⟨v, hv⟩) * algebraMap T (S n) f
    rw [RToS_mk', ← IsLocalization.mk'_one (M := U n) (S n) f, ← IsLocalization.mk'_mul]
    simp only [Subalgebra.coe_one, one_mul, mul_one]
    congr 1; exact Subtype.ext huv.symm
  rw [hmk]
  refine Submodule.smul_mem _ _ ?_
  rw [MvPolynomial.as_sum f, map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  let q0 := d 0 / n; let r0 := d 0 % n
  let q1 := d 1 / n; let r1 := d 1 % n
  let q2 := d 2 / n; let r2 := d 2 % n
  let qd : Fin 3 →₀ ℕ := Finsupp.single 0 (q0 * n) + Finsupp.single 1 (q1 * n) +
    Finsupp.single 2 (q2 * n)
  let rd : Fin 3 →₀ ℕ := Finsupp.single 0 r0 + Finsupp.single 1 r1 + Finsupp.single 2 r2
  have hqd_dvd : n ∣ qd 0 + qd 1 + qd 2 := by
    refine ⟨q0 + q1 + q2, ?_⟩
    simp only [qd, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false]
    ring
  have hd_eq : qd + rd = d := by
    ext i
    fin_cases i
    · change qd 0 + rd 0 = d 0
      simp only [qd, rd, q0, r0, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq,
        ite_true, ite_false, add_zero]
      have := Nat.div_add_mod' (d 0) n; omega
    · change qd 1 + rd 1 = d 1
      simp only [qd, rd, q1, r1, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq,
        ite_true, ite_false, add_zero, zero_add]
      have := Nat.div_add_mod' (d 1) n; omega
    · change qd 2 + rd 2 = d 2
      simp only [qd, rd, q2, r2, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq,
        ite_true, ite_false, add_zero, zero_add]
      have := Nat.div_add_mod' (d 2) n; omega
  have hmon : (monomial d (f.coeff d) : T) =
      (monomial qd (f.coeff d) : T) * ((X 0 : T) ^ r0 * (X 1 : T) ^ r1 * (X 2 : T) ^ r2) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul, monomial_mul, monomial_mul, mul_one, mul_one, mul_one, hd_eq]
  have hqmem : (monomial qd (f.coeff d) : T) ∈ T0 n := by
    have : (monomial qd (f.coeff d) : T) = f.coeff d • monomial qd 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Subalgebra.smul_mem (T0 n) (monomial_mem_T0 n qd hqd_dvd) _
  rw [hmon, map_mul]
  have hsmul : algebraMap T (S n) (monomial qd (f.coeff d)) *
      algebraMap T (S n) ((X 0 : T) ^ r0 * (X 1 : T) ^ r1 * (X 2 : T) ^ r2) =
      (algebraMap (T0 n) (R n) ⟨monomial qd (f.coeff d), hqmem⟩) •
      algebraMap T (S n) ((X 0 : T) ^ r0 * (X 1 : T) ^ r1 * (X 2 : T) ^ r2) := by
    rw [Algebra.smul_def]
    congr 1
    exact (RToS_algMap n ⟨monomial qd (f.coeff d), hqmem⟩).symm
  rw [hsmul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [B, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range]
  exact ⟨((r0, r1), r2), ⟨⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩, Nat.mod_lt _ hn⟩, rfl⟩

lemma isFinite_Sa (n : ℕ) [NeZero n] (hn : 0 < n) (a : ZMod n) :
    Module.Finite (R n) (Sa n a) := by
  have := isFinite_S n hn
  exact Module.Finite.of_surjective (LinearMap.rangeRestrict (projS n a))
    (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)

-- Regular sequence [x^n, y^n, z^n] in R n
noncomputable def xnT0 (n : ℕ) (i : Fin 3) : T0 n :=
  ⟨(X i : T) ^ n, by
    rw [X_pow_eq_monomial]
    exact monomial_mem_T0 n (Finsupp.single i n) ⟨1, by fin_cases i <;> simp⟩⟩

noncomputable def xnR (n : ℕ) (i : Fin 3) : R n :=
  algebraMap (T0 n) (R n) (xnT0 n i)

noncomputable def rsList (n : ℕ) : List (R n) :=
  [xnR n 0, xnR n 1, xnR n 2]

lemma xnR_mem_maximalIdeal (n : ℕ) (hn : 0 < n) (i : Fin 3) :
    xnR n i ∈ IsLocalRing.maximalIdeal (R n) := by
  rw [xnR, IsLocalization.AtPrime.to_map_mem_maximal_iff (R n) (m0 n) (xnT0 n i)]
  rw [mem_m0_iff]
  change ((X i : T) ^ n).coeff 0 = 0
  rw [X_pow_eq_monomial, coeff_monomial, if_neg]
  intro h
  have := congr_arg (fun d : Fin 3 →₀ ℕ => d i) h
  simp at this
  omega

lemma mem_span_xpow_iff (n : ℕ) (k : Fin 3) (f : T) :
    (∀ d, (∀ j : Fin 3, j < k → d j < n) → f.coeff d = 0) ↔
      f ∈ Ideal.span ((Finset.univ.filter (fun j : Fin 3 => j < k)).image
        (fun j => (X j : T) ^ n) : Set T) := by
  constructor
  · intro hf
    rw [MvPolynomial.as_sum f]
    refine Ideal.sum_mem _ fun d _ => ?_
    by_cases hlt : ∀ j : Fin 3, j < k → d j < n
    · rw [hf d hlt, map_zero]; exact Ideal.zero_mem _
    · push Not at hlt
      rcases hlt with ⟨j, hjk, hge⟩
      have hadd : Finsupp.single j n + (d - Finsupp.single j n) = d := by
        ext i
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [hij]
      have hmul : monomial d (f.coeff d) =
          (X j : T) ^ n * monomial (d - Finsupp.single j n) (f.coeff d) := by
        rw [X_pow_eq_monomial, monomial_mul, one_mul, hadd]
      rw [hmul, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨j, hjk, rfl⟩))
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro y hy d hd
      rw [Finset.coe_image, Set.mem_image] at hy
      rcases hy with ⟨j, hj, rfl⟩
      have hjk : j < k := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      rw [X_pow_eq_monomial, coeff_monomial, if_neg]
      intro heq
      have := congr_arg (fun e : Fin 3 →₀ ℕ => e j) heq
      simp at this
      have := hd j hjk
      omega
    · intro d _; simp
    · intro a b _ _ ha hb d hd; rw [coeff_add, ha d hd, hb d hd, add_zero]
    · intro c a _ ha d hd
      rw [smul_eq_mul, coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = d := by simpa using hx
      have hx2 : ∀ j : Fin 3, j < k → x.2 j < n := by
        intro j hjk
        have hdj := hd j hjk
        have : x.1 j + x.2 j = d j := by rw [← hsum]; rfl
        omega
      rw [ha x.2 hx2, mul_zero]

lemma xpow_regular_on_T (n : ℕ) (k : Fin 3) (f : T)
    (hf : (X k : T) ^ n * f ∈ Ideal.span
      ((Finset.univ.filter (fun j : Fin 3 => j < k)).image (fun j => (X j : T) ^ n) : Set T)) :
    f ∈ Ideal.span
      ((Finset.univ.filter (fun j : Fin 3 => j < k)).image (fun j => (X j : T) ^ n) : Set T) := by
  rw [← mem_span_xpow_iff] at hf ⊢
  intro d hd
  have hdk : ∀ j : Fin 3, j < k → (d + Finsupp.single k n) j < n := by
    intro j hjk
    have hne : j ≠ k := ne_of_lt hjk
    simp [hne, hd j hjk]
  have h0 := hf (d + Finsupp.single k n) hdk
  rw [X_pow_eq_monomial, coeff_monomial_mul'] at h0
  simpa [Finsupp.single_le_iff] using h0

lemma algebraMap_xnR (n : ℕ) (i : Fin 3) :
    algebraMap (R n) (S n) (xnR n i) = algebraMap T (S n) ((X i : T) ^ n) :=
  RToS_algMap n (xnT0 n i)

lemma isWeaklyRegular_S (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (S n) (rsList n) := by
  classical
  rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
  intro ⟨iv, hiv⟩ q₁ q₂ hq
  induction q₁ using Submodule.Quotient.induction_on with | H s₁ =>
  induction q₂ using Submodule.Quotient.induction_on with | H s₂ =>
  dsimp only at hq
  rw [Submodule.Quotient.eq]
  have hsub : (rsList n)[iv] • (s₁ - s₂) ∈
      (Ideal.ofList ((rsList n).take iv) • (⊤ : Submodule (R n) (S n))) := by
    rw [smul_sub]
    exact (Submodule.Quotient.eq _).mp hq
  set s := s₁ - s₂
  have hi3 : iv < 3 := hiv
  let k : Fin 3 := ⟨iv, hi3⟩
  have hxk : (rsList n)[iv] = xnR n k := by
    dsimp only [k]
    interval_cases iv <;> rfl
  let I_T : Ideal T := Ideal.span
    ((Finset.univ.filter (fun j : Fin 3 => j < k)).image (fun j => (X j : T) ^ n) : Set T)
  have htake_all : ∀ (m : ℕ) (hm : m < 3),
      Ideal.ofList ((rsList n).take m) =
        Ideal.span ((Finset.univ.filter (fun j : Fin 3 => j < (⟨m, hm⟩ : Fin 3))).image
          (fun j => xnR n j) : Set (R n)) := by
    intro m hm
    interval_cases m
    · simp [rsList, Ideal.ofList_nil]
    · simp only [rsList, List.take_succ_cons, List.take_zero, Ideal.ofList_cons,
        Ideal.ofList_nil, sup_bot_eq]
      congr 1; ext r; simp
    · simp only [rsList, List.take_succ_cons, List.take_zero, Ideal.ofList_cons,
        Ideal.ofList_nil, sup_bot_eq]
      have hset : ((Finset.univ.filter (fun j : Fin 3 => j < (⟨2, by decide⟩ : Fin 3))).image
          (fun j => xnR n j) : Set (R n)) = {xnR n 0, xnR n 1} := by
        ext r; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp at hj ⊢
        · rintro (rfl | rfl)
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨1, by decide, rfl⟩
      rw [hset, Ideal.span_insert]
  have hId_eq : ∀ x : S n,
      x ∈ Ideal.ofList ((rsList n).take iv) • (⊤ : Submodule (R n) (S n)) ↔
        x ∈ Ideal.map (algebraMap T (S n)) I_T := by
    have htake := htake_all iv hi3
    rw [htake]
    have hsmul_top : ∀ x : S n,
        x ∈ Ideal.span ((Finset.univ.filter (fun j : Fin 3 => j < k)).image
          (fun j => xnR n j) : Set (R n)) • (⊤ : Submodule (R n) (S n)) ↔
        x ∈ Ideal.map (algebraMap (R n) (S n))
          (Ideal.span ((Finset.univ.filter (fun j : Fin 3 => j < k)).image
            (fun j => xnR n j) : Set (R n))) := by
      intro x
      rw [Ideal.map_span]
      constructor
      · intro hx
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro r hr y _
          have hr' : algebraMap (R n) (S n) r ∈
              Ideal.span (algebraMap (R n) (S n) '' _) :=
            Ideal.mem_map_of_mem (algebraMap (R n) (S n)) hr |> fun h => by
              rwa [Ideal.map_span] at h
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_right y _ hr'
        · intro x y hx hy; exact add_mem hx hy
      · intro hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨r, hr, rfl⟩
          rw [show algebraMap (R n) (S n) r = r • (1 : S n) by simp [Algebra.smul_def]]
          exact Submodule.smul_mem_smul (Ideal.subset_span hr) Submodule.mem_top
        · exact zero_mem _
        · intro x y _ _ hx hy; exact add_mem hx hy
        · intro c x _ hx
          refine Submodule.smul_induction_on hx ?_ ?_
          · intro r hr y _
            have hcomm : c • (r • y) = r • (c * y) := by
              rw [smul_eq_mul, Algebra.smul_def, Algebra.smul_def]; ring
            rw [hcomm]
            exact Submodule.smul_mem_smul hr Submodule.mem_top
          · intro a b ha hb; rw [smul_add]; exact add_mem ha hb
    intro x
    rw [hsmul_top x, Ideal.map_span, Ideal.map_span]
    have hset : algebraMap (R n) (S n) ''
        ((Finset.univ.filter (fun j : Fin 3 => j < k)).image (fun j => xnR n j) : Set (R n)) =
        algebraMap T (S n) ''
        ((Finset.univ.filter (fun j : Fin 3 => j < k)).image (fun j => (X j : T) ^ n) : Set T) := by
      ext y; simp [Set.mem_image, algebraMap_xnR]
    rw [hset]
  have hmem1 : (rsList n)[iv] • s ∈ Ideal.map (algebraMap T (S n)) I_T :=
    (hId_eq _).mp hsub
  rw [hId_eq s]
  obtain ⟨⟨f, u⟩, hs_eq⟩ := IsLocalization.mk'_surjective (U n) s
  dsimp only at hs_eq
  rw [← hs_eq] at hmem1 ⊢
  rw [hxk, Algebra.smul_def, algebraMap_xnR] at hmem1
  have hmul_mk : algebraMap T (S n) ((X k : T) ^ n) * IsLocalization.mk' (S n) f u =
      IsLocalization.mk' (S n) ((X k : T) ^ n * f) u := by
    rw [← IsLocalization.mk'_one (M := U n) (S n), ← IsLocalization.mk'_mul, one_mul]
  rw [hmul_mk] at hmem1
  rw [IsLocalization.mem_map_algebraMap_iff (U n) (S n)] at hmem1 ⊢
  rcases hmem1 with ⟨⟨g, v⟩, hgv⟩
  have hgv' : IsLocalization.mk' (S n) g.1 v =
      IsLocalization.mk' (S n) ((X k : T) ^ n * f) u := by
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    exact hgv.symm
  rw [IsLocalization.eq] at hgv'
  rcases hgv' with ⟨c, hc⟩
  have hdiv : (X k : T) ^ n * ((c : T) * (v : T) * f) ∈ I_T := by
    have heq : (X k : T) ^ n * ((c : T) * (v : T) * f) =
        ((c : T) * (u : T)) * g.1 := by
      calc (X k : T) ^ n * ((c : T) * (v : T) * f)
        = (c : T) * ((v : T) * ((X k : T) ^ n * f)) := by ring
        _ = (c : T) * ((u : T) * g.1) := hc.symm
        _ = ((c : T) * (u : T)) * g.1 := by ring
    rw [heq]
    exact Ideal.mul_mem_left I_T _ g.2
  have hcvf : (c : T) * (v : T) * f ∈ I_T := xpow_regular_on_T n k _ hdiv
  refine ⟨⟨⟨(c : T) * (v : T) * f, hcvf⟩, c * v * u⟩, ?_⟩
  change IsLocalization.mk' (S n) f u * algebraMap T (S n) ((c * v * u : U n) : T) =
    algebraMap T (S n) ((c : T) * (v : T) * f)
  have hmk_eq : IsLocalization.mk' (S n) ((c : T) * (v : T) * f) (c * v * u) =
      IsLocalization.mk' (S n) f u := by
    rw [IsLocalization.eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, Submonoid.coe_mul]
    ring
  exact (IsLocalization.mk'_eq_iff_eq_mul.mp hmk_eq).symm

lemma isWeaklyRegular_of_retract {R' M₁ M₂ : Type*} [CommRing R']
    [AddCommGroup M₁] [Module R' M₁] [AddCommGroup M₂] [Module R' M₂]
    (ι : M₁ →ₗ[R'] M₂) (π : M₂ →ₗ[R'] M₁) (hπ : ∀ x, π (ι x) = x)
    (rs : List R') (hreg : RingTheory.Sequence.IsWeaklyRegular M₂ rs) :
    RingTheory.Sequence.IsWeaklyRegular M₁ rs := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin] at hreg ⊢
  intro i q₁ q₂ hq
  induction q₁ using Submodule.Quotient.induction_on with | H x₁ =>
  induction q₂ using Submodule.Quotient.induction_on with | H x₂ =>
  dsimp only at hq
  rw [Submodule.Quotient.eq]
  have hsub : rs[i.1] • (x₁ - x₂) ∈ Ideal.ofList (rs.take i.1) • (⊤ : Submodule R' M₁) := by
    rw [smul_sub]
    exact (Submodule.Quotient.eq _).mp hq
  have hι : rs[i.1] • ι (x₁ - x₂) ∈ Ideal.ofList (rs.take i.1) • (⊤ : Submodule R' M₂) := by
    rw [← map_smul]
    refine Submodule.smul_induction_on hsub ?_ ?_
    · intro r hr y _; rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  have h2 : ι (x₁ - x₂) ∈ Ideal.ofList (rs.take i.1) • (⊤ : Submodule R' M₂) := by
    have := hreg i (a₁ := Submodule.Quotient.mk (ι (x₁ - x₂))) (a₂ := 0) (by
      dsimp only
      rw [smul_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hι)
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  rw [← hπ (x₁ - x₂)]
  refine Submodule.smul_induction_on h2 ?_ ?_
  · intro r hr y _; rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb

lemma isWeaklyRegular_Sa (n : ℕ) [NeZero n] (a : ZMod n) :
    RingTheory.Sequence.IsWeaklyRegular (Sa n a) (rsList n) :=
  isWeaklyRegular_of_retract (Sa n a).subtype (LinearMap.rangeRestrict (projS n a))
    (fun x => Subtype.ext ((mem_Sa_iff n a x.1).mp x.2)) (rsList n) (isWeaklyRegular_S n)

lemma isWeaklyRegular_pi_fintype {R' : Type*} [CommRing R'] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R' (M i)]
    (rs : List R') (h : ∀ i, RingTheory.Sequence.IsWeaklyRegular (M i) rs) :
    RingTheory.Sequence.IsWeaklyRegular (∀ i, M i) rs := by
  simp only [RingTheory.Sequence.isWeaklyRegular_iff_Fin] at h ⊢
  intro k q₁ q₂ hq
  induction q₁ using Submodule.Quotient.induction_on with | H x₁ =>
  induction q₂ using Submodule.Quotient.induction_on with | H x₂ =>
  dsimp only at hq
  rw [Submodule.Quotient.eq]
  have hsub : rs[k.1] • (x₁ - x₂) ∈
      Ideal.ofList (rs.take k.1) • (⊤ : Submodule R' (∀ i, M i)) := by
    rw [smul_sub]
    exact (Submodule.Quotient.eq _).mp hq
  have hcoord : ∀ i : ι, (x₁ - x₂) i ∈ Ideal.ofList (rs.take k.1) • (⊤ : Submodule R' (M i)) := by
    intro i
    have hi : rs[k.1] • (x₁ - x₂) i ∈ Ideal.ofList (rs.take k.1) • (⊤ : Submodule R' (M i)) := by
      have : (rs[k.1] • (x₁ - x₂)) i ∈ Ideal.ofList (rs.take k.1) • (⊤ : Submodule R' (M i)) := by
        refine Submodule.smul_induction_on hsub ?_ ?_
        · intro r hr y _; exact Submodule.smul_mem_smul hr Submodule.mem_top
        · intro a b ha hb; exact add_mem ha hb
      exact this
    have := h i k (a₁ := Submodule.Quotient.mk ((x₁ - x₂) i)) (a₂ := 0) (by
      dsimp only; rw [smul_zero]; exact (Submodule.Quotient.mk_eq_zero _).mpr hi)
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  have hdecomp : x₁ - x₂ = ∑ i : ι, Pi.single i ((x₁ - x₂) i) := by
    ext j; simp
  rw [hdecomp]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine Submodule.smul_induction_on (hcoord i) ?_ ?_
  · intro r hr y _
    rw [show Pi.single i (r • y) = r • Pi.single i y by
      ext j; by_cases hij : j = i
      · subst hij; simp
      · simp [hij]]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro a b ha hb
    rw [show Pi.single i (a + b) = Pi.single i a + Pi.single i b by
      ext j; by_cases hij : j = i
      · subst hij; simp
      · simp [hij]]
    exact add_mem ha hb

-- Top ≠ ofList (rsList n) • ⊤ on R n (and on Sa n 0, and any nonempty product with Sa n 0)!
lemma top_ne_smul_R (n : ℕ) (hn : 0 < n) :
    (⊤ : Submodule (R n) (R n)) ≠ Ideal.ofList (rsList n) • ⊤ := by
  intro heq
  have h1 : (1 : R n) ∈ Ideal.ofList (rsList n) • (⊤ : Submodule (R n) (R n)) := by
    rw [← heq]; trivial
  have hle : Ideal.ofList (rsList n) ≤ IsLocalRing.maximalIdeal (R n) := by
    rw [rsList, Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_nil,
      sup_bot_eq]
    refine sup_le ?_ (sup_le ?_ ?_) <;>
      rw [Ideal.span_singleton_le_iff_mem] <;>
      exact xnR_mem_maximalIdeal n hn _
  have h1m : (1 : R n) ∈ IsLocalRing.maximalIdeal (R n) := by
    refine Submodule.smul_induction_on h1 ?_ ?_
    · intro r hr y _
      exact Ideal.mul_mem_right y _ (hle hr)
    · intro a b ha hb; exact add_mem ha hb
  exact (IsLocalRing.maximalIdeal.isMaximal (R n)).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)

lemma isRegular_R (n : ℕ) [NeZero n] (hn : 0 < n) :
    RingTheory.Sequence.IsRegular (R n) (rsList n) := by
  refine ⟨?_, top_ne_smul_R n hn⟩
  exact ((RToSaZero n).isWeaklyRegular_congr (rsList n)).mpr (isWeaklyRegular_Sa n 0)

-- Split out helpers for ringKrullDim (R n) = 3!
lemma m0_cube_mem_xn_span (n : ℕ) [NeZero n] (g : T0 n) (hg_m0 : g ∈ m0 n) :
    g ^ 3 ∈ Ideal.span ({xnT0 n 0, xnT0 n 1, xnT0 n 2} : Set (T0 n)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hg_deg : ∀ e : Fin 3 →₀ ℕ, e 0 + e 1 + e 2 < n → (g : T).coeff e = 0 := by
    intro e he
    by_cases he0 : e = 0
    · subst he0; exact (mem_m0_iff n g).mp hg_m0
    · have hpos : 0 < e 0 + e 1 + e 2 := by
        by_contra h0; apply he0; ext i; fin_cases i <;> simp <;> omega
      have hnd : degMod n e ≠ 0 := by
        intro h0
        simp only [degMod] at h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        rcases h0 with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k =>
          have hnk : n * (k + 1) = n * k + n := by ring
          omega
      exact g.2 e hnd
  have hmul_deg : ∀ (p q : T) (a b : ℕ),
      (∀ e, e 0 + e 1 + e 2 < a → p.coeff e = 0) →
      (∀ e, e 0 + e 1 + e 2 < b → q.coeff e = 0) →
      ∀ e, e 0 + e 1 + e 2 < a + b → (p * q).coeff e = 0 := by
    intro p q a b hp hq e he
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = e := by simpa using hx
    have h0 : x.1 0 + x.2 0 = e 0 := by rw [← hsum]; rfl
    have h1 : x.1 1 + x.2 1 = e 1 := by rw [← hsum]; rfl
    have h2 : x.1 2 + x.2 2 = e 2 := by rw [← hsum]; rfl
    by_cases ha : x.1 0 + x.1 1 + x.1 2 < a
    · rw [hp x.1 ha, zero_mul]
    · rw [hq x.2 (by omega), mul_zero]
  have hdvd_supp : ∀ d : ((g : T) ^ 3).support, n ∣ d.1 0 + d.1 1 + d.1 2 := fun d => by
    have hdeg0 : degMod n d.1 = 0 := by
      by_contra hne; exact (mem_support_iff.mp d.2) ((g ^ 3).2 d.1 hne)
    exact (ZMod.natCast_eq_zero_iff _ _).mp hdeg0
  have hsum_g3 : g ^ 3 = ∑ d ∈ ((g : T) ^ 3).support.attach,
      (algebraMap ℚ (T0 n) (((g : T) ^ 3).coeff d.1)) *
        (⟨monomial d.1 1, monomial_mem_T0 n d.1 (hdvd_supp d)⟩ : T0 n) := by
    apply Subtype.ext
    change ((g : T) ^ 3) = (T0 n).val (∑ d ∈ ((g : T) ^ 3).support.attach, _)
    rw [map_sum]
    have hrew : ∀ d ∈ ((g : T) ^ 3).support.attach,
        (T0 n).val (algebraMap ℚ (T0 n) (((g : T) ^ 3).coeff d.1) *
          (⟨monomial d.1 (1 : ℚ), monomial_mem_T0 n d.1 (hdvd_supp d)⟩ : T0 n)) =
        monomial d.1 (((g : T) ^ 3).coeff d.1) := fun d _ => by
      change C (((g : T) ^ 3).coeff d.1) * monomial d.1 (1 : ℚ) = _
      rw [C_mul_monomial, mul_one]
    rw [Finset.sum_congr rfl hrew,
      Finset.sum_attach ((g : T) ^ 3).support (fun d => monomial d (((g : T) ^ 3).coeff d))]
    exact MvPolynomial.as_sum ((g : T) ^ 3)
  rw [hsum_g3]
  refine Ideal.sum_mem _ fun d _ => ?_
  apply Ideal.mul_mem_left
  have hge3n : 3 * n ≤ d.1 0 + d.1 1 + d.1 2 := by
    by_contra hlt
    have h3 : ((g : T) ^ 3).coeff d.1 = 0 := by
      let e : Fin 3 →₀ ℕ := d.1
      have he_lt : e 0 + e 1 + e 2 < n + (n + n) := by dsimp [e]; omega
      change ((g : T) ^ 3).coeff e = 0
      rw [pow_three]
      exact hmul_deg (g : T) ((g : T) * (g : T)) n (n + n) hg_deg
        (hmul_deg (g : T) (g : T) n n hg_deg hg_deg) e he_lt
    exact (mem_support_iff.mp d.2) h3
  have hdvd : n ∣ d.1 0 + d.1 1 + d.1 2 := hdvd_supp d
  have hmon_mem : ∀ j : Fin 3, n ≤ d.1 j →
      (⟨monomial d.1 1, monomial_mem_T0 n d.1 hdvd⟩ : T0 n) ∈
        Ideal.span ({xnT0 n 0, xnT0 n 1, xnT0 n 2} : Set (T0 n)) := by
    intro j hdj
    let d' := d.1 - Finsupp.single j n
    have hd'_add : Finsupp.single j n + d' = d.1 := by
      ext i; by_cases hij : i = j
      · subst hij; simp [d']; omega
      · simp [d', hij]
    have hd'_dvd : n ∣ d' 0 + d' 1 + d' 2 := by
      have h0 := congr_arg (fun e : Fin 3 →₀ ℕ => e 0) hd'_add
      have h1 := congr_arg (fun e : Fin 3 →₀ ℕ => e 1) hd'_add
      have h2 := congr_arg (fun e : Fin 3 →₀ ℕ => e 2) hd'_add
      have hsum' : d' 0 + d' 1 + d' 2 + n = d.1 0 + d.1 1 + d.1 2 := by
        have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by
          rcases j with ⟨jv, hjv⟩
          have : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
          rcases this with rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        rcases hcases with rfl | rfl | rfl <;> simp at h0 h1 h2 <;> omega
      rcases hdvd with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨k, ?_⟩
        have : n * (k + 1) = n * k + n := by ring
        omega
    have hmul : (⟨monomial d.1 1, monomial_mem_T0 n d.1 hdvd⟩ : T0 n) =
        xnT0 n j * ⟨monomial d' 1, monomial_mem_T0 n d' hd'_dvd⟩ := by
      apply Subtype.ext
      change monomial d.1 1 = (X j : T) ^ n * monomial d' 1
      rw [X_pow_eq_monomial, monomial_mul, one_mul, hd'_add]
    rw [hmul, mul_comm]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    fin_cases j <;> simp
  have hsome : n ≤ d.1 0 ∨ n ≤ d.1 1 ∨ n ≤ d.1 2 := by omega
  rcases hsome with h0 | h1 | h2
  · exact hmon_mem 0 h0
  · exact hmon_mem 1 h1
  · exact hmon_mem 2 h2

lemma quot_rsList_map_surjective (n : ℕ) [NeZero n] :
    Function.Surjective ((Ideal.Quotient.mkₐ ℚ (Ideal.ofList (rsList n))).comp
      (IsScalarTower.toAlgHom ℚ (T0 n) (R n))) := by
  let φ : T0 n →ₐ[ℚ] R n ⧸ Ideal.ofList (rsList n) :=
    (Ideal.Quotient.mkₐ ℚ (Ideal.ofList (rsList n))).comp (IsScalarTower.toAlgHom ℚ (T0 n) (R n))
  have hker : Ideal.span ({xnT0 n 0, xnT0 n 1, xnT0 n 2} : Set (T0 n)) ≤
      RingHom.ker φ.toRingHom := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl)
    · change Ideal.Quotient.mk (Ideal.ofList (rsList n)) (xnR n 0) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simp [rsList, Ideal.ofList_cons, Ideal.mem_sup_left]
    · change Ideal.Quotient.mk (Ideal.ofList (rsList n)) (xnR n 1) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simp only [rsList, Ideal.ofList_cons]
      exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span rfl))
    · change Ideal.Quotient.mk (Ideal.ofList (rsList n)) (xnR n 2) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      simp only [rsList, Ideal.ofList_cons]
      exact Ideal.mem_sup_right (Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span rfl)))
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective (m0 n).primeCompl r
  dsimp only
  let c : ℚ := (u.1 : T).coeff 0
  have hc : c ≠ 0 := (mem_primeCompl_iff n u.1).mp u.2
  let g : T0 n := u.1 - algebraMap ℚ (T0 n) c
  have hg_m0 : g ∈ m0 n := by
    rw [mem_m0_iff]
    change ((u.1 : T) - C c).coeff 0 = 0
    rw [coeff_sub, coeff_C, if_pos rfl, sub_self]
  have hg3 : φ (g ^ 3) = 0 := hker (m0_cube_mem_xn_span n g hg_m0)
  let inv_u : T0 n := algebraMap ℚ (T0 n) c⁻¹ - algebraMap ℚ (T0 n) (c⁻¹ ^ 2) * g +
    algebraMap ℚ (T0 n) (c⁻¹ ^ 3) * g ^ 2
  have hinv : φ u.1 * φ inv_u = 1 := by
    rw [← map_mul]
    have hu_eq : u.1 = algebraMap ℚ (T0 n) c + g := by simp [g]
    have hcalc : u.1 * inv_u = 1 + algebraMap ℚ (T0 n) (c⁻¹ ^ 3) * g ^ 3 := by
      rw [hu_eq]
      simp only [inv_u]
      have hc1 : algebraMap ℚ (T0 n) c * algebraMap ℚ (T0 n) c⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one]
      have hc2 : algebraMap ℚ (T0 n) c * algebraMap ℚ (T0 n) (c⁻¹ ^ 2) =
          algebraMap ℚ (T0 n) c⁻¹ := by
        rw [← map_mul]; congr 1; field_simp
      have hc3 : algebraMap ℚ (T0 n) c * algebraMap ℚ (T0 n) (c⁻¹ ^ 3) =
          algebraMap ℚ (T0 n) (c⁻¹ ^ 2) := by
        rw [← map_mul]; congr 1; field_simp
      calc (algebraMap ℚ (T0 n) c + g) *
          (algebraMap ℚ (T0 n) c⁻¹ - algebraMap ℚ (T0 n) (c⁻¹ ^ 2) * g +
            algebraMap ℚ (T0 n) (c⁻¹ ^ 3) * g ^ 2)
        = (algebraMap ℚ (T0 n) c * algebraMap ℚ (T0 n) c⁻¹) +
          (algebraMap ℚ (T0 n) c⁻¹ - algebraMap ℚ (T0 n) c * algebraMap ℚ (T0 n) (c⁻¹ ^ 2)) * g +
          (algebraMap ℚ (T0 n) c * algebraMap ℚ (T0 n) (c⁻¹ ^ 3) -
            algebraMap ℚ (T0 n) (c⁻¹ ^ 2)) * g ^ 2 +
          algebraMap ℚ (T0 n) (c⁻¹ ^ 3) * g ^ 3 := by ring
        _ = 1 + algebraMap ℚ (T0 n) (c⁻¹ ^ 3) * g ^ 3 := by rw [hc1, hc2, hc3]; ring
    rw [hcalc, map_add, map_one, map_mul, hg3, mul_zero, add_zero]
  refine ⟨a * inv_u, ?_⟩
  have hmk : Ideal.Quotient.mk (Ideal.ofList (rsList n)) (IsLocalization.mk' (R n) a u) *
      φ u.1 = φ a := by
    change Ideal.Quotient.mk _ (IsLocalization.mk' (R n) a u) *
        Ideal.Quotient.mk _ (algebraMap (T0 n) (R n) u.1) =
      Ideal.Quotient.mk _ (algebraMap (T0 n) (R n) a)
    rw [← map_mul]
    congr 1
    exact IsLocalization.mk'_spec (R n) a u
  calc φ (a * inv_u) = φ a * φ inv_u := map_mul φ a inv_u
    _ = (Ideal.Quotient.mk (Ideal.ofList (rsList n)) (IsLocalization.mk' (R n) a u) * φ u.1) *
          φ inv_u := by rw [hmk]
    _ = Ideal.Quotient.mk (Ideal.ofList (rsList n)) (IsLocalization.mk' (R n) a u) *
          (φ u.1 * φ inv_u) := by ring
    _ = Ideal.Quotient.mk (Ideal.ofList (rsList n)) (IsLocalization.mk' (R n) a u) := by
        rw [hinv, mul_one]

lemma ringKrullDim_R_eq_three (n : ℕ) [NeZero n] (hn : 0 < n) :
    ringKrullDim (R n) = (3 : WithBot ℕ∞) := by
  classical
  have hNoeth := isNoetherianRing_R n
  have hreg := isRegular_R n hn
  have hdim := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (rsList n) hreg
  have hlen : (rsList n).length = 3 := rfl
  rw [hlen] at hdim
  let Q := R n ⧸ Ideal.ofList (rsList n)
  have hQ_nontriv : Nontrivial Q := by
    have hne : Ideal.ofList (rsList n) ≠ ⊤ := by
      intro htop
      apply top_ne_smul_R n hn
      rw [htop]
      ext x; simp
    exact Ideal.Quotient.nontrivial_iff.mpr hne
  have hQ_fin : Module.Finite ℚ Q := by
    let φ : T0 n →ₐ[ℚ] Q :=
      (Ideal.Quotient.mkₐ ℚ (Ideal.ofList (rsList n))).comp (IsScalarTower.toAlgHom ℚ (T0 n) (R n))
    have hφ_surj : Function.Surjective φ := quot_rsList_map_surjective n
    let B : Finset Q :=
      ((((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
        (fun p => n ∣ p.1.1 + p.1.2 + p.2)).attach).image
        (fun p => φ ⟨monomial (Finsupp.single 0 p.1.1.1 + Finsupp.single 1 p.1.1.2 +
          Finsupp.single 2 p.1.2) 1, monomial_mem_T0 n _ (by
            have h := (Finset.mem_filter.mp p.2).2
            simpa using h)⟩)
    refine ⟨⟨B, ?_⟩⟩
    rw [eq_top_iff]
    intro q _
    obtain ⟨f, rfl⟩ := hφ_surj q
    have hf : (f : T) = ∑ d ∈ (f : T).support, (f : T).coeff d • (monomial d (1 : ℚ) : T) := by
      conv_lhs => rw [MvPolynomial.as_sum (f : T)]
      refine Finset.sum_congr rfl fun d _ => ?_; rw [smul_monomial, smul_eq_mul, mul_one]
    have hmem_each : ∀ d ∈ (f : T).support, n ∣ d 0 + d 1 + d 2 := by
      intro d hd
      have hdeg0 : degMod n d = 0 := by
        by_contra hne; exact (mem_support_iff.mp hd) (f.2 d hne)
      exact (ZMod.natCast_eq_zero_iff _ _).mp hdeg0
    have hsum : f = ∑ d ∈ (f : T).support.attach,
        (f : T).coeff d.1 •
          (⟨monomial d.1 1, monomial_mem_T0 n d.1 (hmem_each d.1 d.2)⟩ : T0 n) := by
      apply Subtype.ext
      change (f : T) = (T0 n).val (∑ d ∈ (f : T).support.attach, _)
      rw [map_sum]
      have hrew : ∀ d ∈ (f : T).support.attach,
          (T0 n).val ((f : T).coeff d.1 •
            (⟨monomial d.1 (1 : ℚ), monomial_mem_T0 n d.1 (hmem_each d.1 d.2)⟩ : T0 n)) =
          (f : T).coeff d.1 • (monomial d.1 (1 : ℚ) : T) := fun d _ => by rw [map_smul]; rfl
      rw [Finset.sum_congr rfl hrew,
        Finset.sum_attach (f : T).support (fun d => (f : T).coeff d • (monomial d (1 : ℚ) : T))]
      exact hf
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hlt : d.1 0 < n ∧ d.1 1 < n ∧ d.1 2 < n
    · apply Submodule.subset_span
      simp only [B, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
      refine ⟨⟨((d.1 0, d.1 1), d.1 2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1,
          Finset.mem_range.mpr hlt.2.1⟩, Finset.mem_range.mpr hlt.2.2⟩, hmem_each d.1 d.2⟩⟩, ?_⟩
      congr 1; apply Subtype.ext
      change monomial (Finsupp.single 0 (d.1 0) + Finsupp.single 1 (d.1 1) +
        Finsupp.single 2 (d.1 2)) 1 = monomial d.1 1
      have hd_eq : Finsupp.single 0 (d.1 0) + Finsupp.single 1 (d.1 1) +
          Finsupp.single 2 (d.1 2) = d.1 := by
        ext i; fin_cases i <;> simp
      rw [hd_eq]
    · have hsome : n ≤ d.1 0 ∨ n ≤ d.1 1 ∨ n ≤ d.1 2 := by omega
      have hker : ∀ j : Fin 3, φ (xnT0 n j) = 0 := by
        intro j
        change Ideal.Quotient.mk (Ideal.ofList (rsList n)) (xnR n j) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        fin_cases j
        · simp [rsList, Ideal.ofList_cons, Ideal.mem_sup_left]
        · simp only [rsList, Ideal.ofList_cons]
          exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span rfl))
        · simp only [rsList, Ideal.ofList_cons]
          exact Ideal.mem_sup_right
            (Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span rfl)))
      have hfac : ∀ j : Fin 3, n ≤ d.1 j →
          φ ⟨monomial d.1 1, monomial_mem_T0 n d.1 (hmem_each d.1 d.2)⟩ = 0 := by
        intro j hdj
        let d' := d.1 - Finsupp.single j n
        have hd'_add : Finsupp.single j n + d' = d.1 := by
          ext i; by_cases hij : i = j
          · subst hij; simp [d']; omega
          · simp [d', hij]
        have hd'_dvd : n ∣ d' 0 + d' 1 + d' 2 := by
          have h0 := congr_arg (fun e : Fin 3 →₀ ℕ => e 0) hd'_add
          have h1 := congr_arg (fun e : Fin 3 →₀ ℕ => e 1) hd'_add
          have h2 := congr_arg (fun e : Fin 3 →₀ ℕ => e 2) hd'_add
          have hsum' : d' 0 + d' 1 + d' 2 + n = d.1 0 + d.1 1 + d.1 2 := by
            have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by
              rcases j with ⟨jv, hjv⟩
              have : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
              rcases this with rfl | rfl | rfl
              · left; rfl
              · right; left; rfl
              · right; right; rfl
            rcases hcases with rfl | rfl | rfl <;> simp at h0 h1 h2 <;> omega
          rcases hmem_each d.1 d.2 with ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            refine ⟨k, ?_⟩
            have : n * (k + 1) = n * k + n := by ring
            omega
        have hmul : (⟨monomial d.1 1, monomial_mem_T0 n d.1 (hmem_each d.1 d.2)⟩ : T0 n) =
            xnT0 n j * ⟨monomial d' 1, monomial_mem_T0 n d' hd'_dvd⟩ := by
          apply Subtype.ext
          change monomial d.1 1 = (X j : T) ^ n * monomial d' 1
          rw [X_pow_eq_monomial, monomial_mul, one_mul, hd'_add]
        rw [hmul, map_mul, hker j, zero_mul]
      have hzero : φ ⟨monomial d.1 1, monomial_mem_T0 n d.1 (hmem_each d.1 d.2)⟩ = 0 := by
        rcases hsome with h0 | h1 | h2
        · exact hfac 0 h0
        · exact hfac 1 h1
        · exact hfac 2 h2
      rw [hzero]
      exact Submodule.zero_mem _
  have hQ_art : IsArtinianRing Q := isArtinian_of_tower ℚ inferInstance
  have hQ_dim : ringKrullDim Q = 0 := by
    rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero]
    infer_instance
  rw [show ringKrullDim (R n ⧸ Ideal.ofList (rsList n)) = 0 from hQ_dim, zero_add] at hdim
  exact hdim.symm


-- ============================================================================
-- PART 3: Hom_R(Sa, Sb) ≃ Sa(b - a), Reflexivity of M, B_mat, A_mat, End_R(M)
-- ============================================================================

lemma X_pow_mem_Sa (n : ℕ) [NeZero n] (i : Fin 3) (k : ℕ) :
    algebraMap T (S n) ((X i : T) ^ k) ∈ Sa n (k : ZMod n) := by
  rw [mem_Sa_iff, ← IsLocalization.mk'_one (M := U n) (S n), projS_mk']
  congr 1
  ext d
  rw [coeff_projT, X_pow_eq_monomial, coeff_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · subst h2; exfalso; apply h1; exact degMod_single n i k
  · rfl

lemma X_pow_ne_zero_S (n : ℕ) (i : Fin 3) (k : ℕ) :
    algebraMap T (S n) ((X i : T) ^ k) ≠ 0 := by
  intro h
  have h0 : (X i : T) ^ k = 0 :=
    IsLocalization.injective (S n) (U_le_nonZeroDivisors n) (by simpa using h)
  have hcoeff : ((X i : T) ^ k).coeff (Finsupp.single i k) = 1 := by
    rw [X_pow_eq_monomial, coeff_monomial, if_pos rfl]
  rw [h0, coeff_zero] at hcoeff
  norm_num at hcoeff

lemma dvd_X0_pow_of_mul_X1_pow (v f u g : T) (k : ℕ)
    (hv : v.coeff 0 ≠ 0)
    (h : v * (X 1 : T) ^ k * f = u * (X 0 : T) ^ k * g) :
    ∃ q : T, (X 0 : T) ^ k * q = f := by
  have hcoeff : ∀ N : ℕ, ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 = N → d 0 < k → f.coeff d = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro d hdN hdk
      let e : Fin 3 →₀ ℕ := d + Finsupp.single 1 k
      have he := congr_arg (coeff e) h
      have hRHS : (u * (X 0 : T) ^ k * g).coeff e = 0 := by
        rw [show u * (X 0 : T) ^ k * g = (X 0 : T) ^ k * (u * g) by ring,
          X_pow_eq_monomial, coeff_monomial_mul', if_neg]
        intro hle
        have h0 := hle 0
        simp only [e, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false,
          add_zero] at h0
        omega
      have hLHS : (v * (X 1 : T) ^ k * f).coeff e = (v * f).coeff d := by
        rw [show v * (X 1 : T) ^ k * f = (X 1 : T) ^ k * (v * f) by ring,
          X_pow_eq_monomial, coeff_monomial_mul', if_pos, one_mul]
        · congr 1; exact add_tsub_cancel_right d _
        · intro j; simp only [e, Finsupp.add_apply]; omega
      rw [hLHS, hRHS] at he
      rw [coeff_mul] at he
      rw [Finset.sum_eq_single (0, d)] at he
      · exact (mul_eq_zero.mp he).resolve_left hv
      · intro x hx hne
        have hxy : x.1 + x.2 = d := by simpa using hx
        have hx0 : x.1 ≠ 0 := by
          intro h0
          apply hne
          have hy : x.2 = d := by rw [← hxy, h0, zero_add]
          exact Prod.ext h0 hy
        have hpos : 0 < x.1 0 + x.1 1 + x.1 2 := by
          by_contra h0
          apply hx0
          ext j; fin_cases j <;> simp <;> omega
        have h0 : x.1 0 + x.2 0 = d 0 := by rw [← hxy]; rfl
        have h1 : x.1 1 + x.2 1 = d 1 := by rw [← hxy]; rfl
        have h2 : x.1 2 + x.2 2 = d 2 := by rw [← hxy]; rfl
        have hfy : f.coeff x.2 = 0 :=
          ih (x.2 0 + x.2 1 + x.2 2) (by omega) x.2 rfl (by omega)
        rw [hfy, mul_zero]
      · intro hnot
        exfalso; apply hnot
        simp
  let q : T := ∑ d ∈ f.support, monomial (d - Finsupp.single 0 k) (f.coeff d)
  refine ⟨q, ?_⟩
  rw [Finset.mul_sum, X_pow_eq_monomial]
  conv_rhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hge : k ≤ d 0 := by
    by_contra hlt
    exact (mem_support_iff.mp hd) (hcoeff _ d rfl (by omega))
  rw [monomial_mul, one_mul]
  have hd_eq : Finsupp.single 0 k + (d - Finsupp.single 0 k) = d := by
    ext j; by_cases hj : j = 0
    · subst hj; simp; omega
    · simp [hj]
  rw [hd_eq]

noncomputable def mulSaHom (n : ℕ) [NeZero n] (a b : ZMod n) :
    Sa n (b - a) →ₗ[R n] (Sa n a →ₗ[R n] Sa n b) where
  toFun q :=
    { toFun := fun w => ⟨q.1 * w.1, by
        have hm := mul_mem_Sa n q.2 w.2
        rwa [sub_add_cancel] at hm⟩
      map_add' := fun w₁ w₂ => Subtype.ext (mul_add q.1 w₁.1 w₂.1)
      map_smul' := fun r w => Subtype.ext (by
        change q.1 * (algebraMap (R n) (S n) r * w.1) =
          algebraMap (R n) (S n) r * (q.1 * w.1)
        ring) }
  map_add' q₁ q₂ := by
    ext w
    exact add_mul q₁.1 q₂.1 w.1
  map_smul' r q := by
    ext w
    change (algebraMap (R n) (S n) r * q.1) * w.1 =
      algebraMap (R n) (S n) r * (q.1 * w.1)
    ring

lemma mulSaHom_bijective (n : ℕ) [NeZero n] (a b : ZMod n) :
    Function.Bijective (mulSaHom n a b) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let k : ℕ := a.val
  have hk_lt : k < n := ZMod.val_lt a
  have hk_cast : (k : ZMod n) = a := ZMod.natCast_zmod_val a
  let xk : Sa n a := ⟨algebraMap T (S n) ((X 0 : T) ^ k), by
    rw [← hk_cast]; exact X_pow_mem_Sa n 0 k⟩
  let yk : Sa n a := ⟨algebraMap T (S n) ((X 1 : T) ^ k), by
    rw [← hk_cast]; exact X_pow_mem_Sa n 1 k⟩
  constructor
  · intro q₁ q₂ hq
    have h1 : (mulSaHom n a b q₁ xk).1 = (mulSaHom n a b q₂ xk).1 := by
      rw [hq]
    change q₁.1 * algebraMap T (S n) ((X 0 : T) ^ k) =
      q₂.1 * algebraMap T (S n) ((X 0 : T) ^ k) at h1
    exact Subtype.ext (mul_right_cancel₀ (X_pow_ne_zero_S n 0 k) h1)
  · intro φ
    obtain ⟨⟨f, u⟩, hfu⟩ := IsLocalization.mk'_surjective (U n) (φ xk).1
    obtain ⟨⟨g, v⟩, hgv⟩ := IsLocalization.mk'_surjective (U n) (φ yk).1
    dsimp only at hfu hgv
    have hyn_mem : (X 1 : T) ^ n ∈ T0 n := by
      rw [X_pow_eq_monomial]
      exact monomial_mem_T0 n (Finsupp.single 1 n) ⟨1, by simp⟩
    have hxky_mem : (X 0 : T) ^ k * (X 1 : T) ^ (n - k) ∈ T0 n := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
      refine monomial_mem_T0 n _ ⟨1, ?_⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false]
      omega
    let r1 : R n := algebraMap (T0 n) (R n) ⟨(X 1 : T) ^ n, hyn_mem⟩
    let r2 : R n := algebraMap (T0 n) (R n) ⟨(X 0 : T) ^ k * (X 1 : T) ^ (n - k), hxky_mem⟩
    have hrel_Sa : r1 • xk = r2 • yk := by
      apply Subtype.ext
      change RToS n (algebraMap (T0 n) (R n) ⟨(X 1 : T) ^ n, hyn_mem⟩) *
          algebraMap T (S n) ((X 0 : T) ^ k) =
        RToS n (algebraMap (T0 n) (R n) ⟨(X 0 : T) ^ k * (X 1 : T) ^ (n - k), hxky_mem⟩) *
          algebraMap T (S n) ((X 1 : T) ^ k)
      rw [RToS_algMap, RToS_algMap, ← map_mul, ← map_mul]
      congr 1
      have : (X 1 : T) ^ (n - k) * (X 1 : T) ^ k = (X 1 : T) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_lt)]
      calc (X 1 : T) ^ n * (X 0 : T) ^ k
        = (X 0 : T) ^ k * ((X 1 : T) ^ (n - k) * (X 1 : T) ^ k) := by rw [this]; ring
        _ = (X 0 : T) ^ k * (X 1 : T) ^ (n - k) * (X 1 : T) ^ k := by ring
    have hrel_phi : (φ (r1 • xk)).1 = (φ (r2 • yk)).1 := by rw [hrel_Sa]
    rw [map_smul, map_smul] at hrel_phi
    change RToS n (algebraMap (T0 n) (R n) _) * (φ xk).1 =
      RToS n (algebraMap (T0 n) (R n) _) * (φ yk).1 at hrel_phi
    rw [RToS_algMap, RToS_algMap, ← hfu, ← hgv] at hrel_phi
    dsimp only at hrel_phi
    have hyn_split : (X 1 : T) ^ n = (X 1 : T) ^ (n - k) * (X 1 : T) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_lt)]
    rw [hyn_split, map_mul, map_mul] at hrel_phi
    have hrel_S : algebraMap T (S n) ((X 1 : T) ^ k) * IsLocalization.mk' (S n) f u =
        algebraMap T (S n) ((X 0 : T) ^ k) * IsLocalization.mk' (S n) g v := by
      apply mul_left_cancel₀ (X_pow_ne_zero_S n 1 (n - k))
      calc algebraMap T (S n) ((X 1 : T) ^ (n - k)) *
            (algebraMap T (S n) ((X 1 : T) ^ k) * IsLocalization.mk' (S n) f u)
        = algebraMap T (S n) ((X 1 : T) ^ (n - k)) * algebraMap T (S n) ((X 1 : T) ^ k) *
            IsLocalization.mk' (S n) f u := by ring
        _ = algebraMap T (S n) ((X 0 : T) ^ k) * algebraMap T (S n) ((X 1 : T) ^ (n - k)) *
            IsLocalization.mk' (S n) g v := hrel_phi
        _ = algebraMap T (S n) ((X 1 : T) ^ (n - k)) *
            (algebraMap T (S n) ((X 0 : T) ^ k) * IsLocalization.mk' (S n) g v) := by ring
    rw [← IsLocalization.mk'_one (M := U n) (S n), ← IsLocalization.mk'_one (M := U n) (S n),
      ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul, one_mul, one_mul,
      IsLocalization.eq] at hrel_S
    rcases hrel_S with ⟨c, hc⟩
    have hc0 : (c : T) ≠ 0 := by
      rcases c.2 with ⟨vc, hvc, huc⟩
      intro h0
      exact (mem_primeCompl_iff n vc).mp hvc
        (by rw [show (vc : T) = 0 from huc.trans h0, coeff_zero])
    have hT_eq : (v : T) * (X 1 : T) ^ k * f = (u : T) * (X 0 : T) ^ k * g := by
      have h1 := mul_left_cancel₀ hc0 hc
      calc (v : T) * (X 1 : T) ^ k * f = (v : T) * ((X 1 : T) ^ k * f) := by ring
        _ = (u : T) * ((X 0 : T) ^ k * g) := h1
        _ = (u : T) * (X 0 : T) ^ k * g := by ring
    have hv0 : (v : T).coeff 0 ≠ 0 := by
      rcases v.2 with ⟨vv, hvv, huv⟩
      rw [← huv]; exact (mem_primeCompl_iff n vv).mp hvv
    obtain ⟨h, hh⟩ := dvd_X0_pow_of_mul_X1_pow (v : T) f (u : T) g k hv0 hT_eq
    let q0 : S n := IsLocalization.mk' (S n) h u
    have hq0_mul : algebraMap T (S n) ((X 0 : T) ^ k) * q0 = (φ xk).1 := by
      rw [← hfu, ← IsLocalization.mk'_one (M := U n) (S n), ← IsLocalization.mk'_mul, one_mul, hh]
    have hq0_mem : q0 ∈ Sa n (b - a) := by
      rw [mem_Sa_iff]
      apply mul_left_cancel₀ (X_pow_ne_zero_S n 0 k)
      have hproj_mul : projS n b (algebraMap T (S n) ((X 0 : T) ^ k) * q0) =
          algebraMap T (S n) ((X 0 : T) ^ k) * projS n (b - a) q0 := by
        rw [projS_mul, Finset.sum_eq_single a]
        · rw [(mem_Sa_iff n a _).mp xk.2]
        · intro c _ hc
          have hxk_p : projS n a (algebraMap T (S n) ((X 0 : T) ^ k)) =
              algebraMap T (S n) ((X 0 : T) ^ k) := (mem_Sa_iff n a _).mp xk.2
          rw [← hxk_p, projS_projS, if_neg hc, zero_mul]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [← hproj_mul, hq0_mul, (mem_Sa_iff n b _).mp (φ xk).2]
    refine ⟨⟨q0, hq0_mem⟩, ?_⟩
    ext w
    change q0 * w.1 = (φ w).1
    have hxnk_mem : algebraMap T (S n) ((X 0 : T) ^ (n - k)) ∈ Sa n (-a) := by
      have hcast : ((n - k : ℕ) : ZMod n) = -a := by
        have h1 : ((n - k : ℕ) : ZMod n) + (k : ZMod n) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hk_lt), ZMod.natCast_self]
        rw [hk_cast] at h1
        exact eq_neg_of_add_eq_zero_left h1
      rw [← hcast]
      exact X_pow_mem_Sa n 0 (n - k)
    have hprod_mem : algebraMap T (S n) ((X 0 : T) ^ (n - k)) * w.1 ∈ Sa n 0 := by
      have hm := mul_mem_Sa n hxnk_mem w.2
      rwa [neg_add_cancel] at hm
    obtain ⟨r, hr⟩ := (RToSaZero n).surjective ⟨_, hprod_mem⟩
    have hr_val : algebraMap (R n) (S n) r = algebraMap T (S n) ((X 0 : T) ^ (n - k)) * w.1 :=
      congrArg Subtype.val hr
    have hrel_w : r • xk = xnR n 0 • w := by
      apply Subtype.ext
      change algebraMap (R n) (S n) r * algebraMap T (S n) ((X 0 : T) ^ k) =
        algebraMap (R n) (S n) (xnR n 0) * w.1
      rw [hr_val, algebraMap_xnR]
      have hpow : (X 0 : T) ^ (n - k) * (X 0 : T) ^ k = (X 0 : T) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_lt)]
      calc algebraMap T (S n) ((X 0 : T) ^ (n - k)) * w.1 * algebraMap T (S n) ((X 0 : T) ^ k)
        = (algebraMap T (S n) ((X 0 : T) ^ (n - k)) *
            algebraMap T (S n) ((X 0 : T) ^ k)) * w.1 := by
            ring
        _ = algebraMap T (S n) ((X 0 : T) ^ n) * w.1 := by rw [← map_mul, hpow]
    have hphi_w : (φ (r • xk)).1 = (φ (xnR n 0 • w)).1 := by rw [hrel_w]
    rw [map_smul, map_smul] at hphi_w
    change algebraMap (R n) (S n) r * (φ xk).1 =
      algebraMap (R n) (S n) (xnR n 0) * (φ w).1 at hphi_w
    rw [hr_val, ← hq0_mul, algebraMap_xnR] at hphi_w
    apply mul_left_cancel₀ (X_pow_ne_zero_S n 0 n)
    have hpow : (X 0 : T) ^ (n - k) * (X 0 : T) ^ k = (X 0 : T) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_lt)]
    calc algebraMap T (S n) ((X 0 : T) ^ n) * (q0 * w.1)
      = (algebraMap T (S n) ((X 0 : T) ^ (n - k)) * algebraMap T (S n) ((X 0 : T) ^ k)) *
          (q0 * w.1) := by rw [← map_mul, hpow]
      _ = algebraMap T (S n) ((X 0 : T) ^ (n - k)) * w.1 *
          (algebraMap T (S n) ((X 0 : T) ^ k) * q0) := by ring
      _ = algebraMap T (S n) ((X 0 : T) ^ n) * (φ w).1 := hphi_w

noncomputable def homEquivSa (n : ℕ) [NeZero n] (a b : ZMod n) :
    (Sa n a →ₗ[R n] Sa n b) ≃ₗ[R n] Sa n (b - a) :=
  (LinearEquiv.ofBijective (mulSaHom n a b) (mulSaHom_bijective n a b)).symm

lemma homEquivSa_symm_apply (n : ℕ) [NeZero n] (a b : ZMod n) (q : Sa n (b - a)) (w : Sa n a) :
    ((homEquivSa n a b).symm q w).1 = q.1 * w.1 := rfl

lemma homEquivSa_apply_mul (n : ℕ) [NeZero n] (a b : ZMod n) (φ : Sa n a →ₗ[R n] Sa n b)
    (w : Sa n a) :
    (homEquivSa n a b φ).1 * w.1 = (φ w).1 := by
  have h := LinearEquiv.symm_apply_apply (homEquivSa n a b) φ
  exact congrArg (fun ψ : Sa n a →ₗ[R n] Sa n b => (ψ w).1) h

-- Reflexivity of Sa n a directly from mulSaHom_bijective (pure Prop, zero kernel unfolding!)
lemma dual_eval_bijective_Sa (n : ℕ) [NeZero n] (a : ZMod n) :
    Function.Bijective (Module.Dual.eval (R n) (Sa n a)) := by
  have hdual_rep : ∀ (c : ZMod n) (φ : Module.Dual (R n) (Sa n c)),
      ∃ q : Sa n (-c), ∀ w : Sa n c, algebraMap (R n) (S n) (φ w) = q.1 * w.1 := by
    intro c φ
    obtain ⟨q, hq⟩ := (mulSaHom_bijective n c 0).2 ((RToSaZero n).toLinearMap.comp φ)
    refine ⟨⟨q.1, by rw [← zero_sub c]; exact q.2⟩, fun w => ?_⟩
    have hw := congrArg (fun ψ : Sa n c →ₗ[R n] Sa n 0 => (ψ w).1) hq
    exact hw.symm
  have hdual_mk : ∀ (c : ZMod n) (q : Sa n (-c)),
      ∃ φ : Module.Dual (R n) (Sa n c), ∀ w : Sa n c, algebraMap (R n) (S n) (φ w) = q.1 * w.1 := by
    intro c q
    let ψ : Sa n c →ₗ[R n] Sa n 0 := mulSaHom n c 0 ⟨q.1, by rw [zero_sub]; exact q.2⟩
    refine ⟨(RToSaZero n).symm.toLinearMap.comp ψ, fun w => ?_⟩
    have h1 : (RToSaZero n ((RToSaZero n).symm (ψ w))).1 = (ψ w).1 :=
      congrArg Subtype.val ((RToSaZero n).apply_symm_apply (ψ w))
    exact h1
  have hdual_uniq : ∀ (c : ZMod n) (q₁ q₂ : Sa n (-c)),
      (∀ w : Sa n c, q₁.1 * w.1 = q₂.1 * w.1) → q₁ = q₂ := by
    intro c q₁ q₂ h
    let k : ℕ := c.val
    have hk_cast : (k : ZMod n) = c := ZMod.natCast_zmod_val c
    let xk : Sa n c := ⟨algebraMap T (S n) ((X 0 : T) ^ k), by
      rw [← hk_cast]; exact X_pow_mem_Sa n 0 k⟩
    exact Subtype.ext (mul_right_cancel₀ (X_pow_ne_zero_S n 0 k) (h xk))
  constructor
  · intro w₁ w₂ hw
    let k : ℕ := (-a).val
    have hk_cast : (k : ZMod n) = -a := ZMod.natCast_zmod_val (-a)
    let xk : Sa n (-a) := ⟨algebraMap T (S n) ((X 0 : T) ^ k), by
      rw [← hk_cast]; exact X_pow_mem_Sa n 0 k⟩
    obtain ⟨φ, hφ⟩ := hdual_mk a xk
    have hev : φ w₁ = φ w₂ := LinearMap.congr_fun hw φ
    have hmul : xk.1 * w₁.1 = xk.1 * w₂.1 := by rw [← hφ w₁, ← hφ w₂, hev]
    exact Subtype.ext (mul_left_cancel₀ (X_pow_ne_zero_S n 0 k) hmul)
  · intro Ψ
    -- Compose Ψ with the map q ↦ φ_q from Sa n (-a) to Dual (Sa n a)
    let mkDual : Sa n (-a) →ₗ[R n] Module.Dual (R n) (Sa n a) :=
      { toFun := fun q => (RToSaZero n).symm.toLinearMap.comp
          (mulSaHom n a 0 ⟨q.1, by rw [zero_sub]; exact q.2⟩)
        map_add' := fun q₁ q₂ => by
          ext w; apply (RToSaZero n).injective; apply Subtype.ext
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
            map_add, LinearEquiv.apply_symm_apply]
          exact add_mul q₁.1 q₂.1 w.1
        map_smul' := fun r q => by
          ext w; apply (RToSaZero n).injective; apply Subtype.ext
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
            LinearEquiv.coe_coe, map_smul, LinearEquiv.apply_symm_apply]
          change (algebraMap (R n) (S n) r * q.1) * w.1 =
            algebraMap (R n) (S n) r * (q.1 * w.1)
          ring }
    obtain ⟨w, hw⟩ := hdual_rep (-a) (Ψ.comp mkDual)
    let ws : S n := w.1
    have hw_mem : ws ∈ Sa n a := by
      have hws : ws ∈ Sa n (- -a) := w.2
      rwa [neg_neg] at hws
    let w' : Sa n a := ⟨ws, hw_mem⟩
    refine ⟨w', ?_⟩
    ext φ
    obtain ⟨q, hq⟩ := hdual_rep a φ
    have hφ_eq : φ = mkDual q := by
      ext v; apply (RToSaZero n).injective; apply Subtype.ext
      have h1 : (RToSaZero n (mkDual q v)).1 = q.1 * v.1 :=
        congrArg Subtype.val ((RToSaZero n).apply_symm_apply _)
      change algebraMap (R n) (S n) (φ v) = (RToSaZero n (mkDual q v)).1
      rw [h1, hq v]
    rw [hφ_eq, Module.Dual.eval_apply]
    apply (RToSaZero n).injective; apply Subtype.ext
    have h1 : (RToSaZero n (mkDual q w')).1 = q.1 * w.1 :=
      congrArg Subtype.val ((RToSaZero n).apply_symm_apply _)
    have h2 : algebraMap (R n) (S n) (Ψ (mkDual q)) = w.1 * q.1 := hw q
    change (RToSaZero n (mkDual q w')).1 = algebraMap (R n) (S n) (Ψ (mkDual q))
    rw [h1, h2, mul_comm]

lemma dual_eval_bijective_pi {R' : Type*} [CommRing R'] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R' (N i)]
    (h : ∀ i, Function.Bijective (Module.Dual.eval R' (N i))) :
    Function.Bijective (Module.Dual.eval R' (∀ i, N i)) := by
  constructor
  · intro x y hxy
    ext i
    apply (h i).1
    ext φ
    have := LinearMap.congr_fun hxy (φ.comp (LinearMap.proj (R := R') i))
    simpa [Module.Dual.eval_apply] using this
  · intro Ψ
    let x : ∀ i, N i := fun i =>
      Classical.choose ((h i).2 (Ψ.comp (LinearMap.lcomp R' R' (LinearMap.proj (R := R') i))))
    refine ⟨x, ?_⟩
    ext φ
    have hφ : φ = ∑ i : ι,
        (φ.comp (LinearMap.single R' N i)).comp (LinearMap.proj (R := R') i) := by
      ext v
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [← map_sum]
      congr 1
      ext j; simp [LinearMap.single_apply]
    rw [Module.Dual.eval_apply]
    conv_rhs => rw [hφ]
    rw [map_sum]
    conv_lhs => rw [hφ]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hspec := Classical.choose_spec
      ((h i).2 (Ψ.comp (LinearMap.lcomp R' R' (LinearMap.proj (R := R') i))))
    have h1 := LinearMap.congr_fun hspec (φ.comp (LinearMap.single R' N i))
    change φ (LinearMap.single R' N i (x i)) =
      Ψ ((φ.comp (LinearMap.single R' N i)).comp (LinearMap.proj (R := R') i)) at h1
    exact h1

-- Index set I n = {a : ZMod n // ¬ (3 ∣ a.val ∧ a.val ≠ 0)}
structure Idx (n : ℕ) [NeZero n] where
  val : ZMod n
  prop : ¬ (3 ∣ val.val ∧ val.val ≠ 0)

lemma Idx.ext {n : ℕ} [NeZero n] {a b : Idx n} (h : a.1 = b.1) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable instance instDecidableEqIdx (n : ℕ) [NeZero n] : DecidableEq (Idx n) :=
  Classical.decEq _

noncomputable instance instFintypeIdx (n : ℕ) [NeZero n] : Fintype (Idx n) := by
  letI : DecidablePred (fun a : ZMod n => ¬ (3 ∣ a.val ∧ a.val ≠ 0)) := Classical.decPred _
  exact Fintype.ofEquiv { a : ZMod n // ¬ (3 ∣ a.val ∧ a.val ≠ 0) }
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def zeroIdx (n : ℕ) [NeZero n] : Idx n :=
  ⟨0, by simp [ZMod.val_zero]⟩

abbrev MMod (n : ℕ) [NeZero n] : Type :=
  ∀ a : Idx n, Sa n a.1

lemma isFinite_MMod (n : ℕ) [NeZero n] (hn : 0 < n) : Module.Finite (R n) (MMod n) := by
  have : ∀ a : Idx n, Module.Finite (R n) (Sa n a.1) := fun a => isFinite_Sa n hn a.1
  infer_instance

lemma dual_eval_bijective_MMod (n : ℕ) [NeZero n] :
    Function.Bijective (Module.Dual.eval (R n) (MMod n)) :=
  dual_eval_bijective_pi fun a => dual_eval_bijective_Sa n a.1

-- Matrix orders BMat n and AMat n as clean structures (zero Subalgebra/Matrix overhead!)
structure BMat (n : ℕ) [NeZero n] where
  mat : ZMod n → ZMod n → S n
  mem : ∀ b a, mat b a ∈ Sa n (b - a)

lemma BMat.ext {n : ℕ} [NeZero n] {X Y : BMat n} (h : ∀ b a, X.mat b a = Y.mat b a) : X = Y := by
  cases X; cases Y; congr; funext b a; exact h b a

noncomputable instance instRingBMat (n : ℕ) [NeZero n] : Ring (BMat n) where
  add X Y :=
    ⟨fun b a => X.mat b a + Y.mat b a,
      fun b a => Submodule.add_mem _ (X.mem b a) (Y.mem b a)⟩
  zero := ⟨fun _ _ => 0, fun _ _ => Submodule.zero_mem _⟩
  neg X := ⟨fun b a => -X.mat b a, fun b a => Submodule.neg_mem _ (X.mem b a)⟩
  mul X Y := ⟨fun b a => ∑ c : ZMod n, X.mat b c * Y.mat c a, fun b a =>
    Submodule.sum_mem _ fun c _ => by
      have hm := mul_mem_Sa n (X.mem b c) (Y.mem c a)
      rwa [show b - c + (c - a) = b - a by ring] at hm⟩
  one := ⟨fun b a => if b = a then 1 else 0, fun b a => by
    by_cases h : b = a
    · subst h; rw [if_pos rfl, sub_self]; exact one_mem_Sa_zero n
    · rw [if_neg h]; exact Submodule.zero_mem _⟩
  nsmul m X := ⟨fun b a => m • X.mat b a, fun b a => nsmul_mem (X.mem b a) m⟩
  zsmul m X := ⟨fun b a => m • X.mat b a, fun b a => zsmul_mem (X.mem b a) m⟩
  add_assoc X Y Z := BMat.ext fun b a => add_assoc _ _ _
  zero_add X := BMat.ext fun b a => zero_add _
  add_zero X := BMat.ext fun b a => add_zero _
  nsmul_zero X := BMat.ext fun b a => zero_smul ℕ _
  nsmul_succ m X := BMat.ext fun b a => succ_nsmul _ m
  zsmul_zero' X := BMat.ext fun b a => zero_smul ℤ _
  zsmul_succ' m X := BMat.ext fun b a => SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m X := BMat.ext fun b a => SubNegMonoid.zsmul_neg' m _
  neg_add_cancel X := BMat.ext fun b a => neg_add_cancel _
  add_comm X Y := BMat.ext fun b a => add_comm _ _
  left_distrib X Y Z := BMat.ext fun b a => by
    change ∑ c, X.mat b c * (Y.mat c a + Z.mat c a) =
      (∑ c, X.mat b c * Y.mat c a) + ∑ c, X.mat b c * Z.mat c a
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib X Y Z := BMat.ext fun b a => by
    change ∑ c, (X.mat b c + Y.mat b c) * Z.mat c a =
      (∑ c, X.mat b c * Z.mat c a) + ∑ c, Y.mat b c * Z.mat c a
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul X := BMat.ext fun b a => by change ∑ c, (0 : S n) * X.mat c a = 0; simp
  mul_zero X := BMat.ext fun b a => by change ∑ c, X.mat b c * 0 = 0; simp
  mul_assoc X Y Z := BMat.ext fun b a => by
    change (∑ d, (∑ c, X.mat b c * Y.mat c d) * Z.mat d a) =
      ∑ c, X.mat b c * (∑ d, Y.mat c d * Z.mat d a)
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  one_mul X := BMat.ext fun b a => by
    change (∑ c, (if b = c then (1 : S n) else 0) * X.mat c a) = X.mat b a
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  mul_one X := BMat.ext fun b a => by
    change (∑ c, X.mat b c * (if c = a then (1 : S n) else 0)) = X.mat b a
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable instance instAlgebraRBMat (n : ℕ) [NeZero n] : Algebra (R n) (BMat n) where
  smul r X := ⟨fun b a => algebraMap (R n) (S n) r * X.mat b a, fun b a => by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r (X.mem b a)⟩
  algebraMap :=
    { toFun := fun r => ⟨fun b a => if b = a then algebraMap (R n) (S n) r else 0, fun b a => by
        by_cases h : b = a
        · subst h; rw [if_pos rfl, sub_self]; exact algMap_mem_Sa_zero n r
        · rw [if_neg h]; exact Submodule.zero_mem _⟩
      map_one' := BMat.ext fun b a => by
        change (if b = a then algebraMap (R n) (S n) 1 else 0) = if b = a then 1 else 0
        rw [map_one]
      map_mul' := fun r₁ r₂ => BMat.ext fun b a => by
        change (if b = a then algebraMap (R n) (S n) (r₁ * r₂) else 0) =
          ∑ c, (if b = c then algebraMap (R n) (S n) r₁ else 0) *
            (if c = a then algebraMap (R n) (S n) r₂ else 0)
        rw [Finset.sum_eq_single b]
        · by_cases h : b = a
          · subst h; simp [map_mul]
          · simp [h]
        · intro c _ hcb; simp [Ne.symm hcb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      map_zero' := BMat.ext fun b a => by
        change (if b = a then algebraMap (R n) (S n) 0 else 0) = 0
        simp
      map_add' := fun r₁ r₂ => BMat.ext fun b a => by
        change (if b = a then algebraMap (R n) (S n) (r₁ + r₂) else 0) =
          (if b = a then algebraMap (R n) (S n) r₁ else 0) +
          (if b = a then algebraMap (R n) (S n) r₂ else 0)
        by_cases h : b = a <;> simp [h, map_add] }
  commutes' r X := BMat.ext fun b a => by
    change (∑ c, (if b = c then algebraMap (R n) (S n) r else 0) * X.mat c a) =
      ∑ c, X.mat b c * (if c = a then algebraMap (R n) (S n) r else 0)
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro c _ hca; simp [hca]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  smul_def' r X := BMat.ext fun b a => by
    change algebraMap (R n) (S n) r * X.mat b a =
      ∑ c, (if b = c then algebraMap (R n) (S n) r else 0) * X.mat c a
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact (h (Finset.mem_univ _)).elim

structure AMat (n : ℕ) [NeZero n] where
  mat : Idx n → Idx n → S n
  mem : ∀ b a, mat b a ∈ Sa n (b.1 - a.1)

lemma AMat.ext {n : ℕ} [NeZero n] {X Y : AMat n} (h : ∀ b a, X.mat b a = Y.mat b a) : X = Y := by
  cases X; cases Y; congr; funext b a; exact h b a

noncomputable instance instRingAMat (n : ℕ) [NeZero n] : Ring (AMat n) where
  add X Y :=
    ⟨fun b a => X.mat b a + Y.mat b a,
      fun b a => Submodule.add_mem _ (X.mem b a) (Y.mem b a)⟩
  zero := ⟨fun _ _ => 0, fun _ _ => Submodule.zero_mem _⟩
  neg X := ⟨fun b a => -X.mat b a, fun b a => Submodule.neg_mem _ (X.mem b a)⟩
  mul X Y := ⟨fun b a => ∑ c : Idx n, X.mat b c * Y.mat c a, fun b a =>
    Submodule.sum_mem _ fun c _ => by
      have hm := mul_mem_Sa n (X.mem b c) (Y.mem c a)
      rwa [show b.1 - c.1 + (c.1 - a.1) = b.1 - a.1 by ring] at hm⟩
  one := ⟨fun b a => if b = a then 1 else 0, fun b a => by
    by_cases h : b = a
    · subst h; rw [if_pos rfl, sub_self]; exact one_mem_Sa_zero n
    · rw [if_neg h]; exact Submodule.zero_mem _⟩
  nsmul m X := ⟨fun b a => m • X.mat b a, fun b a => nsmul_mem (X.mem b a) m⟩
  zsmul m X := ⟨fun b a => m • X.mat b a, fun b a => zsmul_mem (X.mem b a) m⟩
  add_assoc X Y Z := AMat.ext fun b a => add_assoc _ _ _
  zero_add X := AMat.ext fun b a => zero_add _
  add_zero X := AMat.ext fun b a => add_zero _
  nsmul_zero X := AMat.ext fun b a => zero_smul ℕ _
  nsmul_succ m X := AMat.ext fun b a => succ_nsmul _ m
  zsmul_zero' X := AMat.ext fun b a => zero_smul ℤ _
  zsmul_succ' m X := AMat.ext fun b a => SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m X := AMat.ext fun b a => SubNegMonoid.zsmul_neg' m _
  neg_add_cancel X := AMat.ext fun b a => neg_add_cancel _
  add_comm X Y := AMat.ext fun b a => add_comm _ _
  left_distrib X Y Z := AMat.ext fun b a => by
    change ∑ c, X.mat b c * (Y.mat c a + Z.mat c a) =
      (∑ c, X.mat b c * Y.mat c a) + ∑ c, X.mat b c * Z.mat c a
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib X Y Z := AMat.ext fun b a => by
    change ∑ c, (X.mat b c + Y.mat b c) * Z.mat c a =
      (∑ c, X.mat b c * Z.mat c a) + ∑ c, Y.mat b c * Z.mat c a
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul X := AMat.ext fun b a => by change ∑ c, (0 : S n) * X.mat c a = 0; simp
  mul_zero X := AMat.ext fun b a => by change ∑ c, X.mat b c * 0 = 0; simp
  mul_assoc X Y Z := AMat.ext fun b a => by
    change (∑ d, (∑ c, X.mat b c * Y.mat c d) * Z.mat d a) =
      ∑ c, X.mat b c * (∑ d, Y.mat c d * Z.mat d a)
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  one_mul X := AMat.ext fun b a => by
    change (∑ c, (if b = c then (1 : S n) else 0) * X.mat c a) = X.mat b a
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  mul_one X := AMat.ext fun b a => by
    change (∑ c, X.mat b c * (if c = a then (1 : S n) else 0)) = X.mat b a
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable instance instAlgebraRAMat (n : ℕ) [NeZero n] : Algebra (R n) (AMat n) where
  smul r X := ⟨fun b a => algebraMap (R n) (S n) r * X.mat b a, fun b a => by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r (X.mem b a)⟩
  algebraMap :=
    { toFun := fun r => ⟨fun b a => if b = a then algebraMap (R n) (S n) r else 0, fun b a => by
        by_cases h : b = a
        · subst h; rw [if_pos rfl, sub_self]; exact algMap_mem_Sa_zero n r
        · rw [if_neg h]; exact Submodule.zero_mem _⟩
      map_one' := AMat.ext fun b a => by
        change (if b = a then algebraMap (R n) (S n) 1 else 0) = if b = a then 1 else 0
        rw [map_one]
      map_mul' := fun r₁ r₂ => AMat.ext fun b a => by
        change (if b = a then algebraMap (R n) (S n) (r₁ * r₂) else 0) =
          ∑ c, (if b = c then algebraMap (R n) (S n) r₁ else 0) *
            (if c = a then algebraMap (R n) (S n) r₂ else 0)
        rw [Finset.sum_eq_single b]
        · by_cases h : b = a
          · subst h; simp [map_mul]
          · simp [h]
        · intro c _ hcb; simp [Ne.symm hcb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      map_zero' := AMat.ext fun b a => by
        change (if b = a then algebraMap (R n) (S n) 0 else 0) = 0
        simp
      map_add' := fun r₁ r₂ => AMat.ext fun b a => by
        change (if b = a then algebraMap (R n) (S n) (r₁ + r₂) else 0) =
          (if b = a then algebraMap (R n) (S n) r₁ else 0) +
          (if b = a then algebraMap (R n) (S n) r₂ else 0)
        by_cases h : b = a <;> simp [h, map_add] }
  commutes' r X := AMat.ext fun b a => by
    change (∑ c, (if b = c then algebraMap (R n) (S n) r else 0) * X.mat c a) =
      ∑ c, X.mat b c * (if c = a then algebraMap (R n) (S n) r else 0)
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro c _ hca; simp [hca]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  smul_def' r X := AMat.ext fun b a => by
    change algebraMap (R n) (S n) r * X.mat b a =
      ∑ c, (if b = c then algebraMap (R n) (S n) r else 0) * X.mat c a
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact (h (Finset.mem_univ _)).elim

-- Algebra equivalence AMat n ≃ₐ[R n] Module.End (R n) (MMod n)
noncomputable def AMatToEndFun (n : ℕ) [NeZero n] (X : AMat n) : Module.End (R n) (MMod n) where
  toFun v b :=
    ⟨∑ a : Idx n, X.mat b a * (v a).1,
      Submodule.sum_mem _ fun a _ => by
        have hm := mul_mem_Sa n (X.mem b a) (v a).2
        rwa [sub_add_cancel] at hm⟩
  map_add' v₁ v₂ := by
    ext b
    change ∑ a : Idx n, X.mat b a * ((v₁ a).1 + (v₂ a).1) =
      (∑ a : Idx n, X.mat b a * (v₁ a).1) + ∑ a : Idx n, X.mat b a * (v₂ a).1
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext b
    change ∑ a : Idx n, X.mat b a * (algebraMap (R n) (S n) r * (v a).1) =
      algebraMap (R n) (S n) r * ∑ a : Idx n, X.mat b a * (v a).1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

noncomputable def AMatToEnd (n : ℕ) [NeZero n] : AMat n →ₐ[R n] Module.End (R n) (MMod n) where
  toFun := AMatToEndFun n
  map_one' := by
    apply LinearMap.ext; intro v; ext b
    change (∑ a : Idx n, (if b = a then (1 : S n) else 0) * (v a).1) = (v b).1
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  map_mul' X Y := by
    apply LinearMap.ext; intro v; ext b
    change (∑ a : Idx n, (∑ c : Idx n, X.mat b c * Y.mat c a) * (v a).1) =
      ∑ c : Idx n, X.mat b c * (∑ a : Idx n, Y.mat c a * (v a).1)
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  map_zero' := by
    apply LinearMap.ext; intro v; ext b
    change (∑ a : Idx n, (0 : S n) * (v a).1) = 0
    simp
  map_add' X Y := by
    apply LinearMap.ext; intro v; ext b
    change (∑ a : Idx n, (X.mat b a + Y.mat b a) * (v a).1) =
      (∑ a : Idx n, X.mat b a * (v a).1) + ∑ a : Idx n, Y.mat b a * (v a).1
    simp only [add_mul, Finset.sum_add_distrib]
  commutes' r := by
    apply LinearMap.ext; intro v; ext b
    change (∑ a : Idx n, (if b = a then algebraMap (R n) (S n) r else 0) * (v a).1) =
      algebraMap (R n) (S n) r * (v b).1
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable def endEquivAMat (n : ℕ) [NeZero n] :
    Module.End (R n) (MMod n) ≃ₐ[R n] AMat n :=
  (AlgEquiv.ofBijective (AMatToEnd n) ⟨fun X Y hXY => by
    apply AMat.ext; intro b a
    let k : ℕ := a.1.val
    have hk_cast : (k : ZMod n) = a.1 := ZMod.natCast_zmod_val a.1
    let xk : Sa n a.1 := ⟨algebraMap T (S n) ((MvPolynomial.X 0 : T) ^ k), by
      rw [← hk_cast]; exact X_pow_mem_Sa n 0 k⟩
    let v : MMod n := LinearMap.single (R n) (fun i : Idx n => Sa n i.1) a xk
    have hv := congrArg (fun Φ : Module.End (R n) (MMod n) => (Φ v b).1) hXY
    change (∑ c : Idx n, X.mat b c * (v c).1) = ∑ c : Idx n, Y.mat b c * (v c).1 at hv
    have hsumX : ∑ c : Idx n, X.mat b c * (v c).1 = X.mat b a * xk.1 := by
      rw [Finset.sum_eq_single a]
      · simp [v]
      · intro c _ hca; simp [v, LinearMap.single_apply, hca]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsumY : ∑ c : Idx n, Y.mat b c * (v c).1 = Y.mat b a * xk.1 := by
      rw [Finset.sum_eq_single a]
      · simp [v]
      · intro c _ hca; simp [v, LinearMap.single_apply, hca]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsumX, hsumY] at hv
    exact mul_right_cancel₀ (X_pow_ne_zero_S n 0 k) hv,
   fun Φ => by
    let X : AMat n :=
      ⟨fun b a => (homEquivSa n a.1 b.1
        ((LinearMap.proj (R := R n) b).comp
          (Φ.comp (LinearMap.single (R n) (fun i : Idx n => Sa n i.1) a)))).1,
       fun b a => (homEquivSa n a.1 b.1 _).2⟩
    refine ⟨X, ?_⟩
    apply LinearMap.ext; intro v; ext b
    have hv : v = ∑ a : Idx n, LinearMap.single (R n) (fun i : Idx n => Sa n i.1) a (v a) := by
      ext c; simp [LinearMap.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
    change (∑ a : Idx n, X.mat b a * (v a).1) =
      (∑ a : Idx n, (Φ (LinearMap.single (R n) (fun i : Idx n => Sa n i.1) a (v a)) b).1)
    refine Finset.sum_congr rfl fun a _ => ?_
    exact homEquivSa_apply_mul n a.1 b.1 _ (v a)⟩).symm

-- Maximal Cohen-Macaulayness of AMat n and Module.End (R n) (MMod n)!
noncomputable def AMatEquivPi (n : ℕ) [NeZero n] :
    AMat n ≃ₗ[R n] (∀ p : Idx n × Idx n, Sa n (p.1.1 - p.2.1)) where
  toFun X p := ⟨X.mat p.1 p.2, X.mem p.1 p.2⟩
  invFun f := ⟨fun b a => (f (b, a)).1, fun b a => (f (b, a)).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isRegular_AMat (n : ℕ) [NeZero n] (hn : 0 < n) :
    RingTheory.Sequence.IsRegular (AMat n) (rsList n) := by
  refine ⟨?_, ?_⟩
  · exact ((AMatEquivPi n).isWeaklyRegular_congr (rsList n)).mpr
      (isWeaklyRegular_pi_fintype (rsList n) (fun p => isWeaklyRegular_Sa n (p.1.1 - p.2.1)))
  · intro heq
    apply top_ne_smul_R n hn
    have h1 : (1 : AMat n) ∈ Ideal.ofList (rsList n) • (⊤ : Submodule (R n) (AMat n)) := by
      rw [← heq]; trivial
    let π0_raw : AMat n →ₗ[R n] Sa n 0 :=
      { toFun := fun X => ⟨X.mat (zeroIdx n) (zeroIdx n), by
          have := X.mem (zeroIdx n) (zeroIdx n); rwa [sub_self] at this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun r X => Subtype.ext (Algebra.smul_def r _).symm }
    let π0 : AMat n →ₗ[R n] R n := (RToSaZero n).symm.toLinearMap.comp π0_raw
    have hπ1 : π0 1 = 1 := by
      apply (RToSaZero n).injective
      dsimp only [π0, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      change (if zeroIdx n = zeroIdx n then (1 : S n) else 0) = algebraMap (R n) (S n) 1
      simp
    have h1R : (1 : R n) ∈ Ideal.ofList (rsList n) • (⊤ : Submodule (R n) (R n)) := by
      rw [← hπ1]
      refine Submodule.smul_induction_on h1 ?_ ?_
      · intro r hr y _; rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro a b ha hb; rw [map_add]; exact add_mem ha hb
    ext r
    simp only [Submodule.mem_top, true_iff]
    have : r • (1 : R n) ∈ Ideal.ofList (rsList n) • (⊤ : Submodule (R n) (R n)) :=
      Submodule.smul_mem _ r h1R
    simpa using this

lemma isRegular_End_MMod (n : ℕ) [NeZero n] (hn : 0 < n) :
    RingTheory.Sequence.IsRegular (Module.End (R n) (MMod n)) (rsList n) :=
  ((endEquivAMat n).toLinearEquiv.isRegular_congr (rsList n)).mpr (isRegular_AMat n hn)

-- ============================================================================
-- PART 4B: Localized Koszul on S ⊗ W, BMat shift, Be ⊗_A N, gl.dim bounds
-- ============================================================================

section LocKoszul

open TensorProduct

noncomputable abbrev modTW (n : ℕ) (W : Type*) [AddCommGroup W] [Module (S n) W] : Module T W :=
  Module.compHom W (algebraMap T (S n))

lemma isScalarTower_QTW (n : ℕ) (W : Type*) [AddCommGroup W] [Module (S n) W]
    [Module ℚ W] [IsScalarTower ℚ (S n) W] :
    @IsScalarTower ℚ T W _ (modTW n W).toSMul _ := by
  let : Module T W := modTW n W
  refine ⟨fun c f w => ?_⟩
  change algebraMap T (S n) (c • f) • w = c • (algebraMap T (S n) f • w)
  have h1 : algebraMap T (S n) (c • f) = c • algebraMap T (S n) f := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl
  rw [h1, smul_assoc]

noncomputable def ιTS (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] :
    T ⊗[ℚ] W →ₗ[ℚ] S n ⊗[ℚ] W :=
  LinearMap.rTensor W (IsScalarTower.toAlgHom ℚ T (S n)).toLinearMap

lemma ιTS_tmul (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] (f : T) (w : W) :
    ιTS n W (f ⊗ₜ w) = algebraMap T (S n) f ⊗ₜ w := rfl

lemma ιTS_injective (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] :
    Function.Injective (ιTS n W) := by
  classical
  have hinj : Function.Injective (algebraMap T (S n)) :=
    IsLocalization.injective (S n) (U_le_nonZeroDivisors n)
  let b := Module.Basis.ofVectorSpace ℚ W
  let I := Module.Basis.ofVectorSpaceIndex ℚ W
  let toFinsuppT : T ⊗[ℚ] W →ₗ[ℚ] (I →₀ T) :=
    TensorProduct.lift
      { toFun := fun f =>
          (Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton ℚ T f)).comp b.repr.toLinearMap
        map_add' := fun f₁ f₂ => by
          apply LinearMap.ext; intro w; ext i
          simp [smul_add]
        map_smul' := fun q f => by
          apply LinearMap.ext; intro w; ext i
          simp [smul_comm q] }
  let toFinsuppS : S n ⊗[ℚ] W →ₗ[ℚ] (I →₀ S n) :=
    TensorProduct.lift
      { toFun := fun s =>
          (Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton ℚ (S n) s)).comp b.repr.toLinearMap
        map_add' := fun s₁ s₂ => by
          apply LinearMap.ext; intro w; ext i
          simp [smul_add]
        map_smul' := fun q s => by
          apply LinearMap.ext; intro w; ext i
          simp [smul_comm q] }
  let fromFinsuppT : (I →₀ T) → T ⊗[ℚ] W := fun g => g.sum (fun i f => f ⊗ₜ b i)
  have hleft : ∀ z : T ⊗[ℚ] W, fromFinsuppT (toFinsuppT z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [fromFinsuppT]
    | tmul f w =>
      change (Finsupp.mapRange (fun q : ℚ => q • f) (zero_smul ℚ f) (b.repr w)).sum
          (fun i g => g ⊗ₜ b i) = f ⊗ₜ w
      rw [Finsupp.sum_mapRange_index (by intro i; simp)]
      have hrep : ∑ i ∈ (b.repr w).support, (b.repr w i) • b i = w := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr w
      conv_rhs => rw [← hrep]
      rw [TensorProduct.tmul_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul]
    | add x y hx hy =>
      have hadd : ∀ g₁ g₂ : I →₀ T, fromFinsuppT (g₁ + g₂) = fromFinsuppT g₁ + fromFinsuppT g₂ := by
        intro g₁ g₂
        exact Finsupp.sum_add_index' (fun _ => zero_tmul _ _) (fun _ _ _ => add_tmul _ _ _)
      rw [map_add, hadd, hx, hy]
  have hcomm : ∀ (z : T ⊗[ℚ] W) (i : I),
      toFinsuppS (ιTS n W z) i = algebraMap T (S n) (toFinsuppT z i) := by
    intro z i
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul f w =>
      change (b.repr w i) • algebraMap T (S n) f = algebraMap T (S n) ((b.repr w i) • f)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  intro x y hxy
  rw [← hleft x, ← hleft y]
  congr 1
  apply Finsupp.ext; intro i
  apply hinj
  rw [← hcomm x i, ← hcomm y i, hxy]

noncomputable def smulLS (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] (s : S n) :
    S n ⊗[ℚ] W →ₗ[ℚ] S n ⊗[ℚ] W :=
  LinearMap.rTensor W (Algebra.lmul ℚ (S n) s)

lemma smulLS_tmul (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] (s t : S n) (w : W) :
    smulLS n W s (t ⊗ₜ w) = (s * t) ⊗ₜ w := rfl

lemma smulLS_mul (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] (s₁ s₂ : S n)
    (z : S n ⊗[ℚ] W) : smulLS n W (s₁ * s₂) z = smulLS n W s₁ (smulLS n W s₂ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t w => simp [smulLS_tmul, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma smulLS_one (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] (z : S n ⊗[ℚ] W) :
    smulLS n W 1 z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t w => simp [smulLS_tmul]
  | add x y hx hy => rw [map_add, hx, hy]

lemma ιTS_rTensor_lmul (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] (t : T)
    (v : T ⊗[ℚ] W) :
    ιTS n W (LinearMap.rTensor W (Algebra.lmul ℚ T t) v) =
      smulLS n W (algebraMap T (S n) t) (ιTS n W v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul g w =>
    change algebraMap T (S n) (t * g) ⊗ₜ w = (algebraMap T (S n) t * algebraMap T (S n) g) ⊗ₜ w
    rw [map_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

lemma exists_denom_tensor (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] (z : S n ⊗[ℚ] W) :
    ∃ (u : U n) (z₀ : T ⊗[ℚ] W), smulLS n W (algebraMap T (S n) u) z = ιTS n W z₀ := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, by simp⟩
  | tmul s w =>
    obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s
    dsimp only
    refine ⟨u, f ⊗ₜ w, ?_⟩
    rw [smulLS_tmul, ιTS_tmul, mul_comm, IsLocalization.mk'_spec]
  | add x y ihx ihy =>
    rcases ihx with ⟨u₁, x₀, hx⟩
    rcases ihy with ⟨u₂, y₀, hy⟩
    refine ⟨u₁ * u₂,
      LinearMap.rTensor W (Algebra.lmul ℚ T (u₂ : T)) x₀ +
        LinearMap.rTensor W (Algebra.lmul ℚ T (u₁ : T)) y₀, ?_⟩
    rw [map_add, map_add, ιTS_rTensor_lmul, ιTS_rTensor_lmul, ← hx, ← hy]
    simp only [Submonoid.coe_mul, map_mul, ← smulLS_mul, mul_comm (algebraMap T (S n) u₁)]

lemma exists_denom_fin3 (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W]
    (g : Fin 3 → S n ⊗[ℚ] W) :
    ∃ (u : U n) (g₀ : Fin 3 → T ⊗[ℚ] W),
      ∀ j : Fin 3, smulLS n W (algebraMap T (S n) u) (g j) = ιTS n W (g₀ j) := by
  obtain ⟨u0, x0, hx0⟩ := exists_denom_tensor n W (g 0)
  obtain ⟨u1, x1, hx1⟩ := exists_denom_tensor n W (g 1)
  obtain ⟨u2, x2, hx2⟩ := exists_denom_tensor n W (g 2)
  refine ⟨u0 * u1 * u2, fun j => match j with
      | 0 => LinearMap.rTensor W (Algebra.lmul ℚ T ((u1 : T) * (u2 : T))) x0
      | 1 => LinearMap.rTensor W (Algebra.lmul ℚ T ((u0 : T) * (u2 : T))) x1
      | 2 => LinearMap.rTensor W (Algebra.lmul ℚ T ((u0 : T) * (u1 : T))) x2, ?_⟩
  intro j; fin_cases j
  · have hmul : algebraMap T (S n) (u0 * u1 * u2 : U n) =
        algebraMap T (S n) ((u1 : T) * (u2 : T)) * algebraMap T (S n) u0 := by
      simp only [Submonoid.coe_mul, map_mul]; ring
    change smulLS n W (algebraMap T (S n) (u0 * u1 * u2 : U n)) (g 0) = _
    rw [hmul, smulLS_mul, hx0, ← ιTS_rTensor_lmul]
  · have hmul : algebraMap T (S n) (u0 * u1 * u2 : U n) =
        algebraMap T (S n) ((u0 : T) * (u2 : T)) * algebraMap T (S n) u1 := by
      simp only [Submonoid.coe_mul, map_mul]; ring
    change smulLS n W (algebraMap T (S n) (u0 * u1 * u2 : U n)) (g 1) = _
    rw [hmul, smulLS_mul, hx1, ← ιTS_rTensor_lmul]
  · have hmul : algebraMap T (S n) (u0 * u1 * u2 : U n) =
        algebraMap T (S n) ((u0 : T) * (u1 : T)) * algebraMap T (S n) u2 := by
      simp only [Submonoid.coe_mul, map_mul]
    change smulLS n W (algebraMap T (S n) (u0 * u1 * u2 : U n)) (g 2) = _
    rw [hmul, smulLS_mul, hx2, ← ιTS_rTensor_lmul]

noncomputable def LOpS (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℚ W] (i : Fin 3) :
    S n ⊗[ℚ] W →ₗ[ℚ] S n ⊗[ℚ] W :=
  smulLS n W (algebraMap T (S n) (X i : T))

noncomputable def ROpS (n : ℕ) (W : Type*) [AddCommGroup W] [Module (S n) W]
    [Module ℚ W] [IsScalarTower ℚ (S n) W] (i : Fin 3) : S n ⊗[ℚ] W →ₗ[ℚ] S n ⊗[ℚ] W :=
  LinearMap.lTensor (S n) (DistribSMul.toLinearMap ℚ W (algebraMap T (S n) (X i : T)))

noncomputable def DOpS (n : ℕ) (W : Type*) [AddCommGroup W] [Module (S n) W]
    [Module ℚ W] [IsScalarTower ℚ (S n) W] (i : Fin 3) : S n ⊗[ℚ] W →ₗ[ℚ] S n ⊗[ℚ] W :=
  LOpS n W i - ROpS n W i

lemma DOpS_tmul (n : ℕ) (W : Type*) [AddCommGroup W] [Module (S n) W]
    [Module ℚ W] [IsScalarTower ℚ (S n) W] (i : Fin 3) (s : S n) (w : W) :
    DOpS n W i (s ⊗ₜ w) =
      (algebraMap T (S n) (X i : T) * s) ⊗ₜ w - s ⊗ₜ (algebraMap T (S n) (X i : T) • w) := rfl

lemma DOpS_smulLS (n : ℕ) (W : Type*) [AddCommGroup W] [Module (S n) W]
    [Module ℚ W] [IsScalarTower ℚ (S n) W] (i : Fin 3) (s : S n) (z : S n ⊗[ℚ] W) :
    DOpS n W i (smulLS n W s z) = smulLS n W s (DOpS n W i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t w =>
    simp only [smulLS_tmul, DOpS_tmul, map_sub, mul_left_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

lemma ιTS_DOp (n : ℕ) (W : Type*) [AddCommGroup W] [Module (S n) W]
    [Module ℚ W] [IsScalarTower ℚ (S n) W] (i : Fin 3) (z₀ : T ⊗[ℚ] W) :
    let : Module T W := modTW n W
    let : IsScalarTower ℚ T W := isScalarTower_QTW n W
    ιTS n W (MO33173Koszul.DOp W i z₀) = DOpS n W i (ιTS n W z₀) := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  dsimp only
  induction z₀ using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    simp only [MO33173Koszul.DOp, MO33173Koszul.AOp, LinearMap.add_apply, LinearMap.smul_apply,
      neg_one_smul, MO33173Koszul.LOp_tmul, MO33173Koszul.ROp_tmul, map_add, map_neg,
      ιTS_tmul, DOpS_tmul, map_mul, sub_eq_add_neg]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

section LocKoszulDiffs

variable (n : ℕ) (W : Type*) [AddCommGroup W] [Module (S n) W]
  [Module ℚ W] [IsScalarTower ℚ (S n) W]

noncomputable def d3S : S n ⊗[ℚ] W →ₗ[ℚ] (Fin 3 → S n ⊗[ℚ] W) :=
  LinearMap.pi fun j =>
    match j with
    | 0 => DOpS n W 2
    | 1 => -DOpS n W 1
    | 2 => DOpS n W 0

noncomputable def d2S : (Fin 3 → S n ⊗[ℚ] W) →ₗ[ℚ] (Fin 3 → S n ⊗[ℚ] W) :=
  LinearMap.pi fun j =>
    match j with
    | 0 => (DOpS n W 1).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 0) +
        (DOpS n W 2).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 1)
    | 1 => -(DOpS n W 0).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 0) +
        (DOpS n W 2).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 2)
    | 2 => -(DOpS n W 0).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 1) -
        (DOpS n W 1).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 2)

noncomputable def d1S : (Fin 3 → S n ⊗[ℚ] W) →ₗ[ℚ] S n ⊗[ℚ] W :=
  (DOpS n W 0).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 0) +
    (DOpS n W 1).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 1) +
    (DOpS n W 2).comp (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => S n ⊗[ℚ] W) 2)

noncomputable def muS : S n ⊗[ℚ] W →ₗ[ℚ] W :=
  TensorProduct.lift
    { toFun := fun s => DistribSMul.toLinearMap ℚ W s
      map_add' := fun s₁ s₂ => by ext w; exact add_smul s₁ s₂ w
      map_smul' := fun c s => by ext w; exact smul_assoc c s w }

lemma muS_tmul (s : S n) (w : W) : muS n W (s ⊗ₜ w) = s • w := rfl

lemma muS_smulLS (s : S n) (z : S n ⊗[ℚ] W) : muS n W (smulLS n W s z) = s • muS n W z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t w => simp [smulLS_tmul, muS_tmul, mul_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, smul_add, hx, hy]

lemma muS_ιTS (z₀ : T ⊗[ℚ] W) :
    let : Module T W := modTW n W
    let : IsScalarTower ℚ T W := isScalarTower_QTW n W
    muS n W (ιTS n W z₀) = MO33173Koszul.muT W z₀ := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  dsimp only
  induction z₀ using TensorProduct.induction_on with
  | zero => simp
  | tmul f w => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma d3S_smulLS (s : S n) (z : S n ⊗[ℚ] W) (j : Fin 3) :
    d3S n W (smulLS n W s z) j = smulLS n W s (d3S n W z j) := by
  fin_cases j
  · exact DOpS_smulLS n W 2 s z
  · change -(DOpS n W 1 (smulLS n W s z)) = smulLS n W s (-(DOpS n W 1 z))
    rw [DOpS_smulLS, map_neg]
  · exact DOpS_smulLS n W 0 s z

lemma d2S_smulLS (s : S n) (g : Fin 3 → S n ⊗[ℚ] W) (j : Fin 3) :
    d2S n W (fun i => smulLS n W s (g i)) j = smulLS n W s (d2S n W g j) := by
  fin_cases j
  · change DOpS n W 1 (smulLS n W s (g 0)) + DOpS n W 2 (smulLS n W s (g 1)) =
      smulLS n W s (DOpS n W 1 (g 0) + DOpS n W 2 (g 1))
    rw [DOpS_smulLS, DOpS_smulLS, map_add]
  · change -(DOpS n W 0 (smulLS n W s (g 0))) + DOpS n W 2 (smulLS n W s (g 2)) =
      smulLS n W s (-(DOpS n W 0 (g 0)) + DOpS n W 2 (g 2))
    rw [DOpS_smulLS, DOpS_smulLS, map_add, map_neg]
  · change -(DOpS n W 0 (smulLS n W s (g 1))) - DOpS n W 1 (smulLS n W s (g 2)) =
      smulLS n W s (-(DOpS n W 0 (g 1)) - DOpS n W 1 (g 2))
    rw [DOpS_smulLS, DOpS_smulLS, map_sub, map_neg]

lemma d1S_smulLS (s : S n) (h : Fin 3 → S n ⊗[ℚ] W) :
    d1S n W (fun i => smulLS n W s (h i)) = smulLS n W s (d1S n W h) := by
  change DOpS n W 0 (smulLS n W s (h 0)) + DOpS n W 1 (smulLS n W s (h 1)) +
      DOpS n W 2 (smulLS n W s (h 2)) =
    smulLS n W s (DOpS n W 0 (h 0) + DOpS n W 1 (h 1) + DOpS n W 2 (h 2))
  rw [DOpS_smulLS, DOpS_smulLS, DOpS_smulLS, map_add, map_add]

lemma ιTS_d3T (z₀ : T ⊗[ℚ] W) (j : Fin 3) :
    let : Module T W := modTW n W
    let : IsScalarTower ℚ T W := isScalarTower_QTW n W
    ιTS n W (MO33173Koszul.d3T W z₀ j) = d3S n W (ιTS n W z₀) j := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  fin_cases j
  · exact ιTS_DOp n W 2 z₀
  · change ιTS n W (-(MO33173Koszul.DOp W 1 z₀)) = -(DOpS n W 1 (ιTS n W z₀))
    rw [map_neg, ιTS_DOp]
  · exact ιTS_DOp n W 0 z₀

lemma ιTS_d2T (g₀ : Fin 3 → T ⊗[ℚ] W) (j : Fin 3) :
    let : Module T W := modTW n W
    let : IsScalarTower ℚ T W := isScalarTower_QTW n W
    ιTS n W (MO33173Koszul.d2T W g₀ j) = d2S n W (fun i => ιTS n W (g₀ i)) j := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  fin_cases j
  · change ιTS n W (MO33173Koszul.DOp W 1 (g₀ 0) + MO33173Koszul.DOp W 2 (g₀ 1)) = _
    rw [map_add, ιTS_DOp, ιTS_DOp]; rfl
  · change ιTS n W (-(MO33173Koszul.DOp W 0 (g₀ 0)) + MO33173Koszul.DOp W 2 (g₀ 2)) = _
    rw [map_add, map_neg, ιTS_DOp, ιTS_DOp]; rfl
  · change ιTS n W (-(MO33173Koszul.DOp W 0 (g₀ 1)) - MO33173Koszul.DOp W 1 (g₀ 2)) = _
    rw [map_sub, map_neg, ιTS_DOp, ιTS_DOp]; rfl

lemma ιTS_d1T (h₀ : Fin 3 → T ⊗[ℚ] W) :
    let : Module T W := modTW n W
    let : IsScalarTower ℚ T W := isScalarTower_QTW n W
    ιTS n W (MO33173Koszul.d1T W h₀) = d1S n W (fun i => ιTS n W (h₀ i)) := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  change ιTS n W (MO33173Koszul.DOp W 0 (h₀ 0) + MO33173Koszul.DOp W 1 (h₀ 1) +
    MO33173Koszul.DOp W 2 (h₀ 2)) = _
  rw [map_add, map_add, ιTS_DOp, ιTS_DOp, ιTS_DOp]; rfl

lemma d3S_injective : Function.Injective (d3S n W) := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨u, z₀, huz⟩ := exists_denom_tensor n W z
  have hd3 : MO33173Koszul.d3T W z₀ = 0 := by
    ext j
    apply ιTS_injective n W
    rw [Pi.zero_apply, map_zero, ιTS_d3T, ← huz, d3S_smulLS, hz, Pi.zero_apply, map_zero]
  have hz0 : z₀ = 0 := MO33173Koszul.d3T_injective W (by rw [hd3, map_zero])
  rw [hz0, map_zero] at huz
  obtain ⟨uUnit, huUnit⟩ := IsLocalization.map_units (S n) u
  have := congr_arg (smulLS n W ↑uUnit⁻¹) huz
  rw [← smulLS_mul, ← huUnit, Units.inv_mul, smulLS_one, map_zero] at this
  exact this

lemma exact_d3S_d2S : Function.Exact (d3S n W) (d2S n W) := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  intro g
  constructor
  · intro hg
    obtain ⟨u, g₀, hg_eq⟩ := exists_denom_fin3 n W g
    have hd2 : MO33173Koszul.d2T W g₀ = 0 := by
      ext j
      apply ιTS_injective n W
      rw [Pi.zero_apply, map_zero, ιTS_d2T]
      have hfun : (fun i => ιTS n W (g₀ i)) = fun i => smulLS n W (algebraMap T (S n) u) (g i) :=
        funext fun i => (hg_eq i).symm
      rw [hfun, d2S_smulLS, hg, Pi.zero_apply, map_zero]
    obtain ⟨z₀, hz₀⟩ := (MO33173Koszul.exact_d3T_d2T W g₀).mp hd2
    obtain ⟨uUnit, huUnit⟩ := IsLocalization.map_units (S n) u
    refine ⟨smulLS n W ↑uUnit⁻¹ (ιTS n W z₀), ?_⟩
    ext j
    rw [d3S_smulLS, ← ιTS_d3T, hz₀, ← hg_eq j, ← smulLS_mul, ← huUnit, Units.inv_mul, smulLS_one]
  · rintro ⟨z, rfl⟩
    obtain ⟨u, z₀, huz⟩ := exists_denom_tensor n W z
    obtain ⟨uUnit, huUnit⟩ := IsLocalization.map_units (S n) u
    ext j
    have h0 := congr_fun ((MO33173Koszul.exact_d3T_d2T W _).mpr ⟨z₀, rfl⟩) j
    have hsmul : smulLS n W (algebraMap T (S n) u) (d2S n W (d3S n W z) j) = 0 := by
      rw [← d2S_smulLS]
      have hfun : (fun i => smulLS n W (algebraMap T (S n) u) (d3S n W z i)) =
          fun i => ιTS n W (MO33173Koszul.d3T W z₀ i) :=
        funext fun i => by rw [← d3S_smulLS, huz, ιTS_d3T]
      rw [hfun, ← ιTS_d2T, h0, Pi.zero_apply, map_zero]
    have := congr_arg (smulLS n W ↑uUnit⁻¹) hsmul
    rw [← smulLS_mul, ← huUnit, Units.inv_mul, smulLS_one, map_zero] at this
    exact this

lemma exact_d2S_d1S : Function.Exact (d2S n W) (d1S n W) := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  intro h
  constructor
  · intro hh
    obtain ⟨u, h₀, hh_eq⟩ := exists_denom_fin3 n W h
    have hd1 : MO33173Koszul.d1T W h₀ = 0 := by
      apply ιTS_injective n W
      rw [map_zero, ιTS_d1T]
      have hfun : (fun i => ιTS n W (h₀ i)) = fun i => smulLS n W (algebraMap T (S n) u) (h i) :=
        funext fun i => (hh_eq i).symm
      rw [hfun, d1S_smulLS, hh, map_zero]
    obtain ⟨g₀, hg₀⟩ := (MO33173Koszul.exact_d2T_d1T W h₀).mp hd1
    obtain ⟨uUnit, huUnit⟩ := IsLocalization.map_units (S n) u
    refine ⟨fun j => smulLS n W ↑uUnit⁻¹ (ιTS n W (g₀ j)), ?_⟩
    ext j
    rw [d2S_smulLS, ← ιTS_d2T, hg₀, ← hh_eq j, ← smulLS_mul, ← huUnit, Units.inv_mul, smulLS_one]
  · rintro ⟨g, rfl⟩
    obtain ⟨u, g₀, hg_eq⟩ := exists_denom_fin3 n W g
    obtain ⟨uUnit, huUnit⟩ := IsLocalization.map_units (S n) u
    have h0 := (MO33173Koszul.exact_d2T_d1T W _).mpr ⟨g₀, rfl⟩
    have hsmul : smulLS n W (algebraMap T (S n) u) (d1S n W (d2S n W g)) = 0 := by
      rw [← d1S_smulLS]
      have hfun : (fun i => smulLS n W (algebraMap T (S n) u) (d2S n W g i)) =
          fun i => ιTS n W (MO33173Koszul.d2T W g₀ i) :=
        funext fun i => by
          rw [← d2S_smulLS]
          have hfun2 : (fun k => smulLS n W (algebraMap T (S n) u) (g k)) =
              fun k => ιTS n W (g₀ k) := funext hg_eq
          rw [hfun2, ← ιTS_d2T]
      rw [hfun, ← ιTS_d1T, h0, map_zero]
    have := congr_arg (smulLS n W ↑uUnit⁻¹) hsmul
    rw [← smulLS_mul, ← huUnit, Units.inv_mul, smulLS_one, map_zero] at this
    exact this

lemma exact_d1S_muS : Function.Exact (d1S n W) (muS n W) := by
  let : Module T W := modTW n W
  let : IsScalarTower ℚ T W := isScalarTower_QTW n W
  intro z
  constructor
  · intro hz
    obtain ⟨u, z₀, huz⟩ := exists_denom_tensor n W z
    have hmu0 : MO33173Koszul.muT W z₀ = 0 := by
      rw [← muS_ιTS, ← huz, muS_smulLS, hz, smul_zero]
    obtain ⟨h₀, hh₀⟩ := (MO33173Koszul.exact_d1T_muT W z₀).mp hmu0
    obtain ⟨uUnit, huUnit⟩ := IsLocalization.map_units (S n) u
    refine ⟨fun j => smulLS n W ↑uUnit⁻¹ (ιTS n W (h₀ j)), ?_⟩
    rw [d1S_smulLS, ← ιTS_d1T, hh₀, ← huz, ← smulLS_mul, ← huUnit, Units.inv_mul, smulLS_one]
  · rintro ⟨h, rfl⟩
    have hmu_D : ∀ (i : Fin 3) (x : S n ⊗[ℚ] W), muS n W (DOpS n W i x) = 0 := by
      intro i x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s v =>
        rw [DOpS_tmul, map_sub, muS_tmul, muS_tmul, mul_comm (algebraMap T (S n) (X i : T)) s,
          mul_smul, sub_self]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    change muS n W (DOpS n W 0 (h 0) + DOpS n W 1 (h 1) + DOpS n W 2 (h 2)) = 0
    rw [map_add, map_add, hmu_D, hmu_D, hmu_D, add_zero, add_zero]

lemma muS_surjective : Function.Surjective (muS n W) := fun w =>
  ⟨(1 : S n) ⊗ₜ w, by simp [muS_tmul]⟩

end LocKoszulDiffs

end LocKoszul

-- ============================================================================
-- PART 4C: BMat-linearity of shifted Koszul, PB/EP, eSubI, Be ⊗_A N, kB/kA0
-- ============================================================================

section BMatHomology

open TensorProduct CategoryTheory

-- Evaluation at 0 on S n
noncomputable def eval0S (n : ℕ) : S n →+* ℚ :=
  IsLocalization.lift (M := U n) (S := S n) (g := eval0T) (by
    intro u
    rcases u.2 with ⟨v, hv, huv⟩
    rw [isUnit_iff_ne_zero, ← huv, eval0T_eq_coeff_zero]
    exact (mem_primeCompl_iff n v).mp hv)

lemma eval0S_algMap (n : ℕ) (f : T) : eval0S n (algebraMap T (S n) f) = f.coeff 0 := by
  rw [eval0S, IsLocalization.lift_eq, eval0T_eq_coeff_zero]

lemma eval0S_mk' (n : ℕ) (f : T) (u : U n) :
    eval0S n (IsLocalization.mk' (S n) f u) = f.coeff 0 / (u : T).coeff 0 := by
  have hspec := congr_arg (eval0S n) (IsLocalization.mk'_spec (S n) f u)
  rw [map_mul, eval0S_algMap, eval0S_algMap] at hspec
  have hu0 : (u : T).coeff 0 ≠ 0 := by
    rcases u.2 with ⟨v, hv, huv⟩; rw [← huv]; exact (mem_primeCompl_iff n v).mp hv
  exact eq_div_of_mul_eq hu0 hspec

lemma eval0S_eq_zero_of_mem_Sa (n : ℕ) [NeZero n] {a : ZMod n} (ha : a ≠ 0)
    {s : S n} (hs : s ∈ Sa n a) : eval0S n s = 0 := by
  rw [mem_Sa_iff] at hs
  obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective (U n) s
  dsimp only at hs ⊢
  rw [← hs, projS_mk', eval0S_mk', coeff_projT, degMod_zero, if_neg ha.symm, zero_div]

-- Helper: sum of BMat matrices entrywise
lemma BMat.mat_sum {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → BMat n)
    (b c : ZMod n) : (∑ i ∈ s, f i).mat b c = ∑ i ∈ s, (f i).mat b c := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (_ + ·) ih

-- Ring hom ιS : S n →+* BMat n
noncomputable def ιS (n : ℕ) [NeZero n] : S n →+* BMat n where
  toFun s := ⟨fun b a => projS n (b - a) s, fun b a => ⟨s, rfl⟩⟩
  map_one' := by
    apply BMat.ext; intro b a
    change projS n (b - a) 1 = if b = a then (1 : S n) else 0
    have h1 : projS n 0 (1 : S n) = 1 := (mem_Sa_iff n 0 1).mp (one_mem_Sa_zero n)
    by_cases h : b = a
    · subst h; rw [sub_self, if_pos rfl, h1]
    · rw [if_neg h, ← h1, projS_projS, if_neg (sub_ne_zero.mpr h)]
  map_mul' s₁ s₂ := by
    apply BMat.ext; intro b a
    change projS n (b - a) (s₁ * s₂) = ∑ c : ZMod n, projS n (b - c) s₁ * projS n (c - a) s₂
    rw [projS_mul]
    refine (Equiv.sum_comp (Equiv.subLeft b)
      (fun c => projS n c s₁ * projS n (b - a - c) s₂)).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [show b - a - (b - c) = c - a by ring]
  map_zero' := by
    apply BMat.ext; intro b a
    change projS n (b - a) 0 = 0
    exact map_zero _
  map_add' s₁ s₂ := by
    apply BMat.ext; intro b a
    change projS n (b - a) (s₁ + s₂) = projS n (b - a) s₁ + projS n (b - a) s₂
    exact map_add _ _ _

lemma ιS_algMap_Q (n : ℕ) [NeZero n] (q : ℚ) :
    ιS n (algebraMap ℚ (S n) q) = algebraMap (R n) (BMat n) (algebraMap ℚ (R n) q) := by
  apply BMat.ext; intro b a
  have h1 : algebraMap ℚ (S n) q = algebraMap (R n) (S n) (algebraMap ℚ (R n) q) := by
    change algebraMap T (S n) (C q) = RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q))
    rw [RToS_algMap]; rfl
  change projS n (b - a) (algebraMap ℚ (S n) q) =
    if b = a then algebraMap (R n) (S n) (algebraMap ℚ (R n) q) else 0
  rw [h1]
  have h0 : projS n 0 (algebraMap (R n) (S n) (algebraMap ℚ (R n) q)) =
      algebraMap (R n) (S n) (algebraMap ℚ (R n) q) :=
    (mem_Sa_iff n 0 _).mp (algMap_mem_Sa_zero n _)
  by_cases h : b = a
  · subst h; rw [sub_self, if_pos rfl, h0]
  · rw [if_neg h, ← h0, projS_projS, if_neg (sub_ne_zero.mpr h)]

-- Diagonal idempotents eDiag a in BMat n, eI, and non-unital embedding ιA : AMat n →ₙ+* BMat n
noncomputable def eDiag (n : ℕ) [NeZero n] (a : ZMod n) : BMat n :=
  ⟨fun b c => if b = a ∧ c = a then 1 else 0, fun b c => by
    split_ifs with h
    · rw [h.1, h.2, sub_self]; exact one_mem_Sa_zero n
    · exact Submodule.zero_mem _⟩

-- Helper: sum over Idx n as a sum over ZMod n with dite
lemma sum_idx {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (f : Idx n → M) :
    (∑ d : Idx n, f d) =
      ∑ d : ZMod n, if hd : ¬ (3 ∣ d.val ∧ d.val ≠ 0) then f ⟨d, hd⟩ else 0 := by
  have hfilt : (∑ d : ZMod n, if hd : ¬ (3 ∣ d.val ∧ d.val ≠ 0) then f ⟨d, hd⟩ else 0) =
      ∑ d ∈ Finset.univ.filter (fun d : ZMod n => ¬ (3 ∣ d.val ∧ d.val ≠ 0)),
        if hd : ¬ (3 ∣ d.val ∧ d.val ≠ 0) then f ⟨d, hd⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : ¬ (3 ∣ d.val ∧ d.val ≠ 0)
    · rw [dif_pos hd, if_pos hd]
    · rw [dif_neg hd, if_neg hd]
  rw [hfilt]
  refine Finset.sum_bij (fun (d : Idx n) _ => d.1) ?_ ?_ ?_ ?_
  · intro d _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩
  · intro d₁ _ d₂ _ h; exact Idx.ext h
  · intro d hd; exact ⟨⟨d, (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _, rfl⟩
  · intro d _; rw [dif_pos d.2]

-- Helper: projection of an element of Sa n d
lemma projS_eq_ite_of_mem_Sa {n : ℕ} [NeZero n] {d : ZMod n} {s : S n} (hs : s ∈ Sa n d)
    (x : ZMod n) : projS n x s = if x = d then s else 0 := by
  have hsd : projS n d s = s := (mem_Sa_iff n d s).mp hs
  by_cases h : x = d
  · subst h; rw [if_pos rfl, hsd]
  · rw [if_neg h, ← hsd, projS_projS, if_neg h]

lemma eDiag_mul_eDiag (n : ℕ) [NeZero n] (a b : ZMod n) :
    eDiag n a * eDiag n b = if a = b then eDiag n a else 0 := by
  apply BMat.ext; intro p q
  change (∑ c : ZMod n, (if p = a ∧ c = a then (1 : S n) else 0) *
      (if c = b ∧ q = b then 1 else 0)) = _
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; by_cases hp : p = a <;> by_cases hq : q = a <;> simp [eDiag, hp, hq]
    · simp [hab]; rfl
  · intro c _ hca; simp [hca]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_eDiag (n : ℕ) [NeZero n] : ∑ a : ZMod n, eDiag n a = 1 := by
  apply BMat.ext; intro b c
  rw [BMat.mat_sum]
  change (∑ a : ZMod n, (if b = a ∧ c = a then (1 : S n) else 0)) =
    if b = c then (1 : S n) else 0
  rw [Finset.sum_eq_single b]
  · by_cases hbc : b = c
    · subst hbc; simp
    · simp [hbc, Ne.symm hbc]
  · intro a _ hab; simp [Ne.symm hab]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma ιS_mul_eDiag (n : ℕ) [NeZero n] {d : ZMod n} {s : S n} (hs : s ∈ Sa n d) (c : ZMod n) :
    ιS n s * eDiag n c = eDiag n (c + d) * ιS n s := by
  apply BMat.ext; intro b a
  change (∑ p : ZMod n, projS n (b - p) s * (if p = c ∧ a = c then 1 else 0)) =
    ∑ p : ZMod n, (if b = c + d ∧ p = c + d then 1 else 0) * projS n (p - a) s
  rw [Finset.sum_eq_single c, Finset.sum_eq_single (c + d)]
  · simp only [true_and, and_true, projS_eq_ite_of_mem_Sa hs]
    by_cases ha : a = c <;> by_cases hb : b = c + d
    · subst ha hb; simp
    · subst ha; simp [hb, show b - a ≠ d from fun h => hb (by rw [← h]; ring)]
    · subst hb
      have hne : c + d - a ≠ d := fun h => ha (by
        have h1 : c - a = 0 := by
          have := congr_arg (fun z => z - d) h
          rw [show c + d - a - d = c - a by ring, sub_self] at this
          exact this
        exact (sub_eq_zero.mp h1).symm)
      simp [ha, hne]
    · simp [ha, hb]
  · intro p _ hp; simp [hp]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro p _ hp; simp [hp]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma ιS_entry_mul_eDiag (n : ℕ) [NeZero n] (M : BMat n) (b c : ZMod n) :
    ιS n (M.mat b c) * eDiag n c = eDiag n b * M * eDiag n c := by
  apply BMat.ext; intro p q
  change (∑ r : ZMod n, projS n (p - r) (M.mat b c) * (if r = c ∧ q = c then 1 else 0)) =
    ∑ r : ZMod n, (∑ t : ZMod n, (if p = b ∧ t = b then 1 else 0) * M.mat t r) *
      (if r = c ∧ q = c then 1 else 0)
  rw [Finset.sum_eq_single c, Finset.sum_eq_single c, Finset.sum_eq_single b]
  · simp only [true_and, and_true, projS_eq_ite_of_mem_Sa (M.mem b c)]
    by_cases hq : q = c <;> by_cases hp : p = b
    · subst hq hp; simp
    · subst hq; simp [hp, show p - q ≠ b - q from fun h => hp (by
        have := congr_arg (fun z => z + q) h; simpa using this)]
    · subst hp; simp [hq]
    · simp [hp, hq]
  · intro t _ ht; simp [ht]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable def eI (n : ℕ) [NeZero n] : BMat n :=
  ∑ a : Idx n, eDiag n a.1

lemma eI_apply (n : ℕ) [NeZero n] (b c : ZMod n) :
    (eI n).mat b c = if b = c ∧ ¬ (3 ∣ b.val ∧ b.val ≠ 0) then 1 else 0 := by
  rw [eI, BMat.mat_sum]
  by_cases h : b = c ∧ ¬ (3 ∣ b.val ∧ b.val ≠ 0)
  · rw [if_pos h, Finset.sum_eq_single (⟨b, h.2⟩ : Idx n)]
    · simp [eDiag, h.1]
    · intro a _ hab
      have hne : b ≠ a.1 := fun heq => hab (Idx.ext heq.symm)
      simp [eDiag, hne]
    · intro hn; exact (hn (Finset.mem_univ _)).elim
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a _ => ?_
    change (if b = a.1 ∧ c = a.1 then (1 : S n) else 0) = 0
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h ⟨rfl, a.2⟩

lemma eI_mul_eI (n : ℕ) [NeZero n] : eI n * eI n = eI n := by
  rw [eI, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · rw [eDiag_mul_eDiag, if_pos rfl]
  · intro b _ hba
    rw [eDiag_mul_eDiag, if_neg (fun h => hba (Idx.ext h.symm))]
  · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable def ιA (n : ℕ) [NeZero n] : AMat n →ₙ+* BMat n where
  toFun X :=
    ⟨fun b c =>
        if hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0) then
          if hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0) then X.mat ⟨b, hb⟩ ⟨c, hc⟩ else 0
        else 0,
     fun b c => by
       by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
       · rw [dif_pos hb]
         by_cases hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0)
         · rw [dif_pos hc]; exact X.mem ⟨b, hb⟩ ⟨c, hc⟩
         · rw [dif_neg hc]; exact Submodule.zero_mem _
       · rw [dif_neg hb]; exact Submodule.zero_mem _⟩
  map_mul' X Y := by
    apply BMat.ext; intro b c
    change (if hb : _ then if hc : _ then ∑ d : Idx n, X.mat ⟨b, hb⟩ d * Y.mat d ⟨c, hc⟩ else 0
        else 0) =
      ∑ d : ZMod n,
        (if hb : _ then if hd : _ then X.mat ⟨b, hb⟩ ⟨d, hd⟩ else 0 else 0) *
        (if hd : _ then if hc : _ then Y.mat ⟨d, hd⟩ ⟨c, hc⟩ else 0 else 0)
    by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
    · rw [dif_pos hb]
      by_cases hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0)
      · rw [dif_pos hc, sum_idx (fun d => X.mat ⟨b, hb⟩ d * Y.mat d ⟨c, hc⟩)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [dif_pos hb]
        by_cases hd : ¬ (3 ∣ d.val ∧ d.val ≠ 0)
        · rw [dif_pos hd, dif_pos hd, dif_pos hd, dif_pos hc]
        · rw [dif_neg hd, dif_neg hd, dif_neg hd, zero_mul]
      · rw [dif_neg hc]
        symm; refine Finset.sum_eq_zero fun d _ => ?_
        by_cases hd : ¬ (3 ∣ d.val ∧ d.val ≠ 0)
        · rw [dif_pos hd, dif_neg hc, mul_zero]
        · rw [dif_neg hd, mul_zero]
    · rw [dif_neg hb]
      symm; refine Finset.sum_eq_zero fun d _ => ?_
      rw [dif_neg hb, zero_mul]
  map_zero' := by
    apply BMat.ext; intro b c
    change (if hb : _ then if hc : _ then (0 : S n) else 0 else 0) = 0
    by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
    · rw [dif_pos hb]
      by_cases hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0)
      · rw [dif_pos hc]
      · rw [dif_neg hc]
    · rw [dif_neg hb]
  map_add' X Y := by
    apply BMat.ext; intro b c
    change (if hb : _ then if hc : _ then X.mat ⟨b, hb⟩ ⟨c, hc⟩ + Y.mat ⟨b, hb⟩ ⟨c, hc⟩ else 0
        else 0) =
      (if hb : _ then if hc : _ then X.mat ⟨b, hb⟩ ⟨c, hc⟩ else 0 else 0) +
      (if hb : _ then if hc : _ then Y.mat ⟨b, hb⟩ ⟨c, hc⟩ else 0 else 0)
    by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
    · rw [dif_pos hb, dif_pos hb, dif_pos hb]
      by_cases hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0)
      · rw [dif_pos hc, dif_pos hc, dif_pos hc]
      · rw [dif_neg hc, dif_neg hc, dif_neg hc, add_zero]
    · rw [dif_neg hb, dif_neg hb, dif_neg hb, add_zero]

lemma ιA_one (n : ℕ) [NeZero n] : ιA n 1 = eI n := by
  apply BMat.ext; intro b c
  rw [eI_apply]
  change (if hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0) then
      if hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0) then
        (if (⟨b, hb⟩ : Idx n) = ⟨c, hc⟩ then (1 : S n) else 0)
      else 0 else 0) = _
  by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
  · rw [dif_pos hb]
    by_cases hbc : b = c
    · subst hbc
      have hcond : b = b ∧ ¬ (3 ∣ b.val ∧ b.val ≠ 0) := ⟨rfl, hb⟩
      rw [dif_pos hb, if_pos rfl, if_pos hcond]
    · rw [if_neg (fun h : b = c ∧ ¬ (3 ∣ b.val ∧ b.val ≠ 0) => hbc h.1)]
      by_cases hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0)
      · rw [dif_pos hc, if_neg (fun h => hbc (congrArg Idx.val h))]
      · rw [dif_neg hc]
  · rw [dif_neg hb, if_neg (fun h : b = c ∧ ¬ (3 ∣ b.val ∧ b.val ≠ 0) => hb h.2)]

lemma eI_mul_ιA (n : ℕ) [NeZero n] (X : AMat n) : eI n * ιA n X = ιA n X := by
  rw [← ιA_one, ← map_mul, one_mul]

lemma ιA_mul_eI (n : ℕ) [NeZero n] (X : AMat n) : ιA n X * eI n = ιA n X := by
  rw [← ιA_one, ← map_mul, mul_one]

-- Induced S n-module and ℚ-vector space structures on any left BMat n-module W
section ShiftModule

variable (n : ℕ) [NeZero n] (W : Type*) [AddCommGroup W] [Module (BMat n) W]

noncomputable abbrev modSWOfB : Module (S n) W :=
  Module.compHom W (ιS n)

noncomputable abbrev modQWOfB : Module ℚ W :=
  Module.compHom W ((ιS n).comp (algebraMap ℚ (S n)))

lemma isScalarTower_QSWOfB :
    @IsScalarTower ℚ (S n) W _ (modSWOfB n W).toSMul (modQWOfB n W).toSMul := by
  let : Module (S n) W := modSWOfB n W
  let : Module ℚ W := modQWOfB n W
  refine ⟨fun q s w => ?_⟩
  change ιS n (q • s) • w = ιS n (algebraMap ℚ (S n) q) • (ιS n s • w)
  rw [Algebra.smul_def, map_mul, mul_smul]

lemma q_smul_comm_BMat (q : ℚ) (M : BMat n) (w : W) :
    let : Module ℚ W := modQWOfB n W
    M • (q • w) = q • (M • w) := by
  let : Module ℚ W := modQWOfB n W
  change M • (ιS n (algebraMap ℚ (S n) q) • w) = ιS n (algebraMap ℚ (S n) q) • (M • w)
  rw [← mul_smul, ← mul_smul, ιS_algMap_Q, Algebra.commutes]

-- Shifted BMat n-module (S n ⊗[ℚ] W)[+k]
structure ShiftMod (k : ZMod n) where
  val : letI : Module ℚ W := modQWOfB n W; S n ⊗[ℚ] W

noncomputable instance instAddCommGroupShiftMod (k : ZMod n) : AddCommGroup (ShiftMod n W k) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc a b c := congrArg ShiftMod.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg ShiftMod.mk (zero_add a.val)
  add_zero a := congrArg ShiftMod.mk (add_zero a.val)
  nsmul_zero a := congrArg ShiftMod.mk (zero_smul ℕ a.val)
  nsmul_succ m a := congrArg ShiftMod.mk (succ_nsmul a.val m)
  zsmul_zero' a := congrArg ShiftMod.mk (zero_smul ℤ a.val)
  zsmul_succ' m a := congrArg ShiftMod.mk (SubNegMonoid.zsmul_succ' m a.val)
  zsmul_neg' m a := congrArg ShiftMod.mk (SubNegMonoid.zsmul_neg' m a.val)
  neg_add_cancel a := congrArg ShiftMod.mk (neg_add_cancel a.val)
  add_comm a b := congrArg ShiftMod.mk (add_comm a.val b.val)

noncomputable def smulShiftMap (k : ZMod n) (M : BMat n) :
    letI : Module ℚ W := modQWOfB n W
    S n ⊗[ℚ] W →ₗ[ℚ] S n ⊗[ℚ] W :=
  letI : Module ℚ W := modQWOfB n W
  TensorProduct.lift
    { toFun := fun s =>
        { toFun := fun w =>
            ∑ c : ZMod n, ∑ d : ZMod n, ∑ b' : ZMod n,
              (M.mat b' (c + d + k) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w)
          map_add' := fun w₁ w₂ => by
            simp only [smul_add, tmul_add, Finset.sum_add_distrib]
          map_smul' := fun q w => by
            simp only [RingHom.id_apply, q_smul_comm_BMat, tmul_smul, Finset.smul_sum] }
      map_add' := fun s₁ s₂ => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, mul_add,
          add_tmul, Finset.sum_add_distrib]
      map_smul' := fun q s => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun b' _ => ?_
        have hp : projS n d (q • s) = q • projS n d s := by
          have h1 : q • s = (algebraMap ℚ (R n) q) • s := by
            rw [Algebra.smul_def, Algebra.smul_def]
            congr 1
            change algebraMap T (S n) (C q) =
              RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q))
            rw [RToS_algMap]; rfl
          rw [h1, map_smul]
          have h2 : (algebraMap ℚ (R n) q) • projS n d s = q • projS n d s := by
            rw [Algebra.smul_def, Algebra.smul_def]
            congr 1
            change RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q)) =
              algebraMap T (S n) (C q)
            rw [RToS_algMap]; rfl
          exact h2
        rw [hp, mul_smul_comm, ← TensorProduct.smul_tmul'] }

lemma smulShiftMap_tmul (k : ZMod n) (M : BMat n) (s : S n) (w : W) :
    let : Module ℚ W := modQWOfB n W
    smulShiftMap n W k M (s ⊗ₜ[ℚ] w) =
      ∑ c : ZMod n, ∑ d : ZMod n, ∑ b' : ZMod n,
        (M.mat b' (c + d + k) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w) := rfl

lemma smulShiftMap_one (k : ZMod n) :
    let : Module ℚ W := modQWOfB n W
    smulShiftMap n W k 1 = LinearMap.id := by
  let : Module ℚ W := modQWOfB n W
  apply TensorProduct.ext'; intro s w
  rw [smulShiftMap_tmul, LinearMap.id_apply]
  have hinner : ∀ c d : ZMod n,
      (∑ b' : ZMod n, ((1 : BMat n).mat b' (c + d + k) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w)) =
        projS n d s ⊗ₜ[ℚ] (eDiag n c • w) := by
    intro c d
    rw [Finset.sum_eq_single (c + d + k)]
    · change ((if c + d + k = c + d + k then (1 : S n) else 0) * projS n d s) ⊗ₜ[ℚ] _ = _
      simp
    · intro b' _ hb'
      change ((if b' = c + d + k then (1 : S n) else 0) * projS n d s) ⊗ₜ[ℚ] _ = 0
      rw [if_neg hb', zero_mul, zero_tmul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [hinner, ← TensorProduct.sum_tmul, sum_projS, ← TensorProduct.tmul_sum,
    ← Finset.sum_smul, sum_eDiag, one_smul]

lemma smulShiftMap_mul (k : ZMod n) (M₁ M₂ : BMat n) :
    let : Module ℚ W := modQWOfB n W
    smulShiftMap n W k (M₁ * M₂) = (smulShiftMap n W k M₁).comp (smulShiftMap n W k M₂) := by
  let : Module ℚ W := modQWOfB n W
  apply TensorProduct.ext'; intro s w
  rw [LinearMap.comp_apply, smulShiftMap_tmul, smulShiftMap_tmul, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_sum]
  have hstep : ∀ b' : ZMod n,
      smulShiftMap n W k M₁ ((M₂.mat b' (c + d + k) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w)) =
        ∑ b'' : ZMod n,
          (M₁.mat b'' b' * (M₂.mat b' (c + d + k) * projS n d s)) ⊗ₜ[ℚ] (eDiag n c • w) := by
    intro b'
    rw [smulShiftMap_tmul, Finset.sum_eq_single c]
    · have hmem : M₂.mat b' (c + d + k) * projS n d s ∈ Sa n (b' - c - k) := by
        have hm := mul_mem_Sa n (M₂.mem b' (c + d + k)) (⟨s, rfl⟩ : projS n d s ∈ Sa n d)
        rwa [show b' - (c + d + k) + d = b' - c - k by ring] at hm
      rw [Finset.sum_eq_single (b' - c - k)]
      · refine Finset.sum_congr rfl fun b'' _ => ?_
        rw [show c + (b' - c - k) + k = b' by ring, projS_eq_ite_of_mem_Sa hmem, if_pos rfl,
          ← mul_smul, eDiag_mul_eDiag, if_pos rfl]
      · intro d' _ hd'
        refine Finset.sum_eq_zero fun b'' _ => ?_
        rw [projS_eq_ite_of_mem_Sa hmem, if_neg hd', mul_zero, zero_tmul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun d' _ => Finset.sum_eq_zero fun b'' _ => ?_
      rw [← mul_smul, eDiag_mul_eDiag, if_neg hc', zero_smul, tmul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b'' _ => ?_
  rw [← TensorProduct.sum_tmul]
  congr 1
  change (∑ b' : ZMod n, M₁.mat b'' b' * M₂.mat b' (c + d + k)) * projS n d s =
    ∑ b' : ZMod n, M₁.mat b'' b' * (M₂.mat b' (c + d + k) * projS n d s)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b' _ => by ring

noncomputable instance instModuleBMatShiftMod (k : ZMod n) :
    Module (BMat n) (ShiftMod n W k) where
  smul M x := ⟨smulShiftMap n W k M x.val⟩
  one_smul x := congrArg ShiftMod.mk (LinearMap.congr_fun (smulShiftMap_one n W k) x.val)
  mul_smul M₁ M₂ x :=
    congrArg ShiftMod.mk (LinearMap.congr_fun (smulShiftMap_mul n W k M₁ M₂) x.val)
  smul_zero M := congrArg ShiftMod.mk (map_zero _)
  smul_add M x y := congrArg ShiftMod.mk (map_add _ x.val y.val)
  add_smul M₁ M₂ x := congrArg ShiftMod.mk (by
    let : Module ℚ W := modQWOfB n W
    change smulShiftMap n W k (M₁ + M₂) x.val =
      smulShiftMap n W k M₁ x.val + smulShiftMap n W k M₂ x.val
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul s w =>
      simp only [smulShiftMap_tmul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun b' _ => ?_
      change ((M₁.mat b' (c + d + k) + M₂.mat b' (c + d + k)) * projS n d s) ⊗ₜ[ℚ] _ = _
      rw [add_mul, add_tmul]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel)
  zero_smul x := congrArg ShiftMod.mk (by
    let : Module ℚ W := modQWOfB n W
    change smulShiftMap n W k 0 x.val = 0
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul s w =>
      rw [smulShiftMap_tmul]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ =>
        Finset.sum_eq_zero fun b' _ => ?_
      change ((0 : S n) * projS n d s) ⊗ₜ[ℚ] _ = 0
      rw [zero_mul, zero_tmul]
    | add a b ha hb => rw [map_add, ha, hb, add_zero])

-- BMat-linear Koszul differentials on ShiftMod n W k!
noncomputable def DOpB (k k' : ZMod n) (hk : k' = k + 1) (i : Fin 3) :
    ShiftMod n W k' →ₗ[BMat n] ShiftMod n W k where
  toFun x :=
    letI : Module (S n) W := modSWOfB n W
    letI : Module ℚ W := modQWOfB n W
    letI : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
    ⟨DOpS n W i x.val⟩
  map_add' x y :=
    letI : Module (S n) W := modSWOfB n W
    letI : Module ℚ W := modQWOfB n W
    letI : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
    congrArg ShiftMod.mk (map_add (DOpS n W i) x.val y.val)
  map_smul' M x := by
    let : Module (S n) W := modSWOfB n W
    let : Module ℚ W := modQWOfB n W
    let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
    apply congrArg ShiftMod.mk
    change DOpS n W i (smulShiftMap n W k' M x.val) = smulShiftMap n W k M (DOpS n W i x.val)
    subst hk
    have hxi : algebraMap T (S n) (X i : T) ∈ Sa n (1 : ZMod n) := by
      have := X_pow_mem_Sa n i 1
      simpa using this
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul s w =>
      rw [smulShiftMap_tmul, DOpS_tmul, map_sub, smulShiftMap_tmul, smulShiftMap_tmul]
      have h1 : ∀ c : ZMod n, DOpS n W i (∑ d : ZMod n, ∑ b' : ZMod n,
            (M.mat b' (c + d + (k + 1)) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w)) =
          (∑ d : ZMod n, ∑ b' : ZMod n,
            (algebraMap T (S n) (X i : T) * (M.mat b' (c + d + (k + 1)) * projS n d s)) ⊗ₜ[ℚ]
              (eDiag n c • w)) -
          (∑ d : ZMod n, ∑ b' : ZMod n,
            (M.mat b' (c + d + (k + 1)) * projS n d s) ⊗ₜ[ℚ]
              (ιS n (algebraMap T (S n) (X i : T)) • (eDiag n c • w))) := fun c => by
        rw [map_sum]
        have h2 : ∀ d : ZMod n, DOpS n W i (∑ b' : ZMod n,
              (M.mat b' (c + d + (k + 1)) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w)) =
            (∑ b' : ZMod n,
              (algebraMap T (S n) (X i : T) * (M.mat b' (c + d + (k + 1)) * projS n d s)) ⊗ₜ[ℚ]
                (eDiag n c • w)) -
            (∑ b' : ZMod n,
              (M.mat b' (c + d + (k + 1)) * projS n d s) ⊗ₜ[ℚ]
                (ιS n (algebraMap T (S n) (X i : T)) • (eDiag n c • w))) := fun d => by
          rw [map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b' _ => DOpS_tmul n W i _ _
        simp_rw [h2]
        exact Finset.sum_sub_distrib _ _
      rw [map_sum]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib]
      have hL : (∑ c : ZMod n, ∑ d : ZMod n, ∑ b' : ZMod n,
            (algebraMap T (S n) (X i : T) * (M.mat b' (c + d + (k + 1)) * projS n d s)) ⊗ₜ[ℚ]
              (eDiag n c • w)) =
          ∑ c : ZMod n, ∑ d' : ZMod n, ∑ b' : ZMod n,
            (M.mat b' (c + d' + k) * projS n d' (algebraMap T (S n) (X i : T) * s)) ⊗ₜ[ℚ]
              (eDiag n c • w) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hproj_mul : ∀ d' : ZMod n,
            projS n d' (algebraMap T (S n) (X i : T) * s) =
              algebraMap T (S n) (X i : T) * projS n (d' - 1) s := fun d' => by
          rw [projS_mul, Finset.sum_eq_single (1 : ZMod n)]
          · rw [(mem_Sa_iff n 1 _).mp hxi]
          · intro e _ he
            have h1 := (mem_Sa_iff n 1 _).mp hxi
            rw [← h1, projS_projS, if_neg he, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        refine (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b' _ => ?_).trans
          (Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
            (fun d' => ∑ b' : ZMod n,
              (M.mat b' (c + d' + k) *
                projS n d' (algebraMap T (S n) (X i : T) * s)) ⊗ₜ[ℚ] (eDiag n c • w)))
        change (algebraMap T (S n) (X i : T) * (M.mat b' (c + d + (k + 1)) * projS n d s)) ⊗ₜ[ℚ]
            (eDiag n c • w) =
          (M.mat b' (c + (d + 1) + k) *
            projS n (d + 1) (algebraMap T (S n) (X i : T) * s)) ⊗ₜ[ℚ] (eDiag n c • w)
        rw [hproj_mul, add_sub_cancel_right]
        apply congrArg (· ⊗ₜ[ℚ] (eDiag n c • w))
        rw [show c + (d + 1) + k = c + d + (k + 1) by ring]
        ring
      have hR : (∑ c : ZMod n, ∑ d : ZMod n, ∑ b' : ZMod n,
            (M.mat b' (c + d + (k + 1)) * projS n d s) ⊗ₜ[ℚ]
              (ιS n (algebraMap T (S n) (X i : T)) • (eDiag n c • w))) =
          ∑ c' : ZMod n, ∑ d : ZMod n, ∑ b' : ZMod n,
            (M.mat b' (c' + d + k) * projS n d s) ⊗ₜ[ℚ]
              (eDiag n c' • (ιS n (algebraMap T (S n) (X i : T)) • w)) := by
        refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun b' _ => ?_).trans
          (Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
            (fun c' => ∑ d : ZMod n, ∑ b' : ZMod n,
              (M.mat b' (c' + d + k) * projS n d s) ⊗ₜ[ℚ]
                (eDiag n c' • (ιS n (algebraMap T (S n) (X i : T)) • w))))
        change (M.mat b' (c + d + (k + 1)) * projS n d s) ⊗ₜ[ℚ]
            (ιS n (algebraMap T (S n) (X i : T)) • (eDiag n c • w)) =
          (M.mat b' (c + 1 + d + k) * projS n d s) ⊗ₜ[ℚ]
            (eDiag n (c + 1) • (ιS n (algebraMap T (S n) (X i : T)) • w))
        rw [show c + 1 + d + k = c + d + (k + 1) by ring, ← mul_smul, ← mul_smul,
          ιS_mul_eDiag n hxi c]
      rw [hL, hR]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

noncomputable def d3B : ShiftMod n W 3 →ₗ[BMat n] (Fin 3 → ShiftMod n W 2) :=
  LinearMap.pi fun j =>
    match j with
    | 0 => DOpB n W 2 3 (by ring) 2
    | 1 => -DOpB n W 2 3 (by ring) 1
    | 2 => DOpB n W 2 3 (by ring) 0

noncomputable def d2B : (Fin 3 → ShiftMod n W 2) →ₗ[BMat n] (Fin 3 → ShiftMod n W 1) :=
  LinearMap.pi fun j =>
    match j with
    | 0 => (DOpB n W 1 2 (by ring) 1).comp
          (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 2) 0) +
        (DOpB n W 1 2 (by ring) 2).comp
          (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 2) 1)
    | 1 => -(DOpB n W 1 2 (by ring) 0).comp
          (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 2) 0) +
        (DOpB n W 1 2 (by ring) 2).comp
          (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 2) 2)
    | 2 => -(DOpB n W 1 2 (by ring) 0).comp
          (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 2) 1) -
        (DOpB n W 1 2 (by ring) 1).comp
          (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 2) 2)

noncomputable def d1B : (Fin 3 → ShiftMod n W 1) →ₗ[BMat n] ShiftMod n W 0 :=
  (DOpB n W 0 1 (by ring) 0).comp
      (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 1) 0) +
    (DOpB n W 0 1 (by ring) 1).comp
      (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 1) 1) +
    (DOpB n W 0 1 (by ring) 2).comp
      (LinearMap.proj (R := BMat n) (φ := fun _ : Fin 3 => ShiftMod n W 1) 2)

noncomputable def muB : ShiftMod n W 0 →ₗ[BMat n] W where
  toFun x :=
    letI : Module (S n) W := modSWOfB n W
    letI : Module ℚ W := modQWOfB n W
    letI : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
    muS n W x.val
  map_add' x y :=
    letI : Module (S n) W := modSWOfB n W
    letI : Module ℚ W := modQWOfB n W
    letI : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
    map_add (muS n W) x.val y.val
  map_smul' M x := by
    let : Module (S n) W := modSWOfB n W
    let : Module ℚ W := modQWOfB n W
    let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
    change muS n W (smulShiftMap n W 0 M x.val) = M • muS n W x.val
    induction x.val using TensorProduct.induction_on with
    | zero => simp
    | tmul s w =>
      rw [smulShiftMap_tmul, map_sum, muS_tmul]
      have hterm : ∀ c d : ZMod n,
          (∑ b' : ZMod n, muS n W ((M.mat b' (c + d + 0) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w))) =
            M • (ιS n (projS n d s) • (eDiag n c • w)) := by
        intro c d
        have h1 : ∀ b' : ZMod n,
            muS n W ((M.mat b' (c + d + 0) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w)) =
              (eDiag n b' * M * eDiag n (c + d)) • (ιS n (projS n d s) • (eDiag n c • w)) := by
          intro b'
          rw [add_zero, muS_tmul]
          change (ιS n (M.mat b' (c + d) * projS n d s)) • (eDiag n c • w) = _
          rw [map_mul, mul_smul, ← mul_smul (ιS n (projS n d s)) (eDiag n c),
            ιS_mul_eDiag n (⟨s, rfl⟩ : projS n d s ∈ Sa n d) c,
            mul_smul, ← mul_smul (ιS n (M.mat b' (c + d))), ιS_entry_mul_eDiag]
          rw [← mul_smul (eDiag n b' * M * eDiag n (c + d)) (eDiag n (c + d)),
            mul_assoc (eDiag n b' * M), eDiag_mul_eDiag, if_pos rfl]
        simp only [h1, ← Finset.sum_smul, ← Finset.sum_mul, sum_eDiag, one_mul]
        rw [← mul_smul, mul_assoc, ← ιS_mul_eDiag n (⟨s, rfl⟩ : projS n d s ∈ Sa n d) c,
          ← mul_assoc, mul_smul, mul_smul, ← mul_smul (eDiag n c), eDiag_mul_eDiag, if_pos rfl]
      simp_rw [map_sum, hterm, ← Finset.smul_sum, ← Finset.sum_smul, ← map_sum, sum_projS]
      rw [← Finset.smul_sum, ← Finset.sum_smul, sum_eDiag, one_smul]
      rfl
    | add a b ha hb => rw [map_add, map_add, map_add, smul_add, ha, hb]

lemma ShiftMod.ext {k : ZMod n} {x y : ShiftMod n W k} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg ShiftMod.mk h

lemma d3B_val (x : ShiftMod n W 3) (j : Fin 3) :
    let : Module (S n) W := modSWOfB n W
    let : Module ℚ W := modQWOfB n W
    let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
    (d3B n W x j).val = d3S n W x.val j := by
  let : Module (S n) W := modSWOfB n W
  let : Module ℚ W := modQWOfB n W
  let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
  fin_cases j <;> rfl

lemma d2B_val (g : Fin 3 → ShiftMod n W 2) (j : Fin 3) :
    let : Module (S n) W := modSWOfB n W
    let : Module ℚ W := modQWOfB n W
    let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
    (d2B n W g j).val = d2S n W (fun i => (g i).val) j := by
  let : Module (S n) W := modSWOfB n W
  let : Module ℚ W := modQWOfB n W
  let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
  fin_cases j
  · rfl
  · rfl
  · change -(DOpS n W 0 (g 1).val) + -(DOpS n W 1 (g 2).val) =
      -(DOpS n W 0 (g 1).val) - DOpS n W 1 (g 2).val
    exact (sub_eq_add_neg _ _).symm

lemma d3B_injective : Function.Injective (d3B n W) := by
  let : Module (S n) W := modSWOfB n W
  let : Module ℚ W := modQWOfB n W
  let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
  intro x y hxy
  apply ShiftMod.ext
  apply d3S_injective n W
  funext j
  rw [← d3B_val, ← d3B_val, hxy]

lemma exact_d3B_d2B : Function.Exact (d3B n W) (d2B n W) := by
  let : Module (S n) W := modSWOfB n W
  let : Module ℚ W := modQWOfB n W
  let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
  intro g
  constructor
  · intro hg
    have hgS : d2S n W (fun j => (g j).val) = 0 := by
      funext j
      rw [← d2B_val, hg]
      rfl
    obtain ⟨z, hz⟩ := (exact_d3S_d2S n W _).mp hgS
    refine ⟨⟨z⟩, ?_⟩
    funext j
    apply ShiftMod.ext
    rw [d3B_val]
    exact congr_fun hz j
  · rintro ⟨x, rfl⟩
    have h0 := (exact_d3S_d2S n W _).mpr ⟨x.val, rfl⟩
    funext j
    apply ShiftMod.ext
    rw [d2B_val, show (fun i => (d3B n W x i).val) = d3S n W x.val from
      funext fun i => d3B_val n W x i]
    exact congr_fun h0 j

lemma exact_d2B_d1B : Function.Exact (d2B n W) (d1B n W) := by
  let : Module (S n) W := modSWOfB n W
  let : Module ℚ W := modQWOfB n W
  let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
  intro h
  constructor
  · intro hh
    have hhS : d1S n W (fun j => (h j).val) = 0 := congrArg ShiftMod.val hh
    obtain ⟨g, hg⟩ := (exact_d2S_d1S n W _).mp hhS
    refine ⟨fun j => ⟨g j⟩, ?_⟩
    funext j
    apply ShiftMod.ext
    rw [d2B_val]
    exact congr_fun hg j
  · rintro ⟨g, rfl⟩
    have h0 := (exact_d2S_d1S n W _).mpr ⟨fun j => (g j).val, rfl⟩
    exact congrArg ShiftMod.mk h0

lemma exact_d1B_muB : Function.Exact (d1B n W) (muB n W) := by
  let : Module (S n) W := modSWOfB n W
  let : Module ℚ W := modQWOfB n W
  let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
  intro x
  constructor
  · intro hx
    obtain ⟨h, hh⟩ := (exact_d1S_muS n W x.val).mp hx
    refine ⟨fun j => ⟨h j⟩, congrArg ShiftMod.mk hh⟩
  · rintro ⟨h, rfl⟩
    exact (exact_d1S_muS n W _).mpr ⟨fun j => (h j).val, rfl⟩

lemma muB_surjective : Function.Surjective (muB n W) := by
  let : Module (S n) W := modSWOfB n W
  let : Module ℚ W := modQWOfB n W
  let : IsScalarTower ℚ (S n) W := isScalarTower_QSWOfB n W
  intro w
  obtain ⟨z, hz⟩ := muS_surjective n W w
  exact ⟨⟨z⟩, hz⟩

end ShiftModule

-- Column modules PB n a (over BMat n) and EP n a (over AMat n)
structure PB (n : ℕ) [NeZero n] (a : ZMod n) where
  col : ZMod n → S n
  mem : ∀ b : ZMod n, col b ∈ Sa n (b - a)

lemma PB.ext {n : ℕ} [NeZero n] {a : ZMod n} {x y : PB n a} (h : x.col = y.col) : x = y := by
  cases x; cases y; cases h; rfl

noncomputable instance instAddCommGroupPB (n : ℕ) [NeZero n] (a : ZMod n) :
    AddCommGroup (PB n a) where
  add x y := ⟨fun b => x.col b + y.col b, fun b => Submodule.add_mem _ (x.mem b) (y.mem b)⟩
  zero := ⟨fun _ => 0, fun _ => Submodule.zero_mem _⟩
  neg x := ⟨fun b => -x.col b, fun b => Submodule.neg_mem _ (x.mem b)⟩
  nsmul m x := ⟨fun b => m • x.col b, fun b => nsmul_mem (x.mem b) m⟩
  zsmul m x := ⟨fun b => m • x.col b, fun b => zsmul_mem (x.mem b) m⟩
  add_assoc x y z := PB.ext (funext fun b => add_assoc _ _ _)
  zero_add x := PB.ext (funext fun b => zero_add _)
  add_zero x := PB.ext (funext fun b => add_zero _)
  nsmul_zero x := PB.ext (funext fun b => zero_smul ℕ _)
  nsmul_succ m x := PB.ext (funext fun b => succ_nsmul _ m)
  zsmul_zero' x := PB.ext (funext fun b => zero_smul ℤ _)
  zsmul_succ' m x := PB.ext (funext fun b => SubNegMonoid.zsmul_succ' m _)
  zsmul_neg' m x := PB.ext (funext fun b => SubNegMonoid.zsmul_neg' m _)
  neg_add_cancel x := PB.ext (funext fun b => neg_add_cancel _)
  add_comm x y := PB.ext (funext fun b => add_comm _ _)

noncomputable instance instModuleBMatPB (n : ℕ) [NeZero n] (a : ZMod n) :
    Module (BMat n) (PB n a) where
  smul M x := ⟨fun b => ∑ c : ZMod n, M.mat b c * x.col c, fun b =>
    Submodule.sum_mem _ fun c _ => by
      have hm := mul_mem_Sa n (M.mem b c) (x.mem c)
      rwa [show b - c + (c - a) = b - a by ring] at hm⟩
  one_smul x := PB.ext (funext fun b => by
    change (∑ c : ZMod n, (if b = c then (1 : S n) else 0) * x.col c) = x.col b
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim)
  mul_smul M₁ M₂ x := PB.ext (funext fun b => by
    change (∑ c : ZMod n, (∑ d : ZMod n, M₁.mat b d * M₂.mat d c) * x.col c) =
      ∑ d : ZMod n, M₁.mat b d * (∑ c : ZMod n, M₂.mat d c * x.col c)
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm)
  smul_zero M := PB.ext (funext fun b => by change ∑ c : ZMod n, M.mat b c * 0 = 0; simp)
  smul_add M x y := PB.ext (funext fun b => by
    change ∑ c : ZMod n, M.mat b c * (x.col c + y.col c) =
      (∑ c : ZMod n, M.mat b c * x.col c) + ∑ c : ZMod n, M.mat b c * y.col c
    simp only [mul_add, Finset.sum_add_distrib])
  add_smul M₁ M₂ x := PB.ext (funext fun b => by
    change ∑ c : ZMod n, (M₁.mat b c + M₂.mat b c) * x.col c =
      (∑ c : ZMod n, M₁.mat b c * x.col c) + ∑ c : ZMod n, M₂.mat b c * x.col c
    simp only [add_mul, Finset.sum_add_distrib])
  zero_smul x := PB.ext (funext fun b => by change ∑ c : ZMod n, (0 : S n) * x.col c = 0; simp)

noncomputable instance instModuleQPB (n : ℕ) [NeZero n] (a : ZMod n) : Module ℚ (PB n a) :=
  modQWOfB n (PB n a)

lemma q_smul_PB_col (n : ℕ) [NeZero n] (a : ZMod n) (q : ℚ) (x : PB n a) (b : ZMod n) :
    (q • x).col b = algebraMap ℚ (S n) q * x.col b := by
  change (∑ c : ZMod n, projS n (b - c) (algebraMap ℚ (S n) q) * x.col c) = _
  have h1 : algebraMap ℚ (S n) q ∈ Sa n 0 := by
    have : algebraMap ℚ (S n) q = algebraMap (R n) (S n) (algebraMap ℚ (R n) q) := by
      change algebraMap T (S n) (C q) = RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q))
      rw [RToS_algMap]; rfl
    rw [this]; exact algMap_mem_Sa_zero n _
  have h0 : projS n 0 (algebraMap ℚ (S n) q) = algebraMap ℚ (S n) q := (mem_Sa_iff n 0 _).mp h1
  rw [Finset.sum_eq_single b]
  · rw [sub_self, h0]
  · intro c _ hcb
    rw [← h0, projS_projS, if_neg (sub_ne_zero.mpr (Ne.symm hcb)), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

-- Column modules EP n a over AMat n
structure EP (n : ℕ) [NeZero n] (a : ZMod n) where
  col : Idx n → S n
  mem : ∀ b : Idx n, col b ∈ Sa n (b.1 - a)

lemma EP.ext {n : ℕ} [NeZero n] {a : ZMod n} {x y : EP n a} (h : x.col = y.col) : x = y := by
  cases x; cases y; cases h; rfl

noncomputable instance instAddCommGroupEP (n : ℕ) [NeZero n] (a : ZMod n) :
    AddCommGroup (EP n a) where
  add x y := ⟨fun b => x.col b + y.col b, fun b => Submodule.add_mem _ (x.mem b) (y.mem b)⟩
  zero := ⟨fun _ => 0, fun _ => Submodule.zero_mem _⟩
  neg x := ⟨fun b => -x.col b, fun b => Submodule.neg_mem _ (x.mem b)⟩
  nsmul m x := ⟨fun b => m • x.col b, fun b => nsmul_mem (x.mem b) m⟩
  zsmul m x := ⟨fun b => m • x.col b, fun b => zsmul_mem (x.mem b) m⟩
  add_assoc x y z := EP.ext (funext fun b => add_assoc _ _ _)
  zero_add x := EP.ext (funext fun b => zero_add _)
  add_zero x := EP.ext (funext fun b => add_zero _)
  nsmul_zero x := EP.ext (funext fun b => zero_smul ℕ _)
  nsmul_succ m x := EP.ext (funext fun b => succ_nsmul _ m)
  zsmul_zero' x := EP.ext (funext fun b => zero_smul ℤ _)
  zsmul_succ' m x := EP.ext (funext fun b => SubNegMonoid.zsmul_succ' m _)
  zsmul_neg' m x := EP.ext (funext fun b => SubNegMonoid.zsmul_neg' m _)
  neg_add_cancel x := EP.ext (funext fun b => neg_add_cancel _)
  add_comm x y := EP.ext (funext fun b => add_comm _ _)

lemma EP.col_sum {n : ℕ} [NeZero n] {a : ZMod n} {ι : Type*} (s : Finset ι) (f : ι → EP n a)
    (b : Idx n) : (∑ i ∈ s, f i).col b = ∑ i ∈ s, (f i).col b := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc]
    exact congrArg (_ + ·) ih

noncomputable instance instModuleAMatEP (n : ℕ) [NeZero n] (a : ZMod n) :
    Module (AMat n) (EP n a) where
  smul X x := ⟨fun b => ∑ c : Idx n, X.mat b c * x.col c, fun b =>
    Submodule.sum_mem _ fun c _ => by
      have hm := mul_mem_Sa n (X.mem b c) (x.mem c)
      rwa [show b.1 - c.1 + (c.1 - a) = b.1 - a by ring] at hm⟩
  one_smul x := EP.ext (funext fun b => by
    change (∑ c : Idx n, (if b = c then (1 : S n) else 0) * x.col c) = x.col b
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim)
  mul_smul X Y x := EP.ext (funext fun b => by
    change (∑ c : Idx n, (∑ d : Idx n, X.mat b d * Y.mat d c) * x.col c) =
      ∑ d : Idx n, X.mat b d * (∑ c : Idx n, Y.mat d c * x.col c)
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm)
  smul_zero X := EP.ext (funext fun b => by change ∑ c : Idx n, X.mat b c * 0 = 0; simp)
  smul_add X x y := EP.ext (funext fun b => by
    change ∑ c : Idx n, X.mat b c * (x.col c + y.col c) =
      (∑ c : Idx n, X.mat b c * x.col c) + ∑ c : Idx n, X.mat b c * y.col c
    simp only [mul_add, Finset.sum_add_distrib])
  add_smul X Y x := EP.ext (funext fun b => by
    change ∑ c : Idx n, (X.mat b c + Y.mat b c) * x.col c =
      (∑ c : Idx n, X.mat b c * x.col c) + ∑ c : Idx n, Y.mat b c * x.col c
    simp only [add_mul, Finset.sum_add_distrib])
  zero_smul x := EP.ext (funext fun b => by change ∑ c : Idx n, (0 : S n) * x.col c = 0; simp)

noncomputable instance instModuleQEP (n : ℕ) [NeZero n] (a : ZMod n) : Module ℚ (EP n a) :=
  Module.compHom (EP n a) ((algebraMap (R n) (AMat n)).comp (algebraMap ℚ (R n)))

lemma q_smul_EP_col (n : ℕ) [NeZero n] (a : ZMod n) (q : ℚ) (x : EP n a) (b : Idx n) :
    (q • x).col b = algebraMap ℚ (S n) q * x.col b := by
  change (∑ c : Idx n,
      (if b = c then algebraMap (R n) (S n) (algebraMap ℚ (R n) q) else 0) * x.col c) = _
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl]
    congr 1
    change RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q)) = algebraMap T (S n) (C q)
    rw [RToS_algMap]; rfl
  · intro c _ hcb
    rw [if_neg (Ne.symm hcb), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

-- Exact functor eSubI : BMat-Mod → AMat-Mod
structure eSubI (n : ℕ) [NeZero n] (U : Type*) [AddCommGroup U] [Module (BMat n) U] where
  val : U
  fix : eI n • val = val

lemma eSubI.ext {n : ℕ} [NeZero n] {U : Type*} [AddCommGroup U] [Module (BMat n) U]
    {x y : eSubI n U} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance instAddCommGroupESubI (n : ℕ) [NeZero n] (U : Type*) [AddCommGroup U] [Module (BMat n) U] :
    AddCommGroup (eSubI n U) where
  add x y := ⟨x.val + y.val, by rw [smul_add, x.fix, y.fix]⟩
  zero := ⟨0, smul_zero _⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.fix]⟩
  nsmul m x := ⟨m • x.val, by rw [smul_comm, x.fix]⟩
  zsmul m x := ⟨m • x.val, by rw [smul_comm, x.fix]⟩
  add_assoc a b c := eSubI.ext (add_assoc a.val b.val c.val)
  zero_add a := eSubI.ext (zero_add a.val)
  add_zero a := eSubI.ext (add_zero a.val)
  nsmul_zero a := eSubI.ext (zero_smul ℕ a.val)
  nsmul_succ m a := eSubI.ext (succ_nsmul a.val m)
  zsmul_zero' a := eSubI.ext (zero_smul ℤ a.val)
  zsmul_succ' m a := eSubI.ext (SubNegMonoid.zsmul_succ' m a.val)
  zsmul_neg' m a := eSubI.ext (SubNegMonoid.zsmul_neg' m a.val)
  neg_add_cancel a := eSubI.ext (neg_add_cancel a.val)
  add_comm a b := eSubI.ext (add_comm a.val b.val)

noncomputable instance instModuleAMatESubI (n : ℕ) [NeZero n] (U : Type*)
    [AddCommGroup U] [Module (BMat n) U] : Module (AMat n) (eSubI n U) where
  smul X u := ⟨ιA n X • u.val, by rw [← mul_smul, eI_mul_ιA]⟩
  one_smul u := eSubI.ext (by change ιA n 1 • u.val = u.val; rw [ιA_one, u.fix])
  mul_smul X Y u := eSubI.ext (by
    change ιA n (X * Y) • u.val = ιA n X • (ιA n Y • u.val)
    rw [map_mul, mul_smul])
  smul_zero X := eSubI.ext (smul_zero _)
  smul_add X u v := eSubI.ext (smul_add _ u.val v.val)
  add_smul X Y u := eSubI.ext (by
    change ιA n (X + Y) • u.val = ιA n X • u.val + ιA n Y • u.val
    rw [map_add, add_smul])
  zero_smul u := eSubI.ext (by change ιA n 0 • u.val = 0; rw [map_zero, zero_smul])

noncomputable def eMap {n : ℕ} [NeZero n] {U V : Type*}
    [AddCommGroup U] [Module (BMat n) U] [AddCommGroup V] [Module (BMat n) V]
    (f : U →ₗ[BMat n] V) : eSubI n U →ₗ[AMat n] eSubI n V where
  toFun u := ⟨f u.val, by rw [← map_smul, u.fix]⟩
  map_add' u v := eSubI.ext (map_add f u.val v.val)
  map_smul' X u := eSubI.ext (map_smul f (ιA n X) u.val)

lemma eMap_injective {n : ℕ} [NeZero n] {U V : Type*}
    [AddCommGroup U] [Module (BMat n) U] [AddCommGroup V] [Module (BMat n) V]
    {f : U →ₗ[BMat n] V} (hf : Function.Injective f) : Function.Injective (eMap f) :=
  fun _ _ h => eSubI.ext (hf (congrArg eSubI.val h))

lemma eMap_surjective {n : ℕ} [NeZero n] {U V : Type*}
    [AddCommGroup U] [Module (BMat n) U] [AddCommGroup V] [Module (BMat n) V]
    {f : U →ₗ[BMat n] V} (hf : Function.Surjective f) : Function.Surjective (eMap f) := by
  intro v
  obtain ⟨u, hu⟩ := hf v.val
  refine ⟨⟨eI n • u, by rw [← mul_smul, eI_mul_eI]⟩, eSubI.ext ?_⟩
  change f (eI n • u) = v.val
  rw [map_smul, hu, v.fix]

lemma eMap_exact {n : ℕ} [NeZero n] {U V W : Type*}
    [AddCommGroup U] [Module (BMat n) U] [AddCommGroup V] [Module (BMat n) V]
    [AddCommGroup W] [Module (BMat n) W]
    {f : U →ₗ[BMat n] V} {g : V →ₗ[BMat n] W} (hfg : Function.Exact f g) :
    Function.Exact (eMap f) (eMap g) := by
  intro v
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := (hfg v.val).mp (congrArg eSubI.val hv)
    refine ⟨⟨eI n • u, by rw [← mul_smul, eI_mul_eI]⟩, eSubI.ext ?_⟩
    change f (eI n • u) = v.val
    rw [map_smul, hu, v.fix]
  · rintro ⟨u, rfl⟩
    exact eSubI.ext ((hfg (f u.val)).mpr ⟨u.val, rfl⟩)

-- Decomposing eSubI (ShiftMod n W k) into finite product of (J_c →₀ EP n (c + k))!
noncomputable def eSubI_pi_equiv (n : ℕ) [NeZero n] {ι : Type*} (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module (BMat n) (U i)] :
    eSubI n (∀ i, U i) ≃ₗ[AMat n] (∀ i, eSubI n (U i)) where
  toFun u i := ⟨u.val i, congr_fun u.fix i⟩
  invFun f := ⟨fun i => (f i).val, funext fun i => (f i).fix⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def eSubI_PB_equiv (n : ℕ) [NeZero n] (a : ZMod n) :
    eSubI n (PB n a) ≃ₗ[AMat n] EP n a where
  toFun u := ⟨fun b => u.val.col b.1, fun b => u.val.mem b.1⟩
  invFun x :=
    ⟨⟨fun b => if hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0) then x.col ⟨b, hb⟩ else 0,
      fun b => by
        by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
        · rw [dif_pos hb]; exact x.mem ⟨b, hb⟩
        · rw [dif_neg hb]; exact Submodule.zero_mem _⟩,
     PB.ext (funext fun b => by
       change (∑ c : ZMod n, (eI n).mat b c *
         (if hc : _ then x.col ⟨c, hc⟩ else 0)) = if hb : _ then x.col ⟨b, hb⟩ else 0
       rw [Finset.sum_eq_single b]
       · rw [eI_apply]
         by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
         · have hcond : b = b ∧ ¬ (3 ∣ b.val ∧ b.val ≠ 0) := ⟨rfl, hb⟩
           rw [if_pos hcond, one_mul, dif_pos hb]
         · rw [if_neg (fun h : b = b ∧ ¬ (3 ∣ b.val ∧ b.val ≠ 0) => hb h.2), zero_mul, dif_neg hb]
       · intro c _ hcb
         rw [eI_apply, if_neg (fun h => hcb h.1.symm), zero_mul]
       · intro h; exact (h (Finset.mem_univ _)).elim)⟩
  left_inv u := eSubI.ext (PB.ext (funext fun b => by
    dsimp only
    have hfix := congr_fun (congrArg PB.col u.fix) b
    change (∑ c : ZMod n, (eI n).mat b c * u.val.col c) = u.val.col b at hfix
    rw [Finset.sum_eq_single b] at hfix
    · rw [eI_apply] at hfix
      by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
      · rw [dif_pos hb]
      · rw [if_neg (fun h : b = b ∧ ¬ (3 ∣ b.val ∧ b.val ≠ 0) => hb h.2), zero_mul] at hfix
        rw [dif_neg hb]; exact hfix
    · intro c _ hcb; rw [eI_apply, if_neg (fun h => hcb h.1.symm), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim))
  right_inv x := EP.ext (funext fun b => by
    change (if hb : _ then x.col ⟨b.1, hb⟩ else 0) = x.col b
    rw [dif_pos b.2])
  map_add' _ _ := rfl
  map_smul' X u := EP.ext (funext fun b => by
    change (∑ c : ZMod n, (ιA n X).mat b.1 c * u.val.col c) =
      ∑ c : Idx n, X.mat b c * u.val.col c.1
    rw [sum_idx]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (if hb : _ then if hc : _ then X.mat ⟨b.1, hb⟩ ⟨c, hc⟩ else 0 else 0) * u.val.col c = _
    rw [dif_pos b.2]
    by_cases hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0)
    · rw [dif_pos hc, dif_pos hc]
    · rw [dif_neg hc, dif_neg hc, zero_mul])

-- Direct isomorphism: eSubI n (ShiftMod n W k) ≃ₗ[AMat n] (∀ c : ZMod n, J_c →₀ EP n (c + k))!
noncomputable def eSub (n : ℕ) [NeZero n] (W : Type*) [AddCommGroup W] [Module (BMat n) W]
    (c : ZMod n) :
    letI : Module ℚ W := modQWOfB n W
    Submodule ℚ W :=
  letI : Module ℚ W := modQWOfB n W
  { carrier := { w | eDiag n c • w = w }
    add_mem' := fun ha hb => by change eDiag n c • (_ + _) = _; rw [smul_add, ha, hb]
    zero_mem' := smul_zero _
    smul_mem' := fun q _ hw => by
      change eDiag n c • (q • _) = _
      rw [q_smul_comm_BMat, hw] }

lemma eDiag_smul_mem_eSub (n : ℕ) [NeZero n] (W : Type*) [AddCommGroup W] [Module (BMat n) W]
    (c : ZMod n) (w : W) : eDiag n c • w ∈ eSub n W c := by
  change eDiag n c • (eDiag n c • w) = eDiag n c • w
  rw [← mul_smul, eDiag_mul_eDiag, if_pos rfl]

lemma projS_mem_Sa (n : ℕ) [NeZero n] (a : ZMod n) (s : S n) :
    projS n a s ∈ Sa n a := ⟨s, rfl⟩

noncomputable def eSubI_ShiftMod_equiv (n : ℕ) [NeZero n] (W : Type*)
    [AddCommGroup W] [Module (BMat n) W] (k : ZMod n) :
    letI : Module ℚ W := modQWOfB n W
    eSubI n (ShiftMod n W k) ≃ₗ[AMat n]
      (∀ c : ZMod n, Module.Basis.ofVectorSpaceIndex ℚ (eSub n W c) →₀ EP n (c + k)) := by
  classical
  letI : Module ℚ W := modQWOfB n W
  let b := fun c : ZMod n => Module.Basis.ofVectorSpace ℚ (eSub n W c)
  -- Forward map on S n ⊗[ℚ] W → (∀ c, J_c →₀ EP n (c + k))
  let toFunT : S n ⊗[ℚ] W →ₗ[ℚ] (∀ c : ZMod n, _ →₀ EP n (c + k)) :=
    TensorProduct.lift
      { toFun := fun s =>
          { toFun := fun w c =>
              let wc : eSub n W c := ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩
              let col : EP n (c + k) :=
                ⟨fun p => projS n (p.1 - (c + k)) s, fun p => projS_mem_Sa n _ s⟩
              ((b c).repr wc).mapRange (fun q => q • col) (zero_smul ℚ col)
            map_add' := fun w₁ w₂ => by
              ext c j; apply EP.ext; funext p
              have hw : (⟨eDiag n c • (w₁ + w₂), eDiag_smul_mem_eSub n W c (w₁ + w₂)⟩ :
                  eSub n W c) =
                ⟨eDiag n c • w₁, eDiag_smul_mem_eSub n W c w₁⟩ +
                ⟨eDiag n c • w₂, eDiag_smul_mem_eSub n W c w₂⟩ :=
                Subtype.ext (smul_add _ w₁ w₂)
              simp only [Pi.add_apply, hw, map_add, Finsupp.mapRange_apply, Finsupp.add_apply,
                add_smul]
            map_smul' := fun q w => by
              ext c j; apply EP.ext; funext p
              have hw : (⟨eDiag n c • (q • w), eDiag_smul_mem_eSub n W c (q • w)⟩ :
                  eSub n W c) =
                q • ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩ :=
                Subtype.ext (q_smul_comm_BMat n W q _ w)
              simp only [RingHom.id_apply, Pi.smul_apply, hw, map_smul, Finsupp.mapRange_apply,
                Finsupp.smul_apply, smul_eq_mul, mul_smul] }
        map_add' := fun s₁ s₂ => by
          apply LinearMap.ext; intro w; ext c j; apply EP.ext; funext p
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
            Finsupp.mapRange_apply, Finsupp.add_apply]
          change (((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j •
              (⟨fun q => projS n (q.1 - (c + k)) (s₁ + s₂),
                fun q => projS_mem_Sa n _ (s₁ + s₂)⟩ : EP n (c + k))).col p =
            (((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j •
              (⟨fun q => projS n (q.1 - (c + k)) s₁,
                fun q => projS_mem_Sa n _ s₁⟩ : EP n (c + k))).col p +
            (((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j •
              (⟨fun q => projS n (q.1 - (c + k)) s₂,
                fun q => projS_mem_Sa n _ s₂⟩ : EP n (c + k))).col p
          rw [q_smul_EP_col, q_smul_EP_col, q_smul_EP_col]
          change algebraMap ℚ (S n) _ * projS n (p.1 - (c + k)) (s₁ + s₂) =
            algebraMap ℚ (S n) _ * projS n (p.1 - (c + k)) s₁ +
            algebraMap ℚ (S n) _ * projS n (p.1 - (c + k)) s₂
          rw [map_add, mul_add]
        map_smul' := fun q s => by
          apply LinearMap.ext; intro w; ext c j; apply EP.ext; funext p
          have hp : projS n (p.1 - (c + k)) (q • s) =
              algebraMap ℚ (S n) q * projS n (p.1 - (c + k)) s := by
            have h1 : q • s = (algebraMap ℚ (R n) q) • s := by
              rw [Algebra.smul_def, Algebra.smul_def]; congr 1
              change algebraMap T (S n) (C q) =
                RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q))
              rw [RToS_algMap]; rfl
            rw [h1, map_smul, Algebra.smul_def]
            congr 1
            change RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q)) =
              algebraMap T (S n) (C q)
            rw [RToS_algMap]; rfl
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            Pi.smul_apply, Finsupp.mapRange_apply, Finsupp.smul_apply, q_smul_EP_col, hp]
          ring }
  -- Backward map (∀ c, J_c →₀ EP n (c + k)) → eSubI n (ShiftMod n W k)
  let invFunRaw : (∀ c : ZMod n, _ →₀ EP n (c + k)) → S n ⊗[ℚ] W := fun f =>
    ∑ c : ZMod n, (f c).sum (fun j col => (∑ p : Idx n, col.col p) ⊗ₜ[ℚ] (b c j).1)
  have hinv_fix : ∀ f, smulShiftMap n W k (eI n) (invFunRaw f) = invFunRaw f := by
    intro f
    simp only [invFunRaw, map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smulShiftMap_tmul, Finset.sum_eq_single c]
    · have hmem : ((f c) j).col p ∈ Sa n (p.1 - (c + k)) := ((f c) j).mem p
      rw [Finset.sum_eq_single (p.1 - (c + k))]
      · rw [Finset.sum_eq_single p.1]
        · have hcond : p.1 = p.1 ∧ ¬ (3 ∣ p.1.val ∧ p.1.val ≠ 0) := ⟨rfl, p.2⟩
          rw [show c + (p.1 - (c + k)) + k = p.1 by ring, eI_apply, if_pos hcond,
            projS_eq_ite_of_mem_Sa hmem, if_pos rfl, one_mul, (b c j).2]
        · intro b' _ hb'
          rw [show c + (p.1 - (c + k)) + k = p.1 by ring, eI_apply,
            if_neg (fun h => hb' h.1), zero_mul, zero_tmul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro d _ hd
        refine Finset.sum_eq_zero fun b' _ => ?_
        rw [projS_eq_ite_of_mem_Sa hmem, if_neg hd, mul_zero, zero_tmul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun b' _ => ?_
      have h0 : eDiag n c' • (b c j).1 = 0 := by
        rw [← (b c j).2, ← mul_smul, eDiag_mul_eDiag, if_neg hc', zero_smul]
      rw [h0, tmul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine
    { toFun := fun u => toFunT u.val.val
      invFun := fun f => ⟨⟨invFunRaw f⟩, congrArg ShiftMod.mk (hinv_fix f)⟩
      left_inv := fun u => by
        apply eSubI.ext; apply congrArg ShiftMod.mk
        change invFunRaw (toFunT u.val.val) = u.val.val
        have hfix : smulShiftMap n W k (eI n) u.val.val = u.val.val := congrArg ShiftMod.val u.fix
        suffices hgen : ∀ z : S n ⊗[ℚ] W, invFunRaw (toFunT z) = smulShiftMap n W k (eI n) z by
          rw [hgen, hfix]
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp [invFunRaw]
        | tmul s w =>
          rw [smulShiftMap_tmul]
          have hto : toFunT (s ⊗ₜ[ℚ] w) = fun c =>
              ((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩).mapRange
                (fun q => q • (⟨fun p => projS n (p.1 - (c + k)) s,
                  fun p => projS_mem_Sa n _ s⟩ : EP n (c + k)))
                (zero_smul ℚ _) := by
            rw [TensorProduct.lift.tmul]; rfl
          rw [hto]
          simp only [invFunRaw]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finsupp.sum_mapRange_index (by
            intro j
            change (∑ _ : Idx n, (0 : S n)) ⊗ₜ[ℚ] (b c j).1 = 0
            simp)]
          have hrep : ∑ j ∈ ((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩).support,
              (((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j) • (b c j).1 =
              eDiag n c • w := by
            have h1 := (b c).linearCombination_repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩
            have h2 := congrArg Subtype.val h1
            simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h2
          have hLHS : ((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩).sum
              (fun j q => (∑ p : Idx n,
                (q • (⟨fun p => projS n (p.1 - (c + k)) s,
                  fun p => projS_mem_Sa n _ s⟩ : EP n (c + k))).col p) ⊗ₜ[ℚ] (b c j).1) =
              (∑ p : Idx n, projS n (p.1 - (c + k)) s) ⊗ₜ[ℚ] (eDiag n c • w) := by
            conv_rhs => rw [← hrep]
            rw [TensorProduct.tmul_sum, Finsupp.sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hq : (∑ p : Idx n,
                ((((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j) •
                  (⟨fun p => projS n (p.1 - (c + k)) s,
                    fun p => projS_mem_Sa n _ s⟩ : EP n (c + k))).col p) =
              (((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j) •
                (∑ p : Idx n, projS n (p.1 - (c + k)) s) := by
              rw [Algebra.smul_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => q_smul_EP_col n (c + k) _ _ p
            rw [hq, TensorProduct.smul_tmul]
          rw [hLHS, TensorProduct.sum_tmul]
          have hRHS : (∑ d : ZMod n, ∑ b' : ZMod n,
                ((eI n).mat b' (c + d + k) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w)) =
              ∑ p : Idx n, projS n (p.1 - (c + k)) s ⊗ₜ[ℚ] (eDiag n c • w) := by
            have hstep : ∀ d : ZMod n,
                (∑ b' : ZMod n, ((eI n).mat b' (c + d + k) * projS n d s) ⊗ₜ[ℚ] (eDiag n c • w)) =
                  if ¬ (3 ∣ (c + d + k).val ∧ (c + d + k).val ≠ 0) then
                    projS n d s ⊗ₜ[ℚ] (eDiag n c • w)
                  else 0 := by
              intro d
              rw [Finset.sum_eq_single (c + d + k)]
              · rw [eI_apply]
                by_cases h2 : ¬ (3 ∣ (c + d + k).val ∧ (c + d + k).val ≠ 0)
                · have hcond : c + d + k = c + d + k ∧
                      ¬ (3 ∣ (c + d + k).val ∧ (c + d + k).val ≠ 0) :=
                    ⟨rfl, h2⟩
                  rw [if_pos hcond, if_pos h2, one_mul]
                · rw [if_neg (fun h => h2 h.2), if_neg h2, zero_mul, zero_tmul]
              · intro b' _ hb'; rw [eI_apply, if_neg (fun h => hb' h.1), zero_mul, zero_tmul]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp only [hstep]
            rw [← (Equiv.sum_comp (Equiv.subRight (c + k))
              (fun d => if ¬ (3 ∣ (c + d + k).val ∧ (c + d + k).val ≠ 0) then
                projS n d s ⊗ₜ[ℚ] (eDiag n c • w) else 0))]
            have hrew : ∀ p : ZMod n, c + (p - (c + k)) + k = p := fun p => by ring
            simp only [Equiv.subRight_apply, hrew]
            rw [sum_idx (fun p : Idx n => projS n (p.1 - (c + k)) s ⊗ₜ[ℚ] (eDiag n c • w))]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : ¬ (3 ∣ p.val ∧ p.val ≠ 0)
            · rw [if_pos hp, dif_pos hp]
            · rw [if_neg hp, dif_neg hp]
          exact hRHS.symm
        | add x y hx hy =>
          have hadd : ∀ f₁ f₂, invFunRaw (f₁ + f₂) = invFunRaw f₁ + invFunRaw f₂ := by
            intro f₁ f₂
            simp only [invFunRaw, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Pi.add_apply, Finsupp.sum_add_index']
            · intro j
              change (∑ _ : Idx n, (0 : S n)) ⊗ₜ[ℚ] (b c j).1 = 0
              simp
            · intro j col₁ col₂; simp only [← add_tmul, ← Finset.sum_add_distrib]; rfl
          rw [map_add, hadd, hx, hy, map_add]
      right_inv := fun f => by
        ext c j; apply EP.ext; funext p
        change (toFunT (invFunRaw f) c j).col p = (f c j).col p
        simp only [invFunRaw, map_sum, Finsupp.sum, Finset.sum_apply, Finsupp.finsetSum_apply,
          EP.col_sum]
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single j]
          · change ((((b c).repr ⟨eDiag n c • (b c j).1, eDiag_smul_mem_eSub n W c _⟩) j) •
              (⟨fun q => projS n (q.1 - (c + k)) (∑ r : Idx n, ((f c) j).col r), _⟩ :
                EP n (c + k))).col p = _
            have hrep : ((b c).repr
                ⟨eDiag n c • (b c j).1, eDiag_smul_mem_eSub n W c _⟩) j = 1 := by
              have heq : (⟨eDiag n c • (b c j).1,
                  eDiag_smul_mem_eSub n W c _⟩ : eSub n W c) = b c j :=
                Subtype.ext (b c j).2
              rw [heq, Module.Basis.repr_self, Finsupp.single_eq_same]
            rw [hrep, one_smul]
            change projS n (p.1 - (c + k)) (∑ r : Idx n, ((f c) j).col r) = ((f c) j).col p
            rw [map_sum, Finset.sum_eq_single p]
            · exact (mem_Sa_iff n _ _).mp (((f c) j).mem p)
            · intro r _ hrp
              have hr := (mem_Sa_iff n (r.1 - (c + k)) _).mp (((f c) j).mem r)
              rw [← hr, projS_projS, if_neg (fun h => hrp (Idx.ext (show r.1 = p.1 from by
                have := congr_arg (fun z => z + (c + k)) h
                simpa using this.symm)))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j' _ hj'
            change ((((b c).repr ⟨eDiag n c • (b c j').1, eDiag_smul_mem_eSub n W c _⟩) j) •
              (⟨fun q => projS n (q.1 - (c + k)) (∑ r : Idx n, ((f c) j').col r),
                fun q => projS_mem_Sa n _ _⟩ : EP n (c + k))).col p = 0
            have heq : (⟨eDiag n c • (b c j').1,
                eDiag_smul_mem_eSub n W c _⟩ : eSub n W c) = b c j' :=
              Subtype.ext (b c j').2
            rw [heq, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj'.symm, zero_smul]; rfl
          · intro hj
            have h0 : (f c) j = 0 := Finsupp.notMem_support_iff.mp hj
            rw [h0]
            change ((toFunT ((∑ _ : Idx n, (0 : S n)) ⊗ₜ[ℚ] (b c j).1) c) j).col p = 0
            simp only [Finset.sum_const_zero, zero_tmul, map_zero, Pi.zero_apply,
              Finsupp.zero_apply]
            rfl
        · intro c' _ hc'
          refine Finset.sum_eq_zero fun j' _ => ?_
          change ((((b c).repr ⟨eDiag n c • (b c' j').1, eDiag_smul_mem_eSub n W c _⟩) j) •
            (⟨fun q => projS n (q.1 - (c + k)) (∑ r : Idx n, ((f c') j').col r),
              fun q => projS_mem_Sa n _ _⟩ : EP n (c + k))).col p = 0
          have h0 : (⟨eDiag n c • (b c' j').1, eDiag_smul_mem_eSub n W c _⟩ : eSub n W c) = 0 := by
            apply Subtype.ext
            change eDiag n c • (b c' j').1 = 0
            rw [← (b c' j').2, ← mul_smul, eDiag_mul_eDiag, if_neg (Ne.symm hc'), zero_smul]
          rw [h0, map_zero, Finsupp.zero_apply, zero_smul]; rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      map_add' := fun u v => map_add toFunT u.val.val v.val.val
      map_smul' := fun X u => by
        change toFunT (smulShiftMap n W k (ιA n X) u.val.val) = X • toFunT u.val.val
        induction u.val.val using TensorProduct.induction_on with
        | zero => simp
        | tmul s w =>
          ext c j; apply EP.ext; funext p
          rw [smulShiftMap_tmul, map_sum]
          simp only [Finset.sum_apply, Finsupp.finsetSum_apply, EP.col_sum]
          change (∑ c' : ZMod n, ((toFunT (∑ d : ZMod n, ∑ b' : ZMod n,
            ((ιA n X).mat b' (c' + d + k) * projS n d s) ⊗ₜ[ℚ] (eDiag n c' • w)) c) j).col p) =
            ∑ q : Idx n, X.mat p q * ((toFunT (s ⊗ₜ[ℚ] w) c) j).col q
          rw [Finset.sum_eq_single c]
          · simp only [map_sum, Finset.sum_apply, Finsupp.finsetSum_apply, EP.col_sum]
            have hinner : ∀ d b' : ZMod n,
                ((toFunT (((ιA n X).mat b' (c + d + k) * projS n d s) ⊗ₜ[ℚ]
                    (eDiag n c • w)) c) j).col p =
                  if b' = p.1 then
                    algebraMap ℚ (S n)
                      (((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j) *
                      ((ιA n X).mat p.1 (c + d + k) * projS n d s)
                  else 0 := by
              intro d b'
              have hmem : (ιA n X).mat b' (c + d + k) * projS n d s ∈ Sa n (b' - (c + k)) := by
                have hm := mul_mem_Sa n ((ιA n X).mem b' (c + d + k)) (projS_mem_Sa n d s)
                rwa [show b' - (c + d + k) + d = b' - (c + k) by ring] at hm
              have hproj : projS n (p.1 - (c + k)) ((ιA n X).mat b' (c + d + k) * projS n d s) =
                  if b' = p.1 then (ιA n X).mat p.1 (c + d + k) * projS n d s else 0 := by
                have h0 := (mem_Sa_iff n (b' - (c + k)) _).mp hmem
                rw [← h0, projS_projS]
                by_cases hbp : b' = p.1
                · subst hbp; rw [if_pos rfl, if_pos rfl, h0]
                · rw [if_neg hbp, if_neg (fun h => hbp (show b' = p.1 from by
                    have := congr_arg (fun z => z + (c + k)) h
                    simpa using this.symm))]
              change ((((b c).repr ⟨eDiag n c • (eDiag n c • w), eDiag_smul_mem_eSub n W c _⟩) j) •
                (⟨fun r => projS n (r.1 - (c + k)) ((ιA n X).mat b' (c + d + k) * projS n d s),
                  fun r => projS_mem_Sa n _ _⟩ : EP n (c + k))).col p = _
              rw [q_smul_EP_col]
              have he : (⟨eDiag n c • (eDiag n c • w),
                  eDiag_smul_mem_eSub n W c _⟩ : eSub n W c) =
                  ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩ := by
                apply Subtype.ext
                change eDiag n c • (eDiag n c • w) = eDiag n c • w
                rw [← mul_smul, eDiag_mul_eDiag, if_pos rfl]
              rw [he]
              change algebraMap ℚ (S n) _ * projS n (p.1 - (c + k)) _ = _
              rw [hproj]
              split_ifs <;> simp
            have hsum_b' : ∀ d : ZMod n,
                (∑ b' : ZMod n, ((toFunT (((ιA n X).mat b' (c + d + k) * projS n d s) ⊗ₜ[ℚ]
                  (eDiag n c • w)) c) j).col p) =
                  algebraMap ℚ (S n) (((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j) *
                    ((ιA n X).mat p.1 (c + d + k) * projS n d s) := fun d => by
              simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            simp_rw [hsum_b']
            rw [← (Equiv.sum_comp (Equiv.subRight (c + k))
              (fun d => algebraMap ℚ (S n)
                (((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j) *
                ((ιA n X).mat p.1 (c + d + k) * projS n d s)))]
            have hrew : ∀ q : ZMod n, c + (q - (c + k)) + k = q := fun q => by ring
            simp only [Equiv.subRight_apply, hrew]
            rw [sum_idx]
            refine Finset.sum_congr rfl fun q _ => ?_
            change algebraMap ℚ (S n) _ *
              ((if hp : _ then if hq : _ then X.mat ⟨p.1, hp⟩ ⟨q, hq⟩ else 0 else 0) *
                projS n (q - (c + k)) s) = _
            rw [dif_pos p.2]
            by_cases hq : ¬ (3 ∣ q.val ∧ q.val ≠ 0)
            · rw [dif_pos hq, dif_pos hq]
              change _ = X.mat p ⟨q, hq⟩ *
                ((((b c).repr ⟨eDiag n c • w, eDiag_smul_mem_eSub n W c w⟩) j) •
                  (⟨fun r => projS n (r.1 - (c + k)) s,
                    fun r => projS_mem_Sa n _ s⟩ : EP n (c + k))).col ⟨q, hq⟩
              rw [q_smul_EP_col]; ring
            · rw [dif_neg hq, dif_neg hq, zero_mul, mul_zero]
          · intro c' _ hc'
            simp only [map_sum, Finset.sum_apply, Finsupp.finsetSum_apply, EP.col_sum]
            refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun b' _ => ?_
            change ((((b c).repr ⟨eDiag n c • (eDiag n c' • w), eDiag_smul_mem_eSub n W c _⟩) j) •
              (⟨fun r => projS n (r.1 - (c + k)) ((ιA n X).mat b' (c' + d + k) * projS n d s),
                fun r => projS_mem_Sa n _ _⟩ : EP n (c + k))).col p = 0
            have h0 : (⟨eDiag n c • (eDiag n c' • w),
                eDiag_smul_mem_eSub n W c _⟩ : eSub n W c) = 0 := by
              apply Subtype.ext
              change eDiag n c • (eDiag n c' • w) = 0
              rw [← mul_smul, eDiag_mul_eDiag, if_neg (Ne.symm hc'), zero_smul]
            rw [h0, map_zero, Finsupp.zero_apply, zero_smul]; rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        | add x y hx hy => rw [map_add, map_add, map_add, smul_add, hx, hy] }

-- Construction of W = Be ⊗_{AMat} N with eSubI n W ≃ₗ[AMat n] N!
noncomputable instance instModuleQAMat (n : ℕ) [NeZero n] : Module ℚ (AMat n) :=
  Module.compHom (AMat n) ((algebraMap (R n) (AMat n)).comp (algebraMap ℚ (R n)))

structure Be (n : ℕ) [NeZero n] where
  mat : ZMod n → Idx n → S n
  mem : ∀ (b : ZMod n) (a : Idx n), mat b a ∈ Sa n (b - a.1)

lemma Be.ext {n : ℕ} [NeZero n] {X Y : Be n} (h : ∀ b a, X.mat b a = Y.mat b a) : X = Y := by
  cases X; cases Y; congr; funext b a; exact h b a

noncomputable instance instAddCommGroupBe (n : ℕ) [NeZero n] : AddCommGroup (Be n) where
  add X Y :=
    ⟨fun b a => X.mat b a + Y.mat b a,
      fun b a => Submodule.add_mem _ (X.mem b a) (Y.mem b a)⟩
  zero := ⟨fun _ _ => 0, fun _ _ => Submodule.zero_mem _⟩
  neg X := ⟨fun b a => -X.mat b a, fun b a => Submodule.neg_mem _ (X.mem b a)⟩
  nsmul m X := ⟨fun b a => m • X.mat b a, fun b a => nsmul_mem (X.mem b a) m⟩
  zsmul m X := ⟨fun b a => m • X.mat b a, fun b a => zsmul_mem (X.mem b a) m⟩
  add_assoc X Y Z := Be.ext fun b a => add_assoc _ _ _
  zero_add X := Be.ext fun b a => zero_add _
  add_zero X := Be.ext fun b a => add_zero _
  nsmul_zero X := Be.ext fun b a => zero_smul ℕ _
  nsmul_succ m X := Be.ext fun b a => succ_nsmul _ m
  zsmul_zero' X := Be.ext fun b a => zero_smul ℤ _
  zsmul_succ' m X := Be.ext fun b a => SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m X := Be.ext fun b a => SubNegMonoid.zsmul_neg' m _
  neg_add_cancel X := Be.ext fun b a => neg_add_cancel _
  add_comm X Y := Be.ext fun b a => add_comm _ _

noncomputable instance instModuleBMatBe (n : ℕ) [NeZero n] : Module (BMat n) (Be n) where
  smul M X := ⟨fun b a => ∑ c : ZMod n, M.mat b c * X.mat c a, fun b a =>
    Submodule.sum_mem _ fun c _ => by
      have hm := mul_mem_Sa n (M.mem b c) (X.mem c a)
      rwa [show b - c + (c - a.1) = b - a.1 by ring] at hm⟩
  one_smul X := Be.ext fun b a => by
    change (∑ c : ZMod n, (if b = c then (1 : S n) else 0) * X.mat c a) = X.mat b a
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  mul_smul M₁ M₂ X := Be.ext fun b a => by
    change (∑ c : ZMod n, (∑ d : ZMod n, M₁.mat b d * M₂.mat d c) * X.mat c a) =
      ∑ d : ZMod n, M₁.mat b d * (∑ c : ZMod n, M₂.mat d c * X.mat c a)
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  smul_zero M := Be.ext fun b a => by change ∑ c : ZMod n, M.mat b c * 0 = 0; simp
  smul_add M X Y := Be.ext fun b a => by
    change ∑ c : ZMod n, M.mat b c * (X.mat c a + Y.mat c a) =
      (∑ c : ZMod n, M.mat b c * X.mat c a) + ∑ c : ZMod n, M.mat b c * Y.mat c a
    simp only [mul_add, Finset.sum_add_distrib]
  add_smul M₁ M₂ X := Be.ext fun b a => by
    change ∑ c : ZMod n, (M₁.mat b c + M₂.mat b c) * X.mat c a =
      (∑ c : ZMod n, M₁.mat b c * X.mat c a) + ∑ c : ZMod n, M₂.mat b c * X.mat c a
    simp only [add_mul, Finset.sum_add_distrib]
  zero_smul X := Be.ext fun b a => by change ∑ c : ZMod n, (0 : S n) * X.mat c a = 0; simp

noncomputable instance instModuleQBe (n : ℕ) [NeZero n] : Module ℚ (Be n) :=
  modQWOfB n (Be n)

noncomputable def BeMulA (n : ℕ) [NeZero n] (X : Be n) (A : AMat n) : Be n :=
  ⟨fun b a => ∑ c : Idx n, X.mat b c * A.mat c a, fun b a =>
    Submodule.sum_mem _ fun c _ => by
      have hm := mul_mem_Sa n (X.mem b c) (A.mem c a)
      rwa [show b - c.1 + (c.1 - a.1) = b - a.1 by ring] at hm⟩

noncomputable def projBeA (n : ℕ) [NeZero n] : Be n →ₗ[ℚ] AMat n where
  toFun X := ⟨fun b a => X.mat b.1 a, fun b a => X.mem b.1 a⟩
  map_add' _ _ := rfl
  map_smul' q X := by
    apply AMat.ext; intro b a
    change (∑ c : ZMod n, projS n (b.1 - c) (algebraMap ℚ (S n) q) * X.mat c a) =
      ∑ c : Idx n, (if b = c then algebraMap (R n) (S n) (algebraMap ℚ (R n) q) else 0) *
        X.mat c.1 a
    have h1 : algebraMap ℚ (S n) q = algebraMap (R n) (S n) (algebraMap ℚ (R n) q) := by
      change algebraMap T (S n) (C q) = RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q))
      rw [RToS_algMap]; rfl
    have h0 : projS n 0 (algebraMap ℚ (S n) q) = algebraMap ℚ (S n) q :=
      (mem_Sa_iff n 0 _).mp (h1 ▸ algMap_mem_Sa_zero n _)
    rw [Finset.sum_eq_single b.1, Finset.sum_eq_single b]
    · rw [sub_self, h0, if_pos rfl, h1]
    · intro c _ hcb; rw [if_neg (Ne.symm hcb), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c _ hcb
      rw [← h0, projS_projS, if_neg (sub_ne_zero.mpr (Ne.symm hcb)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable def inclBe (n : ℕ) [NeZero n] : Be n :=
  ⟨fun b a => if b = a.1 then 1 else 0, fun b a => by
    split_ifs with h
    · subst h; rw [sub_self]; exact one_mem_Sa_zero n
    · exact Submodule.zero_mem _⟩

lemma projBeA_inclBe (n : ℕ) [NeZero n] : projBeA n (inclBe n) = 1 := by
  apply AMat.ext; intro b a
  change (if b.1 = a.1 then (1 : S n) else 0) = if b = a then 1 else 0
  by_cases h : b = a
  · subst h; simp
  · rw [if_neg h, if_neg (fun heq => h (Idx.ext heq))]

lemma projBeA_BeMulA (n : ℕ) [NeZero n] (X : Be n) (A : AMat n) :
    projBeA n (BeMulA n X A) = projBeA n X * A := rfl

lemma projBeA_ιA_smul (n : ℕ) [NeZero n] (A : AMat n) (X : Be n) :
    projBeA n (ιA n A • X) = A * projBeA n X := by
  apply AMat.ext; intro b a
  change (∑ c : ZMod n, (ιA n A).mat b.1 c * X.mat c a) = ∑ c : Idx n, A.mat b c * X.mat c.1 a
  rw [sum_idx]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (if hb : _ then if hc : _ then A.mat ⟨b.1, hb⟩ ⟨c, hc⟩ else 0 else 0) * X.mat c a = _
  rw [dif_pos b.2]
  by_cases hc : ¬ (3 ∣ c.val ∧ c.val ≠ 0)
  · rw [dif_pos hc, dif_pos hc]
  · rw [dif_neg hc, dif_neg hc, zero_mul]

lemma eI_smul_Be (n : ℕ) [NeZero n] (X : Be n) :
    eI n • X = BeMulA n (inclBe n) (projBeA n X) := by
  apply Be.ext; intro b a
  change (∑ c : ZMod n, (eI n).mat b c * X.mat c a) =
    ∑ c : Idx n, (if b = c.1 then (1 : S n) else 0) * X.mat c.1 a
  rw [Finset.sum_eq_single b]
  · rw [eI_apply]
    by_cases hb : ¬ (3 ∣ b.val ∧ b.val ≠ 0)
    · rw [if_pos ⟨rfl, hb⟩, one_mul, Finset.sum_eq_single (⟨b, hb⟩ : Idx n)]
      · simp
      · intro c _ hcb; rw [if_neg (fun h => hcb (Idx.ext h.symm)), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg (fun h => hb h.2), zero_mul]
      symm; refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg (fun h : b = c.1 => hb (h ▸ c.2)), zero_mul]
  · intro c _ hcb; rw [eI_apply, if_neg (fun h => hcb h.1.symm), zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma ιA_smul_inclBe (n : ℕ) [NeZero n] (A : AMat n) :
    ιA n A • inclBe n = BeMulA n (inclBe n) A := by
  rw [← eI_mul_ιA, mul_smul, eI_smul_Be, projBeA_ιA_smul, projBeA_inclBe, mul_one]

section BeTensorSec

variable (n : ℕ) [NeZero n] (N : Type) [AddCommGroup N] [Module (AMat n) N]

noncomputable abbrev modQN : Module ℚ N :=
  Module.compHom N ((algebraMap (R n) (AMat n)).comp (algebraMap ℚ (R n)))

noncomputable def KRel :
    letI : Module ℚ N := modQN n N
    Submodule ℚ (Be n ⊗[ℚ] N) :=
  letI : Module ℚ N := modQN n N
  Submodule.span ℚ { z | ∃ (X : Be n) (A : AMat n) (v : N),
    z = BeMulA n X A ⊗ₜ[ℚ] v - X ⊗ₜ[ℚ] (A • v) }

abbrev BeTensor : Type :=
  letI : Module ℚ N := modQN n N
  (Be n ⊗[ℚ] N) ⧸ KRel n N

noncomputable def smulBeTensorMap (M : BMat n) : BeTensor n N →ₗ[ℚ] BeTensor n N := by
  letI : Module ℚ N := modQN n N
  let lM : Be n →ₗ[ℚ] Be n :=
    { toFun := fun X => M • X
      map_add' := smul_add M
      map_smul' := fun q X => q_smul_comm_BMat n (Be n) q M X }
  refine Submodule.mapQ (KRel n N) (KRel n N) (LinearMap.rTensor N lM) ?_
  rw [KRel, Submodule.span_le]
  rintro _ ⟨X, A, v, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
  have hassoc : lM (BeMulA n X A) = BeMulA n (lM X) A := Be.ext fun b a => by
    change (∑ c : ZMod n, M.mat b c * ∑ d : Idx n, X.mat c d * A.mat d a) =
      ∑ d : Idx n, (∑ c : ZMod n, M.mat b c * X.mat c d) * A.mat d a
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hassoc]
  exact Submodule.subset_span ⟨lM X, A, v, rfl⟩

noncomputable instance instModuleBMatBeTensor : Module (BMat n) (BeTensor n N) where
  smul M x := smulBeTensorMap n N M x
  one_smul x := by
    let : Module ℚ N := modQN n N
    change smulBeTensorMap n N 1 x = x
    induction x using Submodule.Quotient.induction_on with | H z =>
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul X v =>
      change Submodule.Quotient.mk (((1 : BMat n) • X) ⊗ₜ[ℚ] v) = Submodule.Quotient.mk (X ⊗ₜ[ℚ] v)
      rw [one_smul]
    | add a b ha hb =>
      change smulBeTensorMap n N 1 (Submodule.Quotient.mk a + Submodule.Quotient.mk b) =
        Submodule.Quotient.mk a + Submodule.Quotient.mk b
      rw [map_add, ha, hb]
  mul_smul M₁ M₂ x := by
    let : Module ℚ N := modQN n N
    change smulBeTensorMap n N (M₁ * M₂) x = smulBeTensorMap n N M₁ (smulBeTensorMap n N M₂ x)
    induction x using Submodule.Quotient.induction_on with | H z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul X v =>
      change Submodule.Quotient.mk (((M₁ * M₂) • X) ⊗ₜ[ℚ] v) =
        Submodule.Quotient.mk ((M₁ • (M₂ • X)) ⊗ₜ[ℚ] v)
      rw [mul_smul]
    | add a b ha hb =>
      change smulBeTensorMap n N (M₁ * M₂) (Submodule.Quotient.mk a + Submodule.Quotient.mk b) =
        smulBeTensorMap n N M₁
          (smulBeTensorMap n N M₂ (Submodule.Quotient.mk a + Submodule.Quotient.mk b))
      rw [map_add, map_add, map_add, ha, hb]
  smul_zero M := map_zero (smulBeTensorMap n N M)
  smul_add M x y := map_add (smulBeTensorMap n N M) x y
  add_smul M₁ M₂ x := by
    let : Module ℚ N := modQN n N
    change smulBeTensorMap n N (M₁ + M₂) x = smulBeTensorMap n N M₁ x + smulBeTensorMap n N M₂ x
    induction x using Submodule.Quotient.induction_on with | H z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul X v =>
      change Submodule.Quotient.mk (((M₁ + M₂) • X) ⊗ₜ[ℚ] v) =
        Submodule.Quotient.mk ((M₁ • X) ⊗ₜ[ℚ] v) + Submodule.Quotient.mk ((M₂ • X) ⊗ₜ[ℚ] v)
      rw [add_smul, add_tmul]; rfl
    | add a b ha hb =>
      change smulBeTensorMap n N (M₁ + M₂) (Submodule.Quotient.mk a + Submodule.Quotient.mk b) =
        smulBeTensorMap n N M₁ (Submodule.Quotient.mk a + Submodule.Quotient.mk b) +
        smulBeTensorMap n N M₂ (Submodule.Quotient.mk a + Submodule.Quotient.mk b)
      rw [map_add, map_add, map_add, ha, hb]; abel
  zero_smul x := by
    let : Module ℚ N := modQN n N
    change smulBeTensorMap n N 0 x = 0
    induction x using Submodule.Quotient.induction_on with | H z =>
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul X v =>
      change Submodule.Quotient.mk (((0 : BMat n) • X) ⊗ₜ[ℚ] v) = 0
      rw [zero_smul, zero_tmul]; rfl
    | add a b ha hb =>
      change smulBeTensorMap n N 0 (Submodule.Quotient.mk a + Submodule.Quotient.mk b) = 0
      rw [map_add, ha, hb, add_zero]

noncomputable def eSubI_BeTensor_equiv : eSubI n (BeTensor n N) ≃ₗ[AMat n] N := by
  letI : Module ℚ N := modQN n N
  let ψ0 : Be n ⊗[ℚ] N →ₗ[ℚ] N :=
    TensorProduct.lift
      { toFun := fun X =>
          { toFun := fun v => projBeA n X • v
            map_add' := fun v₁ v₂ => smul_add _ v₁ v₂
            map_smul' := fun q v => by
              change projBeA n X • (algebraMap (R n) (AMat n) (algebraMap ℚ (R n) q) • v) =
                algebraMap (R n) (AMat n) (algebraMap ℚ (R n) q) • (projBeA n X • v)
              rw [← mul_smul, ← mul_smul, Algebra.commutes] }
        map_add' := fun X Y => by ext v; exact add_smul (projBeA n X) (projBeA n Y) v
        map_smul' := fun q X => by
          ext v
          change projBeA n (q • X) • v =
            algebraMap (R n) (AMat n) (algebraMap ℚ (R n) q) • (projBeA n X • v)
          rw [map_smul]
          change (algebraMap (R n) (AMat n) (algebraMap ℚ (R n) q) * projBeA n X) • v = _
          rw [mul_smul] }
  have hψ0_ker : KRel n N ≤ LinearMap.ker ψ0 := by
    rw [KRel, Submodule.span_le]
    rintro _ ⟨X, A, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    change projBeA n (BeMulA n X A) • v - projBeA n X • (A • v) = 0
    rw [projBeA_BeMulA, mul_smul, sub_self]
  let ψ : BeTensor n N →ₗ[ℚ] N := Submodule.liftQ (KRel n N) ψ0 hψ0_ker
  let φ : N → BeTensor n N := fun v => Submodule.Quotient.mk (inclBe n ⊗ₜ[ℚ] v)
  have hφ_fix : ∀ v : N, eI n • φ v = φ v := fun v => by
    change Submodule.Quotient.mk ((eI n • inclBe n) ⊗ₜ[ℚ] v) =
      Submodule.Quotient.mk (inclBe n ⊗ₜ[ℚ] v)
    rw [eI_smul_Be, projBeA_inclBe]
    have h1 : BeMulA n (inclBe n) 1 = inclBe n := Be.ext fun b a => by
      change (∑ c : Idx n, (inclBe n).mat b c * (if c = a then (1 : S n) else 0)) =
        (inclBe n).mat b a
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1]
  have hφ_ψ : ∀ w : BeTensor n N, φ (ψ w) = eI n • w := fun w => by
    induction w using Submodule.Quotient.induction_on with | H z =>
    induction z using TensorProduct.induction_on with
    | zero => simp [φ]
    | tmul X v =>
      change Submodule.Quotient.mk (inclBe n ⊗ₜ[ℚ] (projBeA n X • v)) =
        Submodule.Quotient.mk ((eI n • X) ⊗ₜ[ℚ] v)
      rw [eI_smul_Be, eq_comm, Submodule.Quotient.eq]
      exact Submodule.subset_span ⟨inclBe n, projBeA n X, v, rfl⟩
    | add a b ha hb =>
      change φ (ψ (Submodule.Quotient.mk a + Submodule.Quotient.mk b)) =
        eI n • (Submodule.Quotient.mk a + Submodule.Quotient.mk b)
      rw [map_add, smul_add]
      have hφ_add : ∀ v₁ v₂ : N, φ (v₁ + v₂) = φ v₁ + φ v₂ := fun v₁ v₂ => by
        change Submodule.Quotient.mk (inclBe n ⊗ₜ[ℚ] (v₁ + v₂)) = _
        rw [tmul_add]; rfl
      rw [hφ_add, ha, hb]
  refine
    { toFun := fun u => ψ u.val
      invFun := fun v => ⟨φ v, hφ_fix v⟩
      left_inv := fun u => eSubI.ext (by change φ (ψ u.val) = u.val; rw [hφ_ψ, u.fix])
      right_inv := fun v => by
        change projBeA n (inclBe n) • v = v
        rw [projBeA_inclBe, one_smul]
      map_add' := fun u₁ u₂ => map_add ψ u₁.val u₂.val
      map_smul' := fun A u => by
        change ψ (ιA n A • u.val) = A • ψ u.val
        induction u.val using Submodule.Quotient.induction_on with | H z =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul X v =>
          change projBeA n (ιA n A • X) • v = A • (projBeA n X • v)
          rw [projBeA_ιA_smul, mul_smul]
        | add a b ha hb =>
          change ψ (ιA n A • (Submodule.Quotient.mk a + Submodule.Quotient.mk b)) =
            A • ψ (Submodule.Quotient.mk a + Submodule.Quotient.mk b)
          rw [smul_add, map_add, map_add, smul_add, ha, hb] }

end BeTensorSec

-- Simple modules kB n a (over BMat n) and kA0 n (over AMat n)
noncomputable def evalB (n : ℕ) [NeZero n] (a : ZMod n) : BMat n →+* ℚ where
  toFun M := eval0S n (M.mat a a)
  map_one' := by
    change eval0S n (if a = a then (1 : S n) else 0) = 1
    simp
  map_mul' M₁ M₂ := by
    change eval0S n (∑ c : ZMod n, M₁.mat a c * M₂.mat c a) =
      eval0S n (M₁.mat a a) * eval0S n (M₂.mat a a)
    rw [map_sum, Finset.sum_eq_single a]
    · exact map_mul _ _ _
    · intro c _ hca
      rw [map_mul, eval0S_eq_zero_of_mem_Sa n (sub_ne_zero.mpr (Ne.symm hca)) (M₁.mem a c),
        zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  map_zero' := map_zero _
  map_add' M₁ M₂ := map_add _ _ _

structure kB (n : ℕ) [NeZero n] (a : ZMod n) where
  val : ℚ

instance instAddCommGroupKB (n : ℕ) [NeZero n] (a : ZMod n) : AddCommGroup (kB n a) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc x y z := congrArg kB.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg kB.mk (zero_add x.val)
  add_zero x := congrArg kB.mk (add_zero x.val)
  nsmul_zero x := congrArg kB.mk (zero_smul ℕ x.val)
  nsmul_succ m x := congrArg kB.mk (succ_nsmul x.val m)
  zsmul_zero' x := congrArg kB.mk (zero_smul ℤ x.val)
  zsmul_succ' m x := congrArg kB.mk (SubNegMonoid.zsmul_succ' m x.val)
  zsmul_neg' m x := congrArg kB.mk (SubNegMonoid.zsmul_neg' m x.val)
  neg_add_cancel x := congrArg kB.mk (neg_add_cancel x.val)
  add_comm x y := congrArg kB.mk (add_comm x.val y.val)

noncomputable instance instModuleBMatKB (n : ℕ) [NeZero n] (a : ZMod n) :
    Module (BMat n) (kB n a) where
  smul M x := ⟨evalB n a M * x.val⟩
  one_smul x := congrArg kB.mk (by rw [map_one, one_mul])
  mul_smul M₁ M₂ x := congrArg kB.mk (by
    change evalB n a (M₁ * M₂) * x.val = evalB n a M₁ * (evalB n a M₂ * x.val)
    rw [map_mul, mul_assoc])
  smul_zero M := congrArg kB.mk (mul_zero _)
  smul_add M x y := congrArg kB.mk (mul_add _ _ _)
  add_smul M₁ M₂ x := congrArg kB.mk (by
    change evalB n a (M₁ + M₂) * x.val = evalB n a M₁ * x.val + evalB n a M₂ * x.val
    rw [map_add, add_mul])
  zero_smul x := congrArg kB.mk (by rw [map_zero, zero_mul])

-- Direct equivalence ShiftMod n (kB n a) k ≃ₗ[BMat n] PB n (a + k)!
noncomputable def shiftMod_kB_equiv (n : ℕ) [NeZero n] (a k : ZMod n) :
    ShiftMod n (kB n a) k ≃ₗ[BMat n] PB n (a + k) := by
  letI : Module ℚ (kB n a) := modQWOfB n (kB n a)
  have hq_kB : ∀ (q : ℚ) (x : kB n a), (q • x).val = q * x.val := fun q x => by
    change eval0S n (projS n (a - a) (algebraMap ℚ (S n) q)) * x.val = q * x.val
    rw [sub_self]
    have h0 : projS n 0 (algebraMap ℚ (S n) q) = algebraMap ℚ (S n) q := by
      have h1 : algebraMap ℚ (S n) q = algebraMap (R n) (S n) (algebraMap ℚ (R n) q) := by
        change algebraMap T (S n) (C q) = RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q))
        rw [RToS_algMap]; rfl
      rw [h1]; exact (mem_Sa_iff n 0 _).mp (algMap_mem_Sa_zero n _)
    rw [h0]
    change eval0S n (algebraMap T (S n) (C q)) * x.val = q * x.val
    rw [eval0S_algMap, coeff_C, if_pos rfl]
  let toPB : S n ⊗[ℚ] kB n a →ₗ[ℚ] PB n (a + k) :=
    TensorProduct.lift
      { toFun := fun s =>
          { toFun := fun x => ⟨fun b => algebraMap ℚ (S n) x.val * projS n (b - (a + k)) s,
              fun b => by
                have hq : algebraMap ℚ (S n) x.val =
                    algebraMap (R n) (S n) (algebraMap ℚ (R n) x.val) := by
                  change algebraMap T (S n) (C x.val) =
                    RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) x.val))
                  rw [RToS_algMap]; rfl
                rw [hq, ← Algebra.smul_def]
                exact Submodule.smul_mem _ _ ⟨s, rfl⟩⟩
            map_add' := fun x y => PB.ext (funext fun b => by
              change algebraMap ℚ (S n) (x.val + y.val) * _ = _
              rw [map_add, add_mul]; rfl)
            map_smul' := fun q x => PB.ext (funext fun b => by
              change algebraMap ℚ (S n) (q • x).val * _ = _
              rw [hq_kB, q_smul_PB_col, map_mul, mul_assoc]; rfl) }
        map_add' := fun s₁ s₂ => by
          ext x; apply PB.ext; funext b
          change algebraMap ℚ (S n) x.val * projS n (b - (a + k)) (s₁ + s₂) = _
          rw [map_add, mul_add]; rfl
        map_smul' := fun q s => by
          ext x; apply PB.ext; funext b
          have hp : projS n (b - (a + k)) (q • s) =
              algebraMap ℚ (S n) q * projS n (b - (a + k)) s := by
            have h1 : q • s = (algebraMap ℚ (R n) q) • s := by
              rw [Algebra.smul_def, Algebra.smul_def]; congr 1
              change algebraMap T (S n) (C q) =
                RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q))
              rw [RToS_algMap]; rfl
            rw [h1, map_smul, Algebra.smul_def]; congr 1
            change RToS n (algebraMap (T0 n) (R n) (algebraMap ℚ (T0 n) q)) =
              algebraMap T (S n) (C q)
            rw [RToS_algMap]; rfl
          change algebraMap ℚ (S n) x.val * projS n (b - (a + k)) (q • s) =
            (q • (⟨fun b => algebraMap ℚ (S n) x.val * projS n (b - (a + k)) s,
              _⟩ : PB n (a + k))).col b
          rw [hp, q_smul_PB_col]; ring }
  let fromPB : PB n (a + k) → ShiftMod n (kB n a) k := fun x =>
    ⟨(∑ b : ZMod n, x.col b) ⊗ₜ[ℚ] ⟨1⟩⟩
  refine
    { toFun := fun u => toPB u.val
      invFun := fromPB
      left_inv := fun u => by
        apply congrArg ShiftMod.mk
        change (∑ b : ZMod n, (toPB u.val).col b) ⊗ₜ[ℚ] ⟨1⟩ = u.val
        induction u.val using TensorProduct.induction_on with
        | zero =>
          rw [map_zero]
          change (∑ _ : ZMod n, (0 : S n)) ⊗ₜ[ℚ] (⟨1⟩ : kB n a) = 0
          simp
        | tmul s x =>
          change (∑ b : ZMod n, algebraMap ℚ (S n) x.val * projS n (b - (a + k)) s) ⊗ₜ[ℚ] ⟨1⟩ =
            s ⊗ₜ[ℚ] x
          have hsum : ∑ b : ZMod n, projS n (b - (a + k)) s = ∑ d : ZMod n, projS n d s :=
            Equiv.sum_comp (Equiv.subRight (a + k)) (fun d => projS n d s)
          rw [← Finset.mul_sum, hsum, sum_projS, ← Algebra.smul_def, TensorProduct.smul_tmul]
          congr 1
          have hx : x.val • (⟨1⟩ : kB n a) = x := by
            cases x with | mk xv =>
            apply congrArg kB.mk
            change (xv • (⟨1⟩ : kB n a)).val = xv
            rw [hq_kB, mul_one]
          exact hx
        | add z₁ z₂ hz₁ hz₂ =>
          rw [map_add]
          change (∑ b : ZMod n, ((toPB z₁).col b + (toPB z₂).col b)) ⊗ₜ[ℚ] ⟨1⟩ = z₁ + z₂
          rw [Finset.sum_add_distrib, add_tmul, hz₁, hz₂]
      right_inv := fun x => by
        apply PB.ext; funext b
        change algebraMap ℚ (S n) 1 * projS n (b - (a + k)) (∑ c : ZMod n, x.col c) = x.col b
        rw [map_one, one_mul, map_sum, Finset.sum_eq_single b]
        · exact (mem_Sa_iff n _ _).mp (x.mem b)
        · intro c _ hcb
          have hc := (mem_Sa_iff n (c - (a + k)) _).mp (x.mem c)
          rw [← hc, projS_projS, if_neg (fun h => hcb (show c = b from by
            have := congr_arg (fun z => z + (a + k)) h
            simpa using this.symm))]
        · intro h; exact (h (Finset.mem_univ _)).elim
      map_add' := fun u v => map_add toPB u.val v.val
      map_smul' := fun M u => by
        change toPB (smulShiftMap n (kB n a) k M u.val) = M • toPB u.val
        induction u.val using TensorProduct.induction_on with
        | zero => simp
        | tmul s x =>
          apply PB.ext; funext b
          rw [smulShiftMap_tmul, map_sum]
          have hcol_sum : ∀ (S_f : Finset (ZMod n)) (F : ZMod n → PB n (a + k)),
              (∑ c ∈ S_f, F c).col b = ∑ c ∈ S_f, (F c).col b := by
            intro S_f F
            induction S_f using Finset.induction_on with
            | empty => rfl
            | insert c S_f hc ih =>
              rw [Finset.sum_insert hc, Finset.sum_insert hc]
              exact congrArg (_ + ·) ih
          simp only [map_sum, hcol_sum]
          rw [Finset.sum_eq_single a]
          · have hinner : ∀ d b' : ZMod n,
                (toPB ((M.mat b' (a + d + k) * projS n d s) ⊗ₜ[ℚ] (eDiag n a • x))).col b =
                  if b' = b then
                    algebraMap ℚ (S n) x.val * (M.mat b (a + d + k) * projS n d s)
                  else 0 := by
              intro d b'
              have he : eDiag n a • x = x := by
                cases x with | mk xv =>
                apply congrArg kB.mk
                change eval0S n ((eDiag n a).mat a a) * xv = xv
                simp [eDiag]
              rw [he]
              change algebraMap ℚ (S n) x.val *
                  projS n (b - (a + k)) (M.mat b' (a + d + k) * projS n d s) = _
              have hm : M.mat b' (a + d + k) * projS n d s ∈ Sa n (b' - (a + k)) := by
                have h := mul_mem_Sa n (M.mem b' (a + d + k)) (⟨s, rfl⟩ : projS n d s ∈ Sa n d)
                rwa [show b' - (a + d + k) + d = b' - (a + k) by ring] at h
              have h0 := (mem_Sa_iff n (b' - (a + k)) _).mp hm
              rw [← h0, projS_projS]
              by_cases hbb' : b' = b
              · subst hbb'; rw [if_pos rfl, if_pos rfl, h0]
              · rw [if_neg hbb', if_neg (fun h => hbb' (show b' = b from by
                  have := congr_arg (fun z => z + (a + k)) h
                  simpa using this.symm)), mul_zero]
            simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            change _ =
              ∑ c : ZMod n, M.mat b c * (algebraMap ℚ (S n) x.val * projS n (c - (a + k)) s)
            rw [← (Equiv.sum_comp (Equiv.subRight (a + k))
              (fun d => algebraMap ℚ (S n) x.val * (M.mat b (a + d + k) * projS n d s)))]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Equiv.subRight_apply, show a + (c - (a + k)) + k = c by ring]
            ring
          · intro c _ hca
            refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun b' _ => ?_
            have he : eDiag n c • x = 0 := by
              cases x with | mk xv =>
              apply congrArg kB.mk
              change eval0S n ((eDiag n c).mat a a) * xv = 0
              simp [eDiag, Ne.symm hca]
            rw [he, tmul_zero, map_zero]; rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, smul_add, hz₁, hz₂] }

-- Check the explicit formula for d3 on EP n (a + 3) → (Fin 3 → EP n (a + 2)) induced from kB n a!
lemma DOpB_kB_formula (n : ℕ) [NeZero n] (a k k' : ZMod n) (hk : k' = k + 1) (i : Fin 3)
    (x : PB n (a + k')) (b : ZMod n) :
    (shiftMod_kB_equiv n a k
      (DOpB n (kB n a) k k' hk i ((shiftMod_kB_equiv n a k').symm x))).col b =
      algebraMap T (S n) (X i : T) * x.col b := by
  let : Module (S n) (kB n a) := modSWOfB n (kB n a)
  let : Module ℚ (kB n a) := modQWOfB n (kB n a)
  let : IsScalarTower ℚ (S n) (kB n a) := isScalarTower_QSWOfB n (kB n a)
  have hxi_kB : algebraMap T (S n) (X i : T) • (⟨1⟩ : kB n a) = 0 := by
    apply congrArg kB.mk
    change eval0S n (projS n (a - a) (algebraMap T (S n) (X i : T))) * 1 = 0
    have hxi1 : algebraMap T (S n) (X i : T) ∈ Sa n (1 : ZMod n) := by
      simpa using X_pow_mem_Sa n i 1
    rw [sub_self, mul_one]
    by_cases h10 : (1 : ZMod n) = 0
    · have h0 : projS n 0 (algebraMap T (S n) (X i : T)) = algebraMap T (S n) (X i : T) := by
        rw [← h10]; exact (mem_Sa_iff n 1 _).mp hxi1
      rw [h0, eval0S_algMap, MvPolynomial.coeff_X, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
    · have h1 := (mem_Sa_iff n 1 _).mp hxi1
      rw [← h1, projS_projS, if_neg (Ne.symm h10), map_zero]
  change (shiftMod_kB_equiv n a k ⟨DOpS n (kB n a) i ((∑ c : ZMod n, x.col c) ⊗ₜ[ℚ] ⟨1⟩)⟩).col b = _
  rw [DOpS_tmul, hxi_kB, tmul_zero, sub_zero]
  change algebraMap ℚ (S n) 1 *
      projS n (b - (a + k)) (algebraMap T (S n) (X i : T) * ∑ c : ZMod n, x.col c) = _
  rw [map_one, one_mul, Finset.mul_sum, map_sum, Finset.sum_eq_single b]
  · have hxi1 : algebraMap T (S n) (X i : T) ∈ Sa n (1 : ZMod n) := by
      simpa using X_pow_mem_Sa n i 1
    have hm : algebraMap T (S n) (X i : T) * x.col b ∈ Sa n (b - (a + k)) := by
      have h := mul_mem_Sa n hxi1 (x.mem b)
      rwa [show 1 + (b - (a + k')) = b - (a + k) by rw [hk]; ring] at h
    exact (mem_Sa_iff n _ _).mp hm
  · intro c _ hcb
    have hxi1 : algebraMap T (S n) (X i : T) ∈ Sa n (1 : ZMod n) := by
      simpa using X_pow_mem_Sa n i 1
    have hm : algebraMap T (S n) (X i : T) * x.col c ∈ Sa n (c - (a + k)) := by
      have h := mul_mem_Sa n hxi1 (x.mem c)
      rwa [show 1 + (c - (a + k')) = c - (a + k) by rw [hk]; ring] at h
    have h0 := (mem_Sa_iff n _ _).mp hm
    rw [← h0, projS_projS, if_neg]
    intro heq
    apply hcb
    have := congr_arg (fun z => z + (a + k)) heq
    simpa using this.symm
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma subsingleton_eSubI_kB_of_not_idx (n : ℕ) [NeZero n] {a : ZMod n}
    (ha : 3 ∣ a.val ∧ a.val ≠ 0) : Subsingleton (eSubI n (kB n a)) := by
  refine ⟨fun x y => eSubI.ext ?_⟩
  have hzero : ∀ u : eSubI n (kB n a), u.val = 0 := fun u => by
    have hfix := congrArg kB.val u.fix
    change eval0S n ((eI n).mat a a) * u.val.val = u.val.val at hfix
    rw [eI_apply, if_neg (fun h => h.2 ha), map_zero, zero_mul] at hfix
    cases hv : u.val
    rw [hv] at hfix
    exact congrArg kB.mk hfix.symm
  rw [hzero x, hzero y]

end BMatHomology

-- ============================================================================
-- PART 4D: Projective dimension bounds and final OMA.disproof
-- ============================================================================

section ProjDimFinale

open CategoryTheory

-- Generic homological algebra helpers for ModuleCat.{0} A
section HomHelpers

variable {A : Type} [Ring A]

lemma hasProjDimLT_of_linearEquiv {M₁ M₂ : Type} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (e : M₁ ≃ₗ[A] M₂) (d : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of A M₁) d) :
    HasProjectiveDimensionLT (ModuleCat.of A M₂) d := by
  let iso : ModuleCat.of A M₁ ≅ ModuleCat.of A M₂ :=
    { hom := ModuleCat.ofHom e.toLinearMap
      inv := ModuleCat.ofHom e.symm.toLinearMap
      hom_inv_id := by apply ModuleCat.hom_ext; ext x; exact e.symm_apply_apply x
      inv_hom_id := by apply ModuleCat.hom_ext; ext x; exact e.apply_symm_apply x }
  exact hasProjectiveDimensionLT_of_iso iso d

lemma projective_of_linearEquiv {M₁ M₂ : Type} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (e : M₁ ≃ₗ[A] M₂)
    (h : Projective (ModuleCat.of A M₁)) :
    Projective (ModuleCat.of A M₂) := by
  rw [projective_iff_hasProjectiveDimensionLT_one] at h ⊢
  exact hasProjDimLT_of_linearEquiv e 1 h

lemma hasProjDimLT_pi_finset {ι : Type} [DecidableEq ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] (d : ℕ)
    (h : ∀ i, HasProjectiveDimensionLT (ModuleCat.of A (M i)) d) (s : Finset ι) :
    HasProjectiveDimensionLT (ModuleCat.of A (∀ i : ↥s, M i.1)) d := by
  induction s using Finset.induction_on with
  | empty =>
    have hzero : Limits.IsZero (ModuleCat.of A (∀ i : ↥(∅ : Finset ι), M i.1)) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      exact ⟨fun x y => funext fun i => (Finset.notMem_empty i.1 i.2).elim⟩
    have h0 : HasProjectiveDimensionLT (ModuleCat.of A (∀ i : ↥(∅ : Finset ι), M i.1)) 0 :=
      hzero.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 d (Nat.zero_le d)
  | insert a s ha ih =>
    let f : M a →ₗ[A] (∀ i : ↥(insert a s), M i.1) :=
      { toFun := fun x i => if hi : i.1 = a then cast (congrArg M hi.symm) x else 0
        map_add' := fun x y => funext fun i => by
          cases i with | mk iv hiv =>
          by_cases hi : iv = a
          · subst hi; simp
          · simp [hi]
        map_smul' := fun r x => funext fun i => by
          cases i with | mk iv hiv =>
          by_cases hi : iv = a
          · subst hi; simp
          · simp [hi] }
    let g : (∀ i : ↥(insert a s), M i.1) →ₗ[A] (∀ i : ↥s, M i.1) :=
      { toFun := fun v i => v ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfg : Function.Exact f g := by
      intro v
      constructor
      · intro hv
        refine ⟨v ⟨a, Finset.mem_insert_self a s⟩, ?_⟩
        funext i
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hi
        · cases i with | mk iv hiv => dsimp only at hi; subst hi; rfl
        · have his : i.1 ∈ s := (Finset.mem_insert.mp i.2).resolve_left hi
          have := congr_fun hv ⟨i.1, his⟩
          exact this.symm
      · rintro ⟨x, rfl⟩
        funext i
        have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
        dsimp only [f, g, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_neg hne]; rfl
    have hf : Function.Injective f := by
      intro x y hxy
      have := congr_fun hxy ⟨a, Finset.mem_insert_self a s⟩
      simpa [f] using this
    have hg : Function.Surjective g := by
      intro w
      refine ⟨fun i => if hi : i.1 ∈ s then w ⟨i.1, hi⟩ else 0, funext fun i => by
        simp [g, i.2]⟩
    let S_sc := ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero
    have hSE : S_sc.ShortExact := ModuleCat.shortComplex_shortExact S_sc hfg hf hg
    exact hSE.hasProjectiveDimensionLT_X₂ d (h a) ih

lemma hasProjDimLT_pi_fintype {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] (d : ℕ)
    (h : ∀ i, HasProjectiveDimensionLT (ModuleCat.of A (M i)) d) :
    HasProjectiveDimensionLT (ModuleCat.of A (∀ i, M i)) d := by
  let e : (∀ i : ↥(Finset.univ : Finset ι), M i.1) ≃ₗ[A] (∀ i, M i) :=
    { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i => f i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hasProjDimLT_of_linearEquiv e d (hasProjDimLT_pi_finset M d h Finset.univ)

lemma hasProjDimLE_of_exact3 {X₂ X₁ X₀ Y : Type}
    [AddCommGroup X₂] [Module A X₂] [AddCommGroup X₁] [Module A X₁]
    [AddCommGroup X₀] [Module A X₀] [AddCommGroup Y] [Module A Y]
    (f2 : X₂ →ₗ[A] X₁) (f1 : X₁ →ₗ[A] X₀) (f0 : X₀ →ₗ[A] Y)
    (hf2 : Function.Injective f2) (he21 : Function.Exact f2 f1)
    (he10 : Function.Exact f1 f0) (hf0 : Function.Surjective f0)
    {d : ℕ}
    (h2 : HasProjectiveDimensionLE (ModuleCat.of A X₂) d)
    (h1 : HasProjectiveDimensionLE (ModuleCat.of A X₁) (d + 1))
    (h0 : HasProjectiveDimensionLE (ModuleCat.of A X₀) (d + 2)) :
    HasProjectiveDimensionLE (ModuleCat.of A Y) (d + 2) := by
  let Z₁ := LinearMap.range f1
  let g1 : X₁ →ₗ[A] Z₁ := LinearMap.rangeRestrict f1
  let i1 : Z₁ →ₗ[A] X₀ := Z₁.subtype
  have he_a : Function.Exact f2 g1 := by
    intro x
    have h1x : g1 x = 0 ↔ f1 x = 0 := Subtype.ext_iff
    rw [h1x]; exact he21 x
  have hg1_surj : Function.Surjective g1 := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  let Sc1 := ModuleCat.shortComplexOfCompEqZero f2 g1 he_a.linearMap_comp_eq_zero
  have hSE1 : Sc1.ShortExact := ModuleCat.shortComplex_shortExact Sc1 he_a hf2 hg1_surj
  have hZ1 : HasProjectiveDimensionLT (ModuleCat.of A Z₁) (d + 2) :=
    hSE1.hasProjectiveDimensionLT_X₃ (d + 1) h2 h1
  have he_b : Function.Exact i1 f0 := by
    intro x
    constructor
    · intro hx; obtain ⟨y, hy⟩ := (he10 x).mp hx; exact ⟨⟨x, y, hy⟩, rfl⟩
    · rintro ⟨⟨_, y, rfl⟩, rfl⟩; exact (he10 _).mpr ⟨y, rfl⟩
  let Sc2 := ModuleCat.shortComplexOfCompEqZero i1 f0 he_b.linearMap_comp_eq_zero
  have hSE2 : Sc2.ShortExact :=
    ModuleCat.shortComplex_shortExact Sc2 he_b Subtype.val_injective hf0
  exact hSE2.hasProjectiveDimensionLT_X₃ (d + 2) hZ1 h0

lemma hasProjDimLE_of_exact4 {X₃ X₂ X₁ X₀ Y : Type}
    [AddCommGroup X₃] [Module A X₃] [AddCommGroup X₂] [Module A X₂]
    [AddCommGroup X₁] [Module A X₁] [AddCommGroup X₀] [Module A X₀]
    [AddCommGroup Y] [Module A Y]
    (f3 : X₃ →ₗ[A] X₂) (f2 : X₂ →ₗ[A] X₁) (f1 : X₁ →ₗ[A] X₀) (f0 : X₀ →ₗ[A] Y)
    (hf3 : Function.Injective f3) (he32 : Function.Exact f3 f2)
    (he21 : Function.Exact f2 f1) (he10 : Function.Exact f1 f0)
    (hf0 : Function.Surjective f0)
    {d : ℕ}
    (h3 : HasProjectiveDimensionLE (ModuleCat.of A X₃) d)
    (h2 : HasProjectiveDimensionLE (ModuleCat.of A X₂) d)
    (h1 : HasProjectiveDimensionLE (ModuleCat.of A X₁) d)
    (h0 : HasProjectiveDimensionLE (ModuleCat.of A X₀) d) :
    HasProjectiveDimensionLE (ModuleCat.of A Y) (d + 3) := by
  let Z₂ := LinearMap.range f2
  let g2 : X₂ →ₗ[A] Z₂ := LinearMap.rangeRestrict f2
  let i2 : Z₂ →ₗ[A] X₁ := Z₂.subtype
  have he_a : Function.Exact f3 g2 := by
    intro x; have : g2 x = 0 ↔ f2 x = 0 := Subtype.ext_iff; rw [this]; exact he32 x
  have hg2_surj : Function.Surjective g2 := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  let Sc0 := ModuleCat.shortComplexOfCompEqZero f3 g2 he_a.linearMap_comp_eq_zero
  have hSE0 : Sc0.ShortExact := ModuleCat.shortComplex_shortExact Sc0 he_a hf3 hg2_surj
  have hZ2 : HasProjectiveDimensionLE (ModuleCat.of A Z₂) (d + 1) :=
    hSE0.hasProjectiveDimensionLT_X₃ (d + 1) h3
      (hasProjectiveDimensionLT_of_ge _ (d + 1) (d + 2) (Nat.le_succ _))
  have he_b : Function.Exact i2 f1 := by
    intro x; constructor
    · intro hx; obtain ⟨y, hy⟩ := (he21 x).mp hx; exact ⟨⟨x, y, hy⟩, rfl⟩
    · rintro ⟨⟨_, y, rfl⟩, rfl⟩; exact (he21 _).mpr ⟨y, rfl⟩
  exact hasProjDimLE_of_exact3 i2 f1 f0 Subtype.val_injective he_b he10 hf0 hZ2
    (hasProjectiveDimensionLT_of_ge _ (d + 1) (d + 3) (by omega))
    (hasProjectiveDimensionLT_of_ge _ (d + 1) (d + 4) (by omega))

lemma hasProjDimLT_shift2_of_exact3_proj {X₂ P₁ P₀ Y : Type}
    [AddCommGroup X₂] [Module A X₂] [AddCommGroup P₁] [Module A P₁]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup Y] [Module A Y]
    (f2 : X₂ →ₗ[A] P₁) (f1 : P₁ →ₗ[A] P₀) (f0 : P₀ →ₗ[A] Y)
    (hf2 : Function.Injective f2) (he21 : Function.Exact f2 f1)
    (he10 : Function.Exact f1 f0) (hf0 : Function.Surjective f0)
    (hP1 : Projective (ModuleCat.of A P₁)) (hP0 : Projective (ModuleCat.of A P₀))
    {r : ℕ} (hY : HasProjectiveDimensionLT (ModuleCat.of A Y) (r + 3)) :
    HasProjectiveDimensionLT (ModuleCat.of A X₂) (r + 1) := by
  let Z₁ := LinearMap.range f1
  let g1 : P₁ →ₗ[A] Z₁ := LinearMap.rangeRestrict f1
  let i1 : Z₁ →ₗ[A] P₀ := Z₁.subtype
  have he_b : Function.Exact i1 f0 := by
    intro x; constructor
    · intro hx; obtain ⟨y, hy⟩ := (he10 x).mp hx; exact ⟨⟨x, y, hy⟩, rfl⟩
    · rintro ⟨⟨_, y, rfl⟩, rfl⟩; exact (he10 _).mpr ⟨y, rfl⟩
  let Sc2 := ModuleCat.shortComplexOfCompEqZero i1 f0 he_b.linearMap_comp_eq_zero
  have hSE2 : Sc2.ShortExact :=
    ModuleCat.shortComplex_shortExact Sc2 he_b Subtype.val_injective hf0
  have hZ1 : HasProjectiveDimensionLT (ModuleCat.of A Z₁) (r + 2) :=
    (hSE2.hasProjectiveDimensionLT_X₃_iff (r + 1) hP0).mp hY
  have he_a : Function.Exact f2 g1 := by
    intro x; have : g1 x = 0 ↔ f1 x = 0 := Subtype.ext_iff; rw [this]; exact he21 x
  have hg1_surj : Function.Surjective g1 := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  let Sc1 := ModuleCat.shortComplexOfCompEqZero f2 g1 he_a.linearMap_comp_eq_zero
  have hSE1 : Sc1.ShortExact := ModuleCat.shortComplex_shortExact Sc1 he_a hf2 hg1_surj
  exact (hSE1.hasProjectiveDimensionLT_X₃_iff r hP1).mp hZ1

lemma hasProjDimLT_shift3_of_exact4_proj {X₃ P₂ P₁ P₀ Y : Type}
    [AddCommGroup X₃] [Module A X₃] [AddCommGroup P₂] [Module A P₂]
    [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    [AddCommGroup Y] [Module A Y]
    (f3 : X₃ →ₗ[A] P₂) (f2 : P₂ →ₗ[A] P₁) (f1 : P₁ →ₗ[A] P₀) (f0 : P₀ →ₗ[A] Y)
    (hf3 : Function.Injective f3) (he32 : Function.Exact f3 f2)
    (he21 : Function.Exact f2 f1) (he10 : Function.Exact f1 f0)
    (hf0 : Function.Surjective f0)
    (hP2 : Projective (ModuleCat.of A P₂)) (hP1 : Projective (ModuleCat.of A P₁))
    (hP0 : Projective (ModuleCat.of A P₀))
    {r : ℕ} (hY : HasProjectiveDimensionLT (ModuleCat.of A Y) (r + 4)) :
    HasProjectiveDimensionLT (ModuleCat.of A X₃) (r + 1) := by
  let Z₂ := LinearMap.range f2
  let g2 : P₂ →ₗ[A] Z₂ := LinearMap.rangeRestrict f2
  let i2 : Z₂ →ₗ[A] P₁ := Z₂.subtype
  have he_b : Function.Exact i2 f1 := by
    intro x; constructor
    · intro hx; obtain ⟨y, hy⟩ := (he21 x).mp hx; exact ⟨⟨x, y, hy⟩, rfl⟩
    · rintro ⟨⟨_, y, rfl⟩, rfl⟩; exact (he21 _).mpr ⟨y, rfl⟩
  have hZ2 : HasProjectiveDimensionLT (ModuleCat.of A Z₂) (r + 2) :=
    hasProjDimLT_shift2_of_exact3_proj i2 f1 f0 Subtype.val_injective he_b he10 hf0 hP1 hP0 hY
  have he_a : Function.Exact f3 g2 := by
    intro x; have : g2 x = 0 ↔ f2 x = 0 := Subtype.ext_iff; rw [this]; exact he32 x
  have hg2_surj : Function.Surjective g2 := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  let Sc0 := ModuleCat.shortComplexOfCompEqZero f3 g2 he_a.linearMap_comp_eq_zero
  have hSE0 : Sc0.ShortExact := ModuleCat.shortComplex_shortExact Sc0 he_a hf3 hg2_surj
  exact (hSE0.hasProjectiveDimensionLT_X₃_iff r hP2).mp hZ2

lemma exists_left_inverse_of_exact3_pdLT_two {X₂ P₁ P₀ Y : Type}
    [AddCommGroup X₂] [Module A X₂] [AddCommGroup P₁] [Module A P₁]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup Y] [Module A Y]
    (f2 : X₂ →ₗ[A] P₁) (f1 : P₁ →ₗ[A] P₀) (f0 : P₀ →ₗ[A] Y)
    (hf2 : Function.Injective f2) (he21 : Function.Exact f2 f1)
    (he10 : Function.Exact f1 f0) (hf0 : Function.Surjective f0)
    (hP0 : Projective (ModuleCat.of A P₀))
    (hY : HasProjectiveDimensionLT (ModuleCat.of A Y) 2) :
    ∃ ρ : P₁ →ₗ[A] X₂, ∀ x : X₂, ρ (f2 x) = x := by
  let Z₁ := LinearMap.range f1
  let g1 : P₁ →ₗ[A] Z₁ := LinearMap.rangeRestrict f1
  let i1 : Z₁ →ₗ[A] P₀ := Z₁.subtype
  have he_b : Function.Exact i1 f0 := by
    intro x; constructor
    · intro hx; obtain ⟨y, hy⟩ := (he10 x).mp hx; exact ⟨⟨x, y, hy⟩, rfl⟩
    · rintro ⟨⟨_, y, rfl⟩, rfl⟩; exact (he10 _).mpr ⟨y, rfl⟩
  let Sc2 := ModuleCat.shortComplexOfCompEqZero i1 f0 he_b.linearMap_comp_eq_zero
  have hSE2 : Sc2.ShortExact :=
    ModuleCat.shortComplex_shortExact Sc2 he_b Subtype.val_injective hf0
  have hZ1_lt1 : HasProjectiveDimensionLT (ModuleCat.of A Z₁) 1 :=
    (hSE2.hasProjectiveDimensionLT_X₃_iff 0 hP0).mp hY
  have hZ1_proj : Projective (ModuleCat.of A Z₁) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr hZ1_lt1
  have hg1_surj : Function.Surjective g1 := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have : Epi (ModuleCat.ofHom g1) := (ModuleCat.epi_iff_surjective _).mpr hg1_surj
  let σHom : ModuleCat.of A Z₁ ⟶ ModuleCat.of A P₁ :=
    Projective.factorThru (𝟙 (ModuleCat.of A Z₁)) (ModuleCat.ofHom g1)
  have hσHom : σHom ≫ ModuleCat.ofHom g1 = 𝟙 (ModuleCat.of A Z₁) :=
    Projective.factorThru_comp _ _
  let σ : Z₁ →ₗ[A] P₁ := σHom.hom
  have hσ : g1.comp σ = LinearMap.id := by
    apply LinearMap.ext; intro z
    exact congrArg (fun f : ModuleCat.of A Z₁ ⟶ ModuleCat.of A Z₁ => f.hom z) hσHom
  -- Define ρ(y) = unique x with f2 x = y - σ(g1 y)!
  have hker : ∀ y : P₁, ∃ x : X₂, f2 x = y - σ (g1 y) := fun y => by
    apply (he21 (y - σ (g1 y))).mp
    have hg0 : g1 (y - σ (g1 y)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
    exact congrArg Subtype.val hg0
  let ρFun : P₁ → X₂ := fun y => Classical.choose (hker y)
  have hρ_spec : ∀ y : P₁, f2 (ρFun y) = y - σ (g1 y) := fun y => Classical.choose_spec (hker y)
  let ρ : P₁ →ₗ[A] X₂ :=
    { toFun := ρFun
      map_add' := fun y₁ y₂ => hf2 (by
        rw [map_add, hρ_spec, hρ_spec, hρ_spec, map_add, map_add]; abel)
      map_smul' := fun r y => hf2 (by
        rw [map_smul, hρ_spec, hρ_spec, map_smul, map_smul, smul_sub]; rfl) }
  refine ⟨ρ, fun x => hf2 ?_⟩
  change f2 (ρFun (f2 x)) = f2 x
  rw [hρ_spec]
  have hg1_f2 : g1 (f2 x) = 0 := Subtype.ext ((he21 (f2 x)).mpr ⟨x, rfl⟩)
  rw [hg1_f2, map_zero, sub_zero]

end HomHelpers

-- Projectivity of J →₀ EP n a.1 (for a : Idx n) and EP n a.1 and Fin 3 → EP n a.1!
lemma projective_finsupp_EP_of_idx (n : ℕ) [NeZero n] (a : Idx n) (J : Type) :
    Projective (ModuleCat.of (AMat n) (J →₀ EP n a.1)) := by
  let ι_col : EP n a.1 →ₗ[AMat n] AMat n :=
    { toFun := fun x =>
        ⟨fun b c => if c = a then x.col b else 0, fun b c => by
          by_cases h : c = a
          · subst h; rw [if_pos rfl]; exact x.mem b
          · rw [if_neg h]; exact Submodule.zero_mem _⟩
      map_add' := fun x y => AMat.ext fun b c => by
        change (if c = a then x.col b + y.col b else 0) =
          (if c = a then x.col b else 0) + (if c = a then y.col b else 0)
        by_cases h : c = a <;> simp [h]
      map_smul' := fun X x => AMat.ext fun b c => by
        change (if c = a then ∑ d : Idx n, X.mat b d * x.col d else 0) =
          ∑ d : Idx n, X.mat b d * (if c = a then x.col d else 0)
        by_cases h : c = a <;> simp [h] }
  let π_col : AMat n →ₗ[AMat n] EP n a.1 :=
    { toFun := fun X => ⟨fun b => X.mat b a, fun b => X.mem b a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hretract_col : ∀ x : EP n a.1, π_col (ι_col x) = x := fun x =>
    EP.ext (funext fun b => by change (if a = a then x.col b else 0) = x.col b; simp)
  let hRet : Retract (ModuleCat.of (AMat n) (J →₀ EP n a.1))
      (ModuleCat.of (AMat n) (J →₀ AMat n)) :=
    { i := ModuleCat.ofHom (Finsupp.mapRange.linearMap ι_col)
      r := ModuleCat.ofHom (Finsupp.mapRange.linearMap π_col)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro g; ext j
        change π_col (ι_col (g j)) = g j
        exact hretract_col (g j) }
  have hfree : Projective (ModuleCat.of (AMat n) (J →₀ AMat n)) :=
    ModuleCat.projective_of_free (Finsupp.basisSingleOne : Module.Basis J (AMat n) (J →₀ AMat n))
  have hlt1 : HasProjectiveDimensionLT (ModuleCat.of (AMat n) (J →₀ AMat n)) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp hfree
  exact projective_iff_hasProjectiveDimensionLT_one.mpr (hRet.hasProjectiveDimensionLT 1)

lemma projective_EP_of_idx (n : ℕ) [NeZero n] (a : Idx n) :
    Projective (ModuleCat.of (AMat n) (EP n a.1)) := by
  let e : (Unit →₀ EP n a.1) ≃ₗ[AMat n] EP n a.1 :=
    { toFun := fun g => g ()
      invFun := fun x => Finsupp.single () x
      left_inv := fun g => by apply Finsupp.ext; intro u; cases u; simp
      right_inv := fun x => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact projective_of_linearEquiv e (projective_finsupp_EP_of_idx n a Unit)

lemma projective_fin3_EP_of_idx (n : ℕ) [NeZero n] (a : Idx n) :
    Projective (ModuleCat.of (AMat n) (Fin 3 → EP n a.1)) := by
  rw [projective_iff_hasProjectiveDimensionLT_one]
  exact hasProjDimLT_pi_fintype (fun _ : Fin 3 => EP n a.1) 1 (fun _ =>
    projective_iff_hasProjectiveDimensionLT_one.mp (projective_EP_of_idx n a))

-- Explicit AMat-linear Koszul exact sequence for any a : ZMod n from kB n a!
noncomputable def epCongr (n : ℕ) [NeZero n] {a b : ZMod n} (h : a = b) :
    EP n a ≃ₗ[AMat n] EP n b where
  toFun x := ⟨x.col, fun p => h ▸ x.mem p⟩
  invFun x := ⟨x.col, fun p => h.symm ▸ x.mem p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def kB_eP_equiv (n : ℕ) [NeZero n] (a k : ZMod n) :
    eSubI n (ShiftMod n (kB n a) k) ≃ₗ[AMat n] EP n (a + k) :=
  { toFun := fun u => eSubI_PB_equiv n (a + k) (eMap (shiftMod_kB_equiv n a k).toLinearMap u)
    invFun := fun x => eMap (shiftMod_kB_equiv n a k).symm.toLinearMap
      ((eSubI_PB_equiv n (a + k)).symm x)
    left_inv := fun u => eSubI.ext (by
      change (shiftMod_kB_equiv n a k).symm
        (((eSubI_PB_equiv n (a + k)).symm (eSubI_PB_equiv n (a + k)
          (eMap (shiftMod_kB_equiv n a k).toLinearMap u))).val) = u.val
      rw [LinearEquiv.symm_apply_apply]
      exact (shiftMod_kB_equiv n a k).symm_apply_apply u.val)
    right_inv := fun x => by
      change eSubI_PB_equiv n (a + k) (eMap (shiftMod_kB_equiv n a k).toLinearMap
        (eMap (shiftMod_kB_equiv n a k).symm.toLinearMap ((eSubI_PB_equiv n (a + k)).symm x))) = x
      have h : eMap (shiftMod_kB_equiv n a k).toLinearMap
          (eMap (shiftMod_kB_equiv n a k).symm.toLinearMap ((eSubI_PB_equiv n (a + k)).symm x)) =
          (eSubI_PB_equiv n (a + k)).symm x := eSubI.ext (LinearEquiv.apply_symm_apply _ _)
      rw [h, LinearEquiv.apply_symm_apply]
    map_add' := fun u v => by rw [map_add, map_add]
    map_smul' := fun X u => by rw [map_smul, map_smul]; rfl }

noncomputable def kB_eP_pi3_equiv (n : ℕ) [NeZero n] (a k : ZMod n) :
    eSubI n (Fin 3 → ShiftMod n (kB n a) k) ≃ₗ[AMat n] (Fin 3 → EP n (a + k)) :=
  (eSubI_pi_equiv n (fun _ : Fin 3 => ShiftMod n (kB n a) k)).trans
    (LinearEquiv.piCongrRight fun _ => kB_eP_equiv n a k)

noncomputable def epD3 (n : ℕ) [NeZero n] (a : ZMod n) :
    EP n (a + 3) →ₗ[AMat n] (Fin 3 → EP n (a + 2)) :=
  (kB_eP_pi3_equiv n a 2).toLinearMap.comp
    ((eMap (d3B n (kB n a))).comp (kB_eP_equiv n a 3).symm.toLinearMap)

noncomputable def epD2 (n : ℕ) [NeZero n] (a : ZMod n) :
    (Fin 3 → EP n (a + 2)) →ₗ[AMat n] (Fin 3 → EP n (a + 1)) :=
  (kB_eP_pi3_equiv n a 1).toLinearMap.comp
    ((eMap (d2B n (kB n a))).comp (kB_eP_pi3_equiv n a 2).symm.toLinearMap)

noncomputable def epD1 (n : ℕ) [NeZero n] (a : ZMod n) :
    (Fin 3 → EP n (a + 1)) →ₗ[AMat n] EP n a :=
  (epCongr n (add_zero a)).toLinearMap.comp
    ((kB_eP_equiv n a 0).toLinearMap.comp
      ((eMap (d1B n (kB n a))).comp (kB_eP_pi3_equiv n a 1).symm.toLinearMap))

noncomputable def epMu (n : ℕ) [NeZero n] (a : ZMod n) :
    EP n a →ₗ[AMat n] eSubI n (kB n a) :=
  (eMap (muB n (kB n a))).comp
    ((kB_eP_equiv n a 0).symm.toLinearMap.comp
      (epCongr n (add_zero a)).symm.toLinearMap)

lemma epD3_injective (n : ℕ) [NeZero n] (a : ZMod n) : Function.Injective (epD3 n a) :=
  (kB_eP_pi3_equiv n a 2).injective.comp
    ((eMap_injective (d3B_injective n (kB n a))).comp (kB_eP_equiv n a 3).symm.injective)

lemma exact_epD3_epD2 (n : ℕ) [NeZero n] (a : ZMod n) : Function.Exact (epD3 n a) (epD2 n a) := by
  intro g
  have h := eMap_exact (exact_d3B_d2B n (kB n a)) ((kB_eP_pi3_equiv n a 2).symm g)
  constructor
  · intro hg
    have hg' : eMap (d2B n (kB n a)) ((kB_eP_pi3_equiv n a 2).symm g) = 0 :=
      (kB_eP_pi3_equiv n a 1).injective (by rw [map_zero]; exact hg)
    obtain ⟨u, hu⟩ := h.mp hg'
    refine ⟨kB_eP_equiv n a 3 u, ?_⟩
    change kB_eP_pi3_equiv n a 2 (eMap (d3B n (kB n a))
      ((kB_eP_equiv n a 3).symm (kB_eP_equiv n a 3 u))) = g
    rw [LinearEquiv.symm_apply_apply, hu, LinearEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    change kB_eP_pi3_equiv n a 1 (eMap (d2B n (kB n a))
      ((kB_eP_pi3_equiv n a 2).symm (kB_eP_pi3_equiv n a 2
        (eMap (d3B n (kB n a)) ((kB_eP_equiv n a 3).symm x))))) = 0
    rw [LinearEquiv.symm_apply_apply,
      (eMap_exact (exact_d3B_d2B n (kB n a)) _).mpr ⟨(kB_eP_equiv n a 3).symm x, rfl⟩, map_zero]

lemma exact_epD2_epD1 (n : ℕ) [NeZero n] (a : ZMod n) : Function.Exact (epD2 n a) (epD1 n a) := by
  intro g
  have h := eMap_exact (exact_d2B_d1B n (kB n a)) ((kB_eP_pi3_equiv n a 1).symm g)
  constructor
  · intro hg
    have hg' : eMap (d1B n (kB n a)) ((kB_eP_pi3_equiv n a 1).symm g) = 0 := by
      apply (kB_eP_equiv n a 0).injective
      rw [map_zero]
      have h1 : epCongr n (add_zero a)
          (kB_eP_equiv n a 0 (eMap (d1B n (kB n a)) ((kB_eP_pi3_equiv n a 1).symm g))) = 0 := hg
      exact (epCongr n (add_zero a)).injective (by rw [map_zero]; exact h1)
    obtain ⟨u, hu⟩ := h.mp hg'
    refine ⟨kB_eP_pi3_equiv n a 2 u, ?_⟩
    change kB_eP_pi3_equiv n a 1 (eMap (d2B n (kB n a))
      ((kB_eP_pi3_equiv n a 2).symm (kB_eP_pi3_equiv n a 2 u))) = g
    rw [LinearEquiv.symm_apply_apply, hu, LinearEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    have h0 : eMap (d1B n (kB n a)) ((kB_eP_pi3_equiv n a 1).symm (epD2 n a x)) = 0 := by
      change eMap (d1B n (kB n a)) ((kB_eP_pi3_equiv n a 1).symm (kB_eP_pi3_equiv n a 1
        (eMap (d2B n (kB n a)) ((kB_eP_pi3_equiv n a 2).symm x)))) = 0
      rw [LinearEquiv.symm_apply_apply]
      exact (eMap_exact (exact_d2B_d1B n (kB n a)) _).mpr ⟨_, rfl⟩
    change epCongr n (add_zero a)
      (kB_eP_equiv n a 0 (eMap (d1B n (kB n a)) ((kB_eP_pi3_equiv n a 1).symm (epD2 n a x)))) = 0
    rw [h0, map_zero, map_zero]

lemma exact_epD1_epMu (n : ℕ) [NeZero n] (a : ZMod n) : Function.Exact (epD1 n a) (epMu n a) := by
  intro x
  let e0 : EP n (a + 0) ≃ₗ[AMat n] EP n a := epCongr n (add_zero a)
  have h := eMap_exact (exact_d1B_muB n (kB n a)) ((kB_eP_equiv n a 0).symm (e0.symm x))
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := h.mp hx
    refine ⟨kB_eP_pi3_equiv n a 1 u, ?_⟩
    change e0 (kB_eP_equiv n a 0 (eMap (d1B n (kB n a))
      ((kB_eP_pi3_equiv n a 1).symm (kB_eP_pi3_equiv n a 1 u)))) = x
    rw [LinearEquiv.symm_apply_apply, hu,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · rintro ⟨g, rfl⟩
    change eMap (muB n (kB n a)) ((kB_eP_equiv n a 0).symm (e0.symm (e0 (kB_eP_equiv n a 0
      (eMap (d1B n (kB n a)) ((kB_eP_pi3_equiv n a 1).symm g)))))) = 0
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (eMap_exact (exact_d1B_muB n (kB n a)) _).mpr ⟨_, rfl⟩

lemma epMu_surjective (n : ℕ) [NeZero n] (a : ZMod n) : Function.Surjective (epMu n a) :=
  (eMap_surjective (muB_surjective n (kB n a))).comp
    ((kB_eP_equiv n a 0).symm.surjective.comp (epCongr n (add_zero a)).symm.surjective)

lemma epD1_surjective_of_not_idx (n : ℕ) [NeZero n] {a : ZMod n}
    (ha : 3 ∣ a.val ∧ a.val ≠ 0) : Function.Surjective (epD1 n a) := by
  have := subsingleton_eSubI_kB_of_not_idx n ha
  intro x
  exact (exact_epD1_epMu n a x).mp (Subsingleton.elim _ 0)

-- Explicit formula for epD3!
lemma epD3_apply_col (n : ℕ) [NeZero n] (a : ZMod n) (x : EP n (a + 3)) (j : Fin 3) (b : Idx n) :
    (epD3 n a x j).col b =
      match j with
      | 0 => algebraMap T (S n) (X 2 : T) * x.col b
      | 1 => -(algebraMap T (S n) (X 1 : T) * x.col b)
      | 2 => algebraMap T (S n) (X 0 : T) * x.col b := by
  let xPB : PB n (a + 3) := ((eSubI_PB_equiv n (a + 3)).symm x).val
  have hxPB_b : xPB.col b.1 = x.col b := by
    change (if hb : _ then x.col ⟨b.1, hb⟩ else 0) = x.col b
    rw [dif_pos b.2]
  fin_cases j
  · have h := DOpB_kB_formula n a 2 3 (by ring) 2 xPB b.1
    rw [hxPB_b] at h; exact h
  · have h := DOpB_kB_formula n a 2 3 (by ring) 1 xPB b.1
    rw [hxPB_b] at h
    change (shiftMod_kB_equiv n a 2 (-(DOpB n (kB n a) 2 3 (by ring) 1
      ((shiftMod_kB_equiv n a 3).symm xPB)))).col b.1 = _
    rw [map_neg]; exact congrArg Neg.neg h
  · have h := DOpB_kB_formula n a 2 3 (by ring) 0 xPB b.1
    rw [hxPB_b] at h; exact h

-- Applying (J →₀ -) to the 3-term exact sequence for EP n a (a ∉ Idx n)
lemma hasProjDimLE_finsupp_EP_step (n : ℕ) [NeZero n] {a : ZMod n} (J : Type)
    (ha : 3 ∣ a.val ∧ a.val ≠ 0)
    (ha1 : ¬ (3 ∣ (a + 1).val ∧ (a + 1).val ≠ 0))
    (ha2 : ¬ (3 ∣ (a + 2).val ∧ (a + 2).val ≠ 0))
    {d : ℕ}
    (h3 : HasProjectiveDimensionLE (ModuleCat.of (AMat n) (J →₀ EP n (a + 3))) d) :
    HasProjectiveDimensionLE (ModuleCat.of (AMat n) (J →₀ EP n a)) (d + 2) := by
  let f2 := Finsupp.mapRange.linearMap (α := J) (epD3 n a)
  let f1 := Finsupp.mapRange.linearMap (α := J) (epD2 n a)
  let f0 := Finsupp.mapRange.linearMap (α := J) (epD1 n a)
  have hf2 : Function.Injective f2 := by
    intro g₁ g₂ h; ext j; exact epD3_injective n a (congrArg (fun g => g j) h)
  have he21 : Function.Exact f2 f1 := by
    intro g; constructor
    · intro hg
      have hex : ∀ j : J, ∃ x : EP n (a + 3), epD3 n a x = g j := fun j =>
        (exact_epD3_epD2 n a (g j)).mp (congrArg (fun u => u j) hg)
      classical
      let h_fun : J → EP n (a + 3) := fun j => if g j = 0 then 0 else Classical.choose (hex j)
      have hsupp : ∀ j : J, h_fun j ≠ 0 → j ∈ g.support := by
        intro j hj
        rw [Finsupp.mem_support_iff]
        intro hg0; apply hj; simp [h_fun, hg0]
      let g0 : J →₀ EP n (a + 3) :=
        { support := g.support.filter (fun j => h_fun j ≠ 0)
          toFun := h_fun
          mem_support_toFun := fun j => by
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact hsupp j }
      refine ⟨g0, ?_⟩
      apply Finsupp.ext; intro j
      change epD3 n a (h_fun j) = g j
      by_cases h0 : g j = 0
      · simp [h_fun, h0]
      · simp only [h_fun, if_neg h0]; exact Classical.choose_spec (hex j)
    · rintro ⟨g0, rfl⟩
      apply Finsupp.ext; intro j
      exact (exact_epD3_epD2 n a _).mpr ⟨g0 j, rfl⟩
  have he10 : Function.Exact f1 f0 := by
    intro g; constructor
    · intro hg
      have hex : ∀ j : J, ∃ x : Fin 3 → EP n (a + 2), epD2 n a x = g j := fun j =>
        (exact_epD2_epD1 n a (g j)).mp (congrArg (fun u => u j) hg)
      classical
      let h_fun : J → (Fin 3 → EP n (a + 2)) :=
        fun j => if g j = 0 then 0 else Classical.choose (hex j)
      let g0 : J →₀ (Fin 3 → EP n (a + 2)) :=
        { support := g.support.filter (fun j => h_fun j ≠ 0)
          toFun := h_fun
          mem_support_toFun := fun j => by
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro hj; rw [Finsupp.mem_support_iff]; intro hg0; apply hj; simp [h_fun, hg0] }
      refine ⟨g0, ?_⟩
      apply Finsupp.ext; intro j
      change epD2 n a (h_fun j) = g j
      by_cases h0 : g j = 0
      · simp [h_fun, h0]
      · simp only [h_fun, if_neg h0]; exact Classical.choose_spec (hex j)
    · rintro ⟨g0, rfl⟩
      apply Finsupp.ext; intro j
      exact (exact_epD2_epD1 n a _).mpr ⟨g0 j, rfl⟩
  have hf0 : Function.Surjective f0 := by
    intro g
    have hex : ∀ j : J, ∃ x : Fin 3 → EP n (a + 1), epD1 n a x = g j := fun j =>
      epD1_surjective_of_not_idx n ha (g j)
    classical
    let h_fun : J → (Fin 3 → EP n (a + 1)) :=
      fun j => if g j = 0 then 0 else Classical.choose (hex j)
    let g0 : J →₀ (Fin 3 → EP n (a + 1)) :=
      { support := g.support.filter (fun j => h_fun j ≠ 0)
        toFun := h_fun
        mem_support_toFun := fun j => by
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro hj; rw [Finsupp.mem_support_iff]; intro hg0; apply hj; simp [h_fun, hg0] }
    refine ⟨g0, ?_⟩
    apply Finsupp.ext; intro j
    change epD1 n a (h_fun j) = g j
    by_cases h0 : g j = 0
    · simp [h_fun, h0]
    · simp only [h_fun, if_neg h0]; exact Classical.choose_spec (hex j)
  -- Show (J →₀ (Fin 3 → EP n (a + 2))) and (J →₀ (Fin 3 → EP n (a + 1))) are projective!
  have hproj_fin3 : ∀ (b : Idx n),
      Projective (ModuleCat.of (AMat n) (J →₀ (Fin 3 → EP n b.1))) := fun b => by
    let e : (Fin 3 → (J →₀ EP n b.1)) ≃ₗ[AMat n] (J →₀ (Fin 3 → EP n b.1)) :=
      { toFun := fun v =>
          Finsupp.mapRange.linearMap
            (LinearMap.single (AMat n) (fun _ : Fin 3 => EP n b.1) 0) (v 0) +
          Finsupp.mapRange.linearMap
            (LinearMap.single (AMat n) (fun _ : Fin 3 => EP n b.1) 1) (v 1) +
          Finsupp.mapRange.linearMap (LinearMap.single (AMat n) (fun _ : Fin 3 => EP n b.1) 2) (v 2)
        invFun := fun g i => Finsupp.mapRange.linearMap
          (LinearMap.proj (R := AMat n) (φ := fun _ : Fin 3 => EP n b.1) i) g
        left_inv := fun v => by
          ext i j
          fin_cases i <;> simp
        right_inv := fun g => by
          ext j i
          fin_cases i <;> simp
        map_add' := fun v₁ v₂ => by ext j i; fin_cases i <;> simp
        map_smul' := fun X v => by ext j i; fin_cases i <;> simp }
    refine projective_of_linearEquiv e ?_
    rw [projective_iff_hasProjectiveDimensionLT_one]
    exact hasProjDimLT_pi_fintype (fun _ : Fin 3 => J →₀ EP n b.1) 1 (fun _ =>
      projective_iff_hasProjectiveDimensionLT_one.mp (projective_finsupp_EP_of_idx n b J))
  have hp2 : HasProjectiveDimensionLE
      (ModuleCat.of (AMat n) (J →₀ (Fin 3 → EP n (a + 2)))) (d + 1) := by
    have := projective_iff_hasProjectiveDimensionLT_one.mp (hproj_fin3 ⟨a + 2, ha2⟩)
    exact hasProjectiveDimensionLT_of_ge _ 1 (d + 2) (by omega)
  have hp1 : HasProjectiveDimensionLE
      (ModuleCat.of (AMat n) (J →₀ (Fin 3 → EP n (a + 1)))) (d + 2) := by
    have := projective_iff_hasProjectiveDimensionLT_one.mp (hproj_fin3 ⟨a + 1, ha1⟩)
    exact hasProjectiveDimensionLT_of_ge _ 1 (d + 3) (by omega)
  exact hasProjDimLE_of_exact3 f2 f1 f0 hf2 he21 he10 hf0 h3 hp2 hp1

-- Arithmetic helper for n = 3 * m + 1 (m ≥ 1)
lemma idx_arith_3m1 (m : ℕ) (hm : 1 ≤ m) [NeZero (3 * m + 1)] :
    (¬ (3 ∣ (0 : ZMod (3 * m + 1)).val ∧ (0 : ZMod (3 * m + 1)).val ≠ 0)) ∧
    (¬ (3 ∣ (1 : ZMod (3 * m + 1)).val ∧ (1 : ZMod (3 * m + 1)).val ≠ 0)) ∧
    (¬ (3 ∣ (2 : ZMod (3 * m + 1)).val ∧ (2 : ZMod (3 * m + 1)).val ≠ 0)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ m →
      (3 ∣ ((3 * j : ℕ) : ZMod (3 * m + 1)).val ∧
        ((3 * j : ℕ) : ZMod (3 * m + 1)).val ≠ 0) ∧
      (¬ (3 ∣ (((3 * j : ℕ) : ZMod (3 * m + 1)) + 1).val ∧
        (((3 * j : ℕ) : ZMod (3 * m + 1)) + 1).val ≠ 0)) ∧
      (¬ (3 ∣ (((3 * j : ℕ) : ZMod (3 * m + 1)) + 2).val ∧
        (((3 * j : ℕ) : ZMod (3 * m + 1)) + 2).val ≠ 0))) := by
  let n := 3 * m + 1
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_natCast_of_lt (show 1 < 3 * m + 1 by omega)
  have h2 : (2 : ZMod n).val = 2 := ZMod.val_natCast_of_lt (show 2 < 3 * m + 1 by omega)
  refine ⟨by simp [ZMod.val_zero], by rw [h1]; omega, by rw [h2]; omega, ?_⟩
  intro j hj1 hjm
  have h3j : ((3 * j : ℕ) : ZMod n).val = 3 * j :=
    ZMod.val_natCast_of_lt (show 3 * j < 3 * m + 1 by omega)
  refine ⟨⟨by rw [h3j]; exact ⟨j, rfl⟩, by rw [h3j]; omega⟩, ?_, ?_⟩
  · by_cases hlt : j < m
    · have hv : (((3 * j : ℕ) : ZMod n) + 1).val = 3 * j + 1 := by
        rw [show ((3 * j : ℕ) : ZMod n) + 1 = ((3 * j + 1 : ℕ) : ZMod n) by push_cast; rfl]
        exact ZMod.val_natCast_of_lt (show 3 * j + 1 < 3 * m + 1 by omega)
      rw [hv]; omega
    · have hjm' : j = m := by omega
      rw [hjm']
      have hv : (((3 * m : ℕ) : ZMod n) + 1) = 0 := by
        rw [show ((3 * m : ℕ) : ZMod n) + 1 = ((n : ℕ) : ZMod n) by dsimp [n]; push_cast; rfl]
        exact ZMod.natCast_self n
      rw [hv, ZMod.val_zero]; simp
  · by_cases hlt : j < m
    · have hv : (((3 * j : ℕ) : ZMod n) + 2).val = 3 * j + 2 := by
        rw [show ((3 * j : ℕ) : ZMod n) + 2 = ((3 * j + 2 : ℕ) : ZMod n) by push_cast; rfl]
        exact ZMod.val_natCast_of_lt (show 3 * j + 2 < 3 * m + 1 by omega)
      rw [hv]; omega
    · have hjm' : j = m := by omega
      rw [hjm']
      have hv : (((3 * m : ℕ) : ZMod n) + 2) = 1 := by
        have h0 : (((3 * m : ℕ) : ZMod n) + 1) = 0 := by
          rw [show ((3 * m : ℕ) : ZMod n) + 1 = ((n : ℕ) : ZMod n) by dsimp [n]; push_cast; rfl]
          exact ZMod.natCast_self n
        calc ((3 * m : ℕ) : ZMod n) + 2 = (((3 * m : ℕ) : ZMod n) + 1) + 1 := by ring
          _ = 1 := by rw [h0, zero_add]
      rw [hv, h1]; omega

-- Upper bound: HasGlobalDimLE (AMat (3 * m + 1)) (2 * m + 3)!
lemma hasGlobalDimLE_AMat (m : ℕ) (hm : 1 ≤ m) [NeZero (3 * m + 1)] :
    OMA.S_mo_33173.HasGlobalDimLE (AMat (3 * m + 1)) (2 * m + 3) := by
  let n := 3 * m + 1
  have harith := idx_arith_3m1 m hm
  have hEP_all : ∀ (a : ZMod n) (J : Type),
      HasProjectiveDimensionLE (ModuleCat.of (AMat n) (J →₀ EP n a)) (2 * m) := by
    intro a J
    by_cases ha : ¬ (3 ∣ a.val ∧ a.val ≠ 0)
    · have := projective_iff_hasProjectiveDimensionLT_one.mp
        (projective_finsupp_EP_of_idx n ⟨a, ha⟩ J)
      exact hasProjectiveDimensionLT_of_ge _ 1 (2 * m + 1) (by omega)
    · push Not at ha
      rcases ha.1 with ⟨j, hj⟩
      have hj1 : 1 ≤ j := by omega
      have hjm : j ≤ m := by have := ZMod.val_lt a; omega
      have ha_eq : a = ((3 * j : ℕ) : ZMod n) := by
        rw [← ZMod.natCast_zmod_val a, hj]
      rw [ha_eq]
      -- Backward induction on r = m - j (0 ≤ r ≤ m - 1):
      have hind : ∀ r : ℕ, r < m →
          HasProjectiveDimensionLE (ModuleCat.of (AMat n) (J →₀ EP n ((3 * (m - r) : ℕ) : ZMod n)))
            (2 * (r + 1)) := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [Nat.sub_zero, zero_add, mul_one]
          have hstep := harith.2.2.2 m hm (le_refl m)
          have h3m3 : (((3 * m : ℕ) : ZMod n) + 3) = (2 : ZMod n) := by
            have h0 : (((3 * m : ℕ) : ZMod n) + 1) = 0 := by
              rw [show ((3 * m : ℕ) : ZMod n) + 1 = ((n : ℕ) : ZMod n) by dsimp [n]; push_cast; rfl]
              exact ZMod.natCast_self n
            calc ((3 * m : ℕ) : ZMod n) + 3 = (((3 * m : ℕ) : ZMod n) + 1) + 2 := by ring
              _ = 2 := by rw [h0, zero_add]
          have hpd2 : HasProjectiveDimensionLE
              (ModuleCat.of (AMat n) (J →₀ EP n (((3 * m : ℕ) : ZMod n) + 3))) 0 := by
            rw [h3m3]
            exact projective_iff_hasProjectiveDimensionLT_one.mp
              (projective_finsupp_EP_of_idx n ⟨2, harith.2.2.1⟩ J)
          exact hasProjDimLE_finsupp_EP_step n J hstep.1 hstep.2.1 hstep.2.2 hpd2
        | succ r ih =>
          intro hr
          have hprev := ih (by omega)
          have hj' : 1 ≤ m - (r + 1) ∧ m - (r + 1) ≤ m := by omega
          have hstep := harith.2.2.2 (m - (r + 1)) hj'.1 hj'.2
          have hadd3 : (((3 * (m - (r + 1)) : ℕ) : ZMod n) + 3) = ((3 * (m - r) : ℕ) : ZMod n) := by
            have hnat : 3 * (m - (r + 1)) + 3 = 3 * (m - r) := by omega
            rw [← hnat]; push_cast; rfl
          have hpd3 : HasProjectiveDimensionLE
              (ModuleCat.of (AMat n) (J →₀ EP n (((3 * (m - (r + 1)) : ℕ) : ZMod n) + 3)))
              (2 * (r + 1)) := by
            rw [hadd3]; exact hprev
          exact hasProjDimLE_finsupp_EP_step n J hstep.1 hstep.2.1 hstep.2.2 hpd3
      have hres := hind (m - j) (by omega)
      rw [show m - (m - j) = j by omega] at hres
      exact hasProjectiveDimensionLT_of_ge _ (2 * (m - j + 1) + 1) (2 * m + 1) (by omega)
  -- Now prove HasProjectiveDimensionLE N (2 * m + 3) for every N : ModuleCat.{0} (AMat n)!
  intro N
  let W := BeTensor n N
  have hShift_pd : ∀ k : ZMod n,
      HasProjectiveDimensionLE (ModuleCat.of (AMat n) (eSubI n (ShiftMod n W k))) (2 * m) := by
    intro k
    let : Module ℚ W := modQWOfB n W
    let e := eSubI_ShiftMod_equiv n W k
    refine hasProjDimLT_of_linearEquiv e.symm (2 * m + 1) ?_
    exact hasProjDimLT_pi_fintype _ (2 * m + 1) (fun c => hEP_all (c + k) _)
  have h3_pd := hShift_pd 3
  have h2_pd : HasProjectiveDimensionLE
      (ModuleCat.of (AMat n) (eSubI n (Fin 3 → ShiftMod n W 2))) (2 * m) := by
    let e := eSubI_pi_equiv n (fun _ : Fin 3 => ShiftMod n W 2)
    refine hasProjDimLT_of_linearEquiv e.symm (2 * m + 1) ?_
    exact hasProjDimLT_pi_fintype _ (2 * m + 1) (fun _ => hShift_pd 2)
  have h1_pd : HasProjectiveDimensionLE
      (ModuleCat.of (AMat n) (eSubI n (Fin 3 → ShiftMod n W 1))) (2 * m) := by
    let e := eSubI_pi_equiv n (fun _ : Fin 3 => ShiftMod n W 1)
    refine hasProjDimLT_of_linearEquiv e.symm (2 * m + 1) ?_
    exact hasProjDimLT_pi_fintype _ (2 * m + 1) (fun _ => hShift_pd 1)
  have h0_pd := hShift_pd 0
  have heW_pd : HasProjectiveDimensionLE (ModuleCat.of (AMat n) (eSubI n W)) (2 * m + 3) :=
    hasProjDimLE_of_exact4 (eMap (d3B n W)) (eMap (d2B n W)) (eMap (d1B n W)) (eMap (muB n W))
      (eMap_injective (d3B_injective n W))
      (eMap_exact (exact_d3B_d2B n W))
      (eMap_exact (exact_d2B_d1B n W))
      (eMap_exact (exact_d1B_muB n W))
      (eMap_surjective (muB_surjective n W))
      h3_pd h2_pd h1_pd h0_pd
  exact hasProjDimLT_of_linearEquiv (eSubI_BeTensor_equiv n N) (2 * m + 4) heW_pd

-- Lower bound: ¬ HasGlobalDimLE (AMat (3 * m + 1)) (2 * m + 2)!
lemma not_hasGlobalDimLE_AMat (m : ℕ) (hm : 1 ≤ m) [NeZero (3 * m + 1)] :
    ¬ OMA.S_mo_33173.HasGlobalDimLE (AMat (3 * m + 1)) (2 * m + 2) := by
  let n := 3 * m + 1
  have harith := idx_arith_3m1 m hm
  intro hgl
  -- Apply hgl to eSubI n (kB n 0)
  have hk0 : HasProjectiveDimensionLT (ModuleCat.of (AMat n) (eSubI n (kB n 0))) (2 * m + 3) :=
    hgl (ModuleCat.of (AMat n) (eSubI n (kB n 0)))
  -- Step 1: 3 projective steps along Koszul resolution of eSubI n (kB n 0) → pd(EP n 3) < 2*m!
  have hEP3 : HasProjectiveDimensionLT (ModuleCat.of (AMat n) (EP n 3)) (2 * m) := by
    have h0_eq : (0 + 3 : ZMod n) = 3 := zero_add 3
    have h1_eq : (0 + 1 : ZMod n) = 1 := zero_add 1
    have h2_eq : (0 + 2 : ZMod n) = 2 := zero_add 2
    have hP0 : Projective (ModuleCat.of (AMat n) (EP n 0)) :=
      projective_EP_of_idx n ⟨0, harith.1⟩
    have hP1 : Projective (ModuleCat.of (AMat n) (Fin 3 → EP n (0 + 1))) := by
      rw [h1_eq]; exact projective_fin3_EP_of_idx n ⟨1, harith.2.1⟩
    have hP2 : Projective (ModuleCat.of (AMat n) (Fin 3 → EP n (0 + 2))) := by
      rw [h2_eq]; exact projective_fin3_EP_of_idx n ⟨2, harith.2.2.1⟩
    have hk0' : HasProjectiveDimensionLT (ModuleCat.of (AMat n) (eSubI n (kB n 0)))
        (2 * m - 1 + 4) := by
      rwa [show 2 * m - 1 + 4 = 2 * m + 3 by omega]
    have hsh := hasProjDimLT_shift3_of_exact4_proj
      (epD3 n 0) (epD2 n 0) (epD1 n 0) (epMu n 0)
      (epD3_injective n 0) (exact_epD3_epD2 n 0) (exact_epD2_epD1 n 0)
      (exact_epD1_epMu n 0) (epMu_surjective n 0) hP2 hP1 hP0 (r := 2 * m - 1) hk0'
    rw [h0_eq] at hsh
    rwa [show 2 * m - 1 + 1 = 2 * m by omega] at hsh
  -- Step 2: Forward induction on j = 1, ..., m: pd(EP n (3*j)) < 2*(m - j) + 2!
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      HasProjectiveDimensionLT (ModuleCat.of (AMat n) (EP n ((3 * j : ℕ) : ZMod n)))
        (2 * (m - j) + 2) := by
    intro j hj1
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjm
      by_cases hj0 : j = 0
      · subst hj0
        have h3 : ((3 * 1 : ℕ) : ZMod n) = 3 := by norm_num
        rw [h3, show 2 * (m - 1) + 2 = 2 * m by omega]
        exact hEP3
      · have hprev := ih (by omega) (by omega)
        have hstep := harith.2.2.2 j (by omega) (by omega)
        have hP1 : Projective (ModuleCat.of (AMat n) (Fin 3 → EP n (((3 * j : ℕ) : ZMod n) + 1))) :=
          projective_fin3_EP_of_idx n ⟨_, hstep.2.1⟩
        have hP2 : Projective (ModuleCat.of (AMat n) (Fin 3 → EP n (((3 * j : ℕ) : ZMod n) + 2))) :=
          projective_fin3_EP_of_idx n ⟨_, hstep.2.2⟩
        have hprev' : HasProjectiveDimensionLT
            (ModuleCat.of (AMat n) (EP n ((3 * j : ℕ) : ZMod n)))
            (2 * (m - (j + 1)) + 1 + 3) := by
          rwa [show 2 * (m - (j + 1)) + 1 + 3 = 2 * (m - j) + 2 by omega]
        have hsh := hasProjDimLT_shift2_of_exact3_proj
          (epD3 n ((3 * j : ℕ) : ZMod n)) (epD2 n ((3 * j : ℕ) : ZMod n))
          (epD1 n ((3 * j : ℕ) : ZMod n))
          (epD3_injective n _) (exact_epD3_epD2 n _) (exact_epD2_epD1 n _)
          (epD1_surjective_of_not_idx n hstep.1) hP2 hP1
          (r := 2 * (m - (j + 1)) + 1) hprev'
        have hadd3 : (((3 * j : ℕ) : ZMod n) + 3) = ((3 * (j + 1) : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hadd3] at hsh
        exact hsh
  have hEP3m : HasProjectiveDimensionLT
      (ModuleCat.of (AMat n) (EP n ((3 * m : ℕ) : ZMod n))) 2 := by
    have := hind m hm (le_refl m)
    simpa using this
  -- Step 3: At j = m, epD3 n (3*m) has an AMat-linear left inverse ρ!
  have hstep_m := harith.2.2.2 m hm (le_refl m)
  have hP0_m : Projective (ModuleCat.of (AMat n) (Fin 3 → EP n (((3 * m : ℕ) : ZMod n) + 1))) :=
    projective_fin3_EP_of_idx n ⟨_, hstep_m.2.1⟩
  obtain ⟨ρ, hρ⟩ := exists_left_inverse_of_exact3_pdLT_two
    (epD3 n ((3 * m : ℕ) : ZMod n)) (epD2 n ((3 * m : ℕ) : ZMod n))
    (epD1 n ((3 * m : ℕ) : ZMod n))
    (epD3_injective n _) (exact_epD3_epD2 n _) (exact_epD2_epD1 n _)
    (epD1_surjective_of_not_idx n hstep_m.1) hP0_m hEP3m
  -- Step 4: Evaluate ρ(epD3 e2) = e2 using AMat-linearity to get 1 = x2*s0 - x1*s1 + x0*s2!
  have h3m2 : (((3 * m : ℕ) : ZMod n) + 2) = (1 : ZMod n) := by
    have h0 : (((3 * m : ℕ) : ZMod n) + 1) = 0 := by
      rw [show ((3 * m : ℕ) : ZMod n) + 1 = ((n : ℕ) : ZMod n) by dsimp [n]; push_cast; rfl]
      exact ZMod.natCast_self n
    calc ((3 * m : ℕ) : ZMod n) + 2 = (((3 * m : ℕ) : ZMod n) + 1) + 1 := by ring
      _ = 1 := by rw [h0, zero_add]
  have h3m3 : (((3 * m : ℕ) : ZMod n) + 3) = (2 : ZMod n) := by
    calc ((3 * m : ℕ) : ZMod n) + 3 = (((3 * m : ℕ) : ZMod n) + 2) + 1 := by ring
      _ = 2 := by rw [h3m2]; ring
  let idx1 : Idx n := ⟨1, harith.2.1⟩
  let idx2 : Idx n := ⟨2, harith.2.2.1⟩
  let e1 : EP n (((3 * m : ℕ) : ZMod n) + 2) :=
    ⟨fun b => if b = idx1 then 1 else 0, fun b => by
      by_cases h : b = idx1
      · subst h; rw [if_pos rfl, h3m2, show idx1.1 - 1 = 0 by simp [idx1]]; exact one_mem_Sa_zero n
      · rw [if_neg h]; exact Submodule.zero_mem _⟩
  let e2 : EP n (((3 * m : ℕ) : ZMod n) + 3) :=
    ⟨fun b => if b = idx2 then 1 else 0, fun b => by
      by_cases h : b = idx2
      · subst h; rw [if_pos rfl, h3m3, show idx2.1 - 2 = 0 by simp [idx2]]; exact one_mem_Sa_zero n
      · rw [if_neg h]; exact Submodule.zero_mem _⟩
  let mkE21 : ∀ (s : S n), s ∈ Sa n 1 → AMat n := fun s hs =>
    ⟨fun b c => if b = idx2 ∧ c = idx1 then s else 0, fun b c => by
      by_cases h : b = idx2 ∧ c = idx1
      · rw [if_pos h, h.1, h.2]
        change s ∈ Sa n ((2 : ZMod n) - 1)
        rw [show (2 : ZMod n) - 1 = 1 by ring]
        exact hs
      · rw [if_neg h]; exact Submodule.zero_mem _⟩
  have hxi : ∀ i : Fin 3, algebraMap T (S n) (X i : T) ∈ Sa n 1 := fun i => by
    simpa using X_pow_mem_Sa n i 1
  let E0 : AMat n := mkE21 (algebraMap T (S n) (X 2 : T)) (hxi 2)
  let E1 : AMat n := mkE21 (-(algebraMap T (S n) (X 1 : T))) (Submodule.neg_mem _ (hxi 1))
  let E2 : AMat n := mkE21 (algebraMap T (S n) (X 0 : T)) (hxi 0)
  let s0 : Fin 3 → EP n (((3 * m : ℕ) : ZMod n) + 2) := Pi.single (0 : Fin 3) e1
  let s1 : Fin 3 → EP n (((3 * m : ℕ) : ZMod n) + 2) := Pi.single (1 : Fin 3) e1
  let s2 : Fin 3 → EP n (((3 * m : ℕ) : ZMod n) + 2) := Pi.single (2 : Fin 3) e1
  have hd3_eq : epD3 n ((3 * m : ℕ) : ZMod n) e2 = E0 • s0 + E1 • s1 + E2 • s2 := by
    funext j; apply EP.ext; funext b
    have hmul_e1 : ∀ (s : S n) (hs : s ∈ Sa n 1),
        (mkE21 s hs • e1).col b = if b = idx2 then s else 0 := fun s hs => by
      change (∑ c : Idx n, (if b = idx2 ∧ c = idx1 then s else 0) * (if c = idx1 then 1 else 0)) = _
      rw [Finset.sum_eq_single idx1]
      · by_cases hb : b = idx2 <;> simp [hb]
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [epD3_apply_col]
    fin_cases j
    · change algebraMap T (S n) (X 2 : T) * (if b = idx2 then 1 else 0) =
        (E0 • e1).col b + (E1 • (0 : EP n _)).col b + (E2 • (0 : EP n _)).col b
      rw [smul_zero, smul_zero, hmul_e1 _ (hxi 2)]
      change algebraMap T (S n) (X 2 : T) * (if b = idx2 then 1 else 0) =
        (if b = idx2 then algebraMap T (S n) (X 2 : T) else 0) + 0 + 0
      by_cases hb : b = idx2 <;> simp [hb]
    · change -(algebraMap T (S n) (X 1 : T) * (if b = idx2 then 1 else 0)) =
        (E0 • (0 : EP n _)).col b + (E1 • e1).col b + (E2 • (0 : EP n _)).col b
      rw [smul_zero, smul_zero, hmul_e1 _ (Submodule.neg_mem _ (hxi 1))]
      change -(algebraMap T (S n) (X 1 : T) * (if b = idx2 then 1 else 0)) =
        0 + (if b = idx2 then -(algebraMap T (S n) (X 1 : T)) else 0) + 0
      by_cases hb : b = idx2 <;> simp [hb]
    · change algebraMap T (S n) (X 0 : T) * (if b = idx2 then 1 else 0) =
        (E0 • (0 : EP n _)).col b + (E1 • (0 : EP n _)).col b + (E2 • e1).col b
      rw [smul_zero, smul_zero, hmul_e1 _ (hxi 0)]
      change algebraMap T (S n) (X 0 : T) * (if b = idx2 then 1 else 0) =
        0 + 0 + (if b = idx2 then algebraMap T (S n) (X 0 : T) else 0)
      by_cases hb : b = idx2 <;> simp [hb]
  have h1 := hρ e2
  rw [hd3_eq, map_add, map_add, map_smul, map_smul, map_smul] at h1
  have hcol := congr_fun (congrArg EP.col h1) idx2
  have hE_col : ∀ (s : S n) (hs : s ∈ Sa n 1) (x : EP n (((3 * m : ℕ) : ZMod n) + 3)),
      (mkE21 s hs • x).col idx2 = s * x.col idx1 := fun s hs x => by
    change (∑ c : Idx n, (if idx2 = idx2 ∧ c = idx1 then s else 0) * x.col c) = s * x.col idx1
    rw [Finset.sum_eq_single idx1]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change (E0 • ρ s0).col idx2 + (E1 • ρ s1).col idx2 + (E2 • ρ s2).col idx2 =
      (if idx2 = idx2 then 1 else 0) at hcol
  rw [if_pos rfl, hE_col _ (hxi 2), hE_col _ (Submodule.neg_mem _ (hxi 1)),
    hE_col _ (hxi 0)] at hcol
  have hev := congr_arg (eval0S n) hcol
  have hX0 : ∀ i : Fin 3, (X i : T).coeff 0 = 0 := fun i => by
    rw [MvPolynomial.coeff_X, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
  simp only [map_add, map_mul, map_neg, map_one, eval0S_algMap, hX0,
    neg_zero, zero_mul, add_zero] at hev
  norm_num at hev

-- Transport HasGlobalDimLE across RingEquiv
lemma hasGlobalDimLE_of_ringEquiv {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) (d : ℕ)
    (h : OMA.S_mo_33173.HasGlobalDimLE A d) : OMA.S_mo_33173.HasGlobalDimLE B d := by
  intro N
  let : Module A N := Module.compHom N e.toRingHom
  have hN : HasProjectiveDimensionLE (ModuleCat.of A N) d := h (ModuleCat.of A N)
  have : RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) :=
    RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e) :=
    RingHomInvPair.of_ringEquiv e.symm
  let e' : (ModuleCat.of A N) ≃ₛₗ[RingHomClass.toRingHom e] N :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e e' d

end ProjDimFinale

end MO33173Work

-- ============================================================================
-- FINAL THEOREM
-- ============================================================================

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33173.main) := by
  intro hmain
  have hmodel : ∀ (m : ℕ), 1 ≤ m →
      let n := 3 * m + 1
      have : NeZero n := ⟨by omega⟩
      OMA.S_mo_33173.HasGlobalDimLE
        (Module.End (MO33173Work.R n) (MO33173Work.MMod n)) (2 * m + 3) ∧
      ¬ OMA.S_mo_33173.HasGlobalDimLE
        (Module.End (MO33173Work.R n) (MO33173Work.MMod n)) (2 * m + 2) := by
    intro m hm
    let n := 3 * m + 1
    have : NeZero n := ⟨by omega⟩
    let e := (MO33173Work.endEquivAMat n).toRingEquiv
    refine ⟨MO33173Work.hasGlobalDimLE_of_ringEquiv e.symm (2 * m + 3)
        (MO33173Work.hasGlobalDimLE_AMat m hm), ?_⟩
    intro hle
    exact MO33173Work.not_hasGlobalDimLE_AMat m hm
      (MO33173Work.hasGlobalDimLE_of_ringEquiv e (2 * m + 2) hle)
  have hsetup : ∀ (m : ℕ), 1 ≤ m →
      let n := 3 * m + 1
      have : NeZero n := ⟨by omega⟩
      IsNoetherianRing (MO33173Work.R n) ∧
      IsIntegrallyClosed (MO33173Work.R n) ∧
      ringKrullDim (MO33173Work.R n) = (3 : WithBot ℕ∞) ∧
      OMA.S_mo_33173.IsMaximalCohenMacaulay (MO33173Work.R n) (MO33173Work.R n) 3 ∧
      Module.Finite (MO33173Work.R n) (MO33173Work.MMod n) ∧
      Function.Bijective (Module.Dual.eval (MO33173Work.R n) (MO33173Work.MMod n)) ∧
      OMA.S_mo_33173.IsMaximalCohenMacaulay (MO33173Work.R n)
        (Module.End (MO33173Work.R n) (MO33173Work.MMod n)) 3 := by
    intro m hm
    let n := 3 * m + 1
    have hn : 0 < n := by omega
    have : NeZero n := ⟨by omega⟩
    have hrs_mem : ∀ r ∈ MO33173Work.rsList n, r ∈ IsLocalRing.maximalIdeal (MO33173Work.R n) := by
      intro r hr
      simp only [MO33173Work.rsList, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact MO33173Work.xnR_mem_maximalIdeal n hn _
    exact ⟨MO33173Work.isNoetherianRing_R n,
      MO33173Work.isIntegrallyClosed_R n,
      MO33173Work.ringKrullDim_R_eq_three n hn,
      ⟨MO33173Work.rsList n, rfl, hrs_mem, MO33173Work.isRegular_R n hn⟩,
      MO33173Work.isFinite_MMod n hn,
      MO33173Work.dual_eval_bijective_MMod n,
      ⟨MO33173Work.rsList n, rfl, hrs_mem, MO33173Work.isRegular_End_MMod n hn⟩⟩
  rcases hmain with hQ1 | hQ2
  · -- Refute Q1 using m = 1 (n = 4, gl.dim = 5 ≠ 3)
    have hs := hsetup 1 (le_refl 1)
    have hm := hmodel 1 (le_refl 1)
    have : NeZero (3 * 1 + 1) := ⟨by omega⟩
    have := hs.1
    have := hs.2.1
    have := hs.2.2.2.2.1
    have hEq := hQ1 3 (by omega) (MO33173Work.R 4) hs.2.2.1 hs.2.2.2.1
      (MO33173Work.MMod 4) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2 ⟨5, hm.1⟩
    apply hm.2
    intro N
    have h3 : CategoryTheory.HasProjectiveDimensionLE N 3 := hEq.1 N
    exact CategoryTheory.hasProjectiveDimensionLT_of_ge N 4 5 (by omega)
  · -- Refute Q2 using m = max 1 B (n = 3*m + 1, gl.dim = 2*m + 3 > 2*m + 2 ≥ B)
    obtain ⟨B, hB⟩ := hQ2 3 (by omega)
    let m := max 1 B
    have hm1 : 1 ≤ m := le_max_left 1 B
    have hBm : B ≤ 2 * m + 2 := by omega
    have hs := hsetup m hm1
    have hm := hmodel m hm1
    have : NeZero (3 * m + 1) := ⟨by omega⟩
    have := hs.1
    have := hs.2.1
    have := hs.2.2.2.2.1
    have hleB := hB (MO33173Work.R (3 * m + 1)) hs.2.2.1 hs.2.2.2.1
      (MO33173Work.MMod (3 * m + 1)) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2 ⟨2 * m + 3, hm.1⟩
    apply hm.2
    intro N
    have hNB : CategoryTheory.HasProjectiveDimensionLE N B := hleB N
    exact CategoryTheory.hasProjectiveDimensionLT_of_ge N (B + 1) (2 * m + 3) (by omega)

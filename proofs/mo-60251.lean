import OMAStatements.S_mo_60251

open OMA.S_mo_60251 MvPolynomial

namespace OMA.P60251

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The homogenization of `m`, in the variables `i` and `j`. -/
noncomputable def form {r : ℕ} (i j : Fin (r + 1)) (m : Polynomial K) : MvPolynomial (Fin (r + 1)) K :=
  ∑ k ∈ Finset.range (m.natDegree + 1), C (m.coeff k) * X i ^ (m.natDegree - k) * X j ^ k

theorem form_hom {r : ℕ} (i j : Fin (r + 1)) (m : Polynomial K) :
    (form i j m).IsHomogeneous m.natDegree := by
  apply IsHomogeneous.sum
  intro k hk
  have hk' : k ≤ m.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have := (isHomogeneous_C_mul_X_pow (m.coeff k) i (m.natDegree - k)).mul (isHomogeneous_X_pow j k)
  rwa [Nat.sub_add_cancel hk'] at this

theorem form_eval {r : ℕ} {i j : Fin (r + 1)} (hij : i ≠ j) (m : Polynomial K) :
    eval (Pi.single j (1 : K) : Fin (r + 1) → K) (form i j m) = m.leadingCoeff := by
  rw [form, map_sum, Finset.sum_eq_single m.natDegree]
  · simp
  · intro k hk hne
    have hnk : m.natDegree - k ≠ 0 := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    simp [Pi.single_apply, hij, zero_pow hnk]
  · intro h
    exact absurd (Finset.self_mem_range_succ _) h

theorem form_aeval {r : ℕ} (i j : Fin (r + 1)) (m : Polynomial K) (v : Fin (r + 1) → L) (hv : v i ≠ 0) :
    aeval v (form i j m) = v i ^ m.natDegree * Polynomial.aeval (v j / v i) m := by
  rw [form, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, div_pow]
  have : v i ^ m.natDegree = v i ^ (m.natDegree - k) * v i ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [this]
  field_simp

theorem not_mem {r : ℕ} (v : Fin (r + 1) → L) {i j : Fin (r + 1)} (hij : i ≠ j) (hv : v i ≠ 0)
    (ht : IsIntegral K (v j / v i)) (d : ℕ) (hd : (minpoly K (v j / v i)).natDegree ≤ d) :
    v ∉ Omega K L r d := by
  rintro ⟨_, h⟩
  have hmon : (minpoly K (v j / v i)).Monic := minpoly.monic ht
  apply h (X i ^ (d - (minpoly K (v j / v i)).natDegree) * form i j (minpoly K (v j / v i)))
  · have := (isHomogeneous_X_pow i (d - (minpoly K (v j / v i)).natDegree)).mul
      (form_hom (K := K) i j (minpoly K (v j / v i)))
    rwa [Nat.sub_add_cancel hd] at this
  · refine mul_ne_zero (pow_ne_zero _ (X_ne_zero i)) ?_
    intro h0
    have := form_eval (K := K) hij (minpoly K (v j / v i))
    rw [h0, map_zero, hmon.leadingCoeff] at this
    exact zero_ne_one this
  · rw [map_mul, form_aeval i j _ v hv, minpoly.aeval, mul_zero, mul_zero]

theorem bin_decomp {d : ℕ} (F : MvPolynomial (Fin 2) K) (hF : F.IsHomogeneous d) :
    F = ∑ k ∈ Finset.range (d + 1),
      monomial (Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single (1 : Fin 2) k)
        (coeff (Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single (1 : Fin 2) k) F) := by
  have hsub : F.support ⊆ (Finset.range (d + 1)).image
      (fun k => Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single (1 : Fin 2) k) := by
    intro s hs
    have hdeg : s.degree = d := by
      by_contra hne
      exact (mem_support_iff.mp hs) (hF.coeff_eq_zero hne)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
    refine Finset.mem_image.mpr ⟨s 1, Finset.mem_range.mpr (by omega), ?_⟩
    ext a
    fin_cases a <;> simp [Finsupp.single_apply] <;> omega
  conv_lhs => rw [F.as_sum]
  rw [Finset.sum_subset hsub (fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]),
    Finset.sum_image]
  intro a _ b _ hab
  have := congrArg (fun f => f (1 : Fin 2)) hab
  simpa using this

theorem bin_aeval {d : ℕ} (F : MvPolynomial (Fin 2) K) (hF : F.IsHomogeneous d) (v : Fin 2 → L) :
    aeval v F = ∑ k ∈ Finset.range (d + 1),
      algebraMap K L (coeff (Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single (1 : Fin 2) k) F) *
        (v 0 ^ (d - k) * v 1 ^ k) := by
  conv_lhs => rw [bin_decomp F hF]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp

theorem mem_of_lt (t : L) (ht : IsIntegral K t) (d : ℕ) (hd : d < (minpoly K t).natDegree) :
    (![1, t] : Fin 2 → L) ∈ Omega K L 1 d := by
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun F hF hF0 h0 => ?_⟩
  let c : ℕ → K := fun k => coeff (Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single (1 : Fin 2) k) F
  let p : Polynomial K := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (c k)
  have hev : aeval (![1, t] : Fin 2 → L) F = Polynomial.aeval t p := by
    rw [bin_aeval F hF]
    simp [p, c, map_sum, Polynomial.aeval_monomial]
  have hpt : Polynomial.aeval t p = 0 := by
    rw [← hev]
    exact h0
  have hcoeff : ∀ k ∈ Finset.range (d + 1), p.coeff k = c k := by
    intro k hk
    simp [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, hk, Finset.mem_range.mp hk]
  have hp0 : p ≠ 0 := by
    intro hp
    apply hF0
    rw [bin_decomp F hF]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hcoeff k hk
    rw [hp, Polynomial.coeff_zero] at this
    show monomial _ (c k) = 0
    rw [← this, monomial_zero]
  have hdeg : p.natDegree ≤ d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have h1 := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t hp0 hpt)
  omega

theorem part1 (r : ℕ) (v : Fin (r + 1) → L) : v ∈ Omega K L r 1 ↔ LinearIndependent K v := by
  constructor
  · rintro ⟨_, h⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    apply h (∑ j, C (g j) * X j)
    · exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (g j) j
    · intro h0
      have := congrArg (eval (Pi.single i (1 : K) : Fin (r + 1) → K)) h0
      simp [Pi.single_apply] at this
      exact hgi this
    · simpa [map_sum, Algebra.smul_def] using hg
  · intro hli
    refine ⟨fun h => hli.ne_zero 0 (by simp [h]), fun F hF hF0 h0 => hF0 ?_⟩
    have hmem : F ∈ homogeneousSubmodule (Fin (r + 1)) K 1 := (mem_homogeneousSubmodule 1 F).mpr hF
    rw [homogeneousSubmodule_one_eq_span_X] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    have hsum : ∑ i, c i • v i = 0 := by
      rw [← hc, map_sum] at h0
      simpa [Algebra.smul_def] using h0
    have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp hli c hsum
    rw [← hc]
    simp [hc0]

theorem part2 (r d : ℕ) : Omega K L r (d + 1) ⊆ Omega K L r d := by
  rintro v ⟨hv, h⟩
  refine ⟨hv, fun F hF hF0 h0 => h (F * X 0) ?_ ?_ ?_⟩
  · exact hF.mul (isHomogeneous_X (R := K) 0)
  · exact mul_ne_zero hF0 (X_ne_zero _)
  · rw [map_mul, h0, zero_mul]

theorem part3 (t : L) (ht : IsIntegral K t) (d : ℕ) :
    ![1, t] ∈ Omega K L 1 d ↔ d < (minpoly K t).natDegree := by
  constructor
  · intro hmem
    by_contra hle
    push Not at hle
    have h1 : (![1, t] : Fin (1 + 1) → L) 0 = 1 := by simp
    have h2 : (![1, t] : Fin (1 + 1) → L) 1 = t := by simp
    have key := not_mem (K := K) (![1, t] : Fin (1 + 1) → L) (i := 0) (j := 1) (by decide)
      (by rw [h1]; exact one_ne_zero)
    rw [h1, h2, div_one] at key
    exact key ht d hle hmem
  · intro hd
    exact mem_of_lt t ht d hd

theorem part4 (halg : Algebra.IsAlgebraic K L) (r : ℕ) (hr : 1 ≤ r) : ⋂ d, Omega K L r d = ∅ := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  ext v
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hall
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact (hall 0).1 (funext h)
  obtain ⟨j, hj⟩ := exists_ne i
  have ht : IsIntegral K (v j / v i) :=
    (@Algebra.IsAlgebraic.isAlgebraic K L _ _ _ halg (v j / v i)).isIntegral
  exact not_mem v (Ne.symm hj) hi ht _ le_rfl (hall _)

end OMA.P60251

theorem OMA.solution : type_of% @OMA.S_mo_60251.main := by
  intro K L _ _ _
  exact ⟨OMA.P60251.part1, OMA.P60251.part2, OMA.P60251.part3, OMA.P60251.part4⟩

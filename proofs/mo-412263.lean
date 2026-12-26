import OMAStatements.S_mo_412263
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_412263

lemma eval_smul_hom {K : Type} [Field K] {σ : Type} [Fintype σ] {F : MvPolynomial σ K} {e : ℕ}
    (hF : F.IsHomogeneous e) (c : K) (x : σ → K) : eval (c • x) F = c ^ e * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsum : ∑ i, s i = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hF (mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hsum]
  ring

lemma poly_eval_aeval {K : Type} [Field K] {σ : Type} (F : MvPolynomial σ K)
    (g : σ → Polynomial K) (u : K) :
    (aeval g F).eval u = eval (fun i => (g i).eval u) F := by
  induction F using MvPolynomial.induction_on <;> simp_all

lemma mv_eval_aeval {K : Type} [Field K] {σ τ : Type} (F : MvPolynomial σ K)
    (g : σ → MvPolynomial τ K) (u : τ → K) :
    eval u (aeval g F) = eval (fun i => eval u (g i)) F := by
  induction F using MvPolynomial.induction_on <;> simp_all

lemma root_or_const {K : Type} [Field K] [IsAlgClosed K] {σ : Type} (F : MvPolynomial σ K)
    (g : σ → Polynomial K) :
    (∃ u, eval (fun i => (g i).eval u) F = 0) ∨ ∃ c, ∀ u, eval (fun i => (g i).eval u) F = c := by
  by_cases hd : (aeval g F).degree = 0
  · right
    refine ⟨(aeval g F).coeff 0, fun u => ?_⟩
    rw [← poly_eval_aeval]
    nth_rw 1 [Polynomial.eq_C_of_degree_eq_zero hd]
    simp
  · left
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨u, by rw [← poly_eval_aeval]; exact hu⟩

lemma exists_zero {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {m e : ℕ}
    {F : MvPolynomial (Fin (m + 1 + 1)) K} (hF : F.IsHomogeneous e) (he : 0 < e) :
    ∃ x : Fin (m + 1 + 1) → K, x ≠ 0 ∧ eval x F = 0 := by
  let z : K → Fin (m + 1 + 1) → K := fun u i => if i = 0 then u else if i = 1 then 1 else 0
  let y : K → Fin (m + 1 + 1) → K := fun v i => if i = 0 then 1 else if i = 1 then v else 0
  have ez : ∀ u, (fun i => (if i = 0 then Polynomial.X else if i = 1 then 1 else 0 :
      Polynomial K).eval u) = z u := by
    intro u; funext i; simp only [z]; split_ifs <;> simp
  have ey : ∀ u, (fun i => (if i = 0 then 1 else if i = 1 then Polynomial.X else 0 :
      Polynomial K).eval u) = y u := by
    intro u; funext i; simp only [y]; split_ifs <;> simp
  have hz1 : ∀ u, z u ≠ 0 := fun u h => by
    have := congrFun h 1; simp [z] at this
  have hy0 : ∀ u, y u ≠ 0 := fun u h => by
    have := congrFun h 0; simp [y] at this
  rcases root_or_const F (fun i => (if i = 0 then Polynomial.X else if i = 1 then 1 else 0 :
      Polynomial K)) with ⟨u, hu⟩ | ⟨c1, hc1⟩
  · exact ⟨z u, hz1 u, by rw [ez] at hu; exact hu⟩
  rcases root_or_const F (fun i => (if i = 0 then 1 else if i = 1 then Polynomial.X else 0 :
      Polynomial K)) with ⟨u, hu⟩ | ⟨c2, hc2⟩
  · exact ⟨y u, hy0 u, by rw [ey] at hu; exact hu⟩
  simp only [ez] at hc1
  simp only [ey] at hc2
  by_cases h0 : c1 = 0
  · exact ⟨z 0, hz1 0, by rw [hc1, h0]⟩
  exfalso
  have e1 : z 1 = y 1 := rfl
  have e2 : y 2 = (2 : K) • z (1 / 2) := by
    funext i; simp only [y, z, Pi.smul_apply, smul_eq_mul]; split_ifs <;> norm_num
  have h1 := hc2 1
  rw [← e1, hc1] at h1
  have h2 := hc2 2
  rw [e2, eval_smul_hom hF, hc1, ← h1] at h2
  have h3 : (2 : K) ^ e = 1 := mul_right_cancel₀ h0 (h2.trans (one_mul c1).symm)
  have h4 : ((2 ^ e : ℕ) : K) = ((1 : ℕ) : K) := by push_cast; exact h3
  have h5 := Nat.cast_injective h4
  have := Nat.one_lt_two_pow he.ne'
  omega

lemma natDeg_aeval_le {K : Type} [Field K] {σ : Type} [Fintype σ] {F : MvPolynomial σ K}
    {e D : ℕ} (hF : F.IsHomogeneous e) (g : σ → Polynomial K)
    (hg : ∀ i, (g i).natDegree ≤ D) : (aeval g F).natDegree ≤ D * e := by
  rw [aeval_def, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  have hsum : ∑ i, s i = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hF (mem_support_iff.mp hs)
  calc _ ≤ (∏ i, g i ^ s i).natDegree := by
        rw [Polynomial.algebraMap_eq]; exact Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ i, (g i ^ s i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i, s i * D := Finset.sum_le_sum fun i _ =>
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i))
    _ = D * e := by rw [← Finset.sum_mul, hsum, mul_comm]

noncomputable def fp {K : Type} [Field K] {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K)
    (i : Fin (m + 1)) : Polynomial K :=
  ∑ j : Fin (d + 1), Polynomial.C (a (i, j)) * Polynomial.X ^ (j : ℕ)

lemma fp_eval {K : Type} [Field K] {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K)
    (i : Fin (m + 1)) (s : K) : (fp a i).eval s = form a s 1 i := by
  simp [fp, form, Polynomial.eval_finsetSum]

lemma fp_natDeg {K : Type} [Field K] {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K)
    (i : Fin (m + 1)) : (fp a i).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)

lemma fp_coeff {K : Type} [Field K] {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K)
    (i : Fin (m + 1)) : (fp a i).coeff d = a (i, Fin.last d) := by
  simp only [fp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro j _ hj
    have : d ≠ (j : ℕ) := fun h => hj (Fin.ext (by simp [h]))
    simp [this]
  · simp

lemma form_one_zero {K : Type} [Field K] {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K)
    (i : Fin (m + 1)) : form a 1 0 i = a (i, Fin.last d) := by
  unfold form
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp
  · intro j _ hj
    have : d - (j : ℕ) ≠ 0 := by
      have := j.2
      have : (j : ℕ) ≠ d := fun h => hj (Fin.ext (by simp [h]))
      omega
    simp [this]
  · simp

lemma form_scale {K : Type} [Field K] {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K)
    (s t : K) (ht : t ≠ 0) : form a s t = t ^ d • form a (s / t) 1 := by
  funext i
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, one_pow, mul_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.2
  have : t ^ d = t ^ (j : ℕ) * t ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [this, div_pow]
  field_simp

lemma liesIn_of_points {K : Type} [Field K] [CharZero K] {m d e : ℕ}
    {F : MvPolynomial (Fin (m + 1)) K} (hF : F.IsHomogeneous e)
    (a : Fin (m + 1) × Fin (d + 1) → K)
    (h : ∀ k : Fin (d * e + 1), eval (form a ((k : ℕ) : K) 1) F = 0) : LiesIn F a := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hQ : aeval (fp a) F = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun k : Fin (d * e + 1) => ((k : ℕ) : K))
      (fun x y hxy => Fin.ext (Nat.cast_injective hxy)) (fun k => ?_) ?_
    · rw [poly_eval_aeval]; simp only [fp_eval]; exact h k
    · simpa using Nat.lt_succ_of_le (natDeg_aeval_le hF _ (fp_natDeg a))
  have hne : ∀ s t : K, t ≠ 0 → eval (form a s t) F = 0 := by
    intro s t ht
    rw [form_scale a s t ht, eval_smul_hom hF]
    have := congrArg (Polynomial.eval (s / t)) hQ
    rw [poly_eval_aeval] at this
    simp only [fp_eval, Polynomial.eval_zero] at this
    rw [this, mul_zero]
  intro s t
  by_cases ht : t = 0
  · subst ht
    have key : ∀ x : K, (fun i => Polynomial.eval x (∑ j : Fin (d + 1),
        Polynomial.C (a (i, j) * s ^ (j : ℕ)) * Polynomial.X ^ (d - (j : ℕ)))) = form a s x := by
      intro x
      funext i
      simp [form, Polynomial.eval_finsetSum]
    have hR : aeval (fun i => ∑ j : Fin (d + 1),
        Polynomial.C (a (i, j) * s ^ (j : ℕ)) * Polynomial.X ^ (d - (j : ℕ))) F = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (s := {(0 : K)}ᶜ) (fun x hx => ?_)
        (Set.finite_singleton _).infinite_compl
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, poly_eval_aeval, key]
      exact hne s x hx
    have := congrArg (Polynomial.eval 0) hR
    rw [poly_eval_aeval, key, Polynomial.eval_zero] at this
    exact this
  · exact hne s t ht

lemma fermat_part {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (n d : ℕ) (hn : 3 ≤ n)
    (a : Fin (2 + 1) × Fin (d + 1) → K) (hm : IsMorphism a)
    (hl : LiesIn (X 0 ^ n + X 1 ^ n - X 2 ^ n) a) : d = 0 := by
  by_contra hd
  have hn0 : n ≠ 0 := by omega
  have hrel : ∀ s, (form a s 1 0) ^ n + (form a s 1 1) ^ n = (form a s 1 2) ^ n := fun s => by
    have := hl s 1
    simp at this
    linear_combination this
  have hpoly : fp a 0 ^ n + fp a 1 ^ n = fp a 2 ^ n :=
    Polynomial.funext fun s => by simp [fp_eval, hrel]
  have nocommon : ∀ u, ¬ (form a u 1 0 = 0 ∧ form a u 1 1 = 0 ∧ form a u 1 2 = 0) :=
    fun u h => by
      obtain ⟨i, hi⟩ := hm u 1 (Or.inr one_ne_zero)
      fin_cases i <;> simp_all
  have cop01 : IsCoprime (fp a 0) (fp a 1) :=
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun u => by
      simp only [Polynomial.coe_aeval_eq_eval, fp_eval]
      by_contra h
      push_neg at h
      apply nocommon u
      have := hrel u
      rw [h.1, h.2, zero_pow hn0, add_zero] at this
      exact ⟨h.1, h.2, (pow_eq_zero_iff hn0).mp this.symm⟩
  have cop02 : IsCoprime (fp a 0) (fp a 2) :=
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun u => by
      simp only [Polynomial.coe_aeval_eq_eval, fp_eval]
      by_contra h
      push_neg at h
      apply nocommon u
      have := hrel u
      rw [h.1, h.2, zero_pow hn0, zero_add] at this
      exact ⟨h.1, (pow_eq_zero_iff hn0).mp this, h.2⟩
  have k2 : (fp a 0).natDegree = 0 → (fp a 1).natDegree = 0 → (fp a 2).natDegree = 0 := by
    intro h0 h1
    have := Polynomial.natDegree_add_le (fp a 0 ^ n) (fp a 1 ^ n)
    rw [hpoly] at this
    simp only [Polynomial.natDegree_pow, h0, h1] at this
    simp at this
    omega
  have k1 : (fp a 0).natDegree = 0 → (fp a 2).natDegree = 0 → (fp a 1).natDegree = 0 := by
    intro h0 h2
    have e : fp a 1 ^ n = fp a 2 ^ n - fp a 0 ^ n := by rw [← hpoly]; ring
    have := Polynomial.natDegree_sub_le (fp a 2 ^ n) (fp a 0 ^ n)
    rw [← e] at this
    simp only [Polynomial.natDegree_pow, h0, h2] at this
    simp at this
    omega
  have hdeg : (fp a 0).natDegree = 0 ∧ (fp a 1).natDegree = 0 ∧ (fp a 2).natDegree = 0 := by
    by_cases h0 : fp a 0 = 0
    · rw [h0, isCoprime_zero_left] at cop01
      have e0 : (fp a 0).natDegree = 0 := by rw [h0]; simp
      have e1 := Polynomial.natDegree_eq_zero_of_isUnit cop01
      exact ⟨e0, e1, k2 e0 e1⟩
    by_cases h1 : fp a 1 = 0
    · rw [h1, isCoprime_zero_right] at cop01
      have e0 := Polynomial.natDegree_eq_zero_of_isUnit cop01
      have e1 : (fp a 1).natDegree = 0 := by rw [h1]; simp
      exact ⟨e0, e1, k2 e0 e1⟩
    by_cases h2 : fp a 2 = 0
    · rw [h2, isCoprime_zero_right] at cop02
      have e0 := Polynomial.natDegree_eq_zero_of_isUnit cop02
      have e2 : (fp a 2).natDegree = 0 := by rw [h2]; simp
      exact ⟨e0, k1 e0 e2, e2⟩
    exact Polynomial.flt hn (by exact_mod_cast hn0) h0 h1 h2 cop01 hpoly
  obtain ⟨h0, h1, h2⟩ := hdeg
  have hall : ∀ i, (fp a i).natDegree = 0 := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨i, hi⟩ := hm 1 0 (Or.inl one_ne_zero)
  rw [form_one_zero, ← fp_coeff a i] at hi
  apply hi
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [hall i]
  omega

end OMA_Helpers

open MvPolynomial OMA.S_mo_412263 in
theorem OMA.solution : type_of% @OMA.S_mo_412263.main := by
  intro K _ _ _
  classical
  refine ⟨fun m d e F hF => ?_, fun n d hn => ⟨?_, OMA_Helpers.fermat_part n d hn⟩⟩
  · refine ⟨fun k => aeval (fun i => ∑ j : Fin (d + 1),
      C (((k : ℕ) : K) ^ (j : ℕ)) * X (i, j)) F, fun k => ?_, fun a => ?_, fun P hP => ?_,
      fun he hlt => ?_⟩
    · have := hF.aeval (fun i => ∑ j : Fin (d + 1), C (((k : ℕ) : K) ^ (j : ℕ)) * X (i, j))
        (n := 1) (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
      simpa using this
    · have key : ∀ k : Fin (d * e + 1), eval a (aeval (fun i => ∑ j : Fin (d + 1),
          C (((k : ℕ) : K) ^ (j : ℕ)) * X (i, j)) F) = eval (form a ((k : ℕ) : K) 1) F := by
        intro k
        rw [OMA_Helpers.mv_eval_aeval]
        refine congrArg (fun x => eval x F) ?_
        funext i
        simp [form, mul_comm]
      simp only [key]
      exact ⟨fun h k => h _ _, OMA_Helpers.liesIn_of_points hF a⟩
    · rw [show Set.range (fun k : Fin (d * e + 1) => aeval (fun i => ∑ j : Fin (d + 1),
          C (((k : ℕ) : K) ^ (j : ℕ)) * X (i, j)) F) = ↑(Finset.univ.image (fun k : Fin (d * e + 1) =>
          aeval (fun i => ∑ j : Fin (d + 1), C (((k : ℕ) : K) ^ (j : ℕ)) * X (i, j)) F)) by simp] at hP
      refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP).trans ?_
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (d * e + 1))))
        (f := fun k : Fin (d * e + 1) => aeval (fun i => ∑ j : Fin (d + 1),
          C (((k : ℕ) : K) ^ (j : ℕ)) * X (i, j)) F)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    · obtain _ | m := m
      · exfalso; nlinarith
      obtain ⟨x, hx, hx0⟩ := OMA_Helpers.exists_zero hF he
      have hform : ∀ s t : K, form (fun p : Fin (m + 1 + 1) × Fin (d + 1) =>
          if p.2 = 0 then x p.1 else 0) s t = t ^ d • x := by
        intro s t
        funext i
        unfold form
        rw [Finset.sum_eq_single 0]
        · simp [mul_comm]
        · intro j _ hj; simp [hj]
        · simp
      refine ⟨fun p => if p.2 = 0 then x p.1 else 0, fun h => hx ?_, fun s t => ?_⟩
      · funext i
        have := congrFun h (i, 0)
        simpa using this
      · rw [hform, OMA_Helpers.eval_smul_hom hF, hx0, mul_zero]
  · refine ⟨fun p => if p.1 = 0 ∧ p.2 = Fin.last d then 1 else if p.1 = 1 ∧ p.2 = 0 then 1 else 0,
      fun s t hst => ?_⟩
    by_cases hs : s = 0
    · refine ⟨1, ?_⟩
      have ht : t ≠ 0 := hst.resolve_left (not_not.mpr hs)
      unfold form
      rw [Finset.sum_eq_single 0]
      · simp [ht]
      · intro j _ hj; simp [hj]
      · simp
    · refine ⟨0, ?_⟩
      unfold form
      rw [Finset.sum_eq_single (Fin.last d)]
      · simp [hs]
      · intro j _ hj; simp [hj]
      · simp

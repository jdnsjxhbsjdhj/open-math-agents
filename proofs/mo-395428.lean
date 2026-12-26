import OMAStatements.S_mo_395428
import Mathlib

namespace OMA_Helpers

lemma exp_bound (x : ℝ) (hx : 0 ≤ x) (t : Finset ℕ) :
    ∑ k ∈ t, x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have h : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact sum_le_hasSum t (fun k _ => by positivity) h

lemma summ (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (hs : Summable x) :
    Summable (fun n : ℕ →₀ ℕ => n.prod (fun j k => x j ^ k / (k.factorial : ℝ))) := by
  classical
  have h0 : ∀ n : ℕ →₀ ℕ, 0 ≤ n.prod (fun j k => x j ^ k / (k.factorial : ℝ)) := fun n =>
    Finset.prod_nonneg fun j _ => div_nonneg (pow_nonneg (hx j) _) (by positivity)
  refine summable_of_sum_le (c := Real.exp (∑' j, x j)) h0 ?_
  intro u
  set I : Finset ℕ := u.biUnion (fun n => n.support) with hI
  let t : ℕ → Finset ℕ := fun j => u.image (fun n => n j)
  have hsub : u ⊆ I.finsupp t := by
    intro n hn
    rw [Finset.mem_finsupp_iff]
    exact ⟨Finset.subset_biUnion_of_mem (fun n : ℕ →₀ ℕ => n.support) hn,
      fun i _ => Finset.mem_image_of_mem (fun n : ℕ →₀ ℕ => n i) hn⟩
  calc _ ≤ ∑ n ∈ I.finsupp t, n.prod (fun j k => x j ^ k / (k.factorial : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => h0 n)
    _ = ∏ j ∈ I, ∑ k ∈ t j, x j ^ k / (k.factorial : ℝ) := by
        rw [Finset.prod_sum, Finset.finsupp, Finset.sum_map]
        refine Finset.sum_congr (by congr!) fun p _ => ?_
        simp only [Function.Embedding.coeFn_mk]
        rw [Finsupp.prod_of_support_subset _ (Finsupp.support_indicator_subset I p) _
          (by simp), ← Finset.prod_attach]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finsupp.indicator_of_mem j.2]
    _ ≤ ∏ j ∈ I, Real.exp (x j) :=
        Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun k _ =>
          div_nonneg (pow_nonneg (hx j) _) (by positivity)) (fun j _ => exp_bound _ (hx j) _)
    _ = Real.exp (∑ j ∈ I, x j) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (hs.sum_le_tsum _ (fun j _ => hx j))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_395428.main := by
  classical
  intro α
  constructor
  · rintro ⟨ψ, hs, hne, h⟩
    have h0 : ψ 0 ≠ 0 := by
      intro h0
      apply hne
      funext n
      have key : ∀ m : ℕ, ∀ n : ℕ →₀ ℕ, n.sum (fun _ k => k) = m → ψ n = 0 := by
        intro m
        induction m with
        | zero =>
          intro n hn
          have : n = 0 := by
            ext j
            by_contra hj
            have := (Finset.sum_eq_zero_iff.1 hn) j (Finsupp.mem_support_iff.2 hj)
            exact hj this
          rw [this, h0]
        | succ m ih =>
          intro n hn
          have : ∃ j, n j ≠ 0 := by
            by_contra hc
            push Not at hc
            have : n = 0 := Finsupp.ext hc
            simp [this] at hn
          obtain ⟨j, hj⟩ := this
          have hle : Finsupp.single j 1 ≤ n := by
            rw [Finsupp.single_le_iff]; omega
          have e : n - Finsupp.single j 1 + Finsupp.single j 1 = n := tsub_add_cancel_of_le hle
          have hm : (n - Finsupp.single j 1).sum (fun _ k => k) = m := by
            rw [← e, Finsupp.sum_add_index' (by simp) (by simp)] at hn
            simpa using hn
          have := h j (n - Finsupp.single j 1)
          rw [ih _ hm, OMA.S_mo_395428.annihilate, e, mul_zero] at this
          refine (mul_eq_zero.1 this).resolve_left ?_
          exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
      exact key _ n rfl
    have hi : Function.Injective (fun j : ℕ => Finsupp.single j (1 : ℕ)) :=
      Finsupp.single_left_injective one_ne_zero
    have h1 := (hs.comp_injective hi).mul_right ((‖ψ 0‖ ^ 2)⁻¹)
    refine h1.congr fun j => ?_
    have := h j 0
    simp [OMA.S_mo_395428.annihilate] at this
    have h2 : ‖ψ 0‖ ≠ 0 := norm_ne_zero_iff.2 h0
    simp only [Function.comp, this, norm_mul]
    field_simp
  · intro hs
    refine ⟨fun n => n.prod (fun j k => α j ^ k / (Real.sqrt (k.factorial : ℝ) : ℂ)), ?_, ?_, ?_⟩
    · refine (OMA_Helpers.summ _ (fun j => by positivity) hs).congr fun n => ?_
      simp only [Finsupp.prod, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [norm_div, norm_pow, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity)]
      ring
    · intro h
      have := congrFun h 0
      simp at this
    · intro j n
      have hz : ∀ i ∈ insert j n.support,
          α i ^ 0 / (Real.sqrt ((Nat.factorial 0 : ℕ) : ℝ) : ℂ) = 1 := by simp
      have hsub : (n + Finsupp.single j 1).support ⊆ insert j n.support := by
        intro i hi
        by_cases hij : i = j
        · simp [hij]
        · simp [Finsupp.single_apply, Ne.symm hij] at hi
          simp [hi]
      simp only [OMA.S_mo_395428.annihilate]
      rw [Finsupp.prod_of_support_subset _ hsub _ hz,
        Finsupp.prod_of_support_subset _ (Finset.subset_insert j n.support) _ hz,
        ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self j n.support),
        ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self j n.support)]
      have hp : ∀ i ∈ (insert j n.support).erase j,
          (n + Finsupp.single j 1 : ℕ →₀ ℕ) i = n i := by
        intro i hi
        simp [Finsupp.single_apply, (Finset.ne_of_mem_erase hi).symm]
      rw [Finset.prod_congr rfl (fun i hi => by rw [hp i hi]), ← mul_assoc, ← mul_assoc]
      congr 1
      have e : (n + Finsupp.single j 1 : ℕ →₀ ℕ) j = n j + 1 := by simp
      have a1 : (Real.sqrt ((n j : ℝ) + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
      have a2 : (Real.sqrt ((n j).factorial : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
      rw [e, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul,
        Nat.cast_succ, pow_succ]
      field_simp

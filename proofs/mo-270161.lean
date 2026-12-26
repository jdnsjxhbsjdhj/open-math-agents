import OMAStatements.S_mo_270161

open OMA.S_mo_270161
open Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_270161.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f x hf hd
    have he : deriv (fun s => Real.exp (f s)) =ᶠ[nhds x]
        (fun s => Real.exp (f s) * deriv f s) := by
      filter_upwards [hf] with s hs
      exact hs.hasDerivAt.exp.deriv
    have hp := ((hf.self_of_nhds.hasDerivAt).exp.mul hd.hasDerivAt).deriv
    have h : deriv (deriv (fun s => Real.exp (f s))) x =
        (deriv (deriv f) x + (deriv f x) ^ 2) * Real.exp (f x) := by
      rw [he.deriv_eq]
      change deriv ((fun s => Real.exp (f s)) * deriv f) x = _
      rw [hp]
      ring
    exact ⟨h, by rw [h, mul_eq_zero]; simp [Real.exp_ne_zero]⟩
  · intro a b x hx
    have ha : Continuous (fun s : ℝ => a * s + b) := by fun_prop
    have hpos : ∀ᶠ s in nhds x, 0 < a * s + b :=
      ha.continuousAt.eventually (lt_mem_nhds hx)
    have he : (fun s : ℝ => Real.exp (Real.log (a * s + b))) =ᶠ[nhds x]
        (fun s => a * s + b) := by
      filter_upwards [hpos] with s hs using Real.exp_log hs
    have hd : ∀ s : ℝ, deriv (fun t : ℝ => a * t + b) s = a := by
      intro s
      simpa using (((hasDerivAt_id s).const_mul a).add_const b).deriv
    have hh : deriv (fun s : ℝ => Real.exp (Real.log (a * s + b))) =ᶠ[nhds x]
        (fun _ => a) := by
      filter_upwards [he.eventually_nhds] with s hs
      have hs' : (fun t : ℝ => Real.exp (Real.log (a * t + b))) =ᶠ[nhds s]
          (fun t => a * t + b) := hs
      exact hs'.deriv_eq.trans (hd s)
    rw [hh.deriv_eq, deriv_const]
  · intro n fp fm
    dsimp only
    have nonneg (v : Fin n → ℝ) : 0 ≤ ∑ i, (v i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    have zero_iff (v : Fin n → ℝ) : (∑ i, (v i) ^ 2) = 0 ↔ v = 0 := by
      constructor
      · intro hz
        funext i
        have hi := Finset.single_le_sum (f := fun j => (v j) ^ 2)
          (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        change v i = 0
        rw [hz] at hi
        nlinarith [sq_nonneg (v i)]
      · rintro rfl
        simp
    have hp := nonneg fp
    have hm := nonneg fm
    rw [← zero_iff fp, ← zero_iff fm]
    rcases le_total (∑ i, (fm i) ^ 2) (∑ i, (fp i) ^ 2) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor
      · linarith
      · constructor
        · intro he
          right
          linarith
        · rintro (he | he) <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor
      · linarith
      · constructor
        · intro he
          left
          linarith
        · rintro (he | he) <;> linarith
  · intro n H g hH hg
    refine ⟨?_, ?_⟩
    · simp [Matrix.conjTranspose_mul, hH.1, Matrix.mul_assoc]
    · intro v hv
      have hgv : g.mulVec v ≠ 0 := by
        intro hz
        apply hv
        have hi := congrArg (fun w => Matrix.mulVec g⁻¹ w) hz
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hi
        exact hi
      have hq := hH.2 (g.mulVec v) hgv
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simpa only [← Matrix.star_mulVec] using hq
  · intro lam h0 h hh0 hd hinit t
    let k : ℝ → ℝ := fun s => h s * Real.exp (lam * s)
    have hk (s : ℝ) : HasDerivAt k 0 s := by
      have hl : HasDerivAt (fun u : ℝ => lam * u) lam s := by
        simpa using (hasDerivAt_id s).const_mul lam
      have hp : HasDerivAt k
          ((-lam * h s) * Real.exp (lam * s) + h s * (Real.exp (lam * s) * lam)) s :=
        (hd s).mul hl.exp
      rw [show (-lam * h s) * Real.exp (lam * s) +
        h s * (Real.exp (lam * s) * lam) = 0 by ring] at hp
      exact hp
    have hconst : k t = k 0 := by
      exact (is_const_of_deriv_eq_zero (fun s => (hk s).differentiableAt)
        (fun s => (hk s).deriv)) t 0
    have he : h t * Real.exp (lam * t) = h0 := by
      simpa [k, hinit] using hconst
    have hv : h t = h0 * Real.exp (-lam * t) := by
      rw [neg_mul, Real.exp_neg, eq_mul_inv_iff_mul_eq₀ (Real.exp_ne_zero _)]
      exact he
    exact ⟨hv, by rw [hv]; exact mul_pos hh0 (Real.exp_pos _)⟩

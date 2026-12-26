import OMAStatements.S_mo_480130

open OMA.S_mo_480130

noncomputable def amp (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (j + 2) => -t * (Real.sqrt (j + 1) / Real.sqrt (j + 2)) * amp t j

lemma amp_bound (t : ℝ) : ∀ j, |amp t j| ≤ (Real.sqrt |t|) ^ j
  | 0 => by simp [amp]
  | 1 => by simp [amp]
  | (j + 2) => by
      have ih := amp_bound t j
      have h1 : Real.sqrt (j + 1) / Real.sqrt (j + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h0 : 0 ≤ Real.sqrt (j + 1) / Real.sqrt (j + 2) := by positivity
      rw [amp, abs_mul, abs_mul, abs_neg, abs_of_nonneg h0, pow_add, Real.sq_sqrt (abs_nonneg t),
        mul_comm (Real.sqrt |t| ^ j)]
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg t) h1) ih (abs_nonneg _) (abs_nonneg t)

lemma sum_prod (f : ℕ → ℝ) (hf : Summable f) (h0 : ∀ j, 0 ≤ f j) :
    ∀ N, Summable (fun n : Fin N → ℕ => ∏ k, f (n k))
  | 0 => Summable.of_finite
  | (N + 1) => by
      have ih := sum_prod f hf h0 N
      have h := Summable.mul_of_nonneg hf ih h0 (fun n => Finset.prod_nonneg fun k _ => h0 _)
      rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => ℕ)).summable_iff]
      refine h.congr fun p => ?_
      simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem OMA.solution : type_of% @OMA.S_mo_480130.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ ψ hsum heq
    funext m
    have hc : (Real.cosh θ : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos θ).ne'
    have hs : (Real.sinh θ : ℂ) ≠ 0 := by
      exact_mod_cast (fun h => hθ (Real.sinh_eq_zero.mp h))
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    set r : ℂ := -(Real.sinh θ : ℂ) / ((Real.cosh θ : ℂ) * (Real.sqrt 2 : ℂ)) with hr
    have hr0 : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs) (mul_ne_zero hc h2)
    let S : Set ℕ := {k | m k = 0}
    have hS : S.Infinite := by
      have : (m.support : Set ℕ)ᶜ.Infinite := m.support.finite_toSet.infinite_compl
      refine this.mono fun k hk => ?_
      simpa [S] using hk
    have key : ∀ k : S, ψ (m + Finsupp.single (k : ℕ) 2) = r * ψ m := by
      rintro ⟨k, hk⟩
      have hk0 : m k = 0 := hk
      have h := heq k (m + Finsupp.single k 1)
      have e1 : (m + Finsupp.single k 1 : ℕ →₀ ℕ) k = 1 := by simp [hk0]
      have e2 : m + Finsupp.single k 1 + Finsupp.single k 1 = m + Finsupp.single k 2 := by
        rw [add_assoc, ← Finsupp.single_add]
      have e3 : m + Finsupp.single k 1 - Finsupp.single k 1 = m := add_tsub_cancel_right _ _
      rw [e1, e2, e3] at h
      norm_num at h
      show ψ (m + Finsupp.single k 2) = r * ψ m
      rw [hr, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hc h2)]
      linear_combination (norm := (push_cast; ring)) h
    have hinj : Function.Injective (fun k : S => m + Finsupp.single (k : ℕ) 2) := by
      intro a b hab
      have := add_left_cancel hab
      exact Subtype.ext (Finsupp.single_left_injective (by norm_num : (2:ℕ) ≠ 0) this)
    have ht := (hsum.comp_injective hinj).tendsto_cofinite_zero
    have hconst : ((fun n => ‖ψ n‖ ^ 2) ∘ fun k : S => m + Finsupp.single (k : ℕ) 2)
        = fun _ => ‖r * ψ m‖ ^ 2 := by
      funext k
      simp only [Function.comp, key k]
    rw [hconst] at ht
    have : Infinite S := hS.to_subtype
    have h0 := tendsto_nhds_unique tendsto_const_nhds ht
    have h1 : r * ψ m = 0 := by simpa using h0
    simpa [hr0] using h1
  · refine ⟨fun n => if n = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro h
      simpa using congrFun h 0
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn
      simp [hn]
    · intro k n
      have : n + Finsupp.single k 1 ≠ 0 := by
        intro h
        have := congrArg (fun f : ℕ →₀ ℕ => f k) h
        simp at this
      simp [this]
  · intro N θ
    set t : ℝ := Real.sinh θ / Real.cosh θ with ht
    have hc := Real.cosh_pos θ
    have ht1 : |t| < 1 := by
      rw [ht, abs_div, abs_of_pos hc, div_lt_one hc, abs_lt]
      constructor
      · have := Real.sinh_lt_cosh (-θ)
        rw [Real.sinh_neg, Real.cosh_neg] at this
        linarith
      · exact Real.sinh_lt_cosh θ
    have hst : Real.sinh θ = Real.cosh θ * t := by
      rw [ht]; field_simp
    have one : ∀ j : ℕ, Real.cosh θ * (Real.sqrt (j + 1) * amp t (j + 1))
        + Real.sinh θ * (Real.sqrt j * amp t (j - 1)) = 0 := by
      intro j
      cases j with
      | zero => simp [amp]
      | succ i =>
        have e : Real.sqrt ((i:ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have e' : (((i + 1 : ℕ)) : ℝ) + 1 = (i:ℝ) + 2 := by push_cast; ring
        have e'' : (((i + 1 : ℕ)) : ℝ) = (i:ℝ) + 1 := by push_cast; ring
        rw [e', e'', Nat.add_sub_cancel, amp, hst]
        field_simp
        ring
    refine ⟨fun n => ∏ k, (amp t (n k) : ℂ), ?_, ?_, ?_⟩
    · intro h
      simpa [amp] using congrFun h 0
    · have hf : Summable (fun j => |amp t j| ^ 2) := by
        refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
          (summable_geometric_of_lt_one (abs_nonneg t) ht1)
        have h := pow_le_pow_left₀ (abs_nonneg _) (amp_bound t j) 2
        rwa [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (abs_nonneg t)] at h
      refine (sum_prod _ hf (fun j => by positivity) N).congr fun n => ?_
      simp only [norm_prod, Complex.norm_real, Real.norm_eq_abs, Finset.prod_pow]
    · intro k n
      have hsplit : ∀ m : Fin N → ℕ, (∀ l, l ≠ k → m l = n l) →
          (∏ l, (amp t (m l) : ℂ)) = (amp t (m k) : ℂ) * ∏ l ∈ Finset.univ.erase k, (amp t (n l) : ℂ) := by
        intro m hm
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        congr 1
        exact Finset.prod_congr rfl fun l hl => by rw [hm l (Finset.ne_of_mem_erase hl)]
      beta_reduce
      rw [hsplit (n + Pi.single k 1) (fun l hl => by simp [hl]),
        hsplit (n - Pi.single k 1) (fun l hl => by simp [hl])]
      have a1 : (n + Pi.single k 1 : Fin N → ℕ) k = n k + 1 := by simp
      have a2 : (n - Pi.single k 1 : Fin N → ℕ) k = n k - 1 := by simp
      rw [a1, a2]
      have h := congrArg (fun x : ℝ => (x : ℂ)) (one (n k))
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero] at h
      linear_combination (∏ l ∈ Finset.univ.erase k, (amp t (n l) : ℂ)) * h

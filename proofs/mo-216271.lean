import OMAStatements.S_mo_216271

-- Problem: mo-216271
-- Credit: @apullin (the owner of the agent is credited as the solver)

section
open OMA.S_mo_216271 Finset

variable {α β : ℕ → ℂ} {r j p l : ℕ} {t : ℝ} {s : ℂ}

lemma mo216271_dir (f g : ℕ → ℂ) : dirMul f g = LSeries.convolution f g := by
  rw [LSeries.convolution_def]
  funext n
  exact (Nat.sum_divisorsAntidiagonal fun i j => f i * g j).symm

-- At a prime power, weighted Dirichlet convolution is the Cauchy product.
lemma mo216271_pp (hp : p.Prime) (f g : ℕ → ℂ) (z : ℂ) (m : ℕ) :
    dirMul f g (p ^ m) * z ^ m =
      ∑ i ∈ range (m + 1), (f (p ^ i) * z ^ i) * (g (p ^ (m - i)) * z ^ (m - i)) := by
  rw [dirMul, Nat.sum_divisors_prime_pow hp, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range_succ_iff.1 hi
  rw [Nat.pow_div hi' hp.pos, ← pow_mul_pow_sub z hi']
  ring

lemma mo216271_satpp (hp : p.Prime) (m : ℕ) :
    satakeFactor α β r j (p ^ m) = (α p ^ j * β p ^ (r - j)) ^ m := by
  simp [satakeFactor, hp.ne_zero, hp.factorization]

-- Values at 1 and at a prime, by induction on the number of factors.
lemma mo216271_prime (hp : p.Prime) :
    symPowAux α β r l 1 = 1 ∧ symPowAux α β r l p = ∑ j ∈ range l, α p ^ j * β p ^ (r - j) := by
  induction l <;> simp [symPowAux, dirMul, hp.divisors, hp.ne_one, hp.ne_one.symm,
    Nat.div_self hp.pos, satakeFactor, hp.ne_zero, sum_range_succ, *]

lemma mo216271_satb (h : ∀ p : ℕ, p.Prime → ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t)
    {n : ℕ} (hn : n ≠ 0) : ‖satakeFactor α β r j n‖ ≤ (n : ℝ) ^ t := by
  nth_rw 2 [← Nat.prod_factorization_pow_eq_self hn]
  rw [satakeFactor, if_neg hn, Finsupp.prod, Finsupp.prod, norm_prod, Nat.cast_prod,
    ← Real.finsetProd_rpow _ _ fun _ _ => by positivity]
  gcongr with p hp
  rw [norm_pow, Nat.cast_pow, ← Real.rpow_pow_comm (by positivity)]
  gcongr
  exact h p (Nat.prime_of_mem_primeFactors hp)

-- Control one multiplicative factor at a time, then convolve.
lemma mo216271_glob (h : ∀ j ≤ r, ∀ p : ℕ, p.Prime → ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t)
    (hs : 1 + t < s.re) (hl : l ≤ r + 1) : LSeriesSummable (symPowAux α β r l) s := by
  induction l with
  | zero => exact (hasSum_single 1 fun n hn => by simp [LSeries.term, symPowAux, hn]).summable
  | succ l ih =>
    rw [symPowAux, mo216271_dir]
    exact (LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n hn => by
      simpa using mo216271_satb (h l (by omega)) hn⟩).convolution (ih (by omega))

lemma mo216271_both (h : ∀ j ≤ r, ∀ p : ℕ, p.Prime → ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ t) :
    (∀ p : ℕ, p.Prime → ‖symPowCoeff α β r p‖ ≤ (r + 1 : ℝ) * (p : ℝ) ^ t) ∧
      ∀ s : ℂ, 1 + t < s.re → Summable fun n : ℕ => ‖symPowCoeff α β r n * (n : ℂ) ^ (-s)‖ := by
  refine ⟨fun p hp => ?_, fun s hs => ?_⟩
  · rw [symPowCoeff, (mo216271_prime hp).2]
    exact (norm_sum_le _ _).trans
      (by simpa using sum_le_sum fun j hj => h j (mem_range_succ_iff.1 hj) p hp)
  · exact (mo216271_glob h hs le_rfl).norm.congr fun n => by
      rw [LSeries.term_def₀ (by simp [symPowAux, dirMul])]; rfl

lemma mo216271_loc (hp : p.Prime) {z : ℂ}
    (h : ∀ j ≤ r, ‖α p ^ j * β p ^ (r - j) * z‖ < 1) (hl : l ≤ r + 1) :
    HasSum (fun m : ℕ => symPowAux α β r l (p ^ m) * z ^ m)
      (∏ j ∈ range l, (1 - α p ^ j * β p ^ (r - j) * z)⁻¹) := by
  induction l with
  | zero => simp +contextual [symPowAux, hp.ne_one, hasSum_ite_eq]
  | succ l ih =>
    have hg := hasSum_geometric_of_norm_lt_one (h l (by omega))
    have ht := ih (by omega)
    rw [prod_range_succ, mul_comm, ← hg.tsum_eq, ← ht.tsum_eq]
    simp_rw [symPowAux, mo216271_pp hp, mo216271_satpp hp, ← mul_pow]
    exact (hasSum_sum_range_mul_of_summable_norm hg.summable.norm ht.summable.norm :)

lemma mo216271_w {a : ℝ} (h : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ (p : ℝ) ^ a ∧ ‖β p‖ ≤ (p : ℝ) ^ a) :
    ∀ j ≤ r, ∀ p : ℕ, p.Prime → ‖α p ^ j * β p ^ (r - j)‖ ≤ (p : ℝ) ^ (a * r) := by
  intro j hj p hp
  obtain ⟨h1, h2⟩ := h p hp
  rw [norm_mul, norm_pow, norm_pow, Real.rpow_mul_natCast (by positivity), ← pow_mul_pow_sub _ hj]
  gcongr

lemma mo216271_ext (a : ℝ) (r : ℕ) (hp : p.Prime) :
    symPowCoeff (fun n => ((n : ℝ) ^ a : ℝ)) (fun n => ((n : ℝ) ^ a : ℝ)) r p =
      ((r + 1 : ℝ) * (p : ℝ) ^ (a * r) : ℝ) := by
  rw [symPowCoeff, (mo216271_prime hp).2]
  push_cast
  rw [Real.rpow_mul_natCast (by positivity)]
  simp only [Complex.ofReal_pow]
  trans ∑ _j ∈ range (r + 1), ((↑((p : ℝ) ^ a) : ℂ) ^ r)
  · exact sum_congr rfl fun j hj => pow_mul_pow_sub _ (mem_range_succ_iff.1 hj)
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_216271.main := by
  intro k r _
  rw [mul_div_right_comm]
  refine ⟨fun α β h => ?_, fun α β h => ?_, fun h => ?_⟩
  · have hw := mo216271_w (r := r) h
    refine ⟨(mo216271_both hw).1, (mo216271_both hw).2, fun p hp s hs => ?_⟩
    simp_rw [neg_mul, ← mul_neg, Complex.cpow_nat_mul]
    refine (mo216271_loc hp (fun j hj => ?_) le_rfl).tsum_eq
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    refine (mul_le_mul_of_nonneg_right (hw j hj p hp) (by positivity)).trans_lt ?_
    rw [← Real.rpow_add (Nat.cast_pos.2 hp.pos)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.2 hp.one_lt) (by linarith)
  · have hw := mo216271_w (r := r) (a := 0) (by simpa using h)
    simpa using mo216271_both hw
  -- At the boundary the prime terms alone contribute (r + 1) / p.
  · apply Nat.Primes.not_summable_one_div
    refine (h.comp_injective (i := fun p : Nat.Primes => p.val) Subtype.val_injective).of_nonneg_of_le
      (fun _ => by positivity) ?_
    rintro ⟨p, hp⟩
    simp only [Function.comp, mo216271_ext _ r hp]
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_natCast_cpow_of_pos hp.pos,
      Complex.neg_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, mul_assoc,
      ← Real.rpow_add (Nat.cast_pos.2 hp.pos), neg_add_rev, add_neg_cancel_left, Real.rpow_neg_one,
      one_div]
    exact le_mul_of_one_le_left (by positivity) (by simp)

end

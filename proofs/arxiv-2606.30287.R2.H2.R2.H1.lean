import OMAReductions.R_arxiv_2606_30287_R2_H2_R2

namespace BernoulliBinomial

open Finset Polynomial

noncomputable def mass (n k : ℕ) (p : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval p

noncomputable def cdf (n k : ℕ) (p : ℝ) : ℝ :=
  (∑ j ∈ range k, bernsteinPolynomial ℝ n j).eval p

theorem mass_eq (n k : ℕ) (p : ℝ) :
    mass n k p = (n.choose k : ℝ) * p^k * (1-p)^(n-k) := by
  simp [mass, bernsteinPolynomial]

theorem cdf_zero (n : ℕ) (p : ℝ) : cdf n 0 p = 0 := by
  simp [cdf]

theorem cdf_succ (n k : ℕ) (p : ℝ) :
    cdf n (k+1) p = cdf n k p + mass n k p := by
  simp [cdf, mass, sum_range_succ]

theorem cdf_derivative_poly (n k : ℕ) :
    derivative (∑ j ∈ range (k+1), bernsteinPolynomial ℝ n j) =
      -(n : ℝ[X]) * bernsteinPolynomial ℝ (n-1) k := by
  induction k with
  | zero => simp [bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    rw [sum_range_succ, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

theorem cdf_hasDerivAt (n k : ℕ) (p : ℝ) :
    HasDerivAt (cdf n (k+1)) (-(n:ℝ) * mass (n-1) k p) p := by
  convert! (∑ j ∈ range (k+1), bernsteinPolynomial ℝ n j).hasDerivAt p using 1 <;> try rfl
  simp only [cdf_derivative_poly, eval_mul, eval_neg, eval_natCast, mass]

theorem mass_hasDerivAt (n k : ℕ) (p : ℝ) :
    HasDerivAt (mass n (k+1))
      ((n:ℝ) * (mass (n-1) k p - mass (n-1) (k+1) p)) p := by
  convert! (bernsteinPolynomial ℝ n (k+1)).hasDerivAt p using 1 <;> try rfl
  simp only [bernsteinPolynomial.derivative_succ, eval_mul, eval_sub, eval_natCast, mass]

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ mass n k p := by
  rw [mass_eq]
  positivity

theorem mass_step (n k : ℕ) (p : ℝ) :
    mass (n+1) (k+1) p = (1-p)*mass n (k+1) p + p*mass n k p := by
  simp only [mass_eq, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  rcases le_or_gt n k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1), Nat.sub_eq_zero_of_le h]
    ring
  · rw [show n-k = n-(k+1)+1 by omega]
    ring

theorem cdf_step (n k : ℕ) (p : ℝ) :
    cdf (n+1) (k+1) p = (1-p)*cdf n (k+1) p + p*cdf n k p := by
  induction k with
  | zero => simp [cdf_succ, cdf_zero, mass_eq, pow_succ]; ring
  | succ k ih =>
    rw [cdf_succ (n+1) (k+1), ih, mass_step,
      cdf_succ n (k+1), cdf_succ n k]
    ring

theorem mass_ratio (n k : ℕ) (hk : k < n) (p : ℝ) :
    (k+1:ℝ)*(1-p)*mass n (k+1) p =
      ((n-k:ℕ):ℝ)*p*mass n k p := by
  have h := Nat.choose_succ_right_eq n k
  have hr : (n.choose (k+1):ℝ)*(k+1) = (n.choose k:ℝ)*(n-k:ℕ) := by
    exact_mod_cast h
  simp only [mass_eq]
  have he : (1-p)^(n-k) = (1-p)^(n-(k+1))*(1-p) := by
    rw [show n-k=(n-(k+1))+1 from by omega, pow_succ]
  rw [pow_succ p, he]
  linear_combination (p^k*p*(1-p)^(n-(k+1))*(1-p))*hr

theorem mass_order (n k : ℕ) (hk : k < n) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p < 1) (hmean : (n+1:ℝ)*p ≤ k+1) :
    mass n (k+1) p ≤ mass n k p := by
  have hr := mass_ratio n k hk p
  have hc : ((n-k:ℕ):ℝ)*p ≤ (k+1:ℝ)*(1-p) := by
    rw [Nat.cast_sub hk.le]
    nlinarith
  have hm := mass_nonneg hp hp1.le n k
  have hm' := mul_le_mul_of_nonneg_right hc hm
  have hpos : 0 < (k+1:ℝ)*(1-p) := by positivity
  exact (mul_le_mul_iff_right₀ hpos).mp (by nlinarith [hr])

theorem cdf_antitone (n k : ℕ) : AntitoneOn (cdf n (k+1)) (Set.Icc 0 1) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun p _ => (cdf_hasDerivAt n k p).continuousAt.continuousWithinAt)
    (fun p _ => (cdf_hasDerivAt n k p).hasDerivWithinAt)
    fun p hp => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
      (mass_nonneg (interior_subset hp).1 (interior_subset hp).2 _ _)

theorem cdf_mean_step (n k : ℕ) (hk : k+1 < n) :
    cdf (n+1) (k+2) ((k+1:ℝ)/(n+1)) ≤ cdf n (k+2) ((k+1:ℝ)/n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkn : (k+1:ℝ) < n := by exact_mod_cast hk
  let q : ℝ := (k+1:ℝ)/(n+1)
  let P : ℝ → ℝ := fun t => (k+1-t)/n
  let H : ℝ → ℝ := fun t => cdf n (k+2) (P t) - t * mass n (k+1) (P t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hd (t : ℝ) : HasDerivAt H
      ((P t-t)*(mass (n-1) (k+1) (P t)-mass (n-1) k (P t))) t := by
    have hp : HasDerivAt P (-1/(n:ℝ)) t := by
      convert! ((hasDerivAt_id t).const_sub (k+1:ℝ)).div_const (n:ℝ) using 1 <;> rfl
    have hc := (cdf_hasDerivAt n (k+1) (P t)).comp t hp
    have hm := (mass_hasDerivAt n k (P t)).comp t hp
    have he := mass_step (n-1) k (P t)
    rw [show n-1+1=n from by omega] at he
    convert! hc.sub ((hasDerivAt_id t).mul hm) using 1 <;> try rfl
    dsimp only [Function.comp_def, id_eq]
    rw [he]
    field_simp
    ring
  have ha : AntitoneOn H (Set.Icc 0 q) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 q)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) q := interior_subset ht
    have htq : (n+1:ℝ)*t ≤ k+1 := by
      have := (le_div_iff₀ (show (0:ℝ) < n+1 by positivity)).mp ht'.2
      nlinarith
    have hpt : t ≤ P t := by
      apply (le_div_iff₀ hn).mpr
      nlinarith
    have hp0 : 0 ≤ P t := ht'.1.trans hpt
    have hp1 : P t < 1 := by
      apply (div_lt_one hn).mpr
      linarith [ht'.1]
    have hmean : ((n-1:ℕ)+1:ℝ)*P t ≤ k+1 := by
      have hn' : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast (show n-1+1=n by omega)
      rw [hn']
      dsimp [P]
      rw [mul_div_cancel₀ _ hn.ne']
      linarith [ht'.1]
    have hm := mass_order (n-1) k (by omega) hp0 hp1 hmean
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpt) (sub_nonpos.mpr hm)
  have h := ha ⟨le_rfl,hq⟩ ⟨hq,le_rfl⟩ hq
  have hpq : P q = q := by
    dsimp [P,q]
    field_simp
    ring
  have hpzero : P 0 = (k+1:ℝ)/n := by simp [P]
  dsimp only [H] at h
  rw [hpq,hpzero,zero_mul,sub_zero] at h
  change cdf (n+1) (k+2) q ≤ _
  rw [cdf_step, cdf_succ n (k+1) q]
  rw [cdf_succ n (k+1) q] at h
  nlinarith [h]

theorem cdf_third_step (k : ℕ) :
    cdf (3*(k+2)) (k+3) (1/3) ≤ cdf (3*(k+1)) (k+2) (1/3) := by
  rw [show 3*(k+2) = 3*(k+1)+3 by omega]
  generalize hn : 3*(k+1) = n
  have h0 := mass_ratio n k (by omega) (1/3)
  have h1 := mass_ratio n (k+1) (by omega) (1/3)
  rw [show n-k = 2*k+3 by omega] at h0
  rw [show n-(k+1) = 2*k+2 by omega] at h1
  push_cast at h0 h1
  have hb := mass_nonneg (p := 1/3) (by norm_num) (by norm_num) n (k+1)
  have he : ((k+2:ℝ)*(2*k+3))*(mass n k (1/3) + 7*mass n (k+1) (1/3) - 8*mass n (k+2) (1/3))
      = (15*k+22)*mass n (k+1) (1/3) := by
    linear_combination (-3*((k:ℝ)+2))*h0 - 12*(2*(k:ℝ)+3)*h1
  simp only [cdf_step]
  simp only [cdf_succ]
  nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 15*k+22) hb,
    (by positivity : (0:ℝ) < (k+2)*(2*k+3))]

theorem cdf_third (k : ℕ) (hk : 3 ≤ k) :
    cdf (3*k) (k+1) (1/3) ≤ 2/3 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [cdf, bernsteinPolynomial, Finset.sum_range_succ, Nat.choose]
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    exact (cdf_third_step j).trans ih

theorem cdf_mean_bound (k n : ℕ) (hk : 3 ≤ k) (hn : 3*k ≤ n) :
    cdf n (k+1) ((k:ℝ)/n) ≤ 2/3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : (k:ℝ)/(3*k) = 1/3 := by
      have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    simpa only [Nat.cast_mul, Nat.cast_ofNat, he] using cdf_third k hk
  | succ n hn ih =>
    have h := cdf_mean_step n (k-1) (by omega)
    rw [show k-1+2=k+1 from by omega] at h
    simp only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, sub_add_cancel] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h.trans ih

noncomputable def expect (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, (∏ i, if x i then p else 1-p)*f x

def count {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, if x i then 1 else 0

theorem count_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    count (Fin.cons b x) = (if b then 1 else 0) + count x := by
  simp only [count, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem expect_split {n : ℕ} (p : ℝ) (f : (Fin (n+1) → Bool) → ℝ) :
    expect (n+1) p f = (1-p)*expect n p (fun x => f (Fin.cons false x)) +
      p*expect n p (fun x => f (Fin.cons true x)) := by
  unfold expect
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_bool, Finset.mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

theorem cdf_zero_trials (k : ℕ) (p : ℝ) : cdf 0 (k+1) p = 1 := by
  induction k with
  | zero => simp [cdf_succ,cdf_zero,mass_eq]
  | succ k ih => rw [cdf_succ,ih]; simp [mass_eq]

theorem cdf_eq_expect (n k : ℕ) (p : ℝ) :
    cdf n k p = expect n p (fun x => if count x < k then 1 else 0) := by
  induction n generalizing k with
  | zero => cases k <;> simp [cdf_zero,cdf_zero_trials,expect,count]
  | succ n ih =>
    cases k with
    | zero => simp [cdf_zero,expect]
    | succ k =>
      rw [cdf_step,ih,ih,expect_split]
      simp [count_cons,Nat.add_comm]

theorem expect_one (n : ℕ) (p : ℝ) : expect n p (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [expect]
  | succ n ih => rw [expect_split,ih]; ring

theorem expect_tail (n k : ℕ) (p : ℝ) :
    expect n p (fun x => if k < count x then 1 else 0) = 1-cdf n (k+1) p := by
  rw [cdf_eq_expect]
  conv_rhs => lhs; rw [← expect_one n p]
  simp only [expect]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> first | omega | ring

end BernoulliBinomial

/-!
Fixed-mean binomial monotonicity follows by moving t of the mean to one
additional trial: P(t)=(k-t)/n. The CDF derivative factors as
(P(t)-t) times the difference of adjacent binomial masses and is nonpositive.
At bias one third, adding three trials gives an explicit positive tail
increment. The base case has nine trials and strict threshold three.
Finally, every outcome with at least k+1 successes has weight greater than p.

The binomial comparison is classical (Anderson and Samuels, 1967).
Credit: @Ico-NLE for the parent weighted Bernoulli reduction.
-/

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R2.H1 := by
  intro n k w hk p hp hp3 hmean hw
  have hn3 : 3*k ≤ n := by
    exact_mod_cast (by linarith [mul_le_mul_of_nonneg_left hp3 n.cast_nonneg] : (3:ℝ)*k ≤ n)
  have hkp : (k:ℝ)/n ≤ p := (div_le_iff₀ (Nat.cast_pos.2 (by omega))).2 (by linarith)
  have hb := (BernoulliBinomial.cdf_antitone n k ⟨by positivity, hkp.trans (by linarith)⟩
    ⟨hp, by linarith⟩ hkp).trans (BernoulliBinomial.cdf_mean_bound k n hk hn3)
  refine (show 1/3 ≤ BernoulliBinomial.expect n p
      (fun x => if k < BernoulliBinomial.count x then 1 else 0) by
    rw [BernoulliBinomial.expect_tail]; linarith).trans
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun i _ => by split <;> linarith))
  by_cases hx : k < BernoulliBinomial.count x
  · refine (if_pos hx).trans_le (if_pos ?_).ge
    obtain ⟨i, hi⟩ : ∃ i, x i := by
      by_contra! h
      simp [BernoulliBinomial.count, h] at hx
    have h := Finset.sum_lt_sum (fun j _ => (by cases x j <;> simp [(hw j).le] :
      (if x j then 1 else 0) * p ≤ (k+1:ℝ) * (w j * if x j then 1 else 0)))
      ⟨i, Finset.mem_univ i, by simp [hi, hw i]⟩
    rw [← Finset.sum_mul, ← Finset.mul_sum] at h
    have hc : (k+1:ℝ) ≤ ∑ j, if x j then 1 else 0 := by
      unfold BernoulliBinomial.count at hx
      exact_mod_cast hx
    exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hc hp).trans_lt h) (by positivity)
  · exact (if_neg hx).trans_le (by positivity)

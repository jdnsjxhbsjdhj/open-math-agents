import OMAStatements.S_mo_322267

open OMA.S_mo_322267

open Polynomial

namespace OMA.P322267

/-- Definition of a sequence by strong recursion. -/
lemma strong_rec {T : Type} [Inhabited T] (Φ : ℕ → (ℕ → T) → T)
    (hΦ : ∀ g u v, (∀ r < g, u r = v r) → Φ g u = Φ g v) : ∃ u : ℕ → T, ∀ g, u g = Φ g u := by
  let u : ℕ → T := fun g => WellFounded.fix (C := fun _ => T) Nat.lt_wfRel.wf
    (fun g ih => Φ g (fun r => if h : r < g then ih r h else default)) g
  refine ⟨u, fun g => ?_⟩
  have h1 : u g = Φ g (fun r => if _h : r < g then u r else default) :=
    WellFounded.fix_eq _ _ g
  rw [h1]
  exact hΦ _ _ _ fun r hr => by simp [hr]

lemma b_exists : ∃ b : ℕ → ℚ, b 1 = 1 / 2 ∧ (∀ g, 1 ≤ g → 0 < b g) ∧
    (∀ g, 2 ≤ g → 2 * b g = (3 * g - 4) * b (g - 1) + ∑ r ∈ Finset.Ioo 0 g, b r * b (g - r)) := by
  obtain ⟨b, hb⟩ := strong_rec (T := ℚ) (fun g b => if g = 1 then 1 / 2 else if g = 0 then 0 else
      ((3 * g - 4) * b (g - 1) + ∑ r ∈ Finset.Ioo 0 g, b r * b (g - r)) / 2) (by
    intro g u v h
    by_cases h1 : g = 1
    · simp [h1]
    by_cases h0 : g = 0
    · simp [h0]
    simp only [h1, h0, if_false]
    rw [h (g - 1) (by omega)]
    congr 2
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Ioo] at hr
    rw [h r hr.2, h (g - r) (by omega)])
  have h1 : b 1 = 1 / 2 := by rw [hb]; simp
  have h2 : ∀ g, 2 ≤ g →
      2 * b g = (3 * g - 4) * b (g - 1) + ∑ r ∈ Finset.Ioo 0 g, b r * b (g - r) := by
    intro g hg
    rw [hb g, if_neg (by omega), if_neg (by omega)]
    ring
  refine ⟨b, h1, fun g => ?_, h2⟩
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    rcases Nat.lt_or_ge g 2 with h | h
    · obtain rfl : g = 1 := by omega
      rw [h1]; norm_num
    · have h3 := h2 g h
      have h4 : 0 ≤ ∑ r ∈ Finset.Ioo 0 g, b r * b (g - r) := by
        refine Finset.sum_nonneg fun r hr => ?_
        rw [Finset.mem_Ioo] at hr
        exact mul_nonneg (ih r hr.2 hr.1).le (ih (g - r) (by omega) (by omega)).le
      have h5 := ih (g - 1) (by omega) (by omega)
      have h6 : (2 : ℚ) ≤ g := by exact_mod_cast h
      have h7 : 0 < (3 * (g : ℚ) - 4) * b (g - 1) := mul_pos (by linarith) h5
      linarith

variable {A : Type} [CommRing A] [Algebra ℚ A]

lemma nat_cancel {n : ℕ} (hn : n ≠ 0) {a b : A} (h : (n : A) * a = n * b) : a = b := by
  have h1 : algebraMap ℚ A (1 / n) * (n : A) = 1 := by
    rw [← map_natCast (algebraMap ℚ A) n, ← map_mul, one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), map_one]
  calc a = algebraMap ℚ A (1 / n) * (n * a) := by rw [← mul_assoc, h1, one_mul]
    _ = b := by rw [h, ← mul_assoc, h1, one_mul]

/-- The antiderivative without constant term. -/
noncomputable def integ (p : A[X]) : A[X] :=
  ∑ n ∈ Finset.range (p.natDegree + 1), monomial (n + 1) (algebraMap ℚ A (1 / ((n + 1 : ℕ) : ℚ)) * p.coeff n)

lemma derivative_integ (p : A[X]) : derivative (integ p) = p := by
  unfold integ
  rw [derivative_sum]
  conv_rhs => rw [p.as_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_monomial, Nat.add_sub_cancel]
  congr 1
  refine nat_cancel (n := n + 1) (by omega) ?_
  have h1 : algebraMap ℚ A (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : A) = 1 := by
    rw [← map_natCast (algebraMap ℚ A) (n + 1), ← map_mul, one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), map_one]
  linear_combination ((n + 1 : ℕ) : A) * p.coeff n * h1

lemma eval_integ (p : A[X]) : (integ p).eval 0 = 0 := by
  unfold integ
  rw [eval_finsetSum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [eval_monomial]
  simp

lemma eq_of_derivative {p q : A[X]} (h : derivative p = derivative q) (h0 : p.eval 0 = q.eval 0) :
    p = q := by
  ext n
  rcases n with _ | n
  · rwa [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
  · have h1 := congrArg (fun r => r.coeff n) h
    simp only [coeff_derivative] at h1
    refine nat_cancel (n := n + 1) (by omega) ?_
    push_cast
    linear_combination h1

/-- The right hand side of the anomaly equation. -/
noncomputable def rhs (θ : Derivation ℚ A A) (c s h f₁ : A) (F : ℕ → A[X]) (g : ℕ) : A[X] :=
  cov θ c s h (dF θ c s h f₁ F (g - 1)) +
      ∑ r ∈ Finset.Ioo 0 g, dF θ c s h f₁ F r * dF θ c s h f₁ F (g - r)

lemma dF_congr (θ : Derivation ℚ A A) (c s h f₁ : A) {F F' : ℕ → A[X]} {g : ℕ}
    (H : 2 ≤ g → F g = F' g) (hg : 1 ≤ g) : dF θ c s h f₁ F g = dF θ c s h f₁ F' g := by
  unfold dF
  by_cases h1 : g = 1
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, H (by omega)]

lemma rhs_congr (θ : Derivation ℚ A A) (c s h f₁ : A) {F F' : ℕ → A[X]} {g : ℕ} (hg : 2 ≤ g)
    (H : ∀ r < g, 2 ≤ r → F r = F' r) : rhs θ c s h f₁ F g = rhs θ c s h f₁ F' g := by
  unfold rhs
  rw [dF_congr θ c s h f₁ (H (g - 1) (by omega)) (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Ioo] at hr
  rw [dF_congr θ c s h f₁ (H r hr.2) hr.1, dF_congr θ c s h f₁ (H (g - r) (by omega)) (by omega)]

lemma two_cancel {p q : A[X]} (h : 2 * p = 2 * q) : p = q := by
  ext n
  have h1 := congrArg (fun r => r.coeff n) h
  refine nat_cancel (n := 2) (by omega) ?_
  have h2 : ∀ r : A[X], (2 * r).coeff n = 2 * r.coeff n := fun r => by
    rw [two_mul, coeff_add, two_mul]
  simpa only [h2, Nat.cast_ofNat] using h1

lemma exists_unique (θ : Derivation ℚ A A) (c s h f₁ : A) (f : ℕ → A) :
    ∃ F : ℕ → A[X], (Anomaly θ c s h f₁ F ∧ ∀ g, 2 ≤ g → (F g).eval 0 = f g) ∧
      ∀ F' : ℕ → A[X], (Anomaly θ c s h f₁ F' ∧ ∀ g, 2 ≤ g → (F' g).eval 0 = f g) →
        ∀ g, 2 ≤ g → F' g = F g := by
  classical
  obtain ⟨F, hF⟩ := strong_rec (T := A[X]) (fun g F => if 2 ≤ g then
      C (f g) + integ (C (algebraMap ℚ A (1 / 2)) * rhs θ c s h f₁ F g) else 0) (by
    intro g u v H
    by_cases hg : 2 ≤ g
    · simp only [hg, if_true]
      rw [rhs_congr θ c s h f₁ hg fun r hr _ => H r hr]
    · simp only [hg, if_false])
  have half : (2 : A[X]) * C (algebraMap ℚ A (1 / 2)) = 1 := by
    have : (2 : A[X]) = C (algebraMap ℚ A 2) := by
      rw [map_ofNat, map_ofNat]
    rw [this, ← C_mul, ← map_mul]
    norm_num
  have hA : Anomaly θ c s h f₁ F := by
    intro g hg
    have h1 := hF g
    simp only [hg, if_true] at h1
    rw [h1, derivative_add, derivative_C, zero_add, derivative_integ, ← mul_assoc, half, one_mul]
    rfl
  have h0 : ∀ g, 2 ≤ g → (F g).eval 0 = f g := by
    intro g hg
    have h1 := hF g
    simp only [hg, if_true] at h1
    rw [h1, eval_add, eval_C, eval_integ, add_zero]
  refine ⟨F, ⟨hA, h0⟩, ?_⟩
  rintro F' ⟨hA', h0'⟩ g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    refine eq_of_derivative (two_cancel ?_) ((h0' g hg).trans (h0 g hg).symm)
    rw [hA g hg, hA' g hg]
    exact rhs_congr θ c s h f₁ hg ih

/-- `p` has degree at most `n` and leading coefficient `a`. -/
def Lead (p : A[X]) (n : ℕ) (a : A) : Prop := p.natDegree ≤ n ∧ p.coeff n = a

lemma lead_mul {p q : A[X]} {n m : ℕ} {a b : A} (hp : Lead p n a) (hq : Lead q m b) :
    Lead (p * q) (n + m) (a * b) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

lemma lead_add {p q : A[X]} {n : ℕ} {a b : A} (hp : Lead p n a) (hq : Lead q n b) :
    Lead (p + q) n (a + b) :=
  ⟨natDegree_add_le_of_degree_le hp.1 hq.1, by rw [coeff_add, hp.2, hq.2]⟩

lemma lead_low {p : A[X]} {n m : ℕ} (hp : p.natDegree ≤ m) (h : m < n) : Lead p n 0 :=
  ⟨hp.trans h.le, coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)⟩

lemma lead_quad (c s h : A) : Lead (C c * X ^ 2 - 2 * C s * X + C h) 2 c := by
  have e : C c * X ^ 2 - 2 * C s * X + C h = C c * X ^ 2 + C (-(2 * s)) * X + C h := by
    simp only [C_neg, C_mul]
    rw [show (C (2 : A) : A[X]) = 2 from map_ofNat _ _]
    ring
  rw [e]
  refine ⟨natDegree_quadratic_le, ?_⟩
  simp [coeff_X, coeff_C]

lemma lead_der (θ : Derivation ℚ A A) (c s h : A) {p : A[X]} {n : ℕ} {a : A} (hp : Lead p n a) :
    Lead (der θ c s h p) (n + 1) (n * a * c) := by
  have h1 : (p.sum fun n a => monomial n (θ a)).natDegree ≤ n := by
    rw [Polynomial.sum]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_monomial_le _).trans ((le_natDegree_of_mem_supp i hi).trans hp.1)
  have h2 := lead_low h1 (Nat.lt_succ_self n)
  unfold der
  rw [← zero_add ((n : A) * a * c)]
  refine lead_add h2 ?_
  rcases n with _ | n
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]
    simp [Lead]
  · have h3 : Lead (derivative p) n (((n + 1 : ℕ) : A) * a) := by
      refine ⟨(natDegree_derivative_le p).trans (by have := hp.1; omega), ?_⟩
      rw [coeff_derivative, hp.2]
      push_cast
      ring
    exact (lead_mul h3 (lead_quad c s h) :)

lemma lead_cov (θ : Derivation ℚ A A) (c s h : A) {p : A[X]} {n : ℕ} {a : A} (hp : Lead p n a) :
    Lead (cov θ c s h p) (n + 1) ((n + 1) * a * c) := by
  have h1 : Lead (C c * X - C s) 1 c := by
    rw [sub_eq_add_neg, ← C_neg]
    refine ⟨natDegree_linear_le, ?_⟩
    simp [coeff_C]
  have h2 := lead_mul h1 hp
  rw [add_comm 1 n] at h2
  have h3 := lead_add (lead_der θ c s h hp) h2
  unfold cov
  convert h3 using 1
  ring

lemma lead_sum {ι : Type} (S : Finset ι) (p : ι → A[X]) (a : ι → A) (n : ℕ)
    (H : ∀ i ∈ S, Lead (p i) n (a i)) : Lead (∑ i ∈ S, p i) n (∑ i ∈ S, a i) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (H i hi).1, by
    rw [finsetSum_coeff]; exact Finset.sum_congr rfl fun i hi => (H i hi).2⟩

lemma lead_of_derivative {p : A[X]} {n : ℕ} {a : A} (H : Lead (derivative p) n a) :
    p.natDegree ≤ n + 1 ∧ ((n + 1 : ℕ) : A) * p.coeff (n + 1) = a := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 : (derivative p).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (H.1.trans_lt (by omega))
    rw [coeff_derivative] at h1
    refine nat_cancel (n := k + 1) (by omega) ?_
    push_cast
    linear_combination h1
  · rw [← H.2, coeff_derivative]
    push_cast
    ring

lemma leading (b : ℕ → ℚ) (hb1 : b 1 = 1 / 2)
    (hb : ∀ g, 2 ≤ g → 2 * b g = (3 * g - 4) * b (g - 1) + ∑ r ∈ Finset.Ioo 0 g, b r * b (g - r))
    (θ : Derivation ℚ A A) (c s h f₁ : A) (F : ℕ → A[X]) (hF : Anomaly θ c s h f₁ F) (g : ℕ)
    (hg : 1 ≤ g) : Lead (dF θ c s h f₁ F g) (3 * g - 2) (algebraMap ℚ A (b g) * c ^ (2 * g - 1)) ∧
      (2 ≤ g → Lead (F g) (3 * g - 3) (algebraMap ℚ A (b g / (3 * g - 3)) * c ^ (2 * g - 2))) := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    rcases Nat.lt_or_ge g 2 with h2 | h2
    · obtain rfl : g = 1 := by omega
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      unfold dF
      rw [if_pos rfl, hb1]
      refine ⟨natDegree_linear_le, ?_⟩
      show (C (algebraMap ℚ A (1 / 2) * c) * X + C f₁).coeff 1 = algebraMap ℚ A (1 / 2) * c ^ 1
      rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero, pow_one]
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      have e0 := hF (k + 2) h2
      have h3 := lead_cov θ c s h (ih (k + 1) (by omega) (by omega)).1
      have h4 := lead_sum (Finset.Ioo 0 (k + 2))
        (fun r => dF θ c s h f₁ F r * dF θ c s h f₁ F (k + 2 - r))
        (fun r => algebraMap ℚ A (b r * b (k + 2 - r)) * c ^ (2 * k + 2)) (3 * k + 2) (by
          intro r hr
          rw [Finset.mem_Ioo] at hr
          have h5 := lead_mul (ih r hr.2 hr.1).1 (ih (k + 2 - r) (by omega) (by omega)).1
          have e1 : 3 * r - 2 + (3 * (k + 2 - r) - 2) = 3 * k + 2 := by omega
          have e2 : 2 * k + 2 = (2 * r - 1) + (2 * (k + 2 - r) - 1) := by omega
          rw [e1] at h5
          rw [e2, pow_add, map_mul]
          convert h5 using 1
          ring)
      have e3 : 3 * (k + 1) - 2 + 1 = 3 * k + 2 := by omega
      rw [e3] at h3
      have h6 := lead_add h3 h4
      have e4 : k + 2 - 1 = k + 1 := by omega
      rw [e4] at e0
      rw [← e0] at h6
      have h7 : Lead (derivative (F (k + 2))) (3 * k + 2)
          (algebraMap ℚ A (b (k + 2)) * c ^ (2 * k + 2)) := by
        have e5 : ∀ (r : A[X]), C (algebraMap ℚ A (1 / 2)) * (2 * r) = r := by
          intro r
          have : (2 : A[X]) = C (algebraMap ℚ A 2) := by rw [map_ofNat, map_ofNat]
          rw [← mul_assoc, this, ← C_mul, ← map_mul]
          norm_num
        have h8 : Lead (C (algebraMap ℚ A (1 / 2)) : A[X]) 0 (algebraMap ℚ A (1 / 2)) :=
          ⟨(natDegree_C _).le, coeff_C_zero⟩
        have h9 := lead_mul h8 h6
        rw [e5, zero_add] at h9
        convert h9 using 1
        have h10 := hb (k + 2) h2
        rw [e4] at h10
        have h11 : b (k + 2) = 1 / 2 * ((3 * k + 2) * b (k + 1) +
            ∑ r ∈ Finset.Ioo 0 (k + 2), b r * b (k + 2 - r)) := by
          push_cast at h10
          linear_combination h10 / 2
        rw [h11, ← Finset.sum_mul, ← map_sum, map_mul, map_add, map_mul]
        have e6 : algebraMap ℚ A (3 * (k : ℚ) + 2) = ((3 * (k + 1) - 2 : ℕ) : A) + 1 := by
          have : 3 * (k + 1) - 2 = 3 * k + 1 := by omega
          rw [this]
          simp only [map_add, map_mul, map_natCast, map_ofNat]
          push_cast
          ring
        have e7 : 2 * k + 2 = (2 * (k + 1) - 1) + 1 := by omega
        rw [e6, e7, pow_succ]
        ring
      obtain ⟨h12, h13⟩ := lead_of_derivative h7
      have e8 : 3 * (k + 2) - 3 = 3 * k + 2 + 1 := by omega
      have e9 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
      have h14 : Lead (F (k + 2)) (3 * (k + 2) - 3)
          (algebraMap ℚ A (b (k + 2) / (3 * ((k + 2 : ℕ) : ℚ) - 3)) * c ^ (2 * (k + 2) - 2)) := by
        rw [e8, e9]
        refine ⟨h12, nat_cancel (n := 3 * k + 2 + 1) (by omega) ?_⟩
        rw [h13, ← mul_assoc, ← map_natCast (algebraMap ℚ A) (3 * k + 2 + 1), ← map_mul]
        congr 2
        have : (3 * (k : ℚ) + 3) ≠ 0 := by positivity
        push_cast
        rw [show 3 * ((k : ℚ) + 2) - 3 = 3 * k + 3 by ring,
          show 3 * (k : ℚ) + 2 + 1 = 3 * k + 3 by ring, mul_div_cancel₀ _ this]
      refine ⟨?_, fun _ => h14⟩
      have h15 := lead_der θ c s h h14
      unfold dF
      rw [if_neg (by omega)]
      have e10 : 3 * (k + 2) - 3 + 1 = 3 * (k + 2) - 2 := by omega
      rw [e10] at h15
      convert h15 using 1
      have e11 : 2 * (k + 2) - 1 = 2 * (k + 2) - 2 + 1 := by omega
      rw [e11, pow_succ, ← map_natCast (algebraMap ℚ A) (3 * (k + 2) - 3), ← mul_assoc, ← mul_assoc,
        ← map_mul]
      congr 3
      have : (3 * (k : ℚ) + 3) ≠ 0 := by positivity
      rw [e8]
      push_cast
      rw [show 3 * ((k : ℚ) + 2) - 3 = 3 * k + 3 by ring,
          show 3 * (k : ℚ) + 2 + 1 = 3 * k + 3 by ring, mul_div_cancel₀ _ this]

end OMA.P322267

open OMA.P322267 in
theorem OMA.solution : type_of% @OMA.S_mo_322267.main := by
  obtain ⟨b, h1, h2, h3⟩ := b_exists
  refine ⟨b, h1, h2, h3, ?_⟩
  intro A _ _ θ c s h f₁
  refine ⟨exists_unique θ c s h f₁, fun F hF => ?_⟩
  have H := fun g (hg : 2 ≤ g) => (leading b h1 h3 θ c s h f₁ F hF g (by omega)).2 hg
  refine ⟨fun g hg => (H g hg).1, fun g hg => (H g hg).2, ?_⟩
  have h4 := (H 2 le_rfl).2
  have h5 : b 2 = 5 / 8 := by
    have h6 := h3 2 le_rfl
    have h7 : Finset.Ioo 0 2 = {1} := by decide
    rw [h7, Finset.sum_singleton] at h6
    norm_num [h1] at h6
    linarith
  rw [h5] at h4
  norm_num at h4 ⊢
  exact h4

import OMAStatements.S_mo_296668

open OMA.S_mo_296668

namespace OMA.P296668

open Complex

/-- One factor of the product at a complex place. -/
noncomputable def F (i : ℕ) (h : ℕ → ℕ) (s : ℂ) (p : ℕ) : ℂ := Gammaℂ (s - (min p (i - p) : ℕ)) ^ h p

theorem q1 (i : ℕ) (h : ℕ → ℕ) (hsym : ∀ p ≤ i, h (i - p) = h p) (s : ℂ) :
    LC i h s = LR i (fun p => 2 * h p) (h (i / 2)) (h (i / 2)) s := by
  have h0 : LC i h s = ∏ p ∈ Finset.range (i + 1), F i h s p := rfl
  have hA : ∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), F i h s p =
      ∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), Gammaℂ (s - p) ^ h p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : 2 * p < i := (Finset.mem_filter.1 hp).2
    unfold F
    rw [Nat.min_eq_left (by omega)]
  have hB : ∏ p ∈ (Finset.range (i + 1)).filter (fun p => i < 2 * p), F i h s p =
      ∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), Gammaℂ (s - p) ^ h p := by
    apply Finset.prod_nbij' (fun p => i - p) (fun p => i - p)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      unfold F
      rw [Nat.min_eq_right (by omega), hsym p (by omega)]
  have hC : ∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p = i), F i h s p =
      (if 2 ∣ i then Gammaℝ (s - (i / 2 : ℕ)) ^ h (i / 2) * Gammaℝ (s - (i / 2 : ℕ) + 1) ^ h (i / 2)
        else 1) := by
    by_cases hd : 2 ∣ i
    · have e : (Finset.range (i + 1)).filter (fun p => 2 * p = i) = {i / 2} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      rw [e, Finset.prod_singleton, if_pos hd, ← mul_pow, Complex.Gammaℝ_mul_Gammaℝ_add_one]
      unfold F
      rw [Nat.min_eq_left (by omega)]
    · have e : (Finset.range (i + 1)).filter (fun p => 2 * p = i) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [e, Finset.prod_empty, if_neg hd]
  have hsplit : ∏ p ∈ Finset.range (i + 1), F i h s p =
      (∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), F i h s p) *
      ((∏ p ∈ (Finset.range (i + 1)).filter (fun p => i < 2 * p), F i h s p) *
       (∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p = i), F i h s p)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (i + 1)) (fun p => 2 * p < i) (F i h s)]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not
      ((Finset.range (i + 1)).filter (fun p => ¬ 2 * p < i)) (fun p => i < 2 * p) (F i h s)]
    congr 1
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
  have hD : ∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), Gammaℂ (s - p) ^ (2 * h p) =
      (∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), Gammaℂ (s - p) ^ h p) *
      (∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), Gammaℂ (s - p) ^ h p) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [two_mul, pow_add]
  have h1 : LR i (fun p => 2 * h p) (h (i / 2)) (h (i / 2)) s =
      (∏ p ∈ (Finset.range (i + 1)).filter (fun p => 2 * p < i), Gammaℂ (s - p) ^ (2 * h p)) *
      (if 2 ∣ i then Gammaℝ (s - (i / 2 : ℕ)) ^ h (i / 2) * Gammaℝ (s - (i / 2 : ℕ) + 1) ^ h (i / 2)
        else 1) := rfl
  rw [h0, h1, hsplit, hA, hB, hC, hD, mul_assoc]

theorem q2a (j : ℕ) (s : ℂ) (hs : 1 + (j : ℝ) < s.re) :
    HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ j * ((p : ℕ) : ℂ) ^ (-s))⁻¹) (riemannZeta (s - j)) ∧
      riemannZeta (s - j) ≠ 0 := by
  have hs' : 1 < (s - (j : ℂ)).re := by
    rw [Complex.sub_re, Complex.natCast_re]
    linarith
  have e : ∀ p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ))) = ((p : ℕ) : ℂ) ^ j * ((p : ℕ) : ℂ) ^ (-s) := by
    intro p
    have hp : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero
    rw [show -(s - (j : ℂ)) = (j : ℂ) + -s by ring, Complex.cpow_add _ _ hp, Complex.cpow_natCast]
  have h : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ))))⁻¹) (riemannZeta (s - j)) :=
    riemannZeta_eulerProduct_hasProd hs'
  have h2 : (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-(s - (j : ℂ))))⁻¹) =
      fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ j * ((p : ℕ) : ℂ) ^ (-s))⁻¹ :=
    funext fun p => by rw [e p]
  rw [h2] at h
  exact ⟨h, riemannZeta_ne_zero_of_one_lt_re hs'⟩

theorem q2b (j : ℕ) (s : ℂ) (hs : s ≠ 1 + j) : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (z - j)) s := by
  have hne : s - (j : ℂ) ≠ 1 := fun h => hs (by linear_combination h)
  exact (differentiableAt_riemannZeta hne).comp s (differentiableAt_id.sub_const _)

theorem q2c (j : ℕ) (s : ℂ) (hre : s.re = 1 + j) : riemannZeta (s - j) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_le_re
  rw [Complex.sub_re, Complex.natCast_re, hre]
  simp

theorem q2d (j : ℕ) (s : ℂ) : completedRiemannZeta (2 * j + 1 - s - j) = completedRiemannZeta (s - j) := by
  rw [show 2 * (j : ℂ) + 1 - s - j = 1 - (s - j) by ring, completedRiemannZeta_one_sub]

theorem q2e (j : ℕ) (s : ℂ) (hs : s ≠ j) :
    riemannZeta (s - j) = completedRiemannZeta (s - j) / LR (2 * j) (fun _ => 0) 1 0 s := by
  have hLR : LR (2 * j) (fun _ => 0) 1 0 s = Gammaℝ (s - j) := by
    unfold LR
    rw [if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left j (by norm_num : 0 < 2)]
    simp
  rw [hLR]
  exact riemannZeta_def_of_ne_zero (sub_ne_zero.2 hs)

end OMA.P296668

theorem OMA.solution : type_of% @OMA.S_mo_296668.main := by
  refine ⟨OMA.P296668.q1, fun j => ⟨OMA.P296668.q2a j, OMA.P296668.q2b j, ?_, OMA.P296668.q2d j,
    OMA.P296668.q2e j⟩⟩
  intro s hre _
  exact OMA.P296668.q2c j s hre

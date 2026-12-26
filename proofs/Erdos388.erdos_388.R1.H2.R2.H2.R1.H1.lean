import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2_H2_R1

open Filter

private lemma block_choose (m k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (m+i)) = k.factorial * (m+k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range,
    ← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  simp [Nat.add_assoc]

private lemma growth_bound (d : ℕ) :
    ∃ N : ℕ, ∀ g : ℕ, N ≤ g → g^d < 2^(g/2) := by
  obtain ⟨N,h⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (d*3) (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨N+3, fun g hg => ?_⟩
  have ht : (g:ℝ)^(d*3) / 2^g < 1 := h g (by omega)
  rw [div_lt_iff₀ (by positivity), one_mul] at ht
  have hn : g^(d*3) < 2^g := by exact_mod_cast ht
  by_contra! he
  apply hn.not_ge
  rw [pow_mul]
  exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show g ≤ g/2*3 by omega)).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left he 3)

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H2_R2_H2_R1.H1 := by
  intro a b C hb hab
  let d := C*a
  obtain ⟨N,hN⟩ := growth_bound (d+2)
  refine ⟨N+b+2, ?_⟩
  intro g m x hg _sep eqn
  have bg : 0 < b*g := Nat.mul_pos hb (by omega)
  have dv : (b*g).factorial * (2*(g/2)).factorial ∣ (a*g).factorial := by
    apply (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
    apply Nat.factorial_dvd_factorial
    have h := Nat.mul_le_mul_right g hab
    rw [Nat.succ_mul] at h
    omega
  have dc : (2*(g/2)).factorial ∣ (x+b*g).choose (b*g) := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos (b*g))
    rw [block_choose, block_choose] at eqn
    rw [← eqn]
    exact dv.trans (dvd_mul_right _ _)
  have val := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.choose_pos (Nat.le_add_left (b*g) x)).ne').mpr dc 2
  rw [Nat.factorization_factorial_mul Nat.prime_two] at val
  have endpoint : g^(d+2) < x+b*g :=
    (hN g (by omega)).trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show g/2 ≤ ((x+b*g).choose (b*g)).factorization 2 by omega)).trans
        (Nat.pow_factorization_choose_le (by omega)))
  have hx : g^d < x := by
    have hbg := Nat.mul_le_mul_right g (show b+1 ≤ g by omega)
    rw [Nat.add_mul, one_mul] at hbg
    rw [pow_add, sq] at endpoint
    have hp : 1 ≤ g^d := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (g^d) hbg, Nat.mul_le_mul_right (b*g) hp,
      Nat.mul_le_mul_left (g^d) (show 1 ≤ g by omega)]
  rw [eqn, Nat.mul_assoc a b g, pow_mul, ← pow_mul g C a]
  calc
    (g^d)^(b*g) < x^(b*g) := Nat.pow_lt_pow_left hx bg.ne'
    _ = ∏ _i ∈ Finset.Icc 1 (b*g), x := by simp
    _ ≤ _ := Finset.prod_le_prod' (fun i _ => Nat.le_add_right x i)

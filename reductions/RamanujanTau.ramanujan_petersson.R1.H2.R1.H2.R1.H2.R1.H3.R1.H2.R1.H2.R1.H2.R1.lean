import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy

/-!
Cutoff-and-Abel-summation reduction for the small-`t` growth bound of the Laplace-theta series
`Phi_m(t) = ∑' n : ℕ, b_m(n) * exp (-n * t)` associated with `L(s, Delta x Sym^(2m - 1) Delta)`
(`m >= 2`).

For any `t in (0, 1]` and `delta > 0`, set `N = floor(t ^ (-(1 + delta)))` and split `Phi_m(t)`
into its finite main sum over `1 <= n <= N` and its exponential tail over `n >= N + 1`:
* `H1`: unconditional summability and uniform `O(1)` bound on the tail beyond `N`
  (provable directly from Hecke's cusp-form bound on the coefficients of `Delta`).
* `H2`: partial-sum growth bound `‖∑_{n=1}^N b_m(n)‖ <= A * N ^ (11 * m + 1 + eps)` for every
  `m >= 2` and `eps > 0`.

Inside `main`, finite Abel summation converts `H2` into a bound on the finite main sum over
`1 <= n <= N`, and combining with `H1` yields `‖Phi_m(t)‖ <= C * t ^ (-(11 * m + 1 + eps))`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Complex

/-- Unconditional summability and uniform boundedness of the exponential tail of the
Laplace-theta series for `L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`) beyond the cutoff
`N = floor(t ^ (-(1 + delta)))`. -/
def H1 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  ∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      let N : ℕ := Nat.floor (t ^ (-(1 + δ)))
      Summable (fun n : ℕ => b m n * Complex.exp (-((n : ℂ) * (t : ℂ)))) ∧
      ‖∑' n : ℕ, b m (n + (N + 1)) * Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖ ≤ C

/-- Partial-sum growth bound for the Dirichlet coefficients of
`L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`). -/
def H2 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
      ‖∑ n ∈ Finset.Icc 1 N, b m n‖ ≤ A * (N : ℝ) ^ (11 * (m : ℝ) + 1 + ε)

section

private lemma sum_Icc_succ (f : ℕ → ℂ) (a : ℕ) :
    ∑ n ∈ Finset.Icc 1 (a + 1), f n = (∑ n ∈ Finset.Icc 1 a, f n) + f (a + 1) := by
  have h1 : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : a + 1 ∉ Finset.Icc 1 a := by simp
  rw [h1, Finset.sum_insert h2, add_comm]

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℂ) (hf0 : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), f n = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp [hf0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, sum_Icc_succ]

private lemma finite_abel_summation (c w : ℕ → ℂ) :
    ∀ m : ℕ,
      ∑ n ∈ Finset.Icc 1 (m + 1), c n * w n =
        (∑ n ∈ Finset.Icc 1 (m + 1), c n) * w (m + 1) +
        ∑ k ∈ Finset.Icc 1 m, (∑ n ∈ Finset.Icc 1 k, c n) * (w k - w (k + 1)) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [sum_Icc_succ (fun n => c n * w n) (m + 1), ih,
      sum_Icc_succ c (m + 1),
      sum_Icc_succ (fun k => (∑ n ∈ Finset.Icc 1 k, c n) * (w k - w (k + 1))) m]
    ring

private lemma norm_exp_neg_le_one (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖Complex.exp (-((n : ℂ) * (t : ℂ)))‖ ≤ 1 := by
  have h1 : Complex.exp (-((n : ℂ) * (t : ℂ))) = ((Real.exp (-((n : ℝ) * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma norm_exp_neg_sub_exp_neg_succ (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖Complex.exp (-((k : ℂ) * (t : ℂ))) - Complex.exp (-(((k + 1 : ℕ) : ℂ) * (t : ℂ)))‖ ≤ t := by
  have h1 : Complex.exp (-((k : ℂ) * (t : ℂ))) = ((Real.exp (-((k : ℝ) * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  have h2 : Complex.exp (-(((k + 1 : ℕ) : ℂ) * (t : ℂ))) =
      ((Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hle : Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) ≤ Real.exp (-((k : ℝ) * t)) :=
    Real.exp_le_exp.mpr (by push_cast; nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) = Real.exp (-((k : ℝ) * t)) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hfac : Real.exp (-((k : ℝ) * t)) - Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) =
      Real.exp (-((k : ℝ) * t)) * (1 - Real.exp (-t)) := by
    rw [hexp]
    ring
  rw [hfac]
  have hE1 : Real.exp (-((k : ℝ) * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hE2 : 1 - Real.exp (-t) ≤ t := by
    linarith [Real.add_one_le_exp (-t)]
  have hE2_nn : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
  nlinarith [Real.exp_pos (-((k : ℝ) * t))]

end

theorem main :
    H1 → H2 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm ε hε
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := by dsimp [ε']; linarith
  set a : ℝ := 11 * (m : ℝ) + 1 + ε'
  have ha_pos : 0 < a := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp [a]
    linarith
  set δ : ℝ := ε / (2 * (a + 1))
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  set B : ℝ := 11 * (m : ℝ) + 1 + ε
  have hB_pos : 0 < B := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp [B]
    linarith
  have hδ_eq : δ * (a + 1) = ε / 2 := by
    dsimp [δ]
    have hne : a + 1 ≠ 0 := by linarith
    field_simp [hne]
  have h_exp1 : -B ≤ -(1 + δ) * a := by
    have h1 : (1 + δ) * a ≤ B := by
      have : δ * a ≤ δ * (a + 1) := by nlinarith
      dsimp [B, a, ε'] at *
      linarith
    linarith
  have h_exp2 : 1 + -(1 + δ) * (a + 1) = -B := by
    calc 1 + -(1 + δ) * (a + 1) = -a - δ * (a + 1) := by ring
      _ = -a - ε / 2 := by rw [hδ_eq]
      _ = -B := by dsimp [B, a, ε']; ring
  obtain ⟨C_tail, htail⟩ := h1 m hm δ hδ_pos
  obtain ⟨A, hpart⟩ := h2 m hm ε' hε'_pos
  set A' : ℝ := max A 0
  set C' : ℝ := max C_tail 0
  have hA'_nn : 0 ≤ A' := le_max_right A 0
  have hC'_nn : 0 ≤ C' := le_max_right C_tail 0
  refine ⟨2 * A' + C', fun t ht ht1 => ?_⟩
  set N : ℕ := Nat.floor (t ^ (-(1 + δ)))
  have h1_le_tpow : (1 : ℝ) ≤ t ^ (-(1 + δ)) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (-(1 + δ)) := (Real.one_rpow _).symm
      _ ≤ t ^ (-(1 + δ)) := Real.rpow_le_rpow_of_nonpos ht ht1 (by linarith)
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast h1_le_tpow)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ t ^ (-(1 + δ)) := Nat.floor_le (by positivity)
  have h1_le_tB : (1 : ℝ) ≤ t ^ (-B) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (-B) := (Real.one_rpow _).symm
      _ ≤ t ^ (-B) := Real.rpow_le_rpow_of_nonpos ht ht1 (by linarith)
  obtain ⟨hsumm, htail_le⟩ := htail t ht ht1
  have hsplit :
      ∑' n : ℕ, b m n * Complex.exp (-((n : ℂ) * (t : ℂ))) =
        (∑ n ∈ Finset.range (N + 1), b m n * Complex.exp (-((n : ℂ) * (t : ℂ)))) +
        ∑' n : ℕ, b m (n + (N + 1)) * Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ))) :=
    (hsumm.sum_add_tsum_nat_add (N + 1)).symm
  have hzero : b m 0 * Complex.exp (-(((0 : ℕ) : ℂ) * (t : ℂ))) = 0 := by
    simp [b]
  have hrange_eq :
      ∑ n ∈ Finset.range (N + 1), b m n * Complex.exp (-((n : ℂ) * (t : ℂ))) =
        ∑ n ∈ Finset.Icc 1 N, b m n * Complex.exp (-((n : ℂ) * (t : ℂ))) :=
    sum_range_succ_eq_sum_Icc (fun n => b m n * Complex.exp (-((n : ℂ) * (t : ℂ)))) hzero N
  obtain ⟨M, hM⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  have habel :
      ∑ n ∈ Finset.Icc 1 N, b m n * Complex.exp (-((n : ℂ) * (t : ℂ))) =
        (∑ n ∈ Finset.Icc 1 N, b m n) * Complex.exp (-((N : ℂ) * (t : ℂ))) +
        ∑ k ∈ Finset.Icc 1 M,
          (∑ n ∈ Finset.Icc 1 k, b m n) *
            (Complex.exp (-((k : ℂ) * (t : ℂ))) -
              Complex.exp (-(((k + 1 : ℕ) : ℂ) * (t : ℂ)))) := by
    rw [hM]
    exact finite_abel_summation (b m) (fun n => Complex.exp (-((n : ℂ) * (t : ℂ)))) M
  have hterm1 :
      ‖(∑ n ∈ Finset.Icc 1 N, b m n) * Complex.exp (-((N : ℂ) * (t : ℂ)))‖ ≤ A' * t ^ (-B) := by
    rw [norm_mul]
    have hS : ‖∑ n ∈ Finset.Icc 1 N, b m n‖ ≤ A' * (N : ℝ) ^ a := by
      have h0 := hpart N hN_ge1
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left A 0) (Real.rpow_nonneg hN_pos.le _))
    have hE : ‖Complex.exp (-((N : ℂ) * (t : ℂ)))‖ ≤ 1 := norm_exp_neg_le_one N ht
    have hpow : (N : ℝ) ^ a ≤ t ^ (-B) := by
      calc (N : ℝ) ^ a
          ≤ (t ^ (-(1 + δ))) ^ a := Real.rpow_le_rpow hN_pos.le hN_le ha_pos.le
        _ = t ^ (-(1 + δ) * a) := (Real.rpow_mul ht.le _ _).symm
        _ ≤ t ^ (-B) := Real.rpow_le_rpow_of_exponent_ge ht ht1 h_exp1
    calc ‖∑ n ∈ Finset.Icc 1 N, b m n‖ * ‖Complex.exp (-((N : ℂ) * (t : ℂ)))‖
        ≤ (A' * (N : ℝ) ^ a) * 1 := mul_le_mul hS hE (norm_nonneg _) (by positivity)
      _ = A' * (N : ℝ) ^ a := mul_one _
      _ ≤ A' * t ^ (-B) := mul_le_mul_of_nonneg_left hpow hA'_nn
  have hterm2 :
      ‖∑ k ∈ Finset.Icc 1 M,
          (∑ n ∈ Finset.Icc 1 k, b m n) *
            (Complex.exp (-((k : ℂ) * (t : ℂ))) -
              Complex.exp (-(((k + 1 : ℕ) : ℂ) * (t : ℂ))))‖ ≤ A' * t ^ (-B) := by
    have hsum_le :
        ‖∑ k ∈ Finset.Icc 1 M,
            (∑ n ∈ Finset.Icc 1 k, b m n) *
              (Complex.exp (-((k : ℂ) * (t : ℂ))) -
                Complex.exp (-(((k + 1 : ℕ) : ℂ) * (t : ℂ))))‖ ≤
        ∑ k ∈ Finset.Icc 1 M, A' * (N : ℝ) ^ a * t := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_leN : (k : ℝ) ≤ (N : ℝ) := by
        have : k ≤ N := by
          have := (Finset.mem_Icc.mp hk).2
          omega
        exact_mod_cast this
      rw [norm_mul]
      have hSk : ‖∑ n ∈ Finset.Icc 1 k, b m n‖ ≤ A' * (N : ℝ) ^ a := by
        have h0 := hpart k hk_ge1
        have h1 : A * (k : ℝ) ^ a ≤ A' * (k : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right (le_max_left A 0) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        have h2 : (k : ℝ) ^ a ≤ (N : ℝ) ^ a :=
          Real.rpow_le_rpow (Nat.cast_nonneg k) hk_leN ha_pos.le
        exact h0.trans (h1.trans (mul_le_mul_of_nonneg_left h2 hA'_nn))
      have hdiff := norm_exp_neg_sub_exp_neg_succ k ht
      exact mul_le_mul hSk hdiff (norm_nonneg _) (by positivity)
    have hcard : ((Finset.Icc 1 M).card : ℝ) ≤ (N : ℝ) := by
      rw [Nat.card_Icc]
      have : M + 1 - 1 ≤ N := by omega
      exact_mod_cast this
    have hpow2 : t * ((N : ℝ) * (N : ℝ) ^ a) ≤ t ^ (-B) := by
      have hNa1 : (N : ℝ) * (N : ℝ) ^ a = (N : ℝ) ^ (a + 1) := by
        rw [Real.rpow_add_one hN_pos.ne', mul_comm]
      rw [hNa1]
      calc t * (N : ℝ) ^ (a + 1)
          ≤ t * (t ^ (-(1 + δ))) ^ (a + 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hN_pos.le hN_le (by linarith)) ht.le
        _ = t ^ (1 : ℝ) * t ^ (-(1 + δ) * (a + 1)) := by
            rw [Real.rpow_one, ← Real.rpow_mul ht.le]
        _ = t ^ (1 + -(1 + δ) * (a + 1)) := (Real.rpow_add ht _ _).symm
        _ = t ^ (-B) := by rw [h_exp2]
    calc ‖∑ k ∈ Finset.Icc 1 M,
            (∑ n ∈ Finset.Icc 1 k, b m n) *
              (Complex.exp (-((k : ℂ) * (t : ℂ))) -
                Complex.exp (-(((k + 1 : ℕ) : ℂ) * (t : ℂ))))‖
        ≤ ∑ k ∈ Finset.Icc 1 M, A' * (N : ℝ) ^ a * t := hsum_le
      _ = ((Finset.Icc 1 M).card : ℝ) * (A' * (N : ℝ) ^ a * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (A' * (N : ℝ) ^ a * t) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A' * (t * ((N : ℝ) * (N : ℝ) ^ a)) := by ring
      _ ≤ A' * t ^ (-B) := mul_le_mul_of_nonneg_left hpow2 hA'_nn
  have hterm3 :
      ‖∑' n : ℕ, b m (n + (N + 1)) * Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖ ≤
        C' * t ^ (-B) := by
    calc ‖∑' n : ℕ, b m (n + (N + 1)) * Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ)))‖
        ≤ C_tail := htail_le
      _ ≤ C' := le_max_left C_tail 0
      _ = C' * 1 := (mul_one C').symm
      _ ≤ C' * t ^ (-B) := mul_le_mul_of_nonneg_left h1_le_tB hC'_nn
  change ‖∑' n : ℕ, b m n * Complex.exp (-((n : ℂ) * (t : ℂ)))‖ ≤ (2 * A' + C') * t ^ (-B)
  rw [hsplit, hrange_eq, habel]
  have htri1 := norm_add_le
    ((∑ n ∈ Finset.Icc 1 N, b m n) * Complex.exp (-((N : ℂ) * (t : ℂ))) +
      ∑ k ∈ Finset.Icc 1 M,
        (∑ n ∈ Finset.Icc 1 k, b m n) *
          (Complex.exp (-((k : ℂ) * (t : ℂ))) -
            Complex.exp (-(((k + 1 : ℕ) : ℂ) * (t : ℂ)))))
    (∑' n : ℕ, b m (n + (N + 1)) * Complex.exp (-(((n + (N + 1) : ℕ) : ℂ) * (t : ℂ))))
  have htri2 := norm_add_le
    ((∑ n ∈ Finset.Icc 1 N, b m n) * Complex.exp (-((N : ℂ) * (t : ℂ))))
    (∑ k ∈ Finset.Icc 1 M,
      (∑ n ∈ Finset.Icc 1 k, b m n) *
        (Complex.exp (-((k : ℂ) * (t : ℂ))) -
          Complex.exp (-(((k + 1 : ℕ) : ℂ) * (t : ℂ)))))
  linarith

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

import OMAStatements.S_mo_422202

open OMA.S_mo_422202
open Finset

namespace OMA.P_mo_422202

lemma q_eq (b : Bool) : q b = 2 * (if b then (1 : ℝ) else 0) - 1 := by
  cases b <;> simp [q] <;> norm_num

lemma q_mul_self (b : Bool) : q b * q b = 1 := by
  cases b <;> simp [q]

lemma sum_q_ne {N : ℕ} (hN : Odd N) (s : Fin N → Bool) : ∑ i, q (s i) ≠ 0 := by
  intro h
  have h1 : ∑ i, q (s i) = 2 * ((univ.filter (fun i => s i = true)).card : ℝ) - N := by
    simp only [q_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  rw [h1] at h
  have h2 : (N : ℝ) = 2 * ((univ.filter (fun i => s i = true)).card : ℝ) := by linarith
  have h3 : N = 2 * (univ.filter (fun i => s i = true)).card := by exact_mod_cast h2
  obtain ⟨k, hk⟩ := hN
  omega

lemma factor (x : ℝ) (hx : 0 < x) (a b : Bool) :
    x ^ (q a * q b / 2) = if a = b then Real.sqrt x else (Real.sqrt x)⁻¹ := by
  have e : q a * q b / 2 = if a = b then (1 / 2 : ℝ) else -(1 / 2) := by
    cases a <;> cases b <;> simp [q] <;> norm_num
  rw [e, Real.sqrt_eq_rpow]
  split_ifs
  · rfl
  · exact Real.rpow_neg hx.le _

lemma S_eq_beta {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z) :
    S z = ∑ s ∈ univ.filter (fun s : Fin N → Bool => ∑ i, q (s i) = 0),
      ∏ i, ∏ j ∈ Ioi i,
        (if s i = s j then Real.sqrt ‖z i - z j‖ else (Real.sqrt ‖z i - z j‖)⁻¹) := by
  unfold S
  refine Finset.sum_congr rfl (fun s _ => Finset.prod_congr rfl
    (fun i _ => Finset.prod_congr rfl (fun j hj => ?_)))
  exact factor _ (norm_pos_iff.2 (sub_ne_zero.2 (hz.ne (ne_of_lt (mem_Ioi.1 hj))))) _ _

def e2 : Bool × Bool ≃ (Fin 2 → Bool) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv p := by rcases p with ⟨a, b⟩; rfl
  right_inv f := by funext i; fin_cases i <;> rfl

def e4 : Bool × Bool × Bool × Bool ≃ (Fin 4 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv p := by rcases p with ⟨a, b, c, d⟩; rfl
  right_inv f := by funext i; fin_cases i <;> rfl

lemma two_point (z : Fin 2 → ℂ) : S z = 2 * ‖z 0 - z 1‖ ^ (-(1 / 2) : ℝ) := by
  have hI0 : Ioi (0 : Fin 2) = {1} := by decide
  have hI1 : Ioi (1 : Fin 2) = ∅ := by decide
  unfold S
  rw [Finset.sum_filter, ← e2.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [e2, Fin.sum_univ_two, Fin.prod_univ_two, hI0, hI1, q]
  norm_num
  ring_nf

lemma four_point (z : Fin 4 → ℂ) (hz : Function.Injective z) :
    S z = 2 * (‖z 0 - z 1‖ * ‖z 2 - z 3‖ + ‖z 0 - z 2‖ * ‖z 1 - z 3‖ +
          ‖z 0 - z 3‖ * ‖z 1 - z 2‖) /
        Real.sqrt (‖z 0 - z 1‖ * ‖z 0 - z 2‖ * ‖z 0 - z 3‖ * ‖z 1 - z 2‖ * ‖z 1 - z 3‖ *
          ‖z 2 - z 3‖) := by
  have hI0 : Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hI1 : Ioi (1 : Fin 4) = {2, 3} := by decide
  have hI2 : Ioi (2 : Fin 4) = {3} := by decide
  have hI3 : Ioi (3 : Fin 4) = ∅ := by decide
  have hp : ∀ i j : Fin 4, i ≠ j → 0 < ‖z i - z j‖ :=
    fun i j h => norm_pos_iff.2 (sub_ne_zero.2 (hz.ne h))
  rw [S_eq_beta z hz, Finset.sum_filter, ← e4.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [e4, Fin.sum_univ_four, Fin.prod_univ_four, hI0, hI1, hI2, hI3, q]
  norm_num
  obtain ⟨b01, h01, e01⟩ : ∃ b, 0 < b ∧ ‖z 0 - z 1‖ = b ^ 2 :=
    ⟨_, Real.sqrt_pos.2 (hp 0 1 (by decide)), (Real.sq_sqrt (hp 0 1 (by decide)).le).symm⟩
  obtain ⟨b02, h02, e02⟩ : ∃ b, 0 < b ∧ ‖z 0 - z 2‖ = b ^ 2 :=
    ⟨_, Real.sqrt_pos.2 (hp 0 2 (by decide)), (Real.sq_sqrt (hp 0 2 (by decide)).le).symm⟩
  obtain ⟨b03, h03, e03⟩ : ∃ b, 0 < b ∧ ‖z 0 - z 3‖ = b ^ 2 :=
    ⟨_, Real.sqrt_pos.2 (hp 0 3 (by decide)), (Real.sq_sqrt (hp 0 3 (by decide)).le).symm⟩
  obtain ⟨b12, h12, e12⟩ : ∃ b, 0 < b ∧ ‖z 1 - z 2‖ = b ^ 2 :=
    ⟨_, Real.sqrt_pos.2 (hp 1 2 (by decide)), (Real.sq_sqrt (hp 1 2 (by decide)).le).symm⟩
  obtain ⟨b13, h13, e13⟩ : ∃ b, 0 < b ∧ ‖z 1 - z 3‖ = b ^ 2 :=
    ⟨_, Real.sqrt_pos.2 (hp 1 3 (by decide)), (Real.sq_sqrt (hp 1 3 (by decide)).le).symm⟩
  obtain ⟨b23, h23, e23⟩ : ∃ b, 0 < b ∧ ‖z 2 - z 3‖ = b ^ 2 :=
    ⟨_, Real.sqrt_pos.2 (hp 2 3 (by decide)), (Real.sq_sqrt (hp 2 3 (by decide)).le).symm⟩
  rw [e01, e02, e03, e12, e13, e23]
  simp only [Real.sqrt_sq h01.le, Real.sqrt_sq h02.le,
    Real.sqrt_sq h03.le, Real.sqrt_sq h12.le, Real.sqrt_sq h13.le, Real.sqrt_sq h23.le]
  field_simp
  ring

lemma bpz (z : Fin 4 → ℂ) (hz : Function.Injective z) (u : ℂ)
    (hu : u ^ 2 = 1 - (z 0 - z 1) * (z 2 - z 3) / ((z 0 - z 2) * (z 1 - z 3))) :
    Real.sqrt (S z) = (‖1 + u‖ + ‖1 - u‖) * Real.sqrt (‖z 0 - z 2‖ * ‖z 1 - z 3‖) /
      (‖z 0 - z 1‖ * ‖z 0 - z 2‖ * ‖z 0 - z 3‖ * ‖z 1 - z 2‖ * ‖z 1 - z 3‖ *
        ‖z 2 - z 3‖) ^ (1 / 4 : ℝ) := by
  have hn : ∀ i j : Fin 4, i ≠ j → z i - z j ≠ 0 := fun i j h => sub_ne_zero.2 (hz.ne h)
  have hp : ∀ i j : Fin 4, i ≠ j → 0 < ‖z i - z j‖ := fun i j h => norm_pos_iff.2 (hn i j h)
  have p01 := hp 0 1 (by decide)
  have p02 := hp 0 2 (by decide)
  have p03 := hp 0 3 (by decide)
  have p12 := hp 1 2 (by decide)
  have p13 := hp 1 3 (by decide)
  have p23 := hp 2 3 (by decide)
  set x : ℂ := (z 0 - z 1) * (z 2 - z 3) / ((z 0 - z 2) * (z 1 - z 3)) with hx
  have hx1 : 1 - x = (z 0 - z 3) * (z 1 - z 2) / ((z 0 - z 2) * (z 1 - z 3)) := by
    rw [hx]
    field_simp [hn 0 2 (by decide), hn 1 3 (by decide)]
    ring
  have nx : ‖x‖ = ‖z 0 - z 1‖ * ‖z 2 - z 3‖ / (‖z 0 - z 2‖ * ‖z 1 - z 3‖) := by
    rw [hx, norm_div, norm_mul, norm_mul]
  have nx1 : ‖1 - x‖ = ‖z 0 - z 3‖ * ‖z 1 - z 2‖ / (‖z 0 - z 2‖ * ‖z 1 - z 3‖) := by
    rw [hx1, norm_div, norm_mul, norm_mul]
  have hpar : ‖1 + u‖ ^ 2 + ‖1 - u‖ ^ 2 = 2 + 2 * ‖u‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ (1 : ℂ) u
    simp only [norm_one] at h
    rw [sq, sq, sq]
    linarith
  have hu2 : ‖u‖ ^ 2 = ‖1 - x‖ := by rw [← norm_pow, hu]
  have hprod : ‖1 + u‖ * ‖1 - u‖ = ‖x‖ := by
    rw [← norm_mul]
    congr 1
    linear_combination -hu
  have hkey : (‖1 + u‖ + ‖1 - u‖) ^ 2 * (‖z 0 - z 2‖ * ‖z 1 - z 3‖) =
      2 * (‖z 0 - z 1‖ * ‖z 2 - z 3‖ + ‖z 0 - z 2‖ * ‖z 1 - z 3‖ +
          ‖z 0 - z 3‖ * ‖z 1 - z 2‖) := by
    have e : (‖1 + u‖ + ‖1 - u‖) ^ 2 = 2 + 2 * ‖1 - x‖ + 2 * ‖x‖ := by
      rw [← hu2, ← hprod]; nlinarith [hpar]
    rw [e, nx, nx1]
    field_simp
    ring
  set P : ℝ := ‖z 0 - z 1‖ * ‖z 0 - z 2‖ * ‖z 0 - z 3‖ * ‖z 1 - z 2‖ * ‖z 1 - z 3‖ *
    ‖z 2 - z 3‖ with hPdef
  have hP : 0 < P := by positivity
  have hP4 : (P ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt P := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, Real.sqrt_eq_rpow]
    norm_num
  rw [four_point z hz]
  have hR : 2 * (‖z 0 - z 1‖ * ‖z 2 - z 3‖ + ‖z 0 - z 2‖ * ‖z 1 - z 3‖ +
          ‖z 0 - z 3‖ * ‖z 1 - z 2‖) / Real.sqrt P =
      ((‖1 + u‖ + ‖1 - u‖) * Real.sqrt (‖z 0 - z 2‖ * ‖z 1 - z 3‖) / P ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), hP4, hkey]
  rw [hR, Real.sqrt_sq (by positivity)]

lemma pair_sum {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (f i j + f j i) = ∑ i, ∑ j, f i j - ∑ i, f i i := by
  have h1 : ∀ i : Fin N, ∑ j ∈ Ioi i, (f i j + f j i) =
      ∑ j, ((if i < j then f i j else 0) + (if i < j then f j i else 0)) := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
    congr 1 <;> (apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp)
  have h2 : ∀ i j : Fin N, (if i < j then f i j else 0) + (if j < i then f i j else 0) =
      f i j - (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  have h3 : ∑ i, ∑ j, (if i < j then f j i else 0) =
      ∑ i, ∑ j, (if j < i then f i j else 0) := Finset.sum_comm
  simp_rw [h1, Finset.sum_add_distrib]
  rw [h3, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma covariance (N : ℕ) (z : Fin N → ℂ) (a b c d : ℂ) (hz : Function.Injective z)
    (hD : a * d - b * c ≠ 0) (hc : ∀ i, c * z i + d ≠ 0) :
    Real.sqrt (S (fun i => (a * z i + b) / (c * z i + d))) =
      (∏ i, (‖c * z i + d‖ ^ 2 / ‖a * d - b * c‖) ^ (1 / 8 : ℝ)) * Real.sqrt (S z) := by
  set w : Fin N → ℂ := fun i => (a * z i + b) / (c * z i + d) with hw
  set D : ℝ := ‖a * d - b * c‖ with hDdef
  have hDpos : 0 < D := norm_pos_iff.2 hD
  set L : Fin N → ℝ := fun i => Real.log ‖c * z i + d‖ with hL
  have hcpos : ∀ i, 0 < ‖c * z i + d‖ := fun i => norm_pos_iff.2 (hc i)
  have hzpos : ∀ i j, i ≠ j → 0 < ‖z i - z j‖ :=
    fun i j h => norm_pos_iff.2 (sub_ne_zero.2 (hz.ne h))
  have hdist : ∀ i j, ‖w i - w j‖ = D * ‖z i - z j‖ / (‖c * z i + d‖ * ‖c * z j + d‖) := by
    intro i j
    have : w i - w j = (a * d - b * c) * (z i - z j) / ((c * z i + d) * (c * z j + d)) := by
      simp only [hw]
      rw [div_sub_div _ _ (hc i) (hc j)]
      congr 1
      ring
    rw [this, norm_div, norm_mul, norm_mul]
  have hwpos : ∀ i j, i ≠ j → 0 < ‖w i - w j‖ := by
    intro i j h
    rw [hdist i j]
    have := hzpos i j h
    have := hcpos i
    have := hcpos j
    positivity
  have hlog : ∀ i j, i ≠ j →
      Real.log ‖w i - w j‖ = Real.log ‖z i - z j‖ + (Real.log D - L i - L j) := by
    intro i j h
    have h1 := hzpos i j h
    have h2 := hcpos i
    have h3 := hcpos j
    rw [hdist i j, Real.log_div (by positivity) (by positivity),
      Real.log_mul hDpos.ne' h1.ne', Real.log_mul h2.ne' h3.ne']
    simp only [hL]
    ring
  set E : ℝ := ∑ i, (L i / 2 - Real.log D / 4) with hE
  have hprod : ∀ s : Fin N → Bool, ∑ i, q (s i) = 0 →
      ∏ i, ∏ j ∈ Ioi i, ‖w i - w j‖ ^ (q (s i) * q (s j) / 2) =
        Real.exp E * ∏ i, ∏ j ∈ Ioi i, ‖z i - z j‖ ^ (q (s i) * q (s j) / 2) := by
    intro s hs
    have e1 : ∀ v : Fin N → ℂ, (∀ i j, i ≠ j → 0 < ‖v i - v j‖) →
        ∏ i, ∏ j ∈ Ioi i, ‖v i - v j‖ ^ (q (s i) * q (s j) / 2) =
          Real.exp (∑ i, ∑ j ∈ Ioi i, Real.log ‖v i - v j‖ * (q (s i) * q (s j) / 2)) := by
      intro v hv
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      exact Real.rpow_def_of_pos (hv i j (ne_of_lt (mem_Ioi.1 hj))) _
    rw [e1 w hwpos, e1 z hzpos, ← Real.exp_add]
    congr 1
    set g : Fin N → Fin N → ℝ := fun i j => q (s i) * q (s j) / 2 * (Real.log D / 2 - L i)
      with hg
    have e2 : ∀ i, ∀ j ∈ Ioi i, Real.log ‖w i - w j‖ * (q (s i) * q (s j) / 2) =
        Real.log ‖z i - z j‖ * (q (s i) * q (s j) / 2) + (g i j + g j i) := by
      intro i j hj
      rw [hlog i j (ne_of_lt (mem_Ioi.1 hj))]
      simp only [hg]
      ring
    have e3 : ∑ i, ∑ j ∈ Ioi i, Real.log ‖w i - w j‖ * (q (s i) * q (s j) / 2) =
        ∑ i, ∑ j ∈ Ioi i, Real.log ‖z i - z j‖ * (q (s i) * q (s j) / 2) +
          ∑ i, ∑ j ∈ Ioi i, (g i j + g j i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (e2 i)
    have e4 : ∀ i, ∑ j, g i j = 0 := by
      intro i
      have : ∀ j, g i j = (q (s i) / 2 * (Real.log D / 2 - L i)) * q (s j) := by
        intro j; simp only [hg]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, hs, mul_zero]
    have e5 : ∀ i, g i i = (Real.log D / 2 - L i) / 2 := by
      intro i
      simp only [hg]
      rw [q_mul_self]
      ring
    rw [e3, pair_sum, Finset.sum_congr rfl (fun i _ => e4 i), Finset.sum_const_zero,
      Finset.sum_congr rfl (fun i _ => e5 i), hE]
    have e6 : ∑ i, (L i / 2 - Real.log D / 4) = -∑ i, (Real.log D / 2 - L i) / 2 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith [e6]
  have hS : S w = Real.exp E * S z := by
    unfold S
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s hs => hprod s (mem_filter.1 hs).2)
  have hF : ∏ i, (‖c * z i + d‖ ^ 2 / D) ^ (1 / 8 : ℝ) = Real.exp (E / 2) := by
    have h1 : ∀ i, (‖c * z i + d‖ ^ 2 / D) ^ (1 / 8 : ℝ) =
        Real.exp (Real.log (‖c * z i + d‖ ^ 2 / D) * (1 / 8)) := by
      intro i
      have := hcpos i
      exact Real.rpow_def_of_pos (by positivity) _
    simp_rw [h1]
    rw [← Real.exp_sum]
    congr 1
    rw [hE, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := hcpos i
    rw [Real.log_div (by positivity) hDpos.ne', Real.log_pow]
    simp only [hL]
    push_cast
    ring
  have hexp : Real.exp E = Real.exp (E / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hS, hexp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, hF]

end OMA.P_mo_422202

theorem OMA.solution : type_of% @OMA.S_mo_422202.main := by
  refine ⟨fun N z hN => ?_, OMA.P_mo_422202.two_point,
    fun z hz => ⟨OMA.P_mo_422202.four_point z hz, OMA.P_mo_422202.bpz z hz⟩,
    OMA.P_mo_422202.covariance⟩
  unfold S
  exact Finset.sum_eq_zero (fun s hs => absurd (mem_filter.1 hs).2 (OMA.P_mo_422202.sum_q_ne hN s))

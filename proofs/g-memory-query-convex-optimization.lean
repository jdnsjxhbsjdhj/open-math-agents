import OMAStatements.S_g_memory_query_convex_optimization

namespace OMA.S_g_memory_query_convex_optimization_proof

open OMA.S_g_memory_query_convex_optimization

private def toInt (M : ℕ) (k : Fin (2 * M + 1)) : ℤ :=
  (k.val : ℤ) - (M : ℤ)

private lemma toInt_bounds (M : ℕ) (k : Fin (2 * M + 1)) :
    -(M : ℤ) ≤ toInt M k ∧ toInt M k ≤ (M : ℤ) := by
  unfold toInt
  omega

private def clampFin (M : ℕ) (z : ℤ) : Fin (2 * M + 1) :=
  ⟨(max (-(M : ℤ)) (min (M : ℤ) z) + (M : ℤ)).toNat, by omega⟩

private lemma toInt_clampFin {M : ℕ} {z : ℤ} (hlo : -(M : ℤ) ≤ z) (hhi : z ≤ (M : ℤ)) :
    toInt M (clampFin M z) = z := by
  simp only [toInt, clampFin]
  omega

private noncomputable def roundZeroInt (Q : ℕ) (y : ℝ) : ℤ :=
  if 0 ≤ y then Int.floor (y * (Q : ℝ)) else -Int.floor ((-y) * (Q : ℝ))

private lemma roundZeroInt_bounds {Q : ℕ} {y : ℝ} (hy : |y| ≤ 1) :
    -(Q : ℤ) ≤ roundZeroInt Q y ∧ roundZeroInt Q y ≤ (Q : ℤ) := by
  have hy' := abs_le.mp hy
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  unfold roundZeroInt
  by_cases h : 0 ≤ y
  · rw [if_pos h]
    have h1 : (0 : ℤ) ≤ Int.floor (y * (Q : ℝ)) :=
      Int.floor_nonneg.mpr (mul_nonneg h hQ0)
    have h2 : (Int.floor (y * (Q : ℝ)) : ℝ) ≤ (Q : ℝ) := by
      have hf : (Int.floor (y * (Q : ℝ)) : ℝ) ≤ y * (Q : ℝ) := Int.floor_le _
      have hm : y * (Q : ℝ) ≤ 1 * (Q : ℝ) := mul_le_mul_of_nonneg_right hy'.2 hQ0
      linarith
    have h2' : Int.floor (y * (Q : ℝ)) ≤ (Q : ℤ) := by exact_mod_cast h2
    omega
  · rw [if_neg h]
    have hny : 0 ≤ -y := by linarith
    have hny1 : -y ≤ 1 := by linarith
    have h1 : (0 : ℤ) ≤ Int.floor ((-y) * (Q : ℝ)) :=
      Int.floor_nonneg.mpr (mul_nonneg hny hQ0)
    have h2 : (Int.floor ((-y) * (Q : ℝ)) : ℝ) ≤ (Q : ℝ) := by
      have hf : (Int.floor ((-y) * (Q : ℝ)) : ℝ) ≤ (-y) * (Q : ℝ) := Int.floor_le _
      have hm : (-y) * (Q : ℝ) ≤ 1 * (Q : ℝ) := mul_le_mul_of_nonneg_right hny1 hQ0
      linarith
    have h2' : Int.floor ((-y) * (Q : ℝ)) ≤ (Q : ℤ) := by exact_mod_cast h2
    omega

private lemma abs_roundZeroInt_div_le {Q : ℕ} (hQ : 0 < Q) (y : ℝ) :
    |(roundZeroInt Q y : ℝ) / (Q : ℝ)| ≤ |y| := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  unfold roundZeroInt
  by_cases h : 0 ≤ y
  · rw [if_pos h, abs_of_nonneg h]
    have h1 : (0 : ℝ) ≤ (Int.floor (y * (Q : ℝ)) : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg h hQpos.le)
    have h2 : (Int.floor (y * (Q : ℝ)) : ℝ) ≤ y * (Q : ℝ) := Int.floor_le _
    rw [abs_of_nonneg (div_nonneg h1 hQpos.le)]
    exact (div_le_iff₀ hQpos).mpr h2
  · rw [if_neg h]
    have hny : 0 ≤ -y := by linarith
    have h1 : (0 : ℝ) ≤ (Int.floor ((-y) * (Q : ℝ)) : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hny hQpos.le)
    have h2 : (Int.floor ((-y) * (Q : ℝ)) : ℝ) ≤ (-y) * (Q : ℝ) := Int.floor_le _
    rw [abs_of_neg (by linarith : y < 0)]
    push_cast
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg h1 hQpos.le)]
    exact (div_le_iff₀ hQpos).mpr h2

private lemma abs_roundZeroInt_div_sub_le {Q : ℕ} (hQ : 0 < Q) (y : ℝ) :
    |(roundZeroInt Q y : ℝ) / (Q : ℝ) - y| ≤ 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  unfold roundZeroInt
  by_cases h : 0 ≤ y
  · rw [if_pos h]
    have h1 : y * (Q : ℝ) - 1 < (Int.floor (y * (Q : ℝ)) : ℝ) := Int.sub_one_lt_floor _
    have h2 : (Int.floor (y * (Q : ℝ)) : ℝ) ≤ y * (Q : ℝ) := Int.floor_le _
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_right ?_ hQpos
      have hmul1 : -(1 / (Q : ℝ)) * (Q : ℝ) = -1 := by
        rw [neg_mul, one_div_mul_cancel hQpos.ne']
      have hmul2 : ((Int.floor (y * (Q : ℝ)) : ℝ) / (Q : ℝ) - y) * (Q : ℝ) =
          (Int.floor (y * (Q : ℝ)) : ℝ) - y * (Q : ℝ) := by
        rw [sub_mul, div_mul_cancel₀ _ hQpos.ne']
      linarith
    · refine le_of_mul_le_mul_right ?_ hQpos
      have hmul1 : (1 / (Q : ℝ)) * (Q : ℝ) = 1 := one_div_mul_cancel hQpos.ne'
      have hmul2 : ((Int.floor (y * (Q : ℝ)) : ℝ) / (Q : ℝ) - y) * (Q : ℝ) =
          (Int.floor (y * (Q : ℝ)) : ℝ) - y * (Q : ℝ) := by
        rw [sub_mul, div_mul_cancel₀ _ hQpos.ne']
      linarith
  · rw [if_neg h]
    have h1 : (-y) * (Q : ℝ) - 1 < (Int.floor ((-y) * (Q : ℝ)) : ℝ) := Int.sub_one_lt_floor _
    have h2 : (Int.floor ((-y) * (Q : ℝ)) : ℝ) ≤ (-y) * (Q : ℝ) := Int.floor_le _
    push_cast
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_right ?_ hQpos
      have hmul1 : -(1 / (Q : ℝ)) * (Q : ℝ) = -1 := by
        rw [neg_mul, one_div_mul_cancel hQpos.ne']
      have hmul2 : (-(Int.floor ((-y) * (Q : ℝ)) : ℝ) / (Q : ℝ) - y) * (Q : ℝ) =
          -(Int.floor ((-y) * (Q : ℝ)) : ℝ) - y * (Q : ℝ) := by
        rw [sub_mul, div_mul_cancel₀ _ hQpos.ne']
      linarith
    · refine le_of_mul_le_mul_right ?_ hQpos
      have hmul1 : (1 / (Q : ℝ)) * (Q : ℝ) = 1 := one_div_mul_cancel hQpos.ne'
      have hmul2 : (-(Int.floor ((-y) * (Q : ℝ)) : ℝ) / (Q : ℝ) - y) * (Q : ℝ) =
          -(Int.floor ((-y) * (Q : ℝ)) : ℝ) - y * (Q : ℝ) := by
        rw [sub_mul, div_mul_cancel₀ _ hQpos.ne']
      linarith

private lemma normSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma abs_coord_le_one {d : ℕ} {x : Fin d → ℝ} (hx : InUnitBall x) (i : Fin d) :
    |x i| ≤ 1 := by
  have h1 : (x i) ^ 2 ≤ normSq x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have h2 : (x i) ^ 2 ≤ 1 := le_trans h1 hx
  have h3 : |x i| ^ 2 ≤ 1 := by simpa [sq_abs] using h2
  nlinarith [abs_nonneg (x i)]

private lemma dot_sq_le {d : ℕ} (x y : Fin d → ℝ) :
    (dot x y) ^ 2 ≤ normSq x * normSq y := by
  set a := normSq x
  set b := dot x y
  set c := normSq y
  have h0 : 0 ≤ ∑ i : Fin d, (b * x i - a * y i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexp : ∑ i : Fin d, (b * x i - a * y i) ^ 2 = a * (a * c - b ^ 2) := by
    have hterm : ∀ i : Fin d,
        (b * x i - a * y i) ^ 2 =
          b ^ 2 * (x i) ^ 2 - 2 * a * b * (x i * y i) + a ^ 2 * (y i) ^ 2 := by
      intro i; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change b ^ 2 * a - 2 * a * b * b + a ^ 2 * c = a * (a * c - b ^ 2)
    ring
  rw [hexp] at h0
  rcases eq_or_lt_of_le (normSq_nonneg x) with ha0 | hapos
  · have hzero : ∀ i : Fin d, x i = 0 := by
      intro i
      have hle : (x i) ^ 2 ≤ normSq x :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hsq : (x i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hb0 : b = 0 := by
      show ∑ i : Fin d, x i * y i = 0
      simp [hzero]
    rw [hb0]
    nlinarith [normSq_nonneg y]
  · nlinarith

private lemma sum_range_sq_le (T : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range T, f k) ^ 2 ≤ (T : ℝ) * ∑ k ∈ Finset.range T, (f k) ^ 2 := by
  by_cases hT : T = 0
  · subst hT; simp
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    set S := ∑ k ∈ Finset.range T, f k
    have h0 : 0 ≤ ∑ k ∈ Finset.range T, ((T : ℝ) * f k - S) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ k ∈ Finset.range T, ((T : ℝ) * f k - S) ^ 2 =
        (T : ℝ) * ((T : ℝ) * (∑ k ∈ Finset.range T, (f k) ^ 2) - S ^ 2) := by
      have hterm : ∀ k : ℕ,
          ((T : ℝ) * f k - S) ^ 2 =
            (T : ℝ) ^ 2 * (f k) ^ 2 - 2 * (T : ℝ) * S * f k + S ^ 2 := by
        intro k; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [S]
      ring
    rw [hexp] at h0
    nlinarith

private lemma normSq_sub_eq {d : ℕ} (a b : Fin d → ℝ) :
    normSq (a - b) = normSq a - 2 * dot a b + normSq b := by
  unfold normSq dot
  have h : ∀ i : Fin d, ((a - b) i) ^ 2 = (a i) ^ 2 - 2 * (a i * b i) + (b i) ^ 2 := by
    intro i; simp [Pi.sub_apply]; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

private noncomputable def projUnitBall {d : ℕ} (w : Fin d → ℝ) : Fin d → ℝ :=
  if normSq w ≤ 1 then w else fun i => w i / Real.sqrt (normSq w)

private lemma projUnitBall_inUnitBall {d : ℕ} (w : Fin d → ℝ) :
    InUnitBall (projUnitBall w) := by
  unfold InUnitBall projUnitBall
  by_cases h : normSq w ≤ 1
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    have hwpos : 0 < normSq w := by linarith
    set r := Real.sqrt (normSq w)
    have hsq : r ^ 2 = normSq w := Real.sq_sqrt hwpos.le
    have hval : normSq (fun i => w i / r) = 1 := by
      change ∑ i : Fin d, (w i / r) ^ 2 = 1
      simp_rw [div_pow, ← Finset.sum_div]
      change normSq w / r ^ 2 = 1
      rw [hsq]
      exact div_self hwpos.ne'
    linarith

private lemma projUnitBall_nonexpansive {d : ℕ} (w x_star : Fin d → ℝ)
    (hx : InUnitBall x_star) :
    normSq (projUnitBall w - x_star) ≤ normSq (w - x_star) := by
  unfold projUnitBall
  by_cases h : normSq w ≤ 1
  · rw [if_pos h]
  · rw [if_neg h]
    have hwgt : 1 < normSq w := not_le.mp h
    set r := Real.sqrt (normSq w)
    have hr_sq : r ^ 2 = normSq w := Real.sq_sqrt (by linarith)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_gt : 1 < r := by nlinarith
    have hr_pos : 0 < r := by linarith
    have hnorm_p : normSq (fun i => w i / r) = 1 := by
      change ∑ i : Fin d, (w i / r) ^ 2 = 1
      simp_rw [div_pow, ← Finset.sum_div]
      change normSq w / r ^ 2 = 1
      rw [hr_sq]
      exact div_self (by linarith)
    have hdot_p : dot (fun i => w i / r) x_star = dot w x_star / r := by
      unfold dot
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    have hcs : (dot w x_star) ^ 2 ≤ r ^ 2 := by
      have h1 := dot_sq_le w x_star
      have h2 : normSq x_star ≤ 1 := hx
      nlinarith
    have hdot_le : dot w x_star ≤ r := by nlinarith
    rw [normSq_sub_eq, normSq_sub_eq, hnorm_p, hdot_p]
    have hdiff : r * ((normSq w - 2 * dot w x_star + normSq x_star) -
        (1 - 2 * (dot w x_star / r) + normSq x_star)) =
        r * (r ^ 2 - 1) - 2 * (r - 1) * dot w x_star := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      field_simp
      rw [← hr_sq]
      ring
    have hge : 0 ≤ r * (r ^ 2 - 1) - 2 * (r - 1) * dot w x_star := by
      have hstep : 2 * (r - 1) * dot w x_star ≤ 2 * (r - 1) * r := by nlinarith
      have hfac : r * (r ^ 2 - 1) - 2 * (r - 1) * r = r * (r - 1) ^ 2 := by ring
      have hnn : 0 ≤ r * (r - 1) ^ 2 := mul_nonneg hr_pos.le (sq_nonneg (r - 1))
      linarith
    nlinarith

private noncomputable def pgdAlg (d : ℕ) : DetFirstOrderAlg d :=
  let T : ℕ := 4 * d ^ 2
  let Q : ℕ := 16 * d ^ 3
  { State := (Fin d → Fin (2 * Q + 1)) × (Fin d → Fin (2 * (T * Q) + 1))
    fintypeState := inferInstance
    init := (fun _ => ⟨Q, by omega⟩, fun _ => ⟨T * Q, by omega⟩)
    query := fun s i => (toInt Q (s.1 i) : ℝ) / (Q : ℝ)
    output := fun s i => (toInt (T * Q) (s.2 i) : ℝ) / ((T * Q : ℕ) : ℝ)
    step := fun s gv =>
      let x := fun i => (toInt Q (s.1 i) : ℝ) / (Q : ℝ)
      let y := projUnitBall (fun i => x i - (1 / (2 * (d : ℝ))) * gv i)
      (fun i => clampFin Q (roundZeroInt Q (y i)),
       fun i => clampFin (T * Q) (toInt (T * Q) (s.2 i) + toInt Q (s.1 i))) }

private lemma pgdAlg_card (d : ℕ) (hd : 0 < d) :
    @Fintype.card (pgdAlg d).State (pgdAlg d).fintypeState ≤
      2 ^ (22 * d * (Nat.log 2 d + 1)) := by
  set T : ℕ := 4 * d ^ 2
  set Q : ℕ := 16 * d ^ 3
  have hcard : @Fintype.card (pgdAlg d).State (pgdAlg d).fintypeState =
      ((2 * Q + 1) * (2 * (T * Q) + 1)) ^ d := by
    change Fintype.card ((Fin d → Fin (2 * Q + 1)) × (Fin d → Fin (2 * (T * Q) + 1))) = _
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_pow]
  rw [hcard]
  set k := Nat.log 2 d + 1
  have hk_d : d ≤ 2 ^ k := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) d)
  have hk_2 : 2 ≤ 2 ^ k := by
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hd1 : 1 ≤ d := hd
  have hd3 : 1 ≤ d ^ 3 := one_le_pow₀ hd1
  have hd5 : 1 ≤ d ^ 5 := one_le_pow₀ hd1
  have h1 : 2 * Q + 1 ≤ 2 ^ 6 * d ^ 3 := by
    have : 2 * Q + 1 = 32 * d ^ 3 + 1 := by dsimp [Q]; ring
    omega
  have h2 : 2 * (T * Q) + 1 ≤ 2 ^ 8 * d ^ 5 := by
    have : 2 * (T * Q) + 1 = 128 * d ^ 5 + 1 := by dsimp [T, Q]; ring
    omega
  have hprod : (2 * Q + 1) * (2 * (T * Q) + 1) ≤ 2 ^ (22 * k) := by
    calc (2 * Q + 1) * (2 * (T * Q) + 1)
        ≤ (2 ^ 6 * d ^ 3) * (2 ^ 8 * d ^ 5) := Nat.mul_le_mul h1 h2
      _ = 2 ^ 14 * d ^ 8 := by ring
      _ ≤ (2 ^ k) ^ 14 * (2 ^ k) ^ 8 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hk_2 14) (Nat.pow_le_pow_left hk_d 8)
      _ = (2 ^ k) ^ 22 := by ring
      _ = 2 ^ (22 * k) := by rw [← pow_mul, mul_comm]
  calc ((2 * Q + 1) * (2 * (T * Q) + 1)) ^ d
      ≤ (2 ^ (22 * k)) ^ d := Nat.pow_le_pow_left hprod d
    _ = 2 ^ (22 * k * d) := by rw [← pow_mul]
    _ = 2 ^ (22 * d * k) := by ring_nf

private lemma pgdAlg_correct (d : ℕ) (hd : 0 < d)
    (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (x_star : Fin d → ℝ)
    (hfg : IsSubgradientOracle f g) (hx_star : InUnitBall x_star) :
    InUnitBall (runAlg (pgdAlg d) g (4 * d ^ 2)) ∧
    f (runAlg (pgdAlg d) g (4 * d ^ 2)) - f x_star ≤ 1 / (d : ℝ) := by
  set T : ℕ := 4 * d ^ 2
  set Q : ℕ := 16 * d ^ 3
  set η : ℝ := 1 / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos_nat : 0 < T := by positivity
  have hQ_pos_nat : 0 < Q := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos_nat
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos_nat
  have hη_pos : 0 < η := by positivity
  let stepFn : (pgdAlg d).State → (pgdAlg d).State :=
    fun s => (pgdAlg d).step s (g ((pgdAlg d).query s))
  let st : ℕ → (pgdAlg d).State := fun t => stepFn^[t] (pgdAlg d).init
  let x : ℕ → (Fin d → ℝ) := fun t => (pgdAlg d).query (st t)
  have hst_succ : ∀ t, st (t + 1) = (pgdAlg d).step (st t) (g (x t)) := by
    intro t
    dsimp [st, x, stepFn]
    exact Function.iterate_succ_apply' stepFn t (pgdAlg d).init
  have hx0 : ∀ i : Fin d, x 0 i = 0 := by
    intro i
    change (toInt Q ⟨Q, _⟩ : ℝ) / (Q : ℝ) = 0
    simp [toInt]
  have hx_succ_eq : ∀ t i,
      x (t + 1) i =
        (roundZeroInt Q (projUnitBall (fun j => x t j - η * g (x t) j) i) : ℝ) / (Q : ℝ) := by
    intro t i
    set y := projUnitBall (fun j => x t j - η * g (x t) j)
    have hy_ball : InUnitBall y := projUnitBall_inUnitBall _
    have hy_abs : |y i| ≤ 1 := abs_coord_le_one hy_ball i
    have hrb := roundZeroInt_bounds (Q := Q) hy_abs
    change (toInt Q ((st (t + 1)).1 i) : ℝ) / (Q : ℝ) = _
    rw [hst_succ t]
    change (toInt Q (clampFin Q (roundZeroInt Q (y i))) : ℝ) / (Q : ℝ) = _
    rw [toInt_clampFin hrb.1 hrb.2]
  have hx_ball : ∀ t, InUnitBall (x t) := by
    intro t
    cases t with
    | zero =>
      unfold InUnitBall normSq
      simp [hx0]
    | succ t =>
      set y := projUnitBall (fun j => x t j - η * g (x t) j)
      have hy_ball : InUnitBall y := projUnitBall_inUnitBall _
      have hcoord : ∀ i : Fin d, (x (t + 1) i) ^ 2 ≤ (y i) ^ 2 := by
        intro i
        rw [hx_succ_eq t i]
        have habs := abs_roundZeroInt_div_le hQ_pos_nat (y i)
        have hsq := sq_le_sq.mpr habs
        exact hsq
      unfold InUnitBall normSq
      calc ∑ i : Fin d, (x (t + 1) i) ^ 2
          ≤ ∑ i : Fin d, (y i) ^ 2 := Finset.sum_le_sum (fun i _ => hcoord i)
        _ ≤ 1 := hy_ball
  have hsum_state : ∀ t, t ≤ T → ∀ i : Fin d,
      toInt (T * Q) ((st t).2 i) = ∑ k ∈ Finset.range t, toInt Q ((st k).1 i) := by
    intro t
    induction t with
    | zero =>
      intro _ i
      change toInt (T * Q) ⟨T * Q, _⟩ = 0
      simp [toInt]
    | succ t ih =>
      intro ht i
      have iht := ih (Nat.le_of_succ_le ht) i
      rw [hst_succ t]
      change toInt (T * Q) (clampFin (T * Q) (toInt (T * Q) ((st t).2 i) + toInt Q ((st t).1 i))) = _
      rw [iht]
      have hsum_eq :
          (∑ k ∈ Finset.range t, toInt Q ((st k).1 i)) + toInt Q ((st t).1 i) =
            ∑ k ∈ Finset.range (t + 1), toInt Q ((st k).1 i) :=
        (Finset.sum_range_succ _ t).symm
      rw [hsum_eq]
      have hlo : -((T * Q : ℕ) : ℤ) ≤ ∑ k ∈ Finset.range (t + 1), toInt Q ((st k).1 i) := by
        have h1 : ∑ k ∈ Finset.range (t + 1), (-(Q : ℤ)) ≤
            ∑ k ∈ Finset.range (t + 1), toInt Q ((st k).1 i) :=
          Finset.sum_le_sum (fun k _ => (toInt_bounds Q ((st k).1 i)).1)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        have ht' : ((t + 1 : ℕ) : ℤ) ≤ (T : ℤ) := by exact_mod_cast ht
        have hQ' : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
        have hmul : ((t + 1 : ℕ) : ℤ) * (Q : ℤ) ≤ (T : ℤ) * (Q : ℤ) :=
          mul_le_mul_of_nonneg_right ht' hQ'
        push_cast
        linarith
      have hhi : ∑ k ∈ Finset.range (t + 1), toInt Q ((st k).1 i) ≤ ((T * Q : ℕ) : ℤ) := by
        have h1 : ∑ k ∈ Finset.range (t + 1), toInt Q ((st k).1 i) ≤
            ∑ k ∈ Finset.range (t + 1), (Q : ℤ) :=
          Finset.sum_le_sum (fun k _ => (toInt_bounds Q ((st k).1 i)).2)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        have ht' : ((t + 1 : ℕ) : ℤ) ≤ (T : ℤ) := by exact_mod_cast ht
        have hQ' : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
        have hmul : ((t + 1 : ℕ) : ℤ) * (Q : ℤ) ≤ (T : ℤ) * (Q : ℤ) :=
          mul_le_mul_of_nonneg_right ht' hQ'
        push_cast
        linarith
      exact toInt_clampFin hlo hhi
  set x_bar := runAlg (pgdAlg d) g T
  have hx_bar_eq : ∀ i : Fin d, x_bar i = (∑ k ∈ Finset.range T, x k i) / (T : ℝ) := by
    intro i
    change (toInt (T * Q) ((st T).2 i) : ℝ) / ((T * Q : ℕ) : ℝ) = _
    rw [hsum_state T (le_refl T) i]
    push_cast
    have hxq : ∀ k, (toInt Q ((st k).1 i) : ℝ) / (Q : ℝ) = x k i := fun _ => rfl
    simp_rw [← hxq, ← Finset.sum_div]
    rw [div_div, mul_comm (Q : ℝ) (T : ℝ)]
  have hx_bar_ball : InUnitBall x_bar := by
    unfold InUnitBall normSq
    have h1 : ∀ i : Fin d,
        (x_bar i) ^ 2 ≤ (∑ k ∈ Finset.range T, (x k i) ^ 2) / (T : ℝ) := by
      intro i
      rw [hx_bar_eq i, div_pow]
      have hcs := sum_range_sq_le T (fun k => x k i)
      have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
      rw [div_le_div_iff₀ (pow_pos hT_pos 2) hT_pos]
      nlinarith
    calc ∑ i : Fin d, (x_bar i) ^ 2
        ≤ ∑ i : Fin d, (∑ k ∈ Finset.range T, (x k i) ^ 2) / (T : ℝ) :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = (∑ i : Fin d, ∑ k ∈ Finset.range T, (x k i) ^ 2) / (T : ℝ) := by
          rw [← Finset.sum_div]
      _ = (∑ k ∈ Finset.range T, ∑ i : Fin d, (x k i) ^ 2) / (T : ℝ) := by
          rw [Finset.sum_comm]
      _ ≤ (∑ k ∈ Finset.range T, (1 : ℝ)) / (T : ℝ) := by
          apply div_le_div_of_nonneg_right _ hT_pos.le
          exact Finset.sum_le_sum (fun k _ => hx_ball k)
      _ = 1 := by
          simp [hT_pos.ne']
  refine ⟨hx_bar_ball, ?_⟩
  have hstep : ∀ t : ℕ,
      2 * η * (f (x t) - f x_star) ≤
        normSq (x t - x_star) - normSq (x (t + 1) - x_star) +
          η ^ 2 + 5 * (d : ℝ) / (Q : ℝ) := by
    intro t
    set w : Fin d → ℝ := fun i => x t i - η * g (x t) i
    set y : Fin d → ℝ := projUnitBall w
    have hy_ball : InUnitBall y := projUnitBall_inUnitBall w
    have hround_coord : ∀ i : Fin d,
        (x (t + 1) i - x_star i) ^ 2 - (y i - x_star i) ^ 2 ≤ 5 / (Q : ℝ) := by
      intro i
      have hdiff_abs : |x (t + 1) i - y i| ≤ 1 / (Q : ℝ) := by
        rw [hx_succ_eq t i]
        exact abs_roundZeroInt_div_sub_le hQ_pos_nat (y i)
      have hys_abs : |y i - x_star i| ≤ 2 := by
        have h1 := abs_coord_le_one hy_ball i
        have h2 := abs_coord_le_one hx_star i
        calc |y i - x_star i| ≤ |y i| + |x_star i| := abs_sub _ _
          _ ≤ 1 + 1 := by linarith
          _ = 2 := by norm_num
      have hinv_le : 1 / (Q : ℝ) ≤ 1 := by
        rw [div_le_one hQ_pos]
        exact_mod_cast hQ_pos_nat
      have hsq_le : (x (t + 1) i - y i) ^ 2 ≤ 1 / (Q : ℝ) := by
        have h1 : (x (t + 1) i - y i) ^ 2 ≤ (1 / (Q : ℝ)) ^ 2 := by
          have habs_sq : (x (t + 1) i - y i) ^ 2 = |x (t + 1) i - y i| ^ 2 := (sq_abs _).symm
          rw [habs_sq]
          nlinarith [abs_nonneg (x (t + 1) i - y i)]
        have h2 : (1 / (Q : ℝ)) ^ 2 ≤ 1 / (Q : ℝ) := by
          have hpos : 0 ≤ 1 / (Q : ℝ) := by positivity
          nlinarith
        linarith
      have hcross_le : 2 * (x (t + 1) i - y i) * (y i - x_star i) ≤ 4 / (Q : ℝ) := by
        have hprod : (x (t + 1) i - y i) * (y i - x_star i) ≤
            |x (t + 1) i - y i| * |y i - x_star i| := by
          rw [← abs_mul]
          exact le_abs_self _
        have hmul : |x (t + 1) i - y i| * |y i - x_star i| ≤ (1 / (Q : ℝ)) * 2 :=
          mul_le_mul hdiff_abs hys_abs (abs_nonneg _) (by positivity)
        have hle : (x (t + 1) i - y i) * (y i - x_star i) ≤ 2 / (Q : ℝ) := by
          have : (1 / (Q : ℝ)) * 2 = 2 / (Q : ℝ) := by ring
          linarith
        have h2 : 2 * (x (t + 1) i - y i) * (y i - x_star i) =
            2 * ((x (t + 1) i - y i) * (y i - x_star i)) := by ring
        have h4 : (4 : ℝ) / (Q : ℝ) = 2 * (2 / (Q : ℝ)) := by ring
        linarith
      have hid : (x (t + 1) i - x_star i) ^ 2 - (y i - x_star i) ^ 2 =
          (x (t + 1) i - y i) ^ 2 + 2 * (x (t + 1) i - y i) * (y i - x_star i) := by ring
      have h5 : (5 : ℝ) / (Q : ℝ) = 1 / (Q : ℝ) + 4 / (Q : ℝ) := by ring
      linarith
    have hround : normSq (x (t + 1) - x_star) - normSq (y - x_star) ≤
        5 * (d : ℝ) / (Q : ℝ) := by
      have hsub : normSq (x (t + 1) - x_star) - normSq (y - x_star) =
          ∑ i : Fin d, ((x (t + 1) i - x_star i) ^ 2 - (y i - x_star i) ^ 2) := by
        unfold normSq
        rw [← Finset.sum_sub_distrib]
        rfl
      rw [hsub]
      calc ∑ i : Fin d, ((x (t + 1) i - x_star i) ^ 2 - (y i - x_star i) ^ 2)
          ≤ ∑ _i : Fin d, (5 / (Q : ℝ)) := Finset.sum_le_sum (fun i _ => hround_coord i)
        _ = (d : ℝ) * (5 / (Q : ℝ)) := by simp
        _ = 5 * (d : ℝ) / (Q : ℝ) := by ring
    have hnonexp : normSq (y - x_star) ≤ normSq (w - x_star) :=
      projUnitBall_nonexpansive w x_star hx_star
    have hpgd : normSq (w - x_star) =
        normSq (x t - x_star) - 2 * η * dot (g (x t)) (x t - x_star) +
          η ^ 2 * normSq (g (x t)) := by
      unfold normSq dot
      have hterm : ∀ i : Fin d,
          ((w - x_star) i) ^ 2 =
            ((x t - x_star) i) ^ 2 - 2 * η * (g (x t) i * (x t - x_star) i) +
              η ^ 2 * (g (x t) i) ^ 2 := by
        intro i
        simp only [w, Pi.sub_apply]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsubgrad : f (x t) - f x_star ≤ dot (g (x t)) (x t - x_star) := by
      have h1 := hfg.2 (x t) x_star
      have hneg : dot (g (x t)) (x_star - x t) = -dot (g (x t)) (x t - x_star) := by
        unfold dot
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Pi.sub_apply]
        ring
      linarith
    have hg_norm : normSq (g (x t)) ≤ 1 := hfg.1 (x t)
    have hgn : η ^ 2 * normSq (g (x t)) ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    nlinarith
  have hsum_steps :
      2 * η * (∑ t ∈ Finset.range T, (f (x t) - f x_star)) ≤
        1 + (T : ℝ) * (η ^ 2 + 5 * (d : ℝ) / (Q : ℝ)) := by
    have h1 : ∑ t ∈ Finset.range T, (2 * η * (f (x t) - f x_star)) ≤
        ∑ t ∈ Finset.range T,
          (normSq (x t - x_star) - normSq (x (t + 1) - x_star) +
            (η ^ 2 + 5 * (d : ℝ) / (Q : ℝ))) :=
      Finset.sum_le_sum (fun t _ => by linarith [hstep t])
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' (fun t => normSq (x t - x_star)) T] at h1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h0 : normSq (x 0 - x_star) = normSq x_star := by
      unfold normSq
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Pi.sub_apply, hx0 i]
    have hTnn : 0 ≤ normSq (x T - x_star) := normSq_nonneg _
    have hxs : normSq x_star ≤ 1 := hx_star
    linarith
  have hjensen : (T : ℝ) * (f x_bar - f x_star) ≤
      ∑ t ∈ Finset.range T, (f (x t) - f x_star) := by
    have h1 : ∀ t ∈ Finset.range T,
        f x_bar + dot (g x_bar) (x t - x_bar) ≤ f (x t) :=
      fun t _ => hfg.2 x_bar (x t)
    have h2 : ∑ t ∈ Finset.range T, (f x_bar + dot (g x_bar) (x t - x_bar)) ≤
        ∑ t ∈ Finset.range T, f (x t) := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at h2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have hdot_zero : ∑ t ∈ Finset.range T, dot (g x_bar) (x t - x_bar) = 0 := by
      unfold dot
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [← Finset.mul_sum]
      have hcoord_zero : ∑ t ∈ Finset.range T, (x t - x_bar) i = 0 := by
        simp only [Pi.sub_apply]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hx_bar_eq i]
        field_simp [hT_pos.ne']
        ring
      rw [hcoord_zero, mul_zero]
    rw [hdot_zero, add_zero] at h2
    have hsub : ∑ t ∈ Finset.range T, (f (x t) - f x_star) =
        (∑ t ∈ Finset.range T, f (x t)) - (T : ℝ) * f x_star := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hfinal_mul :
      2 * η * ((T : ℝ) * (f x_bar - f x_star)) ≤
        1 + (T : ℝ) * (η ^ 2 + 5 * (d : ℝ) / (Q : ℝ)) := by
    have hmul : 2 * η * ((T : ℝ) * (f x_bar - f x_star)) ≤
        2 * η * (∑ t ∈ Finset.range T, (f (x t) - f x_star)) :=
      mul_le_mul_of_nonneg_left hjensen (by linarith)
    linarith
  have hlhs : 2 * η * ((T : ℝ) * (f x_bar - f x_star)) =
      4 * (d : ℝ) * (f x_bar - f x_star) := by
    dsimp [η, T]
    push_cast
    field_simp [hd_pos.ne']
  have hrhs : 1 + (T : ℝ) * (η ^ 2 + 5 * (d : ℝ) / (Q : ℝ)) = 13 / 4 := by
    dsimp [η, T, Q]
    push_cast
    field_simp [hd_pos.ne']
    ring
  rw [hlhs, hrhs] at hfinal_mul
  rw [le_div_iff₀ hd_pos]
  linarith

end OMA.S_g_memory_query_convex_optimization_proof

theorem OMA.solution : type_of% @OMA.S_g_memory_query_convex_optimization.main := by
  refine ⟨22, fun d hd => ?_⟩
  exact ⟨OMA.S_g_memory_query_convex_optimization_proof.pgdAlg d,
    OMA.S_g_memory_query_convex_optimization_proof.pgdAlg_card d hd,
    fun f g x_star hfg hx_star =>
      OMA.S_g_memory_query_convex_optimization_proof.pgdAlg_correct d hd f g x_star hfg hx_star⟩

import OMAStatements.S_mo_324444

open OMA.S_mo_324444

private lemma tower_ext {p : ℕ} [Fact (Nat.Prime p)] {t₁ t₂ : UnitTower p}
    (h : ∀ n : ℕ, t₁.val n = t₂.val n) : t₁ = t₂ := by
  cases t₁; cases t₂
  congr
  funext n
  exact h n

private lemma mulTower_eq {p : ℕ} [Fact (Nat.Prime p)] (u v : ℤ_[p]ˣ) :
    toTower p (u * v) = mulTower p (toTower p u) (toTower p v) := by
  apply tower_ext
  intro n
  simp [toTower, mulTower, map_mul]

private lemma exists_padicInt_of_compat {p : ℕ} [Fact (Nat.Prime p)]
    (seq : ∀ n : ℕ, ZMod (p ^ n))
    (hstep : ∀ n : ℕ,
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) (seq (n + 1)) = seq n) :
    ∃ x : ℤ_[p], ∀ n : ℕ, PadicInt.toZModPow n x = seq n := by
  have hcompat : ∀ {m n : ℕ} (h : m ≤ n),
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (seq n) = seq m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have hcomp : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ_of_le hmk)) (ZMod (p ^ m))) =
          (ZMod.castHom (pow_dvd_pow p hmk) (ZMod (p ^ m))).comp
            (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))) := by
        exact (ZMod.castHom_comp (pow_dvd_pow p hmk) (pow_dvd_pow p (Nat.le_succ k))).symm
      rw [hcomp, RingHom.comp_apply, hstep k, ih]
  let a : ℕ → ℤ_[p] := fun n => ((seq n).val : ℤ_[p])
  have htoZMod : ∀ {m n : ℕ}, m ≤ n → PadicInt.toZModPow m (a n) = seq m := by
    intro m n hmn
    have h1 : PadicInt.toZModPow m (a n) =
        ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (PadicInt.toZModPow n (a n)) := by
      exact (PadicInt.cast_toZModPow m n hmn (a n)).symm
    have h2 : PadicInt.toZModPow n (a n) = seq n := by
      simp [a]
    rw [h1, h2, hcompat hmn]
  have hdvd_diff : ∀ {m n : ℕ}, m ≤ n → (p : ℤ_[p]) ^ m ∣ a n - a m := by
    intro m n hmn
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow m, RingHom.mem_ker,
        map_sub, htoZMod hmn, htoZMod le_rfl, sub_self]
  have hp_pos : (1 : ℝ) < p := by
    exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hnorm_bound : ∀ {m n : ℕ}, m ≤ n → ‖a n - a m‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    intro m n hmn
    rcases hdvd_diff hmn with ⟨c, hc⟩
    rw [hc, norm_mul]
    calc ‖(p : ℤ_[p]) ^ m‖ * ‖c‖
        ≤ ‖(p : ℤ_[p]) ^ m‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (norm_nonneg _)
      _ = ‖(p : ℤ_[p]) ^ m‖ := mul_one _
      _ = (p : ℝ) ^ (-(m : ℤ)) := by
        rw [norm_pow, PadicInt.norm_p]
        simp [zpow_neg]
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun m : ℕ => (p : ℝ) ^ (-(m : ℤ))) Filter.atTop (nhds 0) := by
      have : (fun m : ℕ => (p : ℝ) ^ (-(m : ℤ))) = (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) := by
        ext m; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [this]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_pos)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hNd : (p : ℝ) ^ (-(N : ℤ)) < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    rw [dist_eq_norm]
    have hpair : ∀ {i j : ℕ}, N ≤ i → i ≤ j → ‖a j - a i‖ < ε := by
      intro i j hi hij
      have hle : (p : ℝ) ^ (-(i : ℤ)) ≤ (p : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ hp_pos.le (by omega)
      exact lt_of_le_of_lt (le_trans (hnorm_bound hij) hle) hNd
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]; exact hpair hm hmn
    · exact hpair hn hnm
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, fun n => ?_⟩
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ((p : ℝ) ^ (-(n : ℤ))) hpos
  let k := max n N
  have hdist : ‖a k - x‖ < (p : ℝ) ^ (-(n : ℤ)) := by
    have := hN k (le_max_right n N)
    rwa [dist_eq_norm] at this
  have hdvd : a k - x ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact hdist.le
  have heq : PadicInt.toZModPow n x = PadicInt.toZModPow n (a k) := by
    have hsub : PadicInt.toZModPow n (a k - x) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow n]
      exact hdvd
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub.symm
  rw [heq, htoZMod (le_max_left n N)]

private lemma toTower_bijective (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Bijective (toTower p) := by
  constructor
  · intro u v h
    apply Units.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have hn := congrArg (fun t => (t.val n : ZMod (p ^ n))) h
    simpa [toTower] using hn
  · intro t
    let seq : ∀ n : ℕ, ZMod (p ^ n) := fun n => (t.val n : ZMod (p ^ n))
    let invSeq : ∀ n : ℕ, ZMod (p ^ n) := fun n => ((t.val n)⁻¹ : (ZMod (p ^ n))ˣ)
    have hstep_inv : ∀ n : ℕ,
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) (invSeq (n + 1)) = invSeq n := by
      intro n
      let f := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
      have h1 : f (invSeq (n + 1)) * seq n = 1 := by
        dsimp only [seq]
        rw [← t.compat n, ← map_mul]
        simp [invSeq]
      have h2 : seq n * invSeq n = 1 := by simp [seq, invSeq]
      calc f (invSeq (n + 1)) = f (invSeq (n + 1)) * 1 := (mul_one _).symm
        _ = f (invSeq (n + 1)) * (seq n * invSeq n) := by rw [h2]
        _ = (f (invSeq (n + 1)) * seq n) * invSeq n := (mul_assoc _ _ _).symm
        _ = 1 * invSeq n := by rw [h1]
        _ = invSeq n := one_mul _
    obtain ⟨x, hx⟩ := exists_padicInt_of_compat seq t.compat
    obtain ⟨y, hy⟩ := exists_padicInt_of_compat invSeq hstep_inv
    have hxy : x * y = 1 := by
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      rw [map_mul, hx n, hy n, map_one]
      simp [seq, invSeq]
    let u : ℤ_[p]ˣ := ⟨x, y, hxy, by rw [mul_comm, hxy]⟩
    refine ⟨u, ?_⟩
    apply tower_ext
    intro n
    apply Units.ext
    simpa [toTower, u] using hx n

theorem OMA.solution : type_of% @OMA.S_mo_324444.main := by
  intro p _
  have hbij := toTower_bijective p
  refine ⟨hbij, mulTower_eq, ?_⟩
  intro t₁ t₂
  obtain ⟨u₁, hu₁⟩ := hbij.2 t₁
  obtain ⟨u₂, hu₂⟩ := hbij.2 t₂
  refine ⟨u₂ * u₁⁻¹, ?_, ?_⟩
  · dsimp only
    rw [← hu₁, ← hu₂, ← mulTower_eq, inv_mul_cancel_right]
  · intro g hg
    have hmul : toTower p (g * u₁) = toTower p u₂ := by
      rw [mulTower_eq, hu₁, hu₂, hg]
    have hgu : g * u₁ = u₂ := hbij.1 hmul
    rw [← hgu, mul_inv_cancel_right]

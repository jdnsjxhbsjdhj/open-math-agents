import OMAStatements.S_arxiv_2503_16881
import Mathlib

private lemma norm_eq_of_norm_sub_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : K} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this

private lemma norm_pow_sub_one_le {K : Type*} [NormedField K] [IsUltrametricDist K] {ξ : K}
    (h : ‖ξ‖ = 1) (m : ℕ) : ‖ξ ^ m - 1‖ ≤ ‖ξ - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by simp [h])

private lemma norm_one_sub_prim_root {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [CharZero K] [IsUltrametricDist K] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ‖ζ - 1‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  have hp_prime : p.Prime := Fact.out
  have h1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hp_prime.ne_zero).1
    (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp_prime.ne_zero
  have E : ∀ k ∈ Finset.range n, ‖1 - ζ ^ (k + 1)‖ = ‖ζ - 1‖ := fun k hk => by
    have h' := hζ.pow_of_coprime _ (Nat.coprime_of_lt_prime k.add_one_ne_zero
      (by simpa using hk) hp_prime).symm
    obtain ⟨m, -, hm⟩ := h'.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [norm_sub_rev]
    exact le_antisymm (norm_pow_sub_one_le h1 _)
      (by simpa only [hm] using norm_pow_sub_one_le (by simp [h1] : ‖ζ ^ (k + 1)‖ = 1) m)
  have h := congrArg norm hζ.prod_one_sub_pow_eq_order
  push_cast at hp
  rw [norm_prod, Finset.prod_congr rfl E, Finset.prod_const, Finset.card_range, hp] at h
  rw [Nat.cast_add_one, add_sub_cancel_right, one_div, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity), ← h,
    Real.pow_rpow_inv_natCast (norm_nonneg _) (by have := hp_prime.two_le; omega)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_16881.main := by
  intro p _ K _ _ _ hp ζ π γ hζ hπ_cong hγ_cong hπ_eq hγ_eq
  have hp_prime : p.Prime := Fact.out
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_ge2
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp_gt1 : (1 : ℝ) < p := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hpm1_pos
  have hu : ‖ζ - 1‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := norm_one_sub_prim_root hp hζ
  have hu_pos : 0 < ‖ζ - 1‖ := by rw [hu]; exact Real.rpow_pos_of_pos hp_pos _
  have hu_lt1 : ‖ζ - 1‖ < 1 := by
    rw [hu]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (neg_neg_of_pos (div_pos one_pos hpm1_pos))
  have hu_sq_lt : ‖ζ - 1‖ ^ 2 < ‖ζ - 1‖ := pow_lt_self_of_lt_one₀ hu_pos hu_lt1 one_lt_two
  have hπ' := hπ_cong.trans_lt hu_sq_lt
  have hγ' := hγ_cong.trans_lt hu_sq_lt
  have hπ_norm : ‖π‖ = ‖ζ - 1‖ := norm_eq_of_norm_sub_lt hπ'
  have hγ_norm : ‖γ‖ = ‖ζ - 1‖ := norm_eq_of_norm_sub_lt hγ'
  have hπ_ne : π ≠ 0 := norm_pos_iff.mp (hπ_norm ▸ hu_pos)
  have hγ_ne : γ ≠ 0 := norm_pos_iff.mp (hγ_norm ▸ hu_pos)
  have hp_ne : (p : K) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  let a : ℕ → K := fun i => γ ^ (p ^ i) / (p : K) ^ i
  have ha_norm : ∀ i : ℕ, ‖a i‖ = (p : ℝ) ^ ((i : ℝ) - (p : ℝ) ^ i / ((p : ℝ) - 1)) := by
    intro i
    simp only [a, norm_div, norm_pow, hγ_norm, hu, hp]
    rw [← Real.rpow_mul_natCast hp_pos.le, Nat.cast_pow,
      show -(1 / ((p : ℝ) - 1)) * (p : ℝ) ^ i = -((p : ℝ) ^ i / ((p : ℝ) - 1)) by ring,
      inv_pow, ← Real.rpow_natCast (p : ℝ) i, ← Real.rpow_neg (le_of_lt hp_pos),
      div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hp_pos), neg_neg,
      ← Real.rpow_add hp_pos]
    congr 1; ring
  have ha_ge3 : ∀ i : ℕ, 3 ≤ i → ‖a i‖ ≤ (p : ℝ) ^ (-1 : ℝ) * ‖a 2‖ := by
    intro i hi
    rw [ha_norm i, ha_norm 2, ← Real.rpow_add hp_pos]
    refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
    have hexp : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) - (p : ℝ) ^ (k + 1) / ((p : ℝ) - 1) =
        (k : ℝ) - (p : ℝ) ^ k / ((p : ℝ) - 1) + 1 - (p : ℝ) ^ k := fun k => by
      push_cast; field_simp; ring
    induction i with
    | zero => omega
    | succ i ih =>
      rcases (show i = 2 ∨ 3 ≤ i by omega) with rfl | h
      · nlinarith [hexp 2]
      · linarith [ih h, hexp i, one_le_pow₀ (n := i) hp_gt1.le]
  have hS := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
    fun j => ha_ge3 (j + 3) (by omega)
  rw [((hasSum_nat_add_iff' (f := a) 3).2 hγ_eq).tsum_eq, zero_sub, norm_neg,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hS
  have ha01_norm : ‖a 0 + a 1‖ = ‖a 2‖ := by
    rw [← norm_neg (a 2)]
    refine norm_eq_of_norm_sub_lt ?_
    rw [sub_neg_eq_add, norm_neg]
    exact hS.trans_lt (mul_lt_of_lt_one_left (by rw [ha_norm]; exact Real.rpow_pos_of_pos hp_pos _)
      (Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by norm_num)))
  have hπp : π ^ (p - 1) = -(p : K) := by
    have h1 : π * (1 + π ^ (p - 1) / (p : K)) = 0 := by
      rw [mul_add, mul_one, ← mul_div_assoc, ← pow_succ', show p - 1 + 1 = p by omega]
      exact hπ_eq
    have h3 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h1).resolve_left hπ_ne)
    rw [div_eq_iff hp_ne] at h3
    linear_combination h3
  let δ : K := γ / π
  have h1d_eq : 1 - δ ^ (p - 1) = γ⁻¹ * (a 0 + a 1) := by
    simp only [δ, div_pow, hπp, a, pow_zero, pow_one, div_one]
    field_simp
    rw [sub_neg_eq_add, add_mul, ← pow_succ, show p - 1 + 1 = p by omega]
  have hγπ_eq : γ - π = -(π * (1 - δ)) := by simp only [δ]; field_simp; ring
  have hγπ : ‖γ - π‖ < ‖π‖ := by
    rw [← sub_add_sub_cancel γ (ζ - 1) π, hπ_norm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hγ' (by rwa [norm_sub_rev]))
  have hδ1 : ‖δ - 1‖ < 1 := by
    rw [show δ - 1 = (γ - π) / π from div_sub_one hπ_ne, norm_div,
      div_lt_one (norm_pos_iff.2 hπ_ne)]
    exact hγπ
  have hδ_norm : ‖δ‖ = 1 := (norm_eq_of_norm_sub_lt (by rwa [norm_one])).trans norm_one
  have hsum_norm : ‖∑ k ∈ Finset.range (p - 1), δ ^ k‖ = ‖(-1 : K)‖ := by
    refine norm_eq_of_norm_sub_lt ?_
    rw [norm_neg, norm_one, sub_neg_eq_add, show ∑ k ∈ Finset.range (p - 1), δ ^ k + 1 =
        ∑ k ∈ Finset.range (p - 1), (δ ^ k - 1) + p by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_sub hp_prime.one_le, Nat.cast_one]
      ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
        fun k _ => norm_pow_sub_one_le hδ_norm k).trans_lt hδ1)
      (by rw [hp]; exact inv_lt_one_of_one_lt₀ hp_gt1))
  have h := congrArg norm h1d_eq
  rw [← mul_neg_geom_sum, norm_mul, norm_mul, hsum_norm, norm_neg, norm_one, mul_one, norm_inv,
    ha01_norm] at h
  rw [hγπ_eq, norm_neg, norm_mul, h, hπ_norm, hγ_norm, mul_inv_cancel_left₀ hu_pos.ne', ha_norm,
    Nat.cast_ofNat]
  congr 1
  field_simp
  ring

import OMAStatements.S_mo_290794

open OMA.S_mo_290794

namespace OMA.S_mo_290794

private lemma thetaMinus_coeff (n : ℕ) :
    PowerSeries.coeff n thetaMinus =
    if Nat.sqrt n * Nat.sqrt n = n then (-1 : ℤ) ^ Nat.sqrt n else 0 := by
  simp [thetaMinus]

private lemma thetaMinus_coeff_zero : PowerSeries.coeff 0 thetaMinus = 1 := by
  rw [thetaMinus_coeff]
  simp [Nat.sqrt_zero]

private lemma thetaMinus_isUnit : IsUnit thetaMinus := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, thetaMinus_coeff_zero]
  exact isUnit_one

private lemma rec_formula (K : PowerSeries ℤ) (hK : K * thetaMinus = 1) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (Nat.sqrt n + 1), (-1 : ℤ) ^ j * PowerSeries.coeff (n - j * j) K = 0 := by
  have hc : PowerSeries.coeff n (K * thetaMinus) = 0 := by
    rw [hK, PowerSeries.coeff_one, if_neg (by omega)]
  rw [PowerSeries.coeff_mul] at hc
  rw [← hc]
  -- Rewrite the antidiagonal sum by keeping only entries (a, b) where b is a square.
  let S := (Finset.range (Nat.sqrt n + 1)).image (fun j => (n - j * j, j * j))
  have hsub : S ⊆ Finset.HasAntidiagonal.antidiagonal n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    have hjle : j ≤ Nat.sqrt n := by
      rw [Finset.mem_range] at hj; omega
    have hj2 : j * j ≤ n := Nat.le_sqrt.mp hjle
    omega
  have hzero : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, p ∉ S →
      PowerSeries.coeff p.1 K * PowerSeries.coeff p.2 thetaMinus = 0 := by
    intro p hp hnot
    rw [thetaMinus_coeff]
    by_cases hsq : Nat.sqrt p.2 * Nat.sqrt p.2 = p.2
    · exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      refine Finset.mem_image.mpr ⟨Nat.sqrt p.2, ?_, ?_⟩
      · rw [Finset.mem_range]
        have : Nat.sqrt p.2 ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (by omega)
        omega
      · ext <;> omega
    · simp [hsq]
  have hsum_eq :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 K * PowerSeries.coeff p.2 thetaMinus =
      ∑ p ∈ S, PowerSeries.coeff p.1 K * PowerSeries.coeff p.2 thetaMinus := by
    symm
    exact Finset.sum_subset hsub hzero
  rw [hsum_eq]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [thetaMinus_coeff, Nat.sqrt_eq j, if_pos rfl, mul_comm]
  · intro j₁ _ j₂ _ heq
    have : j₁ * j₁ = j₂ * j₂ := congrArg Prod.snd heq
    nlinarith

private lemma thetaMinus_series_part :
    ∃! K : PowerSeries ℤ, K * thetaMinus = 1 ∧
      PowerSeries.coeff 0 K = 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        ∑ j ∈ (Finset.range (Nat.sqrt n + 1)),
          (-1 : ℤ) ^ j * PowerSeries.coeff (n - j * j) K = 0) ∧
      PowerSeries.coeff 1 K = 1 ∧
      PowerSeries.coeff 2 K = 1 ∧
      PowerSeries.coeff 3 K = 1 ∧
      PowerSeries.coeff 4 K = 0 ∧
      PowerSeries.coeff 5 K = -1 := by
  rcases thetaMinus_isUnit with ⟨u, hu⟩
  let K : PowerSeries ℤ := ↑u⁻¹
  have hK : K * thetaMinus = 1 := by
    change (↑u⁻¹ : PowerSeries ℤ) * thetaMinus = 1
    rw [← hu]
    exact Units.inv_mul u
  have hc0 : PowerSeries.coeff 0 K = 1 := by
    have := congrArg (PowerSeries.coeff 0) hK
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      thetaMinus_coeff_zero, mul_one, PowerSeries.coeff_one, if_pos rfl] at this
    exact this
  have hrec := rec_formula K hK
  have sqrt_eq_of_bounds : ∀ {n k : ℕ}, k * k ≤ n → n < (k + 1) * (k + 1) → Nat.sqrt n = k := by
    intro n k h1 h2
    have hle : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
    have hlt : Nat.sqrt n < k + 1 := by
      by_contra hge
      push_neg at hge
      have := Nat.le_sqrt.mp hge
      omega
    omega
  have h1 : PowerSeries.coeff 1 K = 1 := by
    have := hrec 1 (by decide)
    have hs : Nat.sqrt 1 = 1 := sqrt_eq_of_bounds (by decide) (by decide)
    rw [hs] at this
    simp [Finset.sum_range_succ, hc0] at this
    omega
  have h2 : PowerSeries.coeff 2 K = 1 := by
    have := hrec 2 (by decide)
    have hs : Nat.sqrt 2 = 1 := sqrt_eq_of_bounds (by decide) (by decide)
    rw [hs] at this
    simp [Finset.sum_range_succ, h1] at this
    omega
  have h3 : PowerSeries.coeff 3 K = 1 := by
    have := hrec 3 (by decide)
    have hs : Nat.sqrt 3 = 1 := sqrt_eq_of_bounds (by decide) (by decide)
    rw [hs] at this
    simp [Finset.sum_range_succ, h2] at this
    omega
  have h4 : PowerSeries.coeff 4 K = 0 := by
    have := hrec 4 (by decide)
    have hs : Nat.sqrt 4 = 2 := sqrt_eq_of_bounds (by decide) (by decide)
    rw [hs] at this
    simp [Finset.sum_range_succ, hc0, h3] at this
    omega
  have h5 : PowerSeries.coeff 5 K = -1 := by
    have := hrec 5 (by decide)
    have hs : Nat.sqrt 5 = 2 := sqrt_eq_of_bounds (by decide) (by decide)
    rw [hs] at this
    simp [Finset.sum_range_succ, h1, h4] at this
    omega
  refine ⟨K, ⟨hK, hc0, hrec, h1, h2, h3, h4, h5⟩, ?_⟩
  intro K' hK'
  calc K' = K' * 1 := (mul_one K').symm
    _ = K' * (thetaMinus * K) := by rw [mul_comm thetaMinus K, hK]
    _ = (K' * thetaMinus) * K := (mul_assoc K' thetaMinus K).symm
    _ = 1 * K := by rw [hK'.1]
    _ = K := one_mul K

end OMA.S_mo_290794

theorem OMA.solution : type_of% @OMA.S_mo_290794.main := by
  refine ⟨OMA.S_mo_290794.thetaMinus_series_part, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    dsimp [hexForm]
    nlinarith [sq_nonneg (m + n), sq_nonneg m, sq_nonneg n]
  · intro m n
    dsimp [hexForm]
    constructor
    · intro h
      have h4 : (2 * m + n) * (2 * m + n) + 3 * (n * n) = 0 := by linarith
      have hn : n = 0 := by nlinarith
      have hm : m = 0 := by nlinarith
      exact ⟨hm, hn⟩
    · rintro ⟨rfl, rfl⟩; ring
  · intro m n
    dsimp [hexForm]
    have hmod : (m * m + m * n + n * n) % 3 = ((m - n) * (m - n)) % 3 := by
      have heq : m * m + m * n + n * n = (m - n) * (m - n) + 3 * (m * n) := by ring
      rw [heq]; omega
    rw [hmod]
    have hr : (m - n) % 3 = 0 ∨ (m - n) % 3 = 1 ∨ (m - n) % 3 = 2 := by omega
    rcases hr with h | h | h <;>
    · have : ((m - n) * (m - n)) % 3 = (((m - n) % 3) * ((m - n) % 3)) % 3 := by
        rw [Int.mul_emod]
      rw [this, h]; omega
  · intro p
    dsimp [hexForm, eisRot]; ring
  · intro p
    rcases p with ⟨m, n⟩
    simp [Function.iterate_succ_apply', eisRot]
  · intro p hp
    rcases p with ⟨m, n⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    · simp [Function.iterate_succ_apply', eisRot] at h
      apply hp
      ext <;> dsimp <;> omega

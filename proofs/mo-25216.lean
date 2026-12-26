import OMAStatements.S_mo_25216

open OMA.S_mo_25216 PowerSeries

namespace OMA.P25216

variable {K : Type} [Field K]

theorem isZeta_iff (N : ℕ → K) (Z : PowerSeries K) :
    IsZeta N Z ↔ coeff 0 Z = 1 ∧
      ∀ n : ℕ, coeff (n + 1) Z * ((n : K) + 1) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 Z * N (p.2 + 1) := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨by rw [coeff_zero_eq_constantCoeff_apply]; exact h0, fun n => ?_⟩
    have h := congrArg (coeff n) h1
    rw [coeff_derivative, coeff_mul] at h
    simpa only [coeff_mk] using h
  · rintro ⟨h0, h1⟩
    refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0, ?_⟩
    ext n
    rw [coeff_derivative, coeff_mul]
    simpa only [coeff_mk] using h1 n

/-- Approximations of the coefficients of the zeta function. -/
noncomputable def P (N : ℕ → K) (n : ℕ) : ℕ → K :=
  Nat.rec (fun _ => 1)
    (fun n f => Function.update f (n + 1)
      ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * N (p.2 + 1)) / ((n : K) + 1))) n

theorem P_zero (N : ℕ → K) : P N 0 = fun _ => 1 := rfl

theorem P_succ (N : ℕ → K) (n : ℕ) : P N (n + 1) = Function.update (P N n) (n + 1)
    ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, P N n p.1 * N (p.2 + 1)) / ((n : K) + 1)) := rfl

theorem P_stable (N : ℕ → K) : ∀ m k : ℕ, k ≤ m → P N m k = P N k k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    intro k hk
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · have hne : k ≠ m + 1 := by omega
      rw [P_succ, Function.update_of_ne hne]
      exact ih k (by omega)
    · obtain rfl : k = m + 1 := by omega
      rfl

theorem exists_zeta [CharZero K] (N : ℕ → K) : ∃ Z : PowerSeries K, IsZeta N Z := by
  refine ⟨mk fun n => P N n n, (isZeta_iff N _).2 ⟨?_, fun n => ?_⟩⟩
  · rw [coeff_mk, P_zero]
  · rw [coeff_mk]
    have e : P N (n + 1) (n + 1) =
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, P N n p.1 * N (p.2 + 1)) / ((n : K) + 1) := by
      rw [P_succ, Function.update_self]
    rw [e, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_mk, P_stable N n p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)]

theorem zeta_unique [CharZero K] {N : ℕ → K} {Z Z' : PowerSeries K} (h : IsZeta N Z) (h' : IsZeta N Z') :
    Z = Z' := by
  rw [isZeta_iff] at h h'
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h.1, h'.1]
    | succ n =>
      have e : coeff (n + 1) Z * ((n : K) + 1) = coeff (n + 1) Z' * ((n : K) + 1) := by
        rw [h.2 n, h'.2 n]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ih p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)]
      exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) e

theorem zeta_point : IsZeta (fun _ => (1 : K)) (mk 1) := by
  refine (isZeta_iff _ _).2 ⟨by rw [coeff_mk]; rfl, fun n => ?_⟩
  simp [coeff_mk, Finset.Nat.card_antidiagonal]

theorem point_iff [CharZero K] (Z : PowerSeries K) :
    IsZeta (fun _ => (1 : K)) Z ↔ Z * (1 - X) = 1 := by
  have h0 := mk_one_mul_one_sub_eq_one K
  constructor
  · intro h
    rw [zeta_unique h zeta_point]
    exact h0
  · intro h
    have e : Z = mk 1 := by
      calc Z = Z * (mk 1 * (1 - X)) := by rw [h0, mul_one]
        _ = (Z * (1 - X)) * mk 1 := by ring
        _ = mk 1 := by rw [h, one_mul]
    rw [e]
    exact zeta_point

theorem zeta_rescale (N : ℕ → K) (Z : PowerSeries K) (a : K) (h : IsZeta N Z) :
    IsZeta (fun m => a ^ m * N m) (rescale a Z) := by
  rw [isZeta_iff] at h ⊢
  refine ⟨by rw [coeff_rescale, h.1, pow_zero, one_mul], fun n => ?_⟩
  rw [coeff_rescale, mul_assoc, h.2 n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [coeff_rescale, ← hp']
  ring

theorem zeta_mul (N M : ℕ → K) (Z W : PowerSeries K) (hZ : IsZeta N Z) (hW : IsZeta M W) :
    IsZeta (fun m => N m + M m) (Z * W) := by
  obtain ⟨z0, z1⟩ := hZ
  obtain ⟨w0, w1⟩ := hW
  refine ⟨by rw [map_mul, z0, w0, mul_one], ?_⟩
  have e : (mk fun m => N (m + 1) + M (m + 1) : PowerSeries K) =
      mk (fun m => N (m + 1)) + mk (fun m => M (m + 1)) := by
    ext n
    simp [coeff_mk]
  show PowerSeries.derivative K (Z * W) = Z * W * mk fun m => N (m + 1) + M (m + 1)
  rw [e, Derivation.leibniz, z1, w1, smul_eq_mul, smul_eq_mul]
  ring

theorem isZeta_congr {N M : ℕ → K} (h : ∀ m, N m = M m) {Z : PowerSeries K} (hZ : IsZeta N Z) :
    IsZeta M Z := by
  have e : N = M := funext h
  rw [← e]
  exact hZ

theorem half_shift [CharZero K] (q r : K) (hq : r ^ 2 = q) (N : ℕ → K) (Z W : PowerSeries K)
    (hZ : IsZeta N Z) (hW : IsZeta (fun m => N m * (1 - r ^ m) ^ 2) W) :
    W * (rescale r Z) ^ 2 = Z * rescale q Z := by
  have h1 := zeta_mul _ _ _ _ (zeta_mul _ _ _ _ hW (zeta_rescale N Z r hZ)) (zeta_rescale N Z r hZ)
  have h2 := zeta_mul _ _ _ _ hZ (zeta_rescale N Z q hZ)
  have e : W * (rescale r Z) ^ 2 = W * rescale r Z * rescale r Z := by ring
  rw [e]
  refine zeta_unique h1 (isZeta_congr (fun m => ?_) h2)
  show N m + q ^ m * N m = N m * (1 - r ^ m) ^ 2 + r ^ m * N m + r ^ m * N m
  rw [← hq]
  ring

theorem curve [CharZero K] (q r : K) (hq : r ^ 2 = q) (W : PowerSeries K)
    (hW : IsZeta (fun m => (1 - r ^ m) ^ 2) W) :
    W * ((1 - X) * (1 - C q * X)) = (1 - C r * X) ^ 2 := by
  have hW' : IsZeta (fun m => (fun _ => (1 : K)) m * (1 - r ^ m) ^ 2) W :=
    isZeta_congr (fun m => (one_mul _).symm) hW
  have hb := half_shift q r hq (fun _ => 1) (mk 1) W zeta_point hW'
  have h0 : (mk 1 : PowerSeries K) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one K
  have hA : rescale r (mk 1 : PowerSeries K) * (1 - C r * X) = 1 := by
    have h := congrArg (rescale r) h0
    rwa [map_mul, map_sub, map_one, rescale_X] at h
  have hQ : rescale q (mk 1 : PowerSeries K) * (1 - C q * X) = 1 := by
    have h := congrArg (rescale q) h0
    rwa [map_mul, map_sub, map_one, rescale_X] at h
  linear_combination (-(W * (1 - X) * (1 - C q * X) * (rescale r (mk 1) * (1 - C r * X) + 1))) * hA +
    (1 - C r * X) ^ 2 * (1 - X) * (1 - C q * X) * hb +
    (1 - C r * X) ^ 2 * rescale q (mk 1) * (1 - C q * X) * h0 + (1 - C r * X) ^ 2 * hQ

end OMA.P25216

open OMA.P25216 in
theorem OMA.solution : type_of% @OMA.S_mo_25216.main := by
  intro K _ _
  refine ⟨fun N => ?_, point_iff, zeta_rescale, zeta_mul, half_shift, curve⟩
  obtain ⟨Z, hZ⟩ := exists_zeta N
  exact ⟨Z, hZ, fun Z' hZ' => zeta_unique hZ' hZ⟩

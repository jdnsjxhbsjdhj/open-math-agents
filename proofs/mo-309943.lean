import OMAStatements.S_mo_309943

open OMA.S_mo_309943

namespace OMA.P309943

section
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem schur_zero (x : ℕ → R) : schur x 0 = 1 := by rw [schur]

theorem schur_succ (x : ℕ → R) (k : ℕ) :
    schur x (k + 1) = ((k + 1 : ℚ)⁻¹) • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, x (p.1 + 1) * schur x p.2 := by
  rw [schur, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]

theorem smul_inv_eq (k : ℕ) (a b : R) : a = ((k + 1 : ℚ)⁻¹) • b ↔ a * ((k : R) + 1) = b := by
  have hk : (k + 1 : ℚ) ≠ 0 := by positivity
  have e : ∀ c : R, c * ((k : R) + 1) = (k + 1 : ℚ) • c := by
    intro c
    rw [Algebra.smul_def, map_add, map_natCast, map_one, mul_comm]
  rw [e, eq_inv_smul_iff₀ hk]

theorem ode_coeff (x : ℕ → R) (F : PowerSeries R) :
    PowerSeries.derivative R F = PowerSeries.mk (fun n => x (n + 1)) * F ↔
      ∀ k, PowerSeries.coeff (k + 1) F =
        ((k + 1 : ℚ)⁻¹) • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, x (p.1 + 1) * PowerSeries.coeff p.2 F := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun k => ?_
  rw [smul_inv_eq, PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]

theorem correct (x : ℕ → R) (F : PowerSeries R) :
    (PowerSeries.constantCoeff F = 1 ∧ PowerSeries.derivative R F = PowerSeries.mk (fun n => x (n + 1)) * F) ↔
      F = PowerSeries.mk (schur x) := by
  rw [ode_coeff]
  constructor
  · rintro ⟨h0, h⟩
    ext k
    rw [PowerSeries.coeff_mk]
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => rw [schur_zero, ← h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ k =>
        rw [h k, schur_succ]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ih p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)]
  · rintro rfl
    refine ⟨?_, fun k => ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, schur_zero]
    · simp only [PowerSeries.coeff_mk]; exact schur_succ x k

theorem add_formula (x y : ℕ → R) (k : ℕ) :
    schur (fun n => x n + y n) k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, schur x p.1 * schur y p.2 := by
  obtain ⟨x0, x1⟩ := (correct x _).2 rfl
  obtain ⟨y0, y1⟩ := (correct y _).2 rfl
  have key : PowerSeries.mk (schur x) * PowerSeries.mk (schur y) = PowerSeries.mk (schur fun n => x n + y n) := by
    refine (correct _ _).1 ⟨by rw [map_mul, x0, y0, one_mul], ?_⟩
    have e : PowerSeries.mk (fun n => x (n + 1) + y (n + 1)) =
        PowerSeries.mk (fun n => x (n + 1)) + PowerSeries.mk (fun n => y (n + 1)) := by
      ext; simp
    rw [Derivation.leibniz, x1, y1, e]
    simp only [smul_eq_mul]
    ring
  have := congrArg (PowerSeries.coeff k) key
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at this
  rw [← this]
  simp only [PowerSeries.coeff_mk]

theorem schur_two (x : ℕ → R) : schur x 2 = (2 : ℚ)⁻¹ • (x 1 * x 1 + x 2) := by
  have h1 : schur x 1 = x 1 := by
    rw [schur_succ x 0]; simp [schur_zero]
  rw [schur_succ x 1]
  have : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [this, Finset.sum_pair (by decide)]
  simp only [h1, schur_zero, mul_one]
  norm_num

end

variable {L : Type} [AddCommGroup L]

theorem norm_add (B : L →+ L →+ ℤ) (hs : ∀ a b, B a b = B b a) (a b : L) :
    B (a + b) (a + b) = B a a + 2 * B a b + B b b := by
  simp only [map_add, AddMonoidHom.add_apply]
  rw [hs b a]; ring

theorem table (B : L →+ L →+ ℤ) (hs : ∀ a b, B a b = B b a) (hp : ∀ a, a ≠ 0 → 0 < B a a)
    (h2 : ∀ a, B a a ≠ 2) {α β : L} (ha : B α α = 4) (hb : B β β = 4) :
    (β = -α → B α β = -4) ∧ (β ≠ -α → -2 ≤ B α β) := by
  constructor
  · rintro rfl; rw [map_neg, ha]
  · intro hne
    have h0 : α + β ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
    have h1 := hp _ h0
    have h3 := h2 (α + β)
    rw [norm_add B hs, ha, hb] at h1 h3
    omega

end OMA.P309943

open OMA.P309943 in
theorem OMA.solution : type_of% @OMA.S_mo_309943.main := by
  refine ⟨fun R _ _ x F => correct x F, fun R _ _ x y k => add_formula x y k, ?_⟩
  intro L R _ _ _ B ε h hs _ hp h2 α β ha hb
  obtain ⟨t1, t2⟩ := table B hs hp h2 ha hb
  refine ⟨fun n hn => ?_, fun e => ?_, fun e => ⟨?_, fun e2 => ⟨?_, ?_⟩, fun e2 => ?_⟩⟩
  · rw [OMA.S_mo_309943.prod, if_neg]
    by_cases e : β = -α
    · rw [t1 e]; omega
    · have := t2 e; omega
  · have e4 := t1 e
    have e0 : α + β = 0 := by rw [e, add_neg_cancel]
    constructor
    · rw [OMA.S_mo_309943.prod, e4, if_pos (by norm_num), e0]
      norm_num [schur_zero]
    · rw [OMA.S_mo_309943.prod, e4, if_pos (by norm_num), e0]
      have : (-1 - 1 - -4 : ℤ).toNat = 2 := by decide
      rw [this, schur_two]
  · rw [OMA.S_mo_309943.prod, if_neg]
    have := t2 e; omega
  · rw [norm_add B hs, ha, hb, e2]; norm_num
  · rw [OMA.S_mo_309943.prod, e2, if_pos (by norm_num)]
    norm_num [schur_zero]
  · rw [OMA.S_mo_309943.prod, if_neg]
    have := t2 e; omega

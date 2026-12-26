import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2_H2_R1

/-! Numerical budget for the local uniformity step of Erdős 138.
The interval density increment parameter is from Chapman and Prendiville,
*On the Ramsey number of the Brauer configuration*, equation (3.4).
The dyadic length accounting follows the earlier reduction by @tkaiman,
with room for a multiplicative loss in each progression length. -/

namespace OMA.E138Regularity

def lossExponent (k : ℕ) : ℕ := 2 ^ (3 * 2 ^ (k + 7))
noncomputable def stepGain (k : ℕ) : ℝ := ((2 : ℝ) ^ lossExponent k)⁻¹
def initialLevel (k : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ (k + 9)))
def stageLevel (k i : ℕ) : ℕ := initialLevel k - (1 + i * (lossExponent k + 1))
def lengthAt (j : ℕ) : ℕ := 2 ^ (2 ^ j)
def lastStage (k : ℕ) : ℕ := 2 ^ lossExponent k + 1

/-- Even when the initial red density is zero, this many increments exceed one. -/
theorem lastStage_gain (k : ℕ) : 1 < (lastStage k : ℝ) * stepGain k := by
  have hpos : (0 : ℝ) < 2 ^ lossExponent k := by positivity
  unfold lastStage stepGain
  push_cast
  rw [add_mul, mul_inv_cancel₀ hpos.ne', one_mul]
  linarith [inv_pos.mpr hpos]

private theorem level_budget {k : ℕ} (hk : 3 ≤ k) :
    1 + lastStage k * (lossExponent k + 1) + lossExponent k ≤ initialLevel k := by
  let b := 2 ^ (k + 7)
  let E := lossExponent k
  have hb : 3 ≤ b := by
    have h : 2 ^ 2 ≤ 2 ^ (k+7) := Nat.pow_le_pow_right (by omega) (by omega)
    change 3 ≤ 2 ^ (k+7)
    omega
  have he : E = 2 ^ (3 * b) := rfl
  have hE : 1 ≤ E := by rw [he]; exact Nat.one_le_pow _ _ (by omega)
  have hj : initialLevel k = 2 ^ (2 ^ (4 * b)) := by
    unfold initialLevel
    have h : 2 ^ (k+9) = 4*b := by
      dsimp [b]; rw [show k+9=k+7+2 by omega, pow_add]; ring
    rw [h]
  have hpow : 2 ≤ 2 ^ E := by
    have h : 2 ^ 1 ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE
    simpa using h
  have hparts : 2 ^ E + 2 ≤ 2 ^ (E+1) := by rw [pow_succ]; omega
  have hexp : E+1 ≤ 2 ^ E := Nat.lt_two_pow_self
  have hexp2 : 2*E+1 ≤ 2 ^ (4*b) := by
    calc
      _ ≤ 4*E := by omega
      _ = 2 ^ (3*b+2) := by rw [he, pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hj]
  change 1 + (2^E + 1) * (E+1) + E ≤ _
  calc
    _ = (2^E+2)*(E+1) := by ring
    _ ≤ 2^(E+1)*2^E := Nat.mul_le_mul hparts hexp
    _ = 2^(2*E+1) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp2

theorem stageLevel_reserve {k i : ℕ} (hk : 3 ≤ k) (hi : i ≤ lastStage k) :
    lossExponent k ≤ stageLevel k i := by
  have a := level_budget hk
  have b := Nat.mul_le_mul_right (lossExponent k+1) hi
  unfold stageLevel
  omega

theorem stageLevel_succ {k i : ℕ} (hk : 3 ≤ k) (hi : i+1 ≤ lastStage k) :
    stageLevel k i = stageLevel k (i+1) + lossExponent k + 1 := by
  have a := level_budget hk
  have b := Nat.mul_le_mul_right (lossExponent k+1) hi
  rw [Nat.succ_mul] at b
  unfold stageLevel
  rw [Nat.succ_mul]
  omega

theorem stage_zero_twice_le_host {k : ℕ} :
    2 * lengthAt (stageLevel k 0) ≤ 2 ^ (2 ^ (2 ^ (2 ^ (2 ^ (k+9))))) := by
  have hj : 0 < initialLevel k := by unfold initialLevel; positivity
  simp only [stageLevel, zero_mul, add_zero]
  change 2 * 2 ^ (2 ^ (initialLevel k - 1)) ≤ 2 ^ (2 ^ initialLevel k)
  rw [mul_comm, ← pow_succ]
  apply Nat.pow_le_pow_right (by omega)
  have hp : 0 < 2 ^ (initialLevel k - 1) := by positivity
  conv_rhs => rw [show initialLevel k = (initialLevel k-1)+1 by omega, pow_succ]
  omega

theorem stage_prime_size {k i : ℕ} (hk : 3 ≤ k) (hi : i ≤ lastStage k) :
    1024 * k * 2 ^ k ≤ lengthAt (stageLevel k i) := by
  have hk2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have he : 2*k+10 ≤ lossExponent k := by
    have hb : 2 ^ (k+7) = 128 * 2^k := by rw [pow_add]; ring
    have hh : 3 * 2^(k+7) < lossExponent k := Nat.lt_two_pow_self
    omega
  have q : stageLevel k i < 2 ^ stageLevel k i := Nat.lt_two_pow_self
  have hj := stageLevel_reserve hk hi
  calc
    1024 * k * 2^k ≤ 2^10 * 2^k * 2^k := by
      change 1024 * k * 2^k ≤ 1024 * 2^k * 2^k
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2 ^ (2*k+10) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private theorem stage_floor_at (j : ℕ) {k i : ℕ} (hk : 3 ≤ k) (hi : i ≤ lastStage k)
    (hj : j ≤ 512) : max (2^j) (1024*k*2^k) ≤ lengthAt (stageLevel k i) := by
  refine max_le ?_ (stage_prime_size hk hi)
  have hbase : 2 ^ 2 ≤ 2 ^ (k+7) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 2 ^ 9 ≤ lossExponent k :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hr := stageLevel_reserve hk hi
  have h : stageLevel k i < 2 ^ stageLevel k i := Nat.lt_two_pow_self
  have exponentBound : j ≤ 2 ^ stageLevel k i := by omega
  exact Nat.pow_le_pow_right (by decide : 0 < 2) exponentBound

theorem stage_large_floor {k i : ℕ} (hk : 3 ≤ k) (hi : i ≤ lastStage k) :
    max (2^500) (1024*k*2^k) ≤ lengthAt (stageLevel k i) :=
  stage_floor_at 500 hk hi (by decide : 500 ≤ 512)

/-- Losing the factor θ in θ·N^θ costs at most one extra binary level. -/
theorem stage_rpow_floor {k i M : ℕ} (hk : 3 ≤ k) (hi : i < lastStage k)
    (hM : lengthAt (stageLevel k i) ≤ M) :
    (lengthAt (stageLevel k (i+1)) : ℝ) ≤ stepGain k * (M : ℝ) ^ stepGain k := by
  let u := stageLevel k (i+1)
  let E := lossExponent k
  let θ := stepGain k
  have hu : E ≤ u := stageLevel_reserve hk hi
  have hu' : E ≤ 2^u := hu.trans (le_of_lt Nat.lt_two_pow_self)
  have hlevel : stageLevel k i = u + E + 1 := stageLevel_succ hk hi
  have hpos : (0 : ℝ) < 2^E := by positivity
  have hθ : 0 ≤ θ := by dsimp [θ, stepGain]; positivity
  have ha : (2 : ℝ)^(2^(u+E+1) : ℕ) ≤ M := by
    rw [hlevel] at hM
    unfold lengthAt at hM
    exact_mod_cast hM
  have hpow : ((2 : ℝ)^(2^(u+E+1) : ℕ))^θ = (2 : ℝ)^(2^(u+1) : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hcast : ((2^(u+E+1) : ℕ) : ℝ) * θ = ((2^(u+1) : ℕ) : ℝ) := by
      rw [show u+E+1=u+1+E by omega, pow_add, Nat.cast_mul]
      change _ * (2^E : ℕ) * ((2 : ℝ)^E)⁻¹ = _
      push_cast
      exact mul_inv_cancel_right₀ hpos.ne' _
    rw [hcast, Real.rpow_natCast]
  have hstretch : (2 : ℝ) ^ (2 ^ u : ℕ) ≤ θ * (2 : ℝ) ^ (2 ^ (u+1) : ℕ) := by
    change _ ≤ ((2:ℝ)^E)⁻¹ * _
    rw [inv_mul_eq_div, le_div_iff₀ hpos, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    rw [pow_succ]
    omega
  have hreal : (2 : ℝ) ^ (2 ^ u : ℕ) ≤ θ * (M:ℝ)^θ := calc
    _ ≤ θ * (2 : ℝ) ^ (2 ^ (u+1) : ℕ) := hstretch
    _ ≤ θ * (M:ℝ)^θ := by
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ha hθ) hθ
  simpa only [lengthAt, Nat.cast_pow, Nat.cast_ofNat] using hreal

/-- The scheduled length remains large enough to pay for an endpoint deletion. -/
theorem stage_reciprocal_reserve {k i M : ℕ} (hk : 3 ≤ k) (hi : i < lastStage k)
    (hM : lengthAt (stageLevel k i) ≤ M) :
    (stepGain k)⁻¹ ≤ stepGain k * (M:ℝ) ^ stepGain k := by
  refine le_trans ?_ (stage_rpow_floor hk hi hM)
  unfold stepGain lengthAt
  rw [inv_inv, Nat.cast_pow, Nat.cast_ofNat]
  apply pow_le_pow_right₀ (by norm_num)
  exact (stageLevel_reserve hk hi).trans (le_of_lt Nat.lt_two_pow_self)

/-- A finite schedule whose every step pays for both the next interval length
and the reciprocal of the fixed density gain. -/
theorem schedule_with_reserve {k : ℕ} (hk : 3 ≤ k) :
    ∃ T : ℕ, ∃ lengths : ℕ → ℕ,
      2 * lengths 0 ≤ 2^(2^(2^(2^(2^(k+9))))) ∧
      1 < (T:ℝ) * stepGain k ∧
      (∀ i ≤ T, max (2^500) (1024*k*2^k) ≤ lengths i) ∧
      (∀ i < T, ∀ M : ℕ, lengths i ≤ M →
        max (lengths (i+1):ℝ) (stepGain k)⁻¹ ≤ stepGain k * (M:ℝ)^stepGain k) := by
  refine ⟨lastStage k, fun i => lengthAt (stageLevel k i), stage_zero_twice_le_host,
    lastStage_gain k, fun _ hi => stage_large_floor hk hi, ?_⟩
  intro i hi M hM
  exact max_le (stage_rpow_floor hk hi hM) (stage_reciprocal_reserve hk hi hM)

end OMA.E138Regularity

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1.H3 := by
  intro k hk
  exact OMA.E138Regularity.schedule_with_reserve hk

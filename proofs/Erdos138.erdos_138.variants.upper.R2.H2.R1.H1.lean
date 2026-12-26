import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2_H2_R1
import Mathlib

/-!
Three-term affine uniformity for the upper variant of Erdős 138.

The Fourier inverse argument is due to @Williamnowak. The quantitative Roth
density increment is due to @kaceymon (PR #42432). The parallelogram
decomposition adapts @M2gabyte's reduction (PR #35860). The interval and
tower estimates implement the three-term case of @Katsurado's split.
-/

namespace E138Regularity

/-- Coordinates on an increasing progression inside [1,N]. -/
structure Window (N : ℕ) where
  start : ℕ
  step : ℕ
  len : ℕ
  positive : 0 < step
  fit : ∀ t : ℕ, 1 ≤ t → t ≤ len → 1 ≤ start + t * step ∧ start + t * step ≤ N

def Window.colour {N : ℕ} (W : Window N) (χ : ℕ → Fin 2) (t : ℕ) : Fin 2 :=
  χ (W.start + t * W.step)

def Window.full (N : ℕ) : Window N where
  start := 0
  step := 1
  len := N
  positive := by decide
  fit t ht hN := by simpa using And.intro ht hN

def Window.restrict {N : ℕ} (W : Window N) (V : Window W.len) : Window N where
  start := W.start + V.start * W.step
  step := V.step * W.step
  len := V.len
  positive := Nat.mul_pos V.positive W.positive
  fit t ht hm := by
    obtain ⟨hv, hl⟩ := V.fit t ht hm
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using W.fit _ hv hl

@[simp] theorem Window.restrict_colour {N : ℕ} (W : Window N) (V : Window W.len)
    (χ : ℕ → Fin 2) : (W.restrict V).colour χ = V.colour (W.colour χ) := by
  funext t
  simp only [Window.restrict, Window.colour, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

noncomputable def density (χ : ℕ → Fin 2) (M : ℕ) : ℝ :=
  (((Finset.Icc 1 M).filter (fun i => χ i = 0)).card : ℝ) / M

theorem density_nonneg (χ : ℕ → Fin 2) (M : ℕ) : 0 ≤ density χ M := by
  unfold density
  positivity

theorem density_le_one (χ : ℕ → Fin 2) (M : ℕ) : density χ M ≤ 1 := by
  rcases M with _ | M
  · simp [density]
  · unfold density
    apply (div_le_one (by positivity)).2
    exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 (M+1)) (fun i => χ i = 0)).trans
      (by simp [Nat.card_Icc])

end E138Regularity

namespace E138Regularity

/-- Nested affine restrictions accumulate their density gains. The schedule
bounds the length available before each use of the one-step theorem. -/
theorem uniform_window_of_steps
    {N T : ℕ} {θ : ℝ} {lengths : ℕ → ℕ}
    {good : (ℕ → Fin 2) → ℕ → Prop} (χ : ℕ → Fin 2)
    (start : lengths 0 ≤ N) (cutoff : 1 < (T : ℝ) * θ)
    (advance : ∀ i < T, ∀ (M : ℕ), lengths i ≤ M → ∀ ψ : ℕ → Fin 2,
      good ψ M ∨ ∃ V : Window M, lengths (i+1) ≤ V.len ∧
        density ψ M + θ ≤ density (V.colour ψ) V.len) :
    ∃ W : Window N, good (W.colour χ) W.len := by
  classical
  by_contra missing
  have bad (W : Window N) : ¬ good (W.colour χ) W.len :=
    fun hg => missing ⟨W,hg⟩
  have build (i : ℕ) (hi : i ≤ T) :
      ∃ W : Window N, lengths i ≤ W.len ∧ (i : ℝ) * θ ≤ density (W.colour χ) W.len := by
    induction i with
    | zero =>
      refine ⟨Window.full N, start, ?_⟩
      simpa only [Nat.cast_zero, zero_mul] using density_nonneg ((Window.full N).colour χ) (Window.full N).len
    | succ i ih =>
      obtain ⟨W,hw,hd⟩ := ih (by omega)
      obtain hg | ⟨V,hv,hδ⟩ := advance i (by omega) W.len hw (W.colour χ)
      · exact (bad W hg).elim
      · refine ⟨W.restrict V,hv,?_⟩
        rw [Window.restrict_colour]
        change ((i+1 : ℕ) : ℝ) * θ ≤ density (V.colour (W.colour χ)) V.len
        push_cast
        linarith
  obtain ⟨W,_,hW⟩ := build T le_rfl
  exact (not_lt_of_ge (hW.trans (density_le_one _ _))) cutoff

end E138Regularity

/- Numerical budget for the local uniformity step of Erdős 138.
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

theorem stage_step {k i M L : ℕ} (hk : 3 ≤ k) (hi : i < lastStage k)
    (hM : lengthAt (stageLevel k i) ≤ M)
    (hL : stepGain k * (M : ℝ) ^ stepGain k ≤ (L : ℝ)) :
    lengthAt (stageLevel k (i+1)) ≤ L := by
  exact_mod_cast (stage_rpow_floor hk hi hM).trans hL

/-- The scheduled length remains large enough to pay for an endpoint deletion. -/
theorem stage_reciprocal_reserve {k i M : ℕ} (hk : 3 ≤ k) (hi : i < lastStage k)
    (hM : lengthAt (stageLevel k i) ≤ M) :
    (stepGain k)⁻¹ ≤ stepGain k * (M:ℝ) ^ stepGain k := by
  refine le_trans ?_ (stage_rpow_floor hk hi hM)
  unfold stepGain lengthAt
  rw [inv_inv, Nat.cast_pow, Nat.cast_ofNat]
  apply pow_le_pow_right₀ (by norm_num)
  exact (stageLevel_reserve hk hi).trans (le_of_lt Nat.lt_two_pow_self)

/-- A complete explicit schedule for the numerical part of density iteration. -/
theorem tower_schedule {k : ℕ} (hk : 3 ≤ k) :
    ∃ T : ℕ, ∃ lengths : ℕ → ℕ,
      2 * lengths 0 ≤ 2^(2^(2^(2^(2^(k+9))))) ∧
      1 < (T:ℝ) * stepGain k ∧
      (∀ i ≤ T, max (2^500) (1024*k*2^k) ≤ lengths i) ∧
      (∀ i < T, ∀ M L : ℕ, lengths i ≤ M →
        stepGain k * (M:ℝ) ^ stepGain k ≤ (L:ℝ) → lengths (i+1) ≤ L) := by
  exact ⟨lastStage k, fun i => lengthAt (stageLevel k i), stage_zero_twice_le_host,
    lastStage_gain k, fun _ hi => stage_large_floor hk hi,
    fun _ hi _ _ hM hL => stage_step hk hi hM hL⟩

end OMA.E138Regularity

/-
The order-two inverse inequality is due to @Williamnowak; the quantitative Roth density
increment to @kaceymon. The decomposition into parallelograms adapts the canonical
reduction by @M2gabyte (PR #35860). The Boolean-to-subset conversion also occurs in
the counting proof of the sibling H1.
-/

open Finset
open scoped BigOperators Classical

namespace E138Regularity

def FourierInverse : Prop :=
  ∀ (P : ℕ) [NeZero P] (g : ZMod P → ℝ), (∀ x, |g x| ≤ 1) → ∀ σ : ℝ,
    σ ≤ (𝔼 x, 𝔼 v, 𝔼 u, g x * g (x+v) * g (x+u) * g (x+v+u)) →
    ∃ ξ : ZMod P, σ ≤ ‖ZMod.dft (fun x => (g x : ℂ)) ξ / (P : ℂ)‖ ^ 2

/-- A single large Fourier coefficient of an interval-balanced indicator yields a
long ordinary progression with increased density. This is the linear case of the
inverse argument. Its scale and gain are explicit and independent of the degree. -/
def LinearIncrement : Prop :=
  ∀ (N P : ℕ) [NeZero P] (η : ℝ), 0 < N → 2*N < P → 0 < η → η ≤ 1/64 →
    (64/η)^8 ≤ (N : ℝ) → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    (∃ ξ : ZMod P, 4*η ≤ ‖ZMod.dft (fun x => (f x : ℂ)) ξ / (P : ℂ)‖) →
    ∃ a d M : ℕ, 1 ≤ d ∧ 1 ≤ M ∧ (N : ℝ)^η ≤ (M : ℝ) ∧
      (∀ i ∈ Icc 1 M, a + i*d ∈ Icc 1 N) ∧
      (δ+η)*(M : ℝ) ≤ (((Icc 1 M).filter fun i => a+i*d ∈ A).card : ℝ)


end E138Regularity

namespace OMA.E138F

open Finset ComplexConjugate

variable {P : ℕ} [NeZero P]

lemma orth (b : ZMod P) :
    ∑ x : ZMod P, ZMod.stdAddChar (N := P) (x * b) = if b = 0 then (P : ℂ) else 0 := by
  classical
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar P)
  rw [h]
  split_ifs <;> simp [ZMod.card]

lemma inner (v w : ZMod P) (a b : ℂ) :
    ∑ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) = if v = w then a * b * P else 0 := by
  have h : ∀ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) =
      a * b * ZMod.stdAddChar (N := P) (ξ * (v - w)) := by
    intro ξ
    rw [← AddChar.map_neg_eq_conj, show ξ * (v - w) = v * ξ + -(w * ξ) by ring,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [h, ← mul_sum, orth, sub_eq_zero]
  split_ifs <;> simp

/-- Parseval for the standard characters of `ZMod P`. -/
lemma parseval (h : ZMod P → ℂ) :
    ∑ ξ : ZMod P, ‖∑ v, h v * ZMod.stdAddChar (N := P) (v * ξ)‖ ^ 2 = P * ∑ v, ‖h v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp_rw [inner, sum_ite_eq, mem_univ, if_true]
  ring

/-- The squared modulus of a Fourier coefficient is the transform of the autocorrelation. -/
lemma dft_normsq (g : ZMod P → ℝ) (ξ : ZMod P) :
    ((‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ v, ((∑ a, g a * g (a + v) : ℝ) : ℂ) * ZMod.stdAddChar (N := P) (v * ξ) := by
  push_cast
  rw [← Complex.mul_conj', ZMod.dft_apply]
  simp_rw [smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine (Equiv.sum_comp (Equiv.addLeft a) _).symm.trans ?_
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [← AddChar.map_neg_eq_conj, neg_neg, show v * ξ = -(a * ξ) + (a + v) * ξ by ring,
    AddChar.map_add_eq_mul]
  ring

theorem main (g : ZMod P → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod P, (∑ x, ∑ v, ∑ u, g x * g (x + v) * g (x + u) * g (x + v + u)) / (P : ℝ) ^ 3 ≤
      ‖ZMod.dft (fun x => (g x : ℂ)) ξ / (P : ℂ)‖ ^ 2 := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  -- the autocorrelation form of the triple sum
  have hQ : (∑ x, ∑ v, ∑ u, g x * g (x + v) * g (x + u) * g (x + v + u)) =
      ∑ v, (∑ a, g a * g (a + v)) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x) (fun y => g x * g (x + v) * (g y * g (y + v)))]
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [show x + v + u = x + u + v by ring]
    ring
  -- fourth moment
  have h4 : ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2 =
      P * ∑ v, (∑ a, g a * g (a + v)) ^ 2 := by
    have := parseval (P := P) fun v => ((∑ a, g a * g (a + v) : ℝ) : ℂ)
    simp_rw [← dft_normsq g, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    exact this
  -- second moment
  have h2 : ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 ≤ P * P := by
    have hF : ∀ ξ : ZMod P, ZMod.dft (fun x => (g x : ℂ)) ξ =
        ∑ v, (g v : ℂ) * ZMod.stdAddChar (N := P) (v * -ξ) := by
      intro ξ
      rw [ZMod.dft_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, mul_comm, mul_neg]
    simp_rw [hF]
    have hneg := Equiv.sum_comp (Equiv.neg (ZMod P))
      (fun ξ => ‖∑ v, (g v : ℂ) * ZMod.stdAddChar (N := P) (v * ξ)‖ ^ 2)
    simp only [Equiv.neg_apply] at hneg
    rw [hneg, parseval]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    calc ∑ v : ZMod P, ‖(g v : ℂ)‖ ^ 2 ≤ ∑ _v : ZMod P, (1 : ℝ) := by
          refine sum_le_sum fun v _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hg v)
      _ = P := by simp [ZMod.card]
  obtain ⟨ξ₀, -, hmax⟩ := exists_max_image univ
    (fun ξ : ZMod P => ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) univ_nonempty
  refine ⟨ξ₀, ?_⟩
  have h3 : ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2 ≤
      ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 * (P * P) := by
    calc ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2
        ≤ ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 *
            ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 := by
          refine sum_le_sum fun ξ _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax ξ (mem_univ ξ)) (sq_nonneg _)
      _ = ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 *
            ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  rw [h4, ← hQ] at h3
  rw [norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (P : ℝ))
  nlinarith [h5, hP]

end OMA.E138F

theorem E138Regularity.fourier_inverse : E138Regularity.FourierInverse := by
  intro P _ g hg σ hσ
  obtain ⟨ξ, hξ⟩ := OMA.E138F.main g hg
  refine ⟨ξ, hσ.trans (le_trans (le_of_eq ?_) hξ)⟩
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card, ← Finset.sum_div]
  rw [div_div, div_div]
  congr 1
  ring

namespace OMA.Erdos138H2Roth

open Real

/-- Translating a window of integers: the shifted window covers the support. -/
lemma shift_sum {β : Type*} [AddCommMonoid β] (H : ℤ → β) (N : ℕ) (L c : ℤ)
    (hc1 : 1 ≤ c) (hcL : c ≤ L) (hH : ∀ y, y ∉ Icc (1:ℤ) N → H y = 0) :
    ∑ a ∈ Ico (-L) (N:ℤ), H (a + c) = ∑ y ∈ Icc (1:ℤ) N, H y := by
  have h1 : ∑ a ∈ Ico (-L) (N:ℤ), H (a + c) = ∑ y ∈ Ico (-L + c) (N + c), H y := by
    rw [← map_add_right_Ico, sum_map]; rfl
  rw [h1]
  symm
  apply sum_subset
  · intro y hy; simp only [mem_Icc, mem_Ico] at *; omega
  · intro y _ hy; exact hH y hy

lemma sum_zmod_val (P : ℕ) [NeZero P] {β : Type*} [AddCommMonoid β] (h : ℕ → β) :
    ∑ x : ZMod P, h x.val = ∑ y ∈ range P, h y := by
  rcases P with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range h (n+1)

lemma range_to_Icc {β : Type*} [AddCommMonoid β] (K : ℤ → β) (N P : ℕ) (hNP : N < P)
    (hK : ∀ y, y ∉ Icc (1:ℤ) N → K y = 0) :
    ∑ y ∈ range P, K (y : ℤ) = ∑ y ∈ Icc (1:ℤ) N, K y := by
  have : ∑ y ∈ range P, K (y : ℤ) = ∑ y ∈ (range P).map Nat.castEmbedding, K y := by
    rw [sum_map]; rfl
  rw [this]
  symm
  apply sum_subset
  · intro y hy
    simp only [mem_Icc] at hy
    simp only [mem_map, mem_range, Nat.castEmbedding_apply]
    exact ⟨y.toNat, by omega, by omega⟩
  · intro y _ hy; exact hK y hy

theorem roth_increment : E138Regularity.LinearIncrement := by
  intro N P _ η hN hP hη hη64 hNη A hA δ f hxi
  obtain ⟨ξ, hξ⟩ := hxi
  -- basic real facts
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hAcard : (A.card : ℝ) ≤ N := by
    have := card_le_card hA; simp at this; exact_mod_cast this
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    show (A.card : ℝ) / N ≤ 1
    rw [div_le_one hNpos]; exact hAcard
  have hδN : δ * N = A.card := by
    show (A.card : ℝ) / N * N = A.card
    field_simp
  -- the integer-indexed balanced function
  set A' : Finset ℤ := A.map Nat.castEmbedding with hA'
  have hA'sub : ∀ y ∈ A', y ∈ Icc (1:ℤ) N := by
    intro y hy
    simp only [hA', mem_map, Nat.castEmbedding_apply] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    have := hA hn
    simp only [mem_Icc] at this ⊢
    omega
  let G : ℤ → ℝ := fun y => (if y ∈ A' then 1 else 0) - δ * (if y ∈ Icc (1:ℤ) N then 1 else 0)
  have hGsupp : ∀ y, y ∉ Icc (1:ℤ) N → G y = 0 := by
    intro y hy
    have : y ∉ A' := fun h => hy (hA'sub y h)
    simp only [G, if_neg this, if_neg hy]; ring
  have hGabs : ∀ y, |G y| ≤ 1 := by
    intro y
    by_cases h1 : y ∈ A'
    · have h2 := hA'sub y h1
      simp only [G, h1, h2, if_true]
      rw [abs_le]; constructor <;> linarith
    · simp only [G, h1, if_false]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hGle : ∀ y, G y ≤ 1 := fun y => (abs_le.mp (hGabs y)).2
  have hGsum : ∑ y ∈ Icc (1:ℤ) N, G y = 0 := by
    simp only [G, sum_sub_distrib, ← mul_sum, sum_boole]
    have e1 : (Icc (1:ℤ) N).filter (fun y => y ∈ A') = A' := by
      ext y; simp only [mem_filter]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨hA'sub y h, h⟩
    have e2 : (Icc (1:ℤ) N).filter (fun y => y ∈ Icc (1:ℤ) N) = Icc (1:ℤ) N := by
      ext y; simp
    rw [e1, e2, Int.card_Icc, hA', card_map]
    simp only [add_sub_cancel_right, Int.toNat_natCast]
    linarith
  -- phases
  set α : ℝ := (ξ.val : ℝ) / P with hα
  let θ : ℤ → ℝ := fun y => -(2 * π * ((y : ℝ) * α))
  let E : ℤ → ℂ := fun y => Complex.exp (Complex.I * (θ y : ℂ))
  have hEnorm : ∀ y, ‖E y‖ = 1 := fun y => Complex.norm_exp_I_mul_ofReal _
  have hEadd : ∀ a b, E (a + b) = E a * E b := by
    intro a b
    simp only [E, θ, ← Complex.exp_add]
    congr 1
    push_cast; ring
  -- the Fourier coefficient as an integer sum
  set F : ℂ := ∑ y ∈ Icc (1:ℤ) N, (G y : ℂ) * E y with hF
  have hP0 : 0 < P := by omega
  have hPpos : (0:ℝ) < P := by exact_mod_cast hP0
  have hdft : ZMod.dft (fun x => (f x : ℂ)) ξ = F := by
    rw [ZMod.dft_apply]
    have hterm : ∀ x : ZMod P, ZMod.stdAddChar (-(x * ξ)) • (f x : ℂ) =
        (G (x.val : ℤ) : ℂ) * E (x.val : ℤ) := by
      intro x
      have hfx : f x = G (x.val : ℤ) := by
        have i1 : (x.val ∈ A) ↔ ((x.val : ℤ) ∈ A') := by
          simp only [hA', mem_map, Nat.castEmbedding_apply, Nat.cast_inj, exists_eq_right]
        have i2 : (x.val ∈ Icc 1 N) ↔ ((x.val : ℤ) ∈ Icc (1:ℤ) N) := by
          simp only [mem_Icc]; omega
        simp only [f, G]
        rw [if_congr i1 rfl rfl, if_congr i2 rfl rfl]
      have hch : (ZMod.stdAddChar (-(x * ξ)) : ℂ) = E (x.val : ℤ) := by
        have hc : -(x * ξ) = (((-((x.val : ℤ) * (ξ.val : ℤ))) : ℤ) : ZMod P) := by
          push_cast
          simp
        rw [ZMod.stdAddChar_apply, hc, ZMod.toCircle_intCast]
        simp only [E, θ, hα]
        congr 1
        have : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
        push_cast
        field_simp
      rw [smul_eq_mul, hch, hfx, mul_comm]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    rw [sum_zmod_val P (fun y => (G (y : ℤ) : ℂ) * E (y : ℤ))]
    exact range_to_Icc (fun y => (G y : ℂ) * E y) N P (by omega)
      (fun y hy => by simp [hGsupp y hy])
  have hFbig : 8 * η * N ≤ ‖F‖ := by
    rw [hdft, norm_div, Complex.norm_natCast] at hξ
    rw [le_div_iff₀ hPpos] at hξ
    have : (2 * N : ℝ) < P := by exact_mod_cast hP
    nlinarith
  -- Dirichlet approximation
  set Q : ℕ := Nat.sqrt N with hQdef
  have hQpos : 0 < Q := Nat.sqrt_pos.mpr hN
  obtain ⟨j, k, hk0, hkQ, hkα⟩ := Real.exists_int_int_abs_mul_sub_le α hQpos
  obtain ⟨q, hqk⟩ : ∃ q : ℕ, (q : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0.le⟩
  have hq1 : 1 ≤ q := by omega
  have hqQ : q ≤ Q := by omega
  set s : ℝ := Real.sqrt N with hs
  have hs2 : s * s = N := Real.mul_self_sqrt hNpos.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNpos
  have hQs : (Q : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsQ : s < Q + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hqs : (q:ℝ) ≤ s := le_trans (by exact_mod_cast hqQ) hQs
  have hkαq : |(q:ℝ) * α - j| ≤ 1 / (Q + 1) := by
    have : ((k:ℤ):ℝ) = (q:ℝ) := by rw [← hqk, Int.cast_natCast]
    rw [← this]; exact hkα
  -- the progression length
  set M : ℕ := ⌊η * s / 2⌋₊ with hMdef
  have hMle : (M:ℝ) ≤ η * s / 2 := Nat.floor_le (by positivity)
  have hMgt : η * s / 2 < M + 1 := Nat.lt_floor_add_one _
  set u : ℝ := (N:ℝ) ^ ((1:ℝ)/8) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hNpos _
  have hu8 : u ^ 8 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hu1 : 1 ≤ u := Real.one_le_rpow hNr (by norm_num)
  have hsu : s = u ^ 4 := by
    rw [hs, ← hu8, show u ^ 8 = (u ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hηu : 64 ≤ η * u := by
    have h := Real.rpow_le_rpow (by positivity) hNη (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    rw [div_le_iff₀ hη] at h
    linarith
  have hNηu : (N:ℝ) ^ η ≤ u := by
    rw [hu]; exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hbigM : 32 * u ^ 3 ≤ η * s / 2 := by
    rw [hsu]
    have : 64 * u ^ 3 ≤ η * u * u ^ 3 := mul_le_mul_of_nonneg_right hηu (by positivity)
    have e : η * u ^ 4 = η * u * u ^ 3 := by ring
    linarith
  have hu3 : u ≤ u ^ 3 := by
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have : u * 1 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left h2 hu0.le
    have e : u * u ^ 2 = u ^ 3 := by ring
    linarith
  have hNηM : (N:ℝ) ^ η ≤ M := by linarith
  have hM1 : 1 ≤ M := by
    have : (1:ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM1
  -- windows of translates
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = (q:ℤ) * M := ⟨_, rfl⟩
  have hLr : (L:ℝ) = (q:ℝ) * M := by rw [hL]; push_cast; ring
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  set X : Finset ℤ := Ico (-L) (N:ℤ) with hX
  let S : ℤ → ℝ := fun a => ∑ i ∈ Icc 1 M, G (a + (i:ℤ) * q)
  have hc1 : ∀ i ∈ Icc 1 M, (1:ℤ) ≤ (i:ℤ) * q := by
    intro i hi
    have h1 : (1:ℤ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have h2 : (1:ℤ) ≤ q := by exact_mod_cast hq1
    calc (1:ℤ) = 1 * 1 := by norm_num
      _ ≤ (i:ℤ) * q := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hcL : ∀ i ∈ Icc 1 M, (i:ℤ) * q ≤ L := by
    intro i hi
    have h1 : (i:ℤ) ≤ M := by exact_mod_cast (mem_Icc.mp hi).2
    have h2 : (0:ℤ) ≤ q := by positivity
    rw [hL, mul_comm (q:ℤ)]; exact mul_le_mul_of_nonneg_right h1 h2
  have hqM : (q:ℝ) * M ≤ η * N / 2 := by
    calc (q:ℝ) * M ≤ s * (η * s / 2) := mul_le_mul hqs hMle (by positivity) hs0.le
      _ = η * N / 2 := by rw [← hs2]; ring
  have hNM : (N:ℝ) * M / (Q + 1) ≤ η * N / 2 := by
    have hQ1 : (0:ℝ) < Q + 1 := by positivity
    rw [div_le_iff₀ hQ1]
    have : (N:ℝ) * M ≤ s * (Q + 1) * M := by
      apply mul_le_mul_of_nonneg_right _ hMpos.le
      rw [← hs2]; exact mul_le_mul_of_nonneg_left hsQ.le hs0.le
    have h2 : s * M ≤ η * N / 2 := by
      calc s * M ≤ s * (η * s / 2) := mul_le_mul_of_nonneg_left hMle hs0.le
        _ = η * N / 2 := by rw [← hs2]; ring
    nlinarith
  have hS_sum : ∑ a ∈ X, S a = 0 := by
    simp only [S]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [shift_sum G N L _ (hc1 i hi) (hcL i hi) hGsupp, hGsum]
  have havg : (M : ℂ) * F =
      ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) := by
    have : ∀ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) = F := by
      intro i hi
      exact shift_sum (fun y => (G y : ℂ) * E y) N L _ (hc1 i hi) (hcL i hi)
        (fun y hy => by simp [hGsupp y hy])
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hsplit : ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) =
      ∑ a ∈ X, E a * (S a : ℂ) +
        ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1) := by
    have e1 : ∀ (i : ℕ) (a : ℤ), (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) =
        (G (a + (i:ℤ)*q) : ℂ) * E a + (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1) := by
      intro i a; rw [hEadd]; ring
    simp only [e1, sum_add_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    simp only [S]; push_cast; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hphase : ∀ i ∈ Icc 1 M, ‖E ((i:ℤ)*q) - 1‖ ≤ 2 * π * M / (Q + 1) := by
    intro i hi
    have hiM : (i:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hi).2
    have hE : E ((i:ℤ)*q) =
        Complex.exp (Complex.I * ((-(2 * π * (i * ((q:ℝ) * α - j)))) : ℝ)) := by
      simp only [E, θ]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-((i:ℤ) * j), ?_⟩
      push_cast; ring
    rw [hE]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
      Nat.abs_cast]
    calc 2 * π * (i * |(q:ℝ) * α - j|) ≤ 2 * π * (M * (1 / (Q + 1))) := by gcongr
      _ = 2 * π * M / (Q + 1) := by ring
  have hbound : (M:ℝ) * ‖F‖ ≤ ∑ a ∈ X, |S a| + M * (N * (2 * π * M / (Q + 1))) := by
    have h1 : (M:ℝ) * ‖F‖ = ‖(M:ℂ) * F‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [h1, havg, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply sum_congr rfl; intro a _
      rw [norm_mul, hEnorm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ i ∈ Icc 1 M, ‖∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1)‖ ≤
          N * (2 * π * M / (Q + 1)) := by
        intro i hi
        refine (norm_sum_le _ _).trans ?_
        calc ∑ a ∈ X, ‖(G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1)‖
            ≤ ∑ a ∈ X, |G (a + (i:ℤ)*q)| * (2 * π * M / (Q + 1)) := by
              apply sum_le_sum; intro a _
              rw [norm_mul, norm_mul, hEnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hphase i hi) (abs_nonneg _)
          _ = (∑ y ∈ Icc (1:ℤ) N, |G y|) * (2 * π * M / (Q + 1)) := by
              rw [← sum_mul, shift_sum (fun y => |G y|) N L _ (hc1 i hi) (hcL i hi)
                (fun y hy => by simp [hGsupp y hy])]
          _ ≤ N * (2 * π * M / (Q + 1)) := by
              gcongr
              calc ∑ y ∈ Icc (1:ℤ) N, |G y| ≤ ∑ y ∈ Icc (1:ℤ) N, (1:ℝ) :=
                    sum_le_sum (fun y _ => hGabs y)
                _ = N := by simp [Int.card_Icc]
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have key : ∃ a ∈ X, 0 ≤ a ∧ a + L ≤ N ∧ η * M ≤ S a := by
    by_contra hno
    push Not at hno
    have hSle : ∀ a, S a ≤ M := by
      intro a
      calc S a ≤ ∑ i ∈ Icc 1 M, (1:ℝ) := sum_le_sum (fun i _ => hGle _)
        _ = M := by simp
    have hηM : 0 ≤ η * M := by positivity
    have hpos : ∀ a ∈ X, max (S a) 0 ≤
        η * M + (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) := by
      intro a ha
      split_ifs with hin
      · have := hno a ha hin.1 hin.2
        rw [max_le_iff]; constructor <;> linarith
      · rw [max_le_iff]; constructor <;> linarith [hSle a]
    have habs : ∑ a ∈ X, |S a| = 2 * ∑ a ∈ X, max (S a) 0 := by
      have : ∀ a, |S a| = 2 * max (S a) 0 - S a := by
        intro a; rcases le_total 0 (S a) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
      simp only [this, sum_sub_distrib, ← mul_sum, hS_sum, sub_zero]
    have hcardX : (X.card : ℝ) = N + q * M := by
      rw [hX, Int.card_Ico]
      have : ((N:ℤ) - -L).toNat = N + L.toNat := by omega
      rw [this]; push_cast
      rw [show ((L.toNat : ℕ) : ℝ) = (L : ℝ) by
        rw [show ((L.toNat : ℕ) : ℝ) = (((L.toNat : ℕ) : ℤ) : ℝ) by push_cast; rfl,
          Int.toNat_of_nonneg hL0], hLr]
    have hcount : ∑ a ∈ X, (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) ≤ 2 * (q * M) * M := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      have hsub : X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N)) ⊆ Ico (-L) 0 ∪ Ico ((N:ℤ) - L + 1) N := by
        intro a ha
        simp only [hX, mem_filter, mem_Ico, mem_union] at ha ⊢
        omega
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      rw [Int.card_Ico, Int.card_Ico] at hc
      have hc' : (X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card ≤ 2 * L.toNat := by omega
      have hc'' : ((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℝ) ≤ 2 * (q * M) := by
        have : (((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℤ) : ℝ) ≤ ((2 * L : ℤ) : ℝ) := by
          exact_mod_cast (show ((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℤ) ≤ 2 * L by omega)
        push_cast at this; rw [hLr] at this; exact this
      exact mul_le_mul_of_nonneg_right hc'' hMpos.le
    have hsumpos : ∑ a ∈ X, max (S a) 0 ≤ X.card * (η * M) + 2 * (q * M) * M := by
      calc ∑ a ∈ X, max (S a) 0
          ≤ ∑ a ∈ X, (η * M + (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ))) := sum_le_sum hpos
        _ = X.card * (η * M) + ∑ a ∈ X, (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        _ ≤ _ := by linarith [hcount]
    rw [habs] at hbound
    rw [hcardX] at hsumpos
    -- arithmetic contradiction
    have p0 : (M:ℝ) * (8 * η * N) ≤ M * ‖F‖ := mul_le_mul_of_nonneg_left hFbig hMpos.le
    have p1 : (q:ℝ) * M * M ≤ η * N / 2 * M := mul_le_mul_of_nonneg_right hqM hMpos.le
    have p2 : η * ((q:ℝ) * M * M) ≤ η * (η * N / 2 * M) := mul_le_mul_of_nonneg_left p1 hη.le
    have p3 : (M:ℝ) * (N * (2 * π * M / (Q + 1))) = 2 * π * M * (N * M / (Q + 1)) := by ring
    have p4 : 2 * π * M * (N * M / (Q + 1)) ≤ 2 * π * M * (η * N / 2) :=
      mul_le_mul_of_nonneg_left hNM (by positivity)
    have p5 : π * (M * (η * N)) ≤ 3.15 * (M * (η * N)) :=
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by positivity)
    have p6 : η * (η * N / 2 * M) ≤ (1/64) * (η * N / 2 * M) :=
      mul_le_mul_of_nonneg_right hη64 (by positivity)
    have p7 : 0 < M * (η * N) := by positivity
    linarith
  obtain ⟨a, haX, ha0, haL, haS⟩ := key
  have hta : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
  have hmemI : ∀ i ∈ Icc 1 M, a + (i:ℤ) * q ∈ Icc (1:ℤ) N := by
    intro i hi
    have := hc1 i hi; have := hcL i hi
    rw [mem_Icc]; constructor <;> linarith
  refine ⟨a.toNat, q, M, hq1, hM1, hNηM, ?_, ?_⟩
  · intro i hi
    have h := hmemI i hi
    rw [mem_Icc] at h ⊢
    have e : (((a.toNat + i * q : ℕ)) : ℤ) = a + (i:ℤ) * q := by push_cast; rw [hta]
    constructor <;> omega
  · have hSa : S a = (((Icc 1 M).filter fun i => a.toNat + i*q ∈ A).card : ℝ) - δ * M := by
      simp only [S]
      have : ∀ i ∈ Icc 1 M, G (a + (i:ℤ)*q) = (if a.toNat + i*q ∈ A then 1 else 0) - δ := by
        intro i hi
        have hiff : (a + (i:ℤ)*q ∈ A') ↔ (a.toNat + i*q ∈ A) := by
          have e : a + (i:ℤ)*q = ((a.toNat + i*q : ℕ) : ℤ) := by push_cast; rw [hta]
          rw [e]
          simp only [hA', mem_map, Nat.castEmbedding_apply, Nat.cast_inj, exists_eq_right]
        simp only [G, if_pos (hmemI i hi), mul_one]
        rw [if_congr hiff rfl rfl]
      rw [sum_congr rfl this, sum_sub_distrib, sum_boole, sum_const, Nat.card_Icc]
      simp [mul_comm]
    have : η * M ≤ (((Icc 1 M).filter fun i => a.toNat + i*q ∈ A).card : ℝ) - δ * M := hSa ▸ haS
    linarith

end OMA.Erdos138H2Roth


namespace E138Regularity.OrderTwo

open Finset

private def vertexEquiv (s : ℕ) : (Fin s → Bool) ≃ Finset (Fin s) where
  toFun ω := univ.filter (fun i => ω i = true)
  invFun J i := decide (i ∈ J)
  left_inv ω := by
    funext i
    cases hi : ω i <;> simp [hi]
  right_inv J := by
    ext i
    simp

/-- Boolean vertices and subsets give the same unnormalized real Gowers cube. -/
theorem cube_vertex_transport {P s : ℕ} (F : Fin (P + 1) → ℝ) :
    (∑ x : ZMod (P + 1), ∑ h : Fin s → ZMod (P + 1),
      ∏ ω : Fin s → Bool, F (x + ∑ i, if ω i then h i else 0)) =
    ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ i ∈ J, h i) := by
  classical
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro h _
  apply Fintype.prod_equiv (vertexEquiv s)
  intro ω
  congr 2
  change (∑ i, if ω i then h i else 0) =
    ∑ i ∈ univ.filter (fun i => ω i = true), h i
  rw [Finset.sum_filter]

end E138Regularity.OrderTwo

namespace E138Regularity.OrderTwo

private lemma expect_head_tail {G : Type*} [Fintype G] {n : ℕ}
    (F : (Fin (n + 1) → G) → ℝ) :
    (𝔼 h, F h) = 𝔼 v : G, 𝔼 t : Fin n → G, F (Fin.cons v t) := by
  classical
  calc
    _ = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simpa only [univ_product_univ] using
        (expect_product' (univ : Finset G) (univ : Finset (Fin n → G))
          (fun v t => F (Fin.cons v t)))

private lemma cube_head_tail {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : G → ℝ) (x v : G) (t : Fin n → G) :
    (∏ w : Fin (n+1) → Bool, f (x + ∑ j, if w j then Fin.cons v t j else 0)) =
      (∏ w : Fin n → Bool, f (x + v + ∑ j, if w j then t j else 0)) *
      (∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) := by
  classical
  let F (w : Fin (n+1) → Bool) := f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true, if_false,
    Bool.false_eq_true, zero_add, add_assoc]

/-- Splitting off two directions expresses any real cube average as an average of
four-point parallelogram counts of its remaining multiplicative derivatives. -/
private lemma cube_as_parallelograms {G : Type*} [AddCommMonoid G] [Fintype G]
    (n : ℕ) (f : G → ℝ) (D : (Fin n → G) → G → ℝ)
    (hD : ∀ t x, D t x = ∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) :
    (𝔼 x : G, 𝔼 h : Fin (n+2) → G,
      ∏ w : Fin (n+2) → Bool, f (x + ∑ j, if w j then h j else 0)) =
    𝔼 t : Fin n → G, 𝔼 x : G, 𝔼 v : G, 𝔼 u : G,
      D t x * D t (x+v) * D t (x+u) * D t (x+v+u) := by
  classical
  let B (t : Fin n → G) (x v u : G) := D t x * D t (x+v) * D t (x+u) * D t (x+v+u)
  calc
    _ = 𝔼 x : G, 𝔼 v : G, 𝔼 u : G, 𝔼 t : Fin n → G, B t x v u := by
      congr 1; funext x
      rw [expect_head_tail]
      congr 1; funext v
      rw [expect_head_tail]
      congr 1; funext u
      congr 1; funext t
      rw [cube_head_tail, cube_head_tail, cube_head_tail]
      simp only [← hD, B]; ring
    _ = 𝔼 x : G, 𝔼 v : G, 𝔼 t : Fin n → G, 𝔼 u : G, B t x v u := by
      congr 1; funext x; congr 1; funext v; apply Finset.expect_comm
    _ = 𝔼 x : G, 𝔼 t : Fin n → G, 𝔼 v : G, 𝔼 u : G, B t x v u := by
      congr 1; funext x; apply Finset.expect_comm
    _ = _ := Finset.expect_comm _ _ _

private lemma normalized_cube_sum (P n : ℕ) [NeZero P]
    (F : ZMod P → (Fin n → ZMod P) → ℝ) :
    (𝔼 x, 𝔼 h, F x h) = ((P : ℝ) ^ (n+1))⁻¹ * ∑ x, ∑ h, F x h := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, div_eq_mul_inv, ← Finset.sum_mul, pow_succ, mul_inv_rev]
  ring


/-- The order-two cube on the registered subset indexing is the four-point average. -/
theorem cube_two (P : ℕ) (f : ZMod (P+1) → ℝ) :
    (𝔼 x : ZMod (P+1), 𝔼 v, 𝔼 u, f x * f (x+v) * f (x+u) * f (x+v+u)) =
      (((P+1 : ℕ) : ℝ)^3)⁻¹ *
        ∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
          ∏ J : Finset (Fin 2), f (x + ∑ j ∈ J, h j) := by
  have h := cube_as_parallelograms (G := ZMod (P+1)) 0 f (fun _ x => f x)
    (by intro t x; simp)
  have hconst (c : ℝ) : (𝔼 _t : Fin 0 → ZMod (P+1), c) = c := by
    simp
  rw [hconst] at h
  rw [← h, normalized_cube_sum]
  rw [show (0+2+1 : ℕ) = 3 by decide]
  rw [cube_vertex_transport (P := P) (s := 2) f]

/-- One density increment for the registered tolerance at length three. -/
theorem at_three (M P : ℕ) (χ : ℕ → Fin 2) (hM : 0 < M) (hP : 2*M < P+1)
    (hscale : (64 / (1 / 2^45 : ℝ))^8 ≤ (M : ℝ)) :
    let A := (Icc 1 M).filter (fun i => χ i = 0)
    let δ := (A.card : ℝ)/M
    let f : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0
    (∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
       ∏ J : Finset (Fin 2), f (x + ∑ j ∈ J, h j)) <
      ((P+1 : ℕ) : ℝ)^3 * (1 / 2^21 : ℝ)^4 ∨
    ∃ a d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ (M : ℝ)^(1 / 2^45 : ℝ) ≤ (m : ℝ) ∧
      (∀ i ∈ Icc 1 m, a + i*d ∈ Icc 1 M) ∧
      (δ + 1 / 2^45) * (m : ℝ) ≤ (((Icc 1 m).filter (fun i => χ (a+i*d) = 0)).card : ℝ) := by
  classical
  dsimp only
  let A := (Icc 1 M).filter (fun i => χ i = 0)
  let δ : ℝ := (A.card : ℝ) / M
  let f : ZMod (P+1) → ℝ := fun x =>
    if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0
  let C := ∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
      ∏ J : Finset (Fin 2), f (x + ∑ j ∈ J, h j)
  change C < ((P+1 : ℕ) : ℝ)^3 * (1 / 2^21 : ℝ)^4 ∨ _
  by_cases h : C < ((P+1 : ℕ) : ℝ)^3 * (1 / 2^21 : ℝ)^4
  · exact Or.inl h
  right
  have sub : A ⊆ Icc 1 M := filter_subset _ _
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    apply (div_le_one hM').mpr
    exact_mod_cast (show A.card ≤ M by simpa using card_le_card sub)
  have hf (x : ZMod (P+1)) : |f x| ≤ 1 := by
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hPos : 0 < ((P+1 : ℕ) : ℝ)^3 := by positivity
  have hcube : (1 / 2^21 : ℝ)^4 ≤
      𝔼 x : ZMod (P+1), 𝔼 v, 𝔼 u, f x * f (x+v) * f (x+u) * f (x+v+u) := by
    rw [cube_two P f]
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hPos).mpr
    simpa only [mul_comm] using (le_of_not_gt h)
  obtain ⟨ξ,hξ⟩ := E138Regularity.fourier_inverse (P+1) f hf _ hcube
  have ξnorm : 4 * (1 / 2^45 : ℝ) ≤ ‖ZMod.dft (fun x => (f x : ℂ)) ξ / ((P+1 : ℕ) : ℂ)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (by norm_num : (4 * (1 / 2^45 : ℝ))^2 ≤ (1 / 2^21 : ℝ)^4).trans hξ
  have form (x : ZMod (P+1)) : f x =
      (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 M then 1 else 0) := by
    simp only [f, A, mem_filter, mem_Icc]
    split_ifs <;> simp_all
  obtain ⟨a,d,m,hd,hm,len,fit,den⟩ :=
    OMA.Erdos138H2Roth.roth_increment M (P+1) (1 / 2^45) hM hP
      (by norm_num) (by norm_num) hscale A sub ⟨ξ, by simpa only [form] using ξnorm⟩
  refine ⟨a,d,m,hd,hm,len,fit,?_⟩
  have same : ((Icc 1 m).filter fun i => a + i*d ∈ A) =
      ((Icc 1 m).filter fun i => χ (a + i*d) = 0) := by
    ext i
    constructor
    · intro hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp (mem_filter.mp hi).2).2⟩
    · intro hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,
        mem_filter.mpr ⟨fit i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩⟩
  rw [same] at den
  exact den

end E138Regularity.OrderTwo

namespace E138Regularity.OrderTwo

open Finset E138Regularity

/-- The registered local order-two uniformity assertion at the actual zero-colour density. -/
def RegularAtThree (χ : ℕ → Fin 2) (M : ℕ) : Prop :=
  ∃ P : ℕ, (P+1).Prime ∧ 2*M < P+1 ∧ P+1 ≤ 4*M ∧
    1024*3*2^3 ≤ P+1 ∧
    let f : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - density χ M else 0
    (∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
       ∏ J : Finset (Fin 2), f (x + ∑ j ∈ J, h j)) <
      ((P+1 : ℕ) : ℝ)^3 * (1 / 2^21 : ℝ)^4

/-- Select a suitable Bertrand prime, or refine to an ordinary progression of increased density. -/
theorem three_window (χ : ℕ → Fin 2) (M : ℕ) (hscale : (64 / (1 / 2^45 : ℝ))^8 ≤ (M : ℝ)) :
    RegularAtThree χ M ∨
      ∃ V : Window M, (M : ℝ)^(1 / 2^45 : ℝ) ≤ (V.len : ℝ) ∧
        density χ M + 1 / 2^45 ≤ density (V.colour χ) V.len := by
  have big : 24576 ≤ M := by
    exact_mod_cast (show (24576:ℝ) ≤ M from
      (by norm_num : (24576:ℝ) ≤ (64 / (1/2^45 : ℝ))^8).trans hscale)
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M) (by omega)
  obtain ⟨P,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rcases at_three M P χ (by omega) lo hscale with good | ⟨a,d,m,hd,hm,len,fit,den⟩
  · exact Or.inl ⟨P,hp,lo,by omega,by omega,good⟩
  · let V : Window M := ⟨a,d,m,hd, fun i hi hi' => mem_Icc.mp (fit i (mem_Icc.mpr ⟨hi,hi'⟩))⟩
    refine Or.inr ⟨V,len,?_⟩
    apply (le_div_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).mpr
    exact den

end E138Regularity.OrderTwo

namespace E138Regularity.OrderTwo

open scoped BigOperators
open E138Regularity
open OMA.E138Regularity

private theorem dyadic_gain_le : stepGain 3 ≤ 1 / (2 : ℝ)^45 := by
  have h : 45 ≤ lossExponent 3 :=
    (by norm_num : 45 ≤ (2:ℕ)^6).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num : 6 ≤ 3 * 2^(3+7)))
  unfold stepGain
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- Quantitative local uniformity on the full five-level tower for three-term progressions. -/
theorem quantitative_three (χ : ℕ → Fin 2) :
    ∃ W : Window (2^(2^(2^(2^(2^(3+9)))))), RegularAtThree (W.colour χ) W.len := by
  obtain ⟨T,lengths,hstart,hend,hfloor,hnext⟩ := tower_schedule (k := 3) (by omega)
  apply uniform_window_of_steps (T := T) (θ := stepGain 3) (lengths := lengths)
    χ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hstart) hend
  intro i hi M hM ψ
  have floorN : (2 : ℕ)^500 ≤ M := (le_max_left _ _).trans ((hfloor i hi.le).trans hM)
  have floorR : (2 : ℝ)^500 ≤ M := by exact_mod_cast floorN
  have hscale : (64/(1/2^45 : ℝ))^8 ≤ (M : ℝ) := by
    rw [show 64/(1/2^45 : ℝ) = 2^51 by norm_num, ← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 51*8 ≤ 500)).trans floorR
  rcases three_window ψ M hscale with hg | ⟨V, hlen, hdens⟩
  · exact Or.inl hg
  · have hMone : 1 ≤ (M : ℝ) := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) floorR
    have hθone : stepGain 3 ≤ 1 := dyadic_gain_le.trans (by norm_num)
    have hθlen : stepGain 3 * (M : ℝ)^stepGain 3 ≤ (V.len : ℝ) := calc
      _ ≤ (M : ℝ)^stepGain 3 := mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hθone
      _ ≤ (M : ℝ)^(1/2^45 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMone dyadic_gain_le
      _ ≤ _ := hlen
    exact Or.inr ⟨V,hnext i hi M V.len hM hθlen,
      (add_le_add (le_refl (density ψ M)) dyadic_gain_le).trans hdens⟩


/-- The witnesses for the case of three terms in the registered local regularity assertion. -/
theorem registered_three (χ : ℕ → Fin 2) :
    ∃ a d M P : ℕ, 0 < d ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ M → 1 ≤ a + t*d ∧
        a + t*d ≤ 2^(2^(2^(2^(2^(3+9)))))) ∧
      (P+1).Prime ∧ 2*M < P+1 ∧ P+1 ≤ 4*M ∧ 1024*3*2^3 ≤ P+1 ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      let F : Fin (P+1) → ℝ := fun x =>
        if 1 ≤ x.val ∧ x.val ≤ M then (if χ (a + x.val*d) = 0 then 1 else 0) - δ else 0
      (∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
        ∏ J : Finset (Fin 2), F (x + ∑ j ∈ J, h j)) <
        ((P+1 : ℕ) : ℝ)^3 * (1 / (4096 * (((3+1:ℕ):ℝ)^3) * (2:ℝ)^3))^4 := by
  obtain ⟨W,P,prime,low,high,size,uniform⟩ := quantitative_three χ
  refine ⟨W.start,W.step,W.len,P,W.positive,W.fit,prime,low,high,size,
    density (W.colour χ) W.len,density_nonneg _ _,density_le_one _ _,?_⟩
  have scale : 4096 * (((3+1:ℕ):ℝ)^3) * (2:ℝ)^3 = 2^21 := by norm_num
  rw [scale]
  exact uniform

end E138Regularity.OrderTwo

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1.H1 := by
  intro χ
  obtain ⟨a,d,M,P,hd,fit,prime,lo,hi,size,δ,hδ,hδ',hc⟩ :=
    E138Regularity.OrderTwo.registered_three χ
  refine ⟨a,d,M,P,hd,fit,prime,lo,hi,size,δ,hδ,hδ',?_⟩
  have dim : max 2 (if Odd (3 : ℕ) then 3-2 else 3-1) = 2 := by decide
  dsimp only
  rw [dim]
  norm_num at hc ⊢
  exact hc

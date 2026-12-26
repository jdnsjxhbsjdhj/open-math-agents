import OMAReductions.R_Erdos385_erdos_385_variants_lb_R1

/-!
# A reciprocal sum criterion for gaps between balanced semiprimes

Write x = √B and n = B - 1. For each prime a between (1-δ)x and √n
test b = ⌊n/a⌋. The gap B - ab is exactly 1 + n % a. We separate
the distribution of this remainder over primes from the correlation
with the centered von Mangoldt function at the quotient.

The quotient map is its own inverse on the small side of the hyperbola
in the sense that n / (n / a) = a there. Thus in removing proper prime
powers from the weighted sum, each quotient costs at most one log x.
The criterion works at all large endpoints, independently of their factorization.
-/

open Filter Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace OMA.R_Erdos385_erdos_385_variants_lb_R1_H2_R1

/-- A lower bound for a single prime sum with a short remainder.
The expected mass is about -δ log(1-δ) times the square root. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ᶠ B : ℕ in atTop,
    let S := (Icc 1 (B-1).sqrt).filter fun a : ℕ =>
      a.Prime ∧ (1-δ)*√(B:ℝ) ≤ a ∧ (↑((B-1) % a) : ℝ) + 1 ≤ δ*√(B:ℝ)
    δ^2 / 2 * √(B:ℝ) ≤ ∑ a ∈ S, log (a:ℝ)

/-- One-sided control of the centered Mangoldt sum on the same sample.
Only the negative deviation matters, and no power saving is needed. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ᶠ B : ℕ in atTop,
    let S := (Icc 1 (B-1).sqrt).filter fun a : ℕ =>
      a.Prime ∧ (1-δ)*√(B:ℝ) ≤ a ∧ (↑((B-1) % a) : ℝ) + 1 ≤ δ*√(B:ℝ)
    (-(δ^2 / 4 * √(B:ℝ))) ≤ ∑ a ∈ S, log (a:ℝ) * (Λ ((B-1) / a) - 1)

/-- Proper prime powers have negligible mass even with an extra logarithm.
This follows from the Chebyshev square-root bound and log x = o(√x). -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    log x * (Chebyshev.psi (2*x) - Chebyshev.theta (2*x)) < ε*x

section

private lemma small_side {n a : ℕ} (ha : a ∈ Icc 1 n.sqrt) :
    a ≤ n / a := by
  obtain ⟨hpos, hle⟩ := mem_Icc.mp ha
  exact (Nat.le_div_iff_mul_le hpos).mpr
    ((Nat.mul_le_mul hle hle).trans (Nat.sqrt_le n))

private lemma recover {n a : ℕ} (ha : a ∈ Icc 1 n.sqrt) :
    n / (n / a) = a := by
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  have hab := small_side ha
  have hb0 := ha0.trans_le hab
  refine le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb0).mpr ?_))
    ((Nat.le_div_iff_mul_le hb0).mpr (Nat.mul_div_le n a))
  have h := Nat.lt_mul_div_succ n ha0
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [Nat.succ_mul]
  exact h.trans_le (Nat.add_le_add_left hab _)

private lemma quotient_bound {B a : ℕ} {δ : ℝ} (hB : 1 ≤ B)
    (hd : δ < 1/4) (hlo : (1-δ)*√(B:ℝ) ≤ a) :
    (↑((B-1) / a) : ℝ) ≤ 2*√(B:ℝ) := by
  have hx : 0 < √(B:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hB)
  have hprod : (a:ℝ) * ↑((B-1) / a) ≤ (B:ℝ) := by
    exact_mod_cast (Nat.mul_div_le (B-1) a).trans (Nat.sub_le B 1)
  have hhalf : √(B:ℝ) ≤ 2 * (a:ℝ) := by
    linarith only [hlo, mul_lt_mul_of_pos_right hd hx, hx]
  apply le_of_mul_le_mul_left _ hx
  calc
    √(B:ℝ) * ↑((B-1) / a) ≤ 2 * (a:ℝ) * ↑((B-1) / a) :=
      mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ ≤ 2 * (B:ℝ) := by linarith only [hprod]
    _ = √(B:ℝ) * (2*√(B:ℝ)) := by
      linarith only [Real.sq_sqrt (Nat.cast_nonneg B)]

private lemma power_bound {B : ℕ} {δ : ℝ} {S : Finset ℕ} (hB : 1 ≤ B)
    (hd : δ < 1/4) (hS : ∀ a ∈ S, a ∈ Icc 1 (B-1).sqrt ∧ (1-δ)*√(B:ℝ) ≤ a)
    (hbad : ∀ a ∈ S, ¬ ((B-1) / a).Prime) :
    (∑ a ∈ S, log (a:ℝ) * Λ ((B-1) / a)) ≤
      log √(B:ℝ) * (Chebyshev.psi (2*√(B:ℝ)) - Chebyshev.theta (2*√(B:ℝ))) := by
  let f : ℕ → ℕ := fun a => (B-1) / a
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb he
    exact (recover (hS a ha).1).symm.trans
      ((congrArg (fun j : ℕ => (B-1) / j) he).trans (recover (hS b hb).1))
  have hsub : S.image f ⊆ (Ioc 0 ⌊2*√(B:ℝ)⌋₊).filter fun b : ℕ => ¬ b.Prime := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨ha', hlo⟩ := hS a ha
    have ha0 : 0 < a := (mem_Icc.mp ha').1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha0.trans_le (small_side ha'),
      Nat.le_floor (quotient_bound hB hd hlo)⟩, hbad a ha⟩
  have hx : 1 ≤ √(B:ℝ) := Real.le_sqrt_of_sq_le (by simpa using
    (show (1:ℝ) ≤ B by exact_mod_cast hB))
  calc
    _ ≤ ∑ a ∈ S, log √(B:ℝ) * Λ (f a) := by
      refine sum_le_sum fun a ha => ?_
      have ha' := (hS a ha).1
      have hsq := (Nat.le_div_iff_mul_le (show 0 < a from (mem_Icc.mp ha').1)).mp
        (small_side ha')
      have hax : (a:ℝ) ≤ √(B:ℝ) := by
        apply Real.le_sqrt_of_sq_le
        rw [sq]
        exact_mod_cast hsq.trans (Nat.sub_le B 1)
      have ha0 : 0 < a := (mem_Icc.mp ha').1
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) hax)
        ArithmeticFunction.vonMangoldt_nonneg
    _ = log √(B:ℝ) * ∑ b ∈ S.image f, Λ b := by rw [sum_image hinj, mul_sum]
    _ ≤ _ := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
        (Real.log_nonneg hx)

end

theorem main : H1 → H2 → H3 → OMA.R_Erdos385_erdos_385_variants_lb_R1.H2 := by
  intro h₁ h₂ h₃ δ hd hd'
  have hlim : Tendsto (fun B : ℕ => √(B:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁ δ hd hd', h₂ δ hd hd',
    hlim.eventually (h₃ (δ^2 / 4) (by positivity)), eventually_ge_atTop (1:ℕ)]
    with B hmass hcorr hpow hB
  intro p q _ _ _ _ _ _
  let S := (Icc 1 (B-1).sqrt).filter fun a : ℕ =>
    a.Prime ∧ (1-δ)*√(B:ℝ) ≤ a ∧ (↑((B-1) % a) : ℝ) + 1 ≤ δ*√(B:ℝ)
  change δ^2 / 2 * √(B:ℝ) ≤ ∑ a ∈ S, log (a:ℝ) at hmass
  change -(δ^2 / 4 * √(B:ℝ)) ≤ ∑ a ∈ S, log (a:ℝ) * (Λ ((B-1) / a) - 1) at hcorr
  simp only [mul_sub, mul_one, sum_sub_distrib] at hcorr
  have hex : ∃ a ∈ S, ((B-1) / a).Prime := by
    by_contra! hbad
    have hu := power_bound (S := S) hB hd' (by
      intro a ha
      obtain ⟨ha', _, hlo, _⟩ := mem_filter.mp ha
      exact ⟨ha', hlo⟩) hbad
    linarith only [hmass, hcorr, hu, hpow]
  obtain ⟨a, ha, hb⟩ := hex
  obtain ⟨ha', hprime, hlo, hrem⟩ := mem_filter.mp ha
  refine ⟨a, (B-1) / a, hprime, hb, small_side ha', ?_, ?_, hlo⟩
  · exact (Nat.mul_div_le (B-1) a).trans_lt (by omega)
  · have he : (B:ℝ) = (a:ℝ) * ↑((B-1) / a) + ↑((B-1) % a) + 1 := by
      exact_mod_cast (show B = a * ((B-1) / a) + (B-1) % a + 1 by
        rw [Nat.div_add_mod, Nat.sub_add_cancel hB])
    linarith only [he, hrem]

end OMA.R_Erdos385_erdos_385_variants_lb_R1_H2_R1

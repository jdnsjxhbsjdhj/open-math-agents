import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
# Reduction of Uniform Maynard-Tao Bounded Prime Gaps in Residue Classes

Reduces `Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1` (uniform Maynard-Tao for
admissible `k`-tuples in residue classes modulo a squarefree `W ≤ X^(1/100)` avoiding at most one
exceptional prime `p₀`) to three unconditionally true analytic and sieve components:

- `H1`: Linnik-Gallagher lower bound for primes in progressions modulo squarefree `W' ≤ X^(1/80)`
  avoiding at most one exceptional prime `p₀ ≥ log (log X)`, together with Gallagher's mean-value
  bound over primitive characters of conductor `r₁ * r₂` with `r₁ ∣ W'` and `2 ≤ r₂ ≤ (log X)^B`.
- `H2`: Vaughan's cumulative mean-value estimate over primitive conductors (matching the verified
  statement of `Erdos5.erdos_5.variants.goldston_pintz_yildirim.R2.H1.R1.H3`).
- `H3`: Uniform Maynard-Tao sieve for `W'`-tricked admissible `k`-tuples where `W' ≤ X^(1/80)`
  already absorbs every prime `p ≤ log X / 1000` (`p ≠ p₀`), conditional on `H1` and `H2`.

The theorem `main` executes the elementary `W`-trick extension: given any squarefree `W ≤ X^(1/100)`
avoiding `p₀`, it multiplies `W` by the product `W₀` of all primes `p ≤ log X / 1000` with `p ∤ W`
and `p ≠ p₀`, bounds `W₀ ≤ X^(1/400)` via Chebyshev's estimate `θ(y) ≤ log 4 * y` so
`W' = W * W₀ ≤ X^(1/80)`, lifts the residue `b` to `b'` via the Chinese Remainder Theorem using
admissibility of `h`, and invokes `H3`.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1

open Filter Real Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt Classical

/-- Linnik-Gallagher lower bound in progressions modulo squarefree `W' ≤ X^(1/80)` avoiding at most
one exceptional prime `p₀`, plus Gallagher's character-sum bound over polylogarithmic cofactors
`2 ≤ r₂ ≤ (log X)^B`. -/
def H1 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ B : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
    (p₀ = 0 ∨ (p₀.Prime ∧ Real.log (Real.log (X : ℝ)) ≤ (p₀ : ℝ))) ∧
    ∀ W' : ℕ, 1 ≤ W' → Squarefree W' → (W' : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) →
      (p₀.Prime → ¬ p₀ ∣ W') →
      (∀ a : ℕ, Nat.Coprime a W' →
        c₀ * (X : ℝ) / (W'.totient : ℝ) ≤
          ∑ n ∈ Finset.Ioc X (2 * X), if n % W' = a % W' then (Λ n : ℝ) else 0) ∧
      (∑ r₁ ∈ W'.divisors,
        ∑ r₂ ∈ (Finset.Icc 2 ⌊(Real.log (X : ℝ)) ^ B⌋₊).filter
          (fun r₂ => Squarefree r₂ ∧ Nat.Coprime r₂ W' ∧ (p₀.Prime → ¬ p₀ ∣ r₂)),
          ∑ χ ∈ (Finset.univ.filter
            (fun χ : DirichletCharacter ℂ (r₁ * r₂) => χ.IsPrimitive)).erase 1,
            ‖∑ n ∈ Finset.Ioc X (2 * X), (Λ n : ℂ) * χ (n : ZMod (r₁ * r₂))‖
        ≤ C₁ * (X : ℝ))

/-- Vaughan's cumulative mean-value estimate over primitive conductors. -/
def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0 : ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d : ℝ) * P x d ≤ (C * Real.log ((x : ℝ) * k) ^ 3) *
      (x + (x : ℝ) ^ (5 / 6 : ℝ) * k + (x : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)

/-- Uniform Maynard-Tao sieve for `W'`-tricked admissible `k`-tuples where `W' ≤ X^(1/80)` absorbs
all primes `p ≤ log X / 1000` (`p ≠ p₀`), conditional on the Linnik-Gallagher character bound and
Vaughan's cumulative mean-value estimate. -/
def H3 : Prop :=
  (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ B : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
    (p₀ = 0 ∨ (p₀.Prime ∧ Real.log (Real.log (X : ℝ)) ≤ (p₀ : ℝ))) ∧
    ∀ W' : ℕ, 1 ≤ W' → Squarefree W' → (W' : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) →
      (p₀.Prime → ¬ p₀ ∣ W') →
      (∀ a : ℕ, Nat.Coprime a W' →
        c₀ * (X : ℝ) / (W'.totient : ℝ) ≤
          ∑ n ∈ Finset.Ioc X (2 * X), if n % W' = a % W' then (Λ n : ℝ) else 0) ∧
      (∑ r₁ ∈ W'.divisors,
        ∑ r₂ ∈ (Finset.Icc 2 ⌊(Real.log (X : ℝ)) ^ B⌋₊).filter
          (fun r₂ => Squarefree r₂ ∧ Nat.Coprime r₂ W' ∧ (p₀.Prime → ¬ p₀ ∣ r₂)),
          ∑ χ ∈ (Finset.univ.filter
            (fun χ : DirichletCharacter ℂ (r₁ * r₂) => χ.IsPrimitive)).erase 1,
            ‖∑ n ∈ Finset.Ioc X (2 * X), (Λ n : ℂ) * χ (n : ZMod (r₁ * r₂))‖
        ≤ C₁ * (X : ℝ))) →
  (let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0 : ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d : ℝ) * P x d ≤ (C * Real.log ((x : ℝ) * k) ^ 3) *
      (x + (x : ℝ) ^ (5 / 6 : ℝ) * k + (x : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)) →
  ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
    ∀ (W' b' : ℕ) (h : Fin k → ℕ),
      1 ≤ W' → Squarefree W' → (W' : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) →
      (p₀.Prime → ¬ p₀ ∣ W') →
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.log (X : ℝ) / 1000 → p ≠ p₀ → p ∣ W') →
      StrictMono h → (∀ i, (h i : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ)) →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin k, h i % p ≠ r % p) →
      (∀ i : Fin k, Nat.Coprime (b' + h i) W') →
      ∃ n : ℕ, X ≤ n ∧ n ≤ 2 * X ∧ n % W' = b' % W' ∧
        2 ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card

section Helpers

private lemma coprime_of_mod_eq {a b m : ℕ} (hmod : a % m = b % m) (hcop : Nat.Coprime b m) :
    Nat.Coprime a m := by
  unfold Nat.Coprime at hcop ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hcop

private lemma coprime_add_of_mod_ne {p r x : ℕ} (hp : p.Prime) (hne : x % p ≠ r % p) :
    Nat.Coprime ((p - r % p) + x) p := by
  rw [Nat.coprime_comm]
  refine hp.coprime_iff_not_dvd.mpr ?_
  intro hdvd
  have hmod0 : ((p - r % p) + x) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hrmod_lt : r % p < p := Nat.mod_lt r hp.pos
  have h1 : (((p - r % p) + x) + r % p) % p = r % p := by
    rw [Nat.add_mod, hmod0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrmod_lt]
  have h2 : (((p - r % p) + x) + r % p) % p = x % p := by
    have heq : ((p - r % p) + x) + r % p = p + x := by omega
    rw [heq, Nat.add_mod_left]
  exact hne (h2.symm.trans h1)

private lemma exists_crt_extension {k : ℕ} (h : Fin k → ℕ)
    (hadm : ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin k, h i % p ≠ r % p)
    (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime)
    {W b : ℕ} (hW1 : 1 ≤ W) (hWsq : Squarefree W)
    (hWdisj : ∀ p ∈ S, ¬ p ∣ W)
    (hcop : ∀ i : Fin k, Nat.Coprime (b + h i) W) :
    1 ≤ W * ∏ p ∈ S, p ∧
    Squarefree (W * ∏ p ∈ S, p) ∧
    ∃ b' : ℕ, b' % W = b % W ∧
      ∀ i : Fin k, Nat.Coprime (b' + h i) (W * ∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    exact ⟨hW1, hWsq, b, rfl, hcop⟩
  | @insert p s hp_notin ih =>
    have hp : p.Prime := hS_prime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS_prime q (Finset.mem_insert_of_mem hq)
    have hs_disj : ∀ q ∈ s, ¬ q ∣ W := fun q hq => hWdisj q (Finset.mem_insert_of_mem hq)
    obtain ⟨hWs1, hWs_sq, b_s, hb_s_mod, hb_s_cop⟩ := ih hs_prime hs_disj
    set Ws : ℕ := W * ∏ q ∈ s, q
    have hndvd_Ws : ¬ p ∣ Ws := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with hW_dvd | hprod_dvd
      · exact hWdisj p (Finset.mem_insert_self p s) hW_dvd
      · obtain ⟨q, hq_mem, hpq⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hprod_dvd
        have hq : q.Prime := hs_prime q hq_mem
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
        exact hp_notin (heq ▸ hq_mem)
    have hcop_p_Ws : Nat.Coprime p Ws := hp.coprime_iff_not_dvd.mpr hndvd_Ws
    have hprod_eq : W * ∏ q ∈ insert p s, q = Ws * p := by
      rw [Finset.prod_insert hp_notin]
      dsimp only [Ws]
      ring
    rw [hprod_eq]
    have h1 : 1 ≤ Ws * p := Nat.mul_pos hWs1 hp.pos
    have hsq : Squarefree (Ws * p) :=
      (Nat.squarefree_mul hcop_p_Ws.symm).mpr ⟨hWs_sq, hp.squarefree⟩
    obtain ⟨r, hr⟩ := hadm p hp
    let c : ℕ := p - r % p
    obtain ⟨b_new, hb_p, hb_Ws⟩ := Nat.chineseRemainder hcop_p_Ws c b_s
    have hW_dvd_Ws : W ∣ Ws := dvd_mul_right W _
    have hb_mod_W : b_new % W = b % W := by
      calc b_new % W = (b_new % Ws) % W := (Nat.mod_mod_of_dvd b_new hW_dvd_Ws).symm
        _ = (b_s % Ws) % W := by rw [hb_Ws]
        _ = b_s % W := Nat.mod_mod_of_dvd b_s hW_dvd_Ws
        _ = b % W := hb_s_mod
    refine ⟨h1, hsq, b_new, hb_mod_W, fun i => ?_⟩
    have hc_Ws : Nat.Coprime (b_new + h i) Ws := by
      refine coprime_of_mod_eq ?_ (hb_s_cop i)
      rw [Nat.add_mod, hb_Ws, ← Nat.add_mod]
    have hc_p : Nat.Coprime (b_new + h i) p := by
      refine coprime_of_mod_eq ?_ (coprime_add_of_mod_ne hp (hr i))
      rw [Nat.add_mod, hb_p, ← Nat.add_mod]
    exact hc_Ws.mul_right hc_p

private lemma prod_primes_le_rpow_one_div_400 {X : ℕ} (hX : 2 ≤ X) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Real.log (X : ℝ) / 1000) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 400 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  set y : ℝ := Real.log (X : ℝ) / 1000
  have hy_nn : 0 ≤ y := by positivity
  have hprod_pos_nat : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hprod_pos_nat
  have hS_sub : S ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE]
    refine ⟨Nat.le_floor (hS p hp).2, (hS p hp).1⟩
  have hlog_prod : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hS p hp).1.ne_zero
  have hsum_le_theta : ∑ p ∈ S, Real.log (p : ℝ) ≤ Chebyshev.theta y := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    refine Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun p hp _ => ?_)
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hlog_le : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (1 / 400 : ℝ) * Real.log (X : ℝ) := by
    calc Real.log ((∏ p ∈ S, p : ℕ) : ℝ)
        = ∑ p ∈ S, Real.log (p : ℝ) := hlog_prod
      _ ≤ Chebyshev.theta y := hsum_le_theta
      _ ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x hy_nn
      _ ≤ 2 * y := mul_le_mul_of_nonneg_right hlog4_le2 hy_nn
      _ = (2 / 1000 : ℝ) * Real.log (X : ℝ) := by dsimp only [y]; ring
      _ ≤ (1 / 400 : ℝ) * Real.log (X : ℝ) := by linarith
  calc ((∏ p ∈ S, p : ℕ) : ℝ)
      = Real.exp (Real.log ((∏ p ∈ S, p : ℕ) : ℝ)) := (Real.exp_log hprod_pos).symm
    _ ≤ Real.exp ((1 / 400 : ℝ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hlog_le
    _ = Real.exp (Real.log (X : ℝ) * (1 / 400 : ℝ)) := by ring_nf
    _ = (X : ℝ) ^ (1 / 400 : ℝ) := (Real.rpow_def_of_pos hX_pos (1 / 400 : ℝ)).symm

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3
  obtain ⟨k, hk2, hev⟩ := h3 h1 h2
  refine ⟨k, hk2, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with X hX hX2
  obtain ⟨p₀, hp₀⟩ := hX
  refine ⟨p₀, fun W b h hW1 hWsq hW_le hp₀_ndvd hh_mono hh_le hh_adm hh_cop => ?_⟩
  set y : ℝ := Real.log (X : ℝ) / 1000
  let S : Finset ℕ := (Nat.primesLE ⌊y⌋₊).filter (fun p => ¬ p ∣ W ∧ p ≠ p₀)
  have hS_spec : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y ∧ ¬ p ∣ W ∧ p ≠ p₀ := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
    have hp_le_y : (p : ℝ) ≤ y :=
      le_trans (by exact_mod_cast hp.1.1) (Nat.floor_le hy_nn)
    exact ⟨hp.1.2, hp_le_y, hp.2.1, hp.2.2⟩
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (hS_spec p hp).1
  have hS_disj : ∀ p ∈ S, ¬ p ∣ W := fun p hp => (hS_spec p hp).2.2.1
  obtain ⟨hW'1, hW'sq, b', hb'_mod, hb'_cop⟩ :=
    exists_crt_extension h hh_adm S hS_prime hW1 hWsq hS_disj hh_cop
  set W₀ : ℕ := ∏ p ∈ S, p
  set W' : ℕ := W * W₀
  have hW₀_le : (W₀ : ℝ) ≤ (X : ℝ) ^ (1 / 400 : ℝ) :=
    prod_primes_le_rpow_one_div_400 hX2 S (fun p hp => ⟨(hS_spec p hp).1, (hS_spec p hp).2.1⟩)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hW'_le : (W' : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) := by
    have hcast : (W' : ℝ) = (W : ℝ) * (W₀ : ℝ) := by dsimp only [W']; push_cast; rfl
    rw [hcast]
    calc (W : ℝ) * (W₀ : ℝ)
        ≤ (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 400 : ℝ) :=
          mul_le_mul hW_le hW₀_le (Nat.cast_nonneg W₀) (Real.rpow_nonneg hX_pos.le _)
      _ = (X : ℝ) ^ ((1 / 100 : ℝ) + (1 / 400 : ℝ)) := (Real.rpow_add hX_pos _ _).symm
      _ = (X : ℝ) ^ (1 / 80 : ℝ) := by norm_num
  have hp₀_ndvd_W' : p₀.Prime → ¬ p₀ ∣ W' := by
    intro hp₀P hdvd
    rcases hp₀P.dvd_mul.mp hdvd with hW_dvd | hW₀_dvd
    · exact hp₀_ndvd hp₀P hW_dvd
    · obtain ⟨q, hq_mem, hpq⟩ := hp₀P.prime.dvd_finsetProd_iff _ |>.mp hW₀_dvd
      have hqP : q.Prime := (hS_spec q hq_mem).1
      have heq : p₀ = q := (Nat.prime_dvd_prime_iff_eq hp₀P hqP).mp hpq
      exact (hS_spec q hq_mem).2.2.2 heq.symm
  have hsmall_dvd : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y → p ≠ p₀ → p ∣ W' := by
    intro p hpP hp_le hp_ne
    by_cases hpW : p ∣ W
    · exact dvd_mul_of_dvd_left hpW W₀
    · have hp_mem : p ∈ S := by
        rw [Finset.mem_filter, Nat.mem_primesLE]
        exact ⟨⟨Nat.le_floor hp_le, hpP⟩, hpW, hp_ne⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp_mem) W
  obtain ⟨n, hn_lo, hn_hi, hn_mod', hprimes⟩ :=
    hp₀ W' b' h hW'1 hW'sq hW'_le hp₀_ndvd_W' hsmall_dvd hh_mono hh_le hh_adm hb'_cop
  have hW_dvd_W' : W ∣ W' := dvd_mul_right W W₀
  have hn_mod : n % W = b % W := by
    calc n % W = (n % W') % W := (Nat.mod_mod_of_dvd n hW_dvd_W').symm
      _ = (b' % W') % W := by rw [hn_mod']
      _ = b' % W := Nat.mod_mod_of_dvd b' hW_dvd_W'
      _ = b % W := hb'_mod
  exact ⟨n, hn_lo, hn_hi, hn_mod, hprimes⟩

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1

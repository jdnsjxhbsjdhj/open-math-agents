import OMAReductions.R_mo_466230_R1_H2_R1
import Mathlib
-- Credit: @MonMothma1ABY
/-!
# A uniform lower bound for the four-form singular series

Ben's MathOverflow question 466230, formalized by @retiredrats.
This is the singular series step from @bigdegenenergy's reduction #367292.

The four-distinct-residue factor is a lower bound at every prime and is the
actual factor for all sufficiently large primes. We certify the product to
100 over the rationals, then group successive terms in pairs and absorb
each possible loss in the decrease of an explicit rational lower bound.
-/
open Finset
namespace FourSeries
noncomputable section

def base (p : ℕ) : ℝ :=
  if p.Prime ∧ 5 ≤ p then (1 - 4 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 4 else 1

theorem initial_product : (31 / 100 : ℝ) ≤ ∏ p ∈ range 100, base p := by
  have h : (31 / 100 : ℚ) ≤ ∏ p ∈ range 100,
      if p.Prime ∧ 5 ≤ p then (1 - 4 / (p : ℚ)) / (1 - 1 / (p : ℚ)) ^ 4 else 1 := by
    decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_prod, apply_ite Rat.cast, Rat.cast_div, Rat.cast_sub,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, base] using hc

end
end FourSeries
namespace FourSeries

open Filter Finset

noncomputable def factor (m : ℕ) (p : Nat.Primes) : ℝ :=
  if 5 ≤ (p : ℕ) then
    (1 - (({0, (p : ℕ) - 2, m % (p : ℕ), (m + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
      (1 - 1 / (p : ℝ)) ^ 4
  else 1

theorem conv (m : ℕ) (hm : m % 6 = 4)
    (bound : ∀ p : ℕ, 100 ≤ p →
      ‖(1 - 4 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 4 - 1‖ ≤ 7 / (p : ℝ) ^ 2) :
    Multipliable (factor m) := by
  have major : Summable (fun p : Nat.Primes => 7 / (p : ℝ)^2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).subtype Nat.Prime
    simpa only [Function.comp_apply, mul_one_div] using! h.mul_left 7
  have tend : Tendsto (fun p : Nat.Primes => (p : ℕ)) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Nat.Primes.coe_nat_injective.tendsto_cofinite
  have series : Summable (fun p : Nat.Primes => factor m p - 1) := by
    refine Summable.of_norm_bounded_eventually major ?_
    filter_upwards [tend.eventually (eventually_ge_atTop (m + 100))] with p hp
    change m + 100 ≤ (p : ℕ) at hp
    have card : ({0, (p : ℕ) - 2, m, m + 2} : Finset ℕ).card = 4 := by
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp), card_singleton]
    unfold factor
    rw [if_pos (by omega : 5 ≤ (p : ℕ)), Nat.mod_eq_of_lt (by omega : m < (p : ℕ)),
      Nat.mod_eq_of_lt (by omega : m + 2 < (p : ℕ)), card]
    simpa only [Nat.cast_ofNat] using bound p (by omega)
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable series

end FourSeries
namespace FourSeries

private theorem err (p : ℕ) (hp : 100 ≤ p) :
    ‖(1 - 4 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 4 - 1‖ ≤ 7 / (p : ℝ) ^ 2 := by
  have hx : (100 : ℝ) ≤ p := by exact_mod_cast hp
  generalize (p : ℝ) = x at hx ⊢
  have h1 : 0 < x := by linarith
  have h2 : 0 < x - 1 := by linarith
  have h3 : 0 < 1 - 1 / x := by
    have := (div_lt_one h1).mpr (show 1 < x by linarith)
    linarith
  have e : (1 - 4 / x) / (1 - 1 / x) ^ 4 - 1 =
      -((6 * x ^ 2 - 4 * x + 1) / (x - 1) ^ 4) := by
    field_simp
    ring
  have h4 : 0 ≤ 6 * x ^ 2 - 4 * x + 1 := by nlinarith
  rw [e, norm_neg, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have t1 : 0 ≤ x ^ 3 * (x - 24) := mul_nonneg (by positivity) (by linarith)
  have t2 : 0 ≤ x * (41 * x - 28) := mul_nonneg h1.le (by linarith)
  linarith only [t1, t2]

end FourSeries

namespace FourSeries

private lemma nonneg (p : ℕ) : 0 ≤ base p := by
  unfold base
  split_ifs with h
  · have hx : (5 : ℝ) ≤ p := by exact_mod_cast h.2
    have hp : 0 < (p : ℝ) := by linarith
    have he : 4 / (p : ℝ) ≤ 1 := (div_le_one hp).mpr (by linarith)
    exact div_nonneg (by linarith) (by positivity)
  · exact zero_le_one

private theorem minorant (p : ℕ) (hp : 100 ≤ p) :
    1 - 7 / (p : ℝ) ^ 2 ≤ base p := by
  unfold base
  split_ifs with h
  · have hh := err p hp
    rw [Real.norm_eq_abs] at hh
    linarith only [(abs_le.mp hh).1]
  · exact sub_le_self _ (by positivity)

/-- In a block of two successive integers only the odd endpoint can cost
anything. The drop in the proposed lower bound absorbs this loss. -/
private lemma step (x : ℝ) (hx : 99 ≤ x) :
    297 + 1200 / (x + 2) ≤ (297 + 1200 / x) * (1 - 7 / (x + 2) ^ 2) := by
  have hx' : 0 < x := by linarith
  field_simp
  linarith

private theorem even_bound (k : ℕ) (hk : 50 ≤ k) :
    297 + 1200 / (2 * (k : ℝ) - 1) ≤ 1000 * ∏ p ∈ range (2 * k), base p := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
    linarith only [FourSeries.initial_product]
  | succ k hk ih =>
    have hx : 99 ≤ 2 * (k : ℝ) - 1 := by
      have h : (50 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have he : base (2 * k) = 1 := by
      have hn : ¬ (2 * k).Prime := by
        intro h
        rcases h.eq_two_or_odd with h' | h' <;> omega
      simp [base, hn]
    have ht : (2 : ℝ) * k - 1 + 2 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    have ht' : (2 : ℝ) * (↑(k + 1 : ℕ)) - 1 = 2 * k - 1 + 2 := by push_cast; ring
    rw [Nat.mul_succ, prod_range_succ, prod_range_succ, he, mul_one, ← mul_assoc, ht']
    refine (step _ hx).trans ?_
    rw [ht]
    have ht0 : 0 < 2 * (k : ℝ) - 1 := by linarith
    exact (mul_le_mul_of_nonneg_left (minorant (2 * k + 1) (by omega))
      (show 0 ≤ 297 + 1200 / (2 * (k : ℝ) - 1) by positivity)).trans
        (mul_le_mul_of_nonneg_right ih (nonneg _))

end FourSeries

open Filter

namespace FourSeries

private lemma dominates (m : ℕ) (p : Nat.Primes) : base p ≤ factor m p := by
  have hc : ({0, (p : ℕ) - 2, m % (p : ℕ), (m + 2) % (p : ℕ)} : Finset ℕ).card ≤ 4 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))))
  unfold factor base
  by_cases hp : 5 ≤ (p : ℕ)
  · rw [if_pos (And.intro p.property hp), if_pos hp]
    have hc' : (({0, (p : ℕ) - 2, m % (p : ℕ), (m + 2) % (p : ℕ)} : Finset ℕ).card : ℝ)
        ≤ 4 := by exact_mod_cast hc
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right hc' (by positivity)) _) (by positivity)
  · simp [hp]

theorem lower (m : ℕ) (hm : m % 6 = 4) :
    Multipliable (factor m) ∧ (4 : ℝ) ≤ (27 / 2 : ℝ) * ∏' p, factor m p := by
  have h := conv m hm err
  refine ⟨h, ?_⟩
  let g : ℕ → ℝ := fun n => if hp : n.Prime then factor m ⟨n, hp⟩ else 1
  have hg (n : ℕ) : base n ≤ g n := by
    by_cases hp : n.Prime
    · simpa only [g, dif_pos hp] using dominates m ⟨n, hp⟩
    · simp [g, hp, base]
  have hs : Function.mulSupport g ⊆ {p : ℕ | p.Prime} := by
    intro p hne
    by_contra hn
    change ¬ p.Prime at hn
    exact hne (by simp [g, hn])
  have hh : HasProd g (∏' p, factor m p) := by
    apply (hasProd_subtype_iff_of_mulSupport_subset hs).mp
    have he : (g ∘ (↑) : {p : ℕ // p.Prime} → ℝ) = factor m := by
      funext p
      simp [g, p.property]
    exact (congrArg (fun f : Nat.Primes → ℝ => HasProd f (∏' p, factor m p)) he).mpr h.hasProd
  have hlim := hh.tendsto_prod_nat.comp (show Tendsto (fun k : ℕ => 2 * k) atTop atTop from
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k; omega) tendsto_id)
  have low : (297 / 1000 : ℝ) ≤ ∏' p, factor m p := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 50] with k hk
    change (297 / 1000 : ℝ) ≤ ∏ p ∈ range (2 * k), g p
    refine le_trans ?_ (prod_le_prod (fun p _ => nonneg p) (fun p _ => hg p))
    have hpos : 0 < 2 * (k : ℝ) - 1 := by
      have hk' : (50 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    linarith only [even_bound k hk, show (0 : ℝ) ≤ 1200 / (2 * (k : ℝ) - 1) by positivity]
  linarith only [low]

end FourSeries

theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1.H2 := FourSeries.lower


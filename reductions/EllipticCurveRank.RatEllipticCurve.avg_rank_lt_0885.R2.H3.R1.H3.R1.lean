import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1
import Mathlib

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H3

The target bounds the nontrivial 5-quotient sum over the positive-discriminant generic locus
(A, B nonzero, 4*A^3 + 27*B^2 < 0). This file splits that locus by rational 5-torsion:
1. H1: the curves with no rational point of order 5. On them E(Q)[5] = 0, so the
   5-quotient is 5^rank and injects into the 5-Selmer group. This is the setting of the
   Bhargava-Shankar geometry-of-numbers count (Theorem 1 of BS2013, real component with
   positive discriminant, local conditions at the primes below Y relaxed).
2. H2: the curves with a rational point of order 5. They lie in the thin family of the
   Tate normal form E(b, b) parametrised by X_1(5) (genus 0, about H^(1/6) curves of height
   at most H), and their total nontrivial 5-quotient contribution is o(H^(5/6)).

Unconditionally proved inside this file:
- heightLE_finite: heightLE H is finite.
- primes_prod_pos: the finite Euler product over primes below Y of (1 - p^(-10)) is positive.
- split_sum: exact disjoint split of a finsum over a stratum of heightLE H by any predicate.
- main: H1 with eps/2 plus H2 with (eps/2) * V * P give the (1 + eps) * V * P bound.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators Topology

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases Nat.eq_zero_or_pos E.A.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos E.B.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

private lemma primes_prod_pos (Y : ℕ) :
    0 < ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  refine Finset.prod_pos fun p hp => ?_
  have h2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow hp).two_le
  have h2' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast h2
  have h1 : (1 : ℝ) < (p : ℝ) ^ (10 : ℕ) := one_lt_pow₀ h2' (by norm_num)
  have hinv : ((p : ℝ) ^ (10 : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

private lemma split_sum (H : ℕ) (P Q : RatEllipticCurve → Prop) (f : RatEllipticCurve → ℝ) :
    (∑ᶠ E : {E ∈ heightLE H | P E}, f E.1) =
      (∑ᶠ E : {E ∈ heightLE H | P E ∧ ¬ Q E}, f E.1) +
      (∑ᶠ E : {E ∈ heightLE H | P E ∧ Q E}, f E.1) := by
  have hfin := heightLE_finite H
  rw [finsum_set_coe_eq_finsum_mem (f := f) {E ∈ heightLE H | P E},
    finsum_set_coe_eq_finsum_mem (f := f) {E ∈ heightLE H | P E ∧ ¬ Q E},
    finsum_set_coe_eq_finsum_mem (f := f) {E ∈ heightLE H | P E ∧ Q E}]
  have hU : {E ∈ heightLE H | P E} =
      {E ∈ heightLE H | P E ∧ ¬ Q E} ∪ {E ∈ heightLE H | P E ∧ Q E} := by
    ext E
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [hU]
  apply finsum_mem_union
  · rw [Set.disjoint_left]
    rintro E ⟨_, _, h1⟩ ⟨_, _, h2⟩
    exact h1 h2
  · exact hfin.subset fun E hE => hE.1
  · exact hfin.subset fun E hE => hE.1

/-- Curves of the positive-discriminant generic locus with no rational point of order 5:
for every fixed finite prime cutoff Y, the total nontrivial 5-quotient sum is at most
(1 + eps) * V_inf * prod_{p < Y} (1 - p^(-10)) * H^(5/6). -/
def H1 : Prop :=
  ∀ Y : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : {E ∈ heightLE H | (E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) ∧
        ¬ ∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℤ) • P = 0},
      ((Nat.card (E.1.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) - 1 : ℕ) : ℝ)) ≤
      (1 + ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) *
        ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) *
        (H : ℝ) ^ (5 / 6 : ℝ)

/-- Curves of the positive-discriminant generic locus with a rational point of order 5
(the thin X_1(5) family): their total nontrivial 5-quotient sum is o(H^(5/6)). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : {E ∈ heightLE H | (E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) ∧
        ∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℤ) • P = 0},
      ((Nat.card (E.1.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) - 1 : ℕ) : ℝ)) ≤
      ε * (H : ℝ) ^ (5 / 6 : ℝ)

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1.H3 := by
  intro h1 h2 Y ε hε
  have hcpos : 0 < (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) *
      ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) :=
    mul_pos (by positivity) (primes_prod_pos Y)
  filter_upwards [h1 Y (ε / 2) (by linarith), h2 (ε / 2 * ((2 : ℝ) ^ (4 / 3 : ℝ) *
      (3 : ℝ) ^ (-3 / 2 : ℝ) * ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)))
      (by positivity)] with H hA hB
  have hs := split_sum H (fun E => E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0)
    (fun E => ∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℤ) • P = 0) (fun E =>
      ((Nat.card (E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) - 1 : ℕ) : ℝ))
  beta_reduce at hs
  refine le_trans (le_of_eq hs) ?_
  have hR : 0 ≤ (H : ℝ) ^ (5 / 6 : ℝ) := by positivity
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1

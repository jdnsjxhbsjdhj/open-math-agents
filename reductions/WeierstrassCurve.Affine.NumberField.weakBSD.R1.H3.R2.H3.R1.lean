import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.H3

/-!
# Elimination of the divisible two-torsion summand `V` from the analytic-rank formula over number fields

The target step `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2.H3` asks that for every
elliptic curve `E` over a number field `K`, there exists a meromorphic continuation `L` of the
Hasse–Weil L-function whose order at `s = 1` equals
`Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)`, where `V` is the group of `2`-torsion classes
of `Ш(E/K)` divisible by every power of `2`.

Inside this reduction we prove unconditionally for every `AddCommGroup A`:
1. **Collapse of `V` under bounded 2-primary exponent** (`divisible_two_torsion_eq_zero_of_bounded_exp`):
   if `∃ N, ∀ x : A, (∃ n, (2^n : ℕ) • x = 0) → (2^N : ℕ) • x = 0`, then any `x : A` with
   `2 • x = 0` and `∀ j, ∃ y, (2^j : ℕ) • y = x` satisfies `x = 0` (taking `y` with `2^N • y = x`
   gives `2^(N+1) • y = 2 • x = 0`, whence `x = 2^N • y = 0`).
2. **Exact vanishing of `Nat.log 2 (Nat.card V)`** (`log_card_divisible_two_torsion_eq_zero`):
   `V` is `Unique` with sole element `0`, so `Nat.card V = 1` and `Nat.log 2 (Nat.card V) = 0`.

This decouples the two classical conjectures cleanly:
- `H1`: Absence of a `ℚ₂/ℤ₂` summand in `Ш(E/K)` (uniform 2-power exponent bound on `Ш(E/K)[2^∞]`).
- `H2`: Pure weak Birch and Swinnerton-Dyer rank conjecture over number fields
  (`ord_{s=1} L(E/K, s) = rank E(K)`), completely free of `V`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2_H3_R1

open WeierstrassCurve WeierstrassCurve.Affine NumberField

/-- Uniform 2-power exponent bound on `Ш(E/K)[2^∞]` (absence of nontrivial 2-divisible classes). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ N : ℕ, ∀ x : E.tateShafarevich,
      (∃ n : ℕ, (2 ^ n : ℕ) • x = 0) → (2 ^ N : ℕ) • x = 0

/-- Pure weak Birch and Swinnerton-Dyer rank formula over number fields: `L(E/K, s)` has a
meromorphic continuation with order `Module.finrank ℤ E.Point` at `s = 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = ((Module.finrank ℤ E.Point : ℕ) : WithTop ℤ)

section Proof

private lemma divisible_two_torsion_eq_zero_of_bounded_exp {A : Type*} [AddCommGroup A]
    {N : ℕ} (hN : ∀ x : A, (∃ n : ℕ, (2 ^ n : ℕ) • x = 0) → (2 ^ N : ℕ) • x = 0)
    {x : A} (hx2 : (2 : ℕ) • x = 0) (hdiv : ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x) :
    x = 0 := by
  obtain ⟨y, hy⟩ := hdiv N
  have hy_tor : (2 ^ (N + 1) : ℕ) • y = 0 := by
    rw [pow_succ, mul_nsmul, hy, hx2]
  have hy_N : (2 ^ N : ℕ) • y = 0 := hN y ⟨N + 1, hy_tor⟩
  rw [← hy, hy_N]

private lemma log_card_divisible_two_torsion_eq_zero {A : Type*} [AddCommGroup A]
    (hbd : ∃ N : ℕ, ∀ x : A, (∃ n : ℕ, (2 ^ n : ℕ) • x = 0) → (2 ^ N : ℕ) • x = 0) :
    Nat.log 2 (Nat.card {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}) = 0 := by
  obtain ⟨N, hN⟩ := hbd
  letI : Unique {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x} :=
    { default := ⟨0, smul_zero 2, fun j => ⟨0, smul_zero (2 ^ j)⟩⟩
      uniq := fun a => Subtype.ext (divisible_two_torsion_eq_zero_of_bounded_exp hN a.2.1 a.2.2) }
  simp

end Proof

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2.H3 := by
  intro h1 h2 K _ _ _ E _
  dsimp only
  obtain ⟨L, hL, hord⟩ := h2 K E
  have hlog0 := log_card_divisible_two_torsion_eq_zero (h1 K E)
  refine ⟨L, hL, ?_⟩
  rw [hlog0, add_zero]
  exact hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2_H3_R1

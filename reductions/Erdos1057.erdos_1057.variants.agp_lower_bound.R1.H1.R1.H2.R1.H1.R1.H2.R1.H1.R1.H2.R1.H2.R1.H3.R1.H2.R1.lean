import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @bigdegenenergy

/-!
Exact Dirichlet character orthogonality decomposition and conductor split of the
below-sqrt odd-progression universal Selberg discrepancy (`H2` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1`).

For every odd squarefree divisor `D ∈ (L^3, z]` and every integer `n ≥ 1`,
`D ∣ n ↔ (-((n - 1 : ℕ) : ZMod D)) = 1`. Applying Dirichlet character orthogonality
modulo `D` yields the exact real-part identity
`1_{D ∣ n} = (1 / φ(D)) * 1_{Coprime (n - 1) D} + (1 / φ(D)) * ∑_{χ ≠ 1} Re(χ(-(n - 1)))`.

Summing over `n ∈ (x/2, x]` with `n ≡ 1 [MOD (2 * a * q)]`, over `a ∈ A`,
`q ∈ Q` with `a * q ≤ x / L^6` and `Coprime D (a * q)`, and over `D ∈ Dlo`
weighted by `c D`, partitions the target exactly into three regimes:
* `H1`: Principal-character error term (`χ = 1`, elementary Mobius inversion on `Coprime (n - 1) D`).
* `H2`: Small-conductor non-principal characters (`1 < χ.conductor ≤ L ^ 40`, Siegel-Walfisz / BV scale).
* `H3`: Large-conductor non-principal characters (`L ^ 40 < χ.conductor`, Multiplicative Large Sieve scale).
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius

private lemma dvd_iff_neg_sub_one_eq_one_zmod {D n : ℕ} (hn : 1 ≤ n) :
    D ∣ n ↔ (-((n - 1 : ℕ) : ZMod D)) = 1 := by
  have hcast : ((n - 1 : ℕ) : ZMod D) + 1 = (n : ZMod D) := by
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc ((n - 1 : ℕ) : ZMod D) + 1 = ((n - 1 + 1 : ℕ) : ZMod D) := by push_cast; rfl
      _ = (n : ZMod D) := by rw [h1]
  rw [← ZMod.natCast_eq_zero_iff, ← hcast]
  constructor
  · intro h
    have hneg : -((n - 1 : ℕ) : ZMod D) = 1 := by
      calc -((n - 1 : ℕ) : ZMod D) = -((n - 1 : ℕ) : ZMod D) + (((n - 1 : ℕ) : ZMod D) + 1) := by
            rw [h, add_zero]
        _ = 1 := by ring
    exact hneg
  · intro h
    calc ((n - 1 : ℕ) : ZMod D) + 1 = ((n - 1 : ℕ) : ZMod D) + (-((n - 1 : ℕ) : ZMod D)) := by rw [h]
      _ = 0 := add_neg_cancel _

private lemma isUnit_neg_natCast_iff_coprime {D m : ℕ} [NeZero D] :
    IsUnit (-((m : ℕ) : ZMod D)) ↔ Nat.Coprime m D := by
  rw [IsUnit.neg_iff, ZMod.isUnit_iff_coprime]

private lemma ind_dvd_eq_principal_add_nonprinc {D n : ℕ} [NeZero D] (hn : 1 ≤ n) :
    (if D ∣ n then (1 : ℝ) else 0) =
      (if Nat.Coprime (n - 1) D then (1 : ℝ) else 0) / (Nat.totient D : ℝ) +
      (1 / (Nat.totient D : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1),
          (χ (-((n - 1 : ℕ) : ZMod D))).re := by
  have hDpos : 0 < D := NeZero.pos D
  have hphi_pos : (0 : ℝ) < (Nat.totient D : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hDpos
  have hphi_ne : (Nat.totient D : ℝ) ≠ 0 := hphi_pos.ne'
  set a : ZMod D := -((n - 1 : ℕ) : ZMod D)
  have horth : ∑ χ : DirichletCharacter ℂ D, χ a = if a = 1 then (Nat.totient D : ℂ) else 0 :=
    DirichletCharacter.sum_characters_eq ℂ a
  have hre : ∑ χ : DirichletCharacter ℂ D, (χ a).re =
      if a = 1 then (Nat.totient D : ℝ) else 0 := by
    have h1 := congrArg Complex.re horth
    rw [Complex.re_sum] at h1
    rw [h1]
    split_ifs <;> simp
  have hsplit : ∑ χ : DirichletCharacter ℂ D, (χ a).re =
      ((1 : DirichletCharacter ℂ D) a).re +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1), (χ a).re := by
    have h1 : (Finset.univ : Finset (DirichletCharacter ℂ D)) =
        insert 1 ((Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1)) := by
      ext χ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact eq_or_ne χ 1
    have hnot : (1 : DirichletCharacter ℂ D) ∉
        (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1) := by
      simp
    conv_lhs => rw [h1]
    rw [Finset.sum_insert hnot]
  have h1val : ((1 : DirichletCharacter ℂ D) a).re = if Nat.Coprime (n - 1) D then (1 : ℝ) else 0 := by
    by_cases hc : Nat.Coprime (n - 1) D
    · have hu : IsUnit a := isUnit_neg_natCast_iff_coprime.mpr hc
      rw [if_pos hc, MulChar.one_apply hu, Complex.one_re]
    · have hnu : ¬ IsUnit a := fun hu => hc (isUnit_neg_natCast_iff_coprime.mp hu)
      rw [if_neg hc, MulChar.map_nonunit _ hnu, Complex.zero_re]
  have hiff : D ∣ n ↔ a = 1 := dvd_iff_neg_sub_one_eq_one_zmod hn
  have hlhs : (if D ∣ n then (Nat.totient D : ℝ) else 0) =
      (if Nat.Coprime (n - 1) D then (1 : ℝ) else 0) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1), (χ a).re := by
    rw [← h1val, ← hsplit, hre]
    by_cases hd : D ∣ n
    · rw [if_pos hd, if_pos (hiff.mp hd)]
    · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h))]
  have hdiv := congrArg (fun t : ℝ => t / (Nat.totient D : ℝ)) hlhs
  rw [add_div] at hdiv
  have hleft : (if D ∣ n then (Nat.totient D : ℝ) else 0) / (Nat.totient D : ℝ) =
      if D ∣ n then (1 : ℝ) else 0 := by
    split_ifs
    · exact div_self hphi_ne
    · exact zero_div _
  rw [hleft] at hdiv
  rw [hdiv]
  ring

private lemma card_dvd_eq_principal_add_nonprinc {D x a q : ℕ} [NeZero D] :
    (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ) =
      (((Finset.Ioc (x / 2) x).filter
        (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ) +
      (1 / (Nat.totient D : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1),
          ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (χ (-((n - 1 : ℕ) : ZMod D))).re := by
  let Nset := (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))])
  have hfilt1 : (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n) =
      Nset.filter (fun n => D ∣ n) := by
    ext n; simp [Nset, and_assoc]
  have hfilt2 : (Finset.Ioc (x / 2) x).filter
      (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D) =
      Nset.filter (fun n => Nat.Coprime (n - 1) D) := by
    ext n; simp [Nset, and_assoc]
  have hc1 : (((Nset.filter (fun n => D ∣ n)).card : ℝ)) =
      ∑ n ∈ Nset, if D ∣ n then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc2 : (((Nset.filter (fun n => Nat.Coprime (n - 1) D)).card : ℝ)) =
      ∑ n ∈ Nset, if Nat.Coprime (n - 1) D then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hfilt1, hfilt2, hc1, hc2]
  have hpt : ∀ n ∈ Nset,
      (if D ∣ n then (1 : ℝ) else 0) =
      (if Nat.Coprime (n - 1) D then (1 : ℝ) else 0) / (Nat.totient D : ℝ) +
      (1 / (Nat.totient D : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1),
          (χ (-((n - 1 : ℕ) : ZMod D))).re := by
    intro n hn
    have hn_pos : 1 ≤ n := by
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      omega
    exact ind_dvd_eq_principal_add_nonprinc hn_pos
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_comm]

/-- Principal-character (`χ = 1`) discrepancy bound for the below-sqrt odd-progression Selberg sum. -/
def H1 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let L : ℕ := Nat.log 2 x
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    let Dlo : Finset ℕ := (Finset.Ioc (L ^ 3) z).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
    ∑ D ∈ Dlo, c D *
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        (if Nat.Coprime D (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
            - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
        else 0) ≤
    (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

/-- Small-conductor (`1 < χ.conductor ≤ L ^ 40`) non-principal character sum bound
(Siegel-Walfisz / Bombieri-Vinogradov scale). -/
def H2 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let L : ℕ := Nat.log 2 x
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    let Dlo : Finset ℕ := (Finset.Ioc (L ^ 3) z).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
    ∑ D ∈ Dlo,
      (if hD : D = 0 then 0 else
        letI : NeZero D := ⟨hD⟩
        (c D / (Nat.totient D : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
            (fun χ => χ ≠ 1 ∧ χ.conductor ≤ L ^ 40),
            ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
              (if Nat.Coprime D (a * q) then
                ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
                  (χ (-((n - 1 : ℕ) : ZMod D))).re
              else 0)) ≤
    (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

/-- Large-conductor (`L ^ 40 < χ.conductor`) non-principal character sum bound
(Multiplicative Large Sieve scale). -/
def H3 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let L : ℕ := Nat.log 2 x
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    let Dlo : Finset ℕ := (Finset.Ioc (L ^ 3) z).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
    ∑ D ∈ Dlo,
      (if hD : D = 0 then 0 else
        letI : NeZero D := ⟨hD⟩
        (c D / (Nat.totient D : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
            (fun χ => χ ≠ 1 ∧ L ^ 40 < χ.conductor),
            ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
              (if Nat.Coprime D (a * q) then
                ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
                  (χ (-((n - 1 : ℕ) : ZMod D))).re
              else 0)) ≤
    (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

theorem main :
    H1 → H2 → H3 →
      OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨U₁, hU₁⟩ := h1
  obtain ⟨U₂, hU₂⟩ := h2
  obtain ⟨U₃, hU₃⟩ := h3
  refine ⟨max (max U₁ U₂) U₃, fun u hu => ?_⟩
  have hu₁ : U₁ ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu)
  have hu₂ : U₂ ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu)
  have hu₃ : U₃ ≤ u := le_trans (le_max_right _ _) hu
  set x : ℕ := u ^ 13
  set z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
  set L : ℕ := Nat.log 2 x
  set S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
  set Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
  set G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
  set lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
    ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
  set c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
    if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
  set R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  set A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  set Dlo : Finset ℕ := (Finset.Ioc (L ^ 3) z).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
  have hdecomp :
      (∑ D ∈ Dlo, c D *
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          (if Nat.Coprime D (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
          else 0)) =
      (∑ D ∈ Dlo, c D *
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          (if Nat.Coprime D (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
              - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
          else 0)) +
      (∑ D ∈ Dlo,
        if hD : D = 0 then 0 else
          letI : NeZero D := ⟨hD⟩
          (c D / (Nat.totient D : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
              (fun χ => χ ≠ 1 ∧ χ.conductor ≤ L ^ 40),
              ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
                (if Nat.Coprime D (a * q) then
                  ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
                    (χ (-((n - 1 : ℕ) : ZMod D))).re
                else 0)) +
      (∑ D ∈ Dlo,
        if hD : D = 0 then 0 else
          letI : NeZero D := ⟨hD⟩
          (c D / (Nat.totient D : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
              (fun χ => χ ≠ 1 ∧ L ^ 40 < χ.conductor),
              ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
                (if Nat.Coprime D (a * q) then
                  ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
                    (χ (-((n - 1 : ℕ) : ZMod D))).re
                else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hDne : D ≠ 0 := by
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hD).1).1
      omega
    have : NeZero D := ⟨hDne⟩
    rw [dif_neg hDne, dif_neg hDne]
    let f : DirichletCharacter ℂ D → ℝ := fun χ =>
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        if Nat.Coprime D (a * q) then
          ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (χ (-((n - 1 : ℕ) : ZMod D))).re
        else 0
    have hcond_split :
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1), f χ =
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
          (fun χ => χ ≠ 1 ∧ χ.conductor ≤ L ^ 40), f χ) +
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
          (fun χ => χ ≠ 1 ∧ L ^ 40 < χ.conductor), f χ) := by
      have hunion :
          (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1) =
          (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1 ∧ χ.conductor ≤ L ^ 40) ∪
          (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1 ∧ L ^ 40 < χ.conductor) := by
        ext χ
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hne
          by_cases hle : χ.conductor ≤ L ^ 40
          · exact Or.inl ⟨hne, hle⟩
          · exact Or.inr ⟨hne, by omega⟩
        · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
      have hdisj : Disjoint
          ((Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1 ∧ χ.conductor ≤ L ^ 40))
          ((Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1 ∧ L ^ 40 < χ.conductor)) := by
        rw [Finset.disjoint_left]
        intro χ h1' h2'
        have a1 := (Finset.mem_filter.mp h1').2.2
        have a2 := (Finset.mem_filter.mp h2').2.2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hinner :
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          (if Nat.Coprime D (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
          else 0) =
        (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          (if Nat.Coprime D (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
              - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
          else 0)) +
        (1 / (Nat.totient D : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1), f χ := by
      have hswap :
          (1 / (Nat.totient D : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1), f χ =
          ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
            (if Nat.Coprime D (a * q) then
              (1 / (Nat.totient D : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter (fun χ => χ ≠ 1),
                  ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
                    (χ (-((n - 1 : ℕ) : ZMod D))).re
            else 0) := by
        dsimp only [f]
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hcop : Nat.Coprime D (a * q)
        · simp [hcop]
        · simp [hcop]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hcop : Nat.Coprime D (a * q)
      · rw [if_pos hcop, if_pos hcop, if_pos hcop, card_dvd_eq_principal_add_nonprinc (D := D)]
        ring
      · rw [if_neg hcop, if_neg hcop, if_neg hcop, add_zero]
    rw [hinner, hcond_split]
    dsimp only [f]
    ring
  have hb1 := hU₁ u hu₁
  have hb2 := hU₂ u hu₂
  have hb3 := hU₃ u hu₃
  change (∑ D ∈ Dlo, c D *
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        (if Nat.Coprime D (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
        else 0)) ≤
    (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)
  rw [hdecomp]
  linarith only [hb1, hb2, hb3]

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

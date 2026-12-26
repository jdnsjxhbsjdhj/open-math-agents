import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2`
(Standard Siegel-Walfisz theorem for primes in arithmetic progressions `pi(Y; d, r)`).

We reduce `pi(Y; d, r) - pi(Y) / phi(d)` to two canonical inputs:
1. `H1`: Siegel-Walfisz theorem in primitive-character Chebyshev `psi(Y, chi)` form.
2. `H2`: Elementary proper prime-power von Mangoldt bound `sum_{n <= N, not n.Prime} Lambda(n) <= 4 sqrt(N) log N`.

Inside `main`, we lift `H1` to imprimitive non-principal characters via `DirichletCharacter.primitiveCharacter`,
apply Dirichlet character orthogonality (`DirichletCharacter.sum_char_inv_mul_char_eq`), eliminate proper
prime powers via `H2` and primes dividing `d`, and apply discrete Abel summation from `theta` to `pi`.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-- Standard Siegel-Walfisz theorem in primitive-character von Mangoldt form. -/
def H1 : Prop :=
  ∀ A B : ℕ,
    ∀ᶠ Y : ℝ in atTop,
      ∀ (q : ℕ) (_ : NeZero q), 1 < q → (q : ℝ) ≤ Real.log Y ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
            Y / Real.log Y ^ A

/-- Elementary proper prime-power von Mangoldt sum bound. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

section Helpers

private lemma dirichletChar_norm_le_one {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (a : ZMod d) :
    ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (χ (u : ZMod d)) ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard_pos : 0 < Fintype.card (ZMod d)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : 1 < ‖χ (u : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ := one_lt_pow₀ hgt hcard_pos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    norm_num

private lemma sum_vonMangoldt_not_coprime_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n ≤
      (d : ℝ) * Real.log (N : ℝ) := by
  let S := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_eq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_filter_ne_zero]
    congr 1; ext n; simp only [S, Finset.mem_filter]; tauto
  rw [hS_eq]
  let T := d.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
  have hsub : S ⊆ T := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hncop, hΛ_ne⟩ := hn
    have hpp : IsPrimePow n := by
      by_contra h
      exact hΛ_ne (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg h])
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hpd : p ∣ d := by
      by_contra hnd
      apply hncop
      exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
    have hd0 : d ≠ 0 := by omega
    have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
    have hk_le : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    exact Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, rfl⟩⟩
  have hterm_le : ∀ p ∈ d.primeFactors,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n ≤
        Real.log (N : ℝ) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    calc ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n
        ≤ ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          exact (ArithmeticFunction.vonMangoldt_apply_pow hk0).trans (ArithmeticFunction.vonMangoldt_apply_prime hp_prime)
      _ = (Nat.log p N : ℝ) * Real.log (p : ℝ) := by simp
      _ = Real.log ((p : ℝ) ^ (Nat.log p N)) := (Real.log_pow (p : ℝ) (Nat.log p N)).symm
      _ ≤ Real.log (N : ℝ) := by
          apply Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) _)
          exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
  have hpf_card : (d.primeFactors.card : ℝ) ≤ (d : ℝ) := by
    have : d.primeFactors.card ≤ d := by
      have hsubd : d.primeFactors ⊆ Finset.Icc 1 d := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hne := (Nat.mem_primeFactors.mp hp).2.2
        exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mem_primeFactors hp)⟩
      calc d.primeFactors.card ≤ (Finset.Icc 1 d).card := Finset.card_le_card hsubd
        _ = d := by simp
    exact_mod_cast this
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ d.primeFactors, ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
          ArithmeticFunction.vonMangoldt n :=
        sum_biUnion_le_nonneg d.primeFactors
          (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
          ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ d.primeFactors, Real.log (N : ℝ) := Finset.sum_le_sum hterm_le
    _ = (d.primeFactors.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hpf_card hlogN_nn

private lemma imprimitive_psi_diff_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) [NeZero d]
    (χ : DirichletCharacter ℂ d) :
    ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (∑ n ∈ Finset.Icc 1 N, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖ ≤
      (d : ℝ) * Real.log (N : ℝ) := by
  have : NeZero χ.conductor := ⟨by
    intro h0
    have hdvd := χ.conductor_dvd_level
    rw [h0, zero_dvd_iff] at hdvd
    omega⟩
  rw [← Finset.sum_sub_distrib]
  have hdiff_zero : ∀ n ∈ Finset.Icc 1 N, Nat.Coprime n d →
      χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
        χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ) = 0 := by
    intro n _ hcop
    have hchange : χ (n : ZMod d) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
      have hcopZ : IsCoprime (n : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ.primitiveCharacter)
        χ.conductor_dvd_level hcopZ
      rw [χ.changeLevel_primitiveCharacter] at h
      simpa only [Int.cast_natCast] using h
    rw [hchange, sub_self]
  calc ‖∑ n ∈ Finset.Icc 1 N, (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d),
          ‖χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        by_cases hcop : Nat.Coprime n d
        · rw [if_neg (not_not.mpr hcop), hdiff_zero n hn hcop, norm_zero]
        · rw [if_pos hcop]
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hncop : ¬ Nat.Coprime n d := (Finset.mem_filter.mp hn).2
        have hnu : ¬ IsUnit (n : ZMod d) := fun hu => hncop ((ZMod.isUnit_iff_coprime n d).mp hu)
        rw [MulChar.map_nonunit χ hnu, zero_mul, zero_sub, norm_neg, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 := dirichletChar_norm_le_one χ.primitiveCharacter (n : ZMod χ.conductor)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    _ ≤ (d : ℝ) * Real.log (N : ℝ) := sum_vonMangoldt_not_coprime_le N d hN hd

private lemma psi_ap_orthogonality_le {d r N : ℕ} (hd : 1 ≤ d) [NeZero d] (hrd : Nat.Coprime r d)
    {E : ℝ} (hE : 0 ≤ E)
    (hχ_bound : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ E) :
    |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n)| ≤ E := by
  have hur : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hrd
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < d)).ne'
  have hpoint : ∀ n : ℕ,
      ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
        (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ((1 : ℂ) / (Nat.totient d : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
    intro n
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hur (n : ZMod d)
    have hsplit : ∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d)⁻¹ * χ (n : ZMod d) =
        (1 : DirichletCharacter ℂ d) (r : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (n : ZMod d) +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * χ (n : ZMod d) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm
    have h1r : (1 : DirichletCharacter ℂ d) (r : ZMod d)⁻¹ = 1 :=
      MulChar.one_apply ⟨⟨(r : ZMod d)⁻¹, (r : ZMod d),
        by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hur, ZMod.mul_inv_of_unit _ hur⟩, rfl⟩
    have h1n : (1 : DirichletCharacter ℂ d) (n : ZMod d) = if Nat.Coprime n d then 1 else 0 := by
      by_cases hcop : Nat.Coprime n d
      · rw [if_pos hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hcop)]
      · rw [if_neg hcop, MulChar.map_nonunit 1 (fun hu => hcop ((ZMod.isUnit_iff_coprime n d).mp hu))]
    have hmod_iff : (r : ZMod d) = (n : ZMod d) ↔ n ≡ r [MOD d] := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    rw [hsplit, h1r, one_mul, h1n] at horth
    have hsum_er : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        χ (r : ZMod d)⁻¹ * χ (n : ZMod d) =
        (if n ≡ r [MOD d] then (Nat.totient d : ℂ) else 0) - (if Nat.Coprime n d then 1 else 0) := by
      have : (if (r : ZMod d) = (n : ZMod d) then (Nat.totient d : ℂ) else 0) =
          (if n ≡ r [MOD d] then (Nat.totient d : ℂ) else 0) := by
        simp only [hmod_iff]
      rw [this] at horth
      linear_combination horth
    have hfactor : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) =
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * χ (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun χ _ => by ring)
    rw [hfactor, hsum_er]
    split_ifs <;> field_simp <;> ring
  have hcast_eq :
      (((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) =
      ((1 : ℂ) / (Nat.totient d : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    have hlhs :
        (((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N,
          ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
            (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      split_ifs <;> simp <;> ring
    rw [hlhs]
    calc ∑ n ∈ Finset.Icc 1 N,
          ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
            (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ)
        = ∑ n ∈ Finset.Icc 1 N, ((1 : ℂ) / (Nat.totient d : ℂ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
              χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
          Finset.sum_congr rfl (fun n _ => hpoint n)
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ n ∈ Finset.Icc 1 N, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
          rw [← Finset.mul_sum]
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            ∑ n ∈ Finset.Icc 1 N, χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
          rw [Finset.sum_comm]
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl (fun χ _ => (Finset.mul_sum _ _ _).symm)
  have hnorm_eq :
      |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n)| =
      ‖(((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [hnorm_eq, hcast_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hcard_le : (((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card : ℝ) ≤ (Nat.totient d : ℝ) := by
    have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card ≤
        Fintype.card (DirichletCharacter ℂ d) := Finset.card_erase_le
    have h2 : Fintype.card (DirichletCharacter ℂ d) = Nat.totient d := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    exact_mod_cast h1.trans_eq h2
  calc (1 / (Nat.totient d : ℝ)) *
        ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
      ≤ (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (Nat.totient d : ℝ)) *
        ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum (fun χ hχ => ?_)
        rw [norm_mul]
        have h1 := dirichletChar_norm_le_one χ (r : ZMod d)⁻¹
        have h2 := hχ_bound χ (Finset.ne_of_mem_erase hχ)
        exact le_trans (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) (by linarith)
    _ = (1 / (Nat.totient d : ℝ)) * ((((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card : ℝ) * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (Nat.totient d : ℝ)) * ((Nat.totient d : ℝ) * E) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hE) (by positivity)
    _ = E := by field_simp

private lemma abel_theta_to_pi {K₀ M d r : ℕ} {C : ℝ}
    (hd1 : 1 ≤ d) (hK₀ : 3 ≤ K₀) (hK₀M : K₀ ≤ M) (hC : 0 ≤ C)
    (hDθ : ∀ k ∈ Finset.Icc K₀ M,
      |(∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ))| ≤ C * (k : ℝ)) :
    |(((Finset.Icc 1 M).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card : ℝ) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ)| ≤
      (K₀ : ℝ) + 4 * C * (M : ℝ) / Real.log (K₀ : ℝ) := by
  let Dθ (k : ℕ) : ℝ :=
    (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)) -
    ((1 : ℝ) / (Nat.totient d : ℝ)) * (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ))
  let Dπ (k : ℕ) : ℝ :=
    (((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card : ℝ) -
    ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ)
  let g (k : ℕ) : ℝ := 1 / Real.log (k : ℝ)
  have hlogK₀_gt1 : 1 < Real.log (K₀ : ℝ) := by
    have h3 : (3 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    have hlog3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) h3)
  have hlogK₀_pos : 0 < Real.log (K₀ : ℝ) := by linarith
  have hDπ_step : ∀ k : ℕ, 3 ≤ k → Dπ k - Dπ (k - 1) = (Dθ k - Dθ (k - 1)) * g k := by
    intro k hk
    have hlogk_pos : 0 < Real.log (k : ℝ) := by
      have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlog3 : 1 < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      linarith [Real.log_le_log (by norm_num) h3]
    have hsplit_sum : ∀ (Q : ℕ → Prop) [DecidablePred Q] (w : ℕ → ℝ),
        (∑ p ∈ (Finset.Icc 1 k).filter Q, w p) - (∑ p ∈ (Finset.Icc 1 (k - 1)).filter Q, w p) =
          if Q k then w k else 0 := by
      intro Q _ w
      have hIcc : (Finset.Icc 1 k).filter Q =
          (if Q k then {k} else ∅) ∪ (Finset.Icc 1 (k - 1)).filter Q := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        split_ifs with hQk
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, hQp⟩
            by_cases hpk : p = k
            · exact Or.inl hpk
            · exact Or.inr ⟨⟨h1, by omega⟩, hQp⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hQp⟩)
            · exact ⟨⟨by omega, le_rfl⟩, hQk⟩
            · exact ⟨⟨h1, by omega⟩, hQp⟩
        · simp only [Finset.notMem_empty, false_or]
          constructor
          · rintro ⟨⟨h1, h2⟩, hQp⟩
            have hne : p ≠ k := fun h => hQk (h ▸ hQp)
            exact ⟨⟨h1, by omega⟩, hQp⟩
          · rintro ⟨⟨h1, h2⟩, hQp⟩
            exact ⟨⟨h1, by omega⟩, hQp⟩
      rw [hIcc]
      split_ifs with hQk
      · rw [Finset.sum_union]
        · simp
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_singleton] at hp1
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp2
          omega
      · simp
    have h1 := hsplit_sum (fun p => p.Prime ∧ p ≡ r [MOD d]) (fun _ => (1 : ℝ))
    have h2 := hsplit_sum Nat.Prime (fun _ => (1 : ℝ))
    have h3 := hsplit_sum (fun p => p.Prime ∧ p ≡ r [MOD d]) (fun p => Real.log (p : ℝ))
    have h4 := hsplit_sum Nat.Prime (fun p => Real.log (p : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
    have hDπ_eq : Dπ k - Dπ (k - 1) =
        (if k.Prime ∧ k ≡ r [MOD d] then (1 : ℝ) else 0) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) * (if k.Prime then (1 : ℝ) else 0) := by
      dsimp only [Dπ]
      linear_combination h1 - ((1 : ℝ) / (Nat.totient d : ℝ)) * h2
    have hDθ_eq : Dθ k - Dθ (k - 1) =
        (if k.Prime ∧ k ≡ r [MOD d] then Real.log (k : ℝ) else 0) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) * (if k.Prime then Real.log (k : ℝ) else 0) := by
      dsimp only [Dθ]
      linear_combination h3 - ((1 : ℝ) / (Nat.totient d : ℝ)) * h4
    rw [hDπ_eq, hDθ_eq]
    dsimp only [g]
    split_ifs <;> field_simp <;> ring
  have habel : ∀ N : ℕ, K₀ ≤ N →
      Dπ N - Dπ K₀ =
        Dθ N * g N - Dθ K₀ * g K₀ + ∑ k ∈ Finset.Ico K₀ N, Dθ k * (g k - g (k + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp
    | succ m hm ih =>
      have hstep := hDπ_step (m + 1) (by omega)
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hstep
      have hIco : Finset.Ico K₀ (m + 1) = insert m (Finset.Ico K₀ m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      linarith
  have hDπ_K₀ : |Dπ K₀| ≤ (K₀ : ℝ) := by
    have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    have hinv_le1 : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_ge1 (by positivity)
    have h1 : (((Finset.Icc 1 K₀).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card : ℝ) ≤ (K₀ : ℝ) := by
      have : ((Finset.Icc 1 K₀).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card ≤ K₀ :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have h2 : ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 K₀).filter Nat.Prime).card : ℝ) ≤ (K₀ : ℝ) := by
      have hcard : (((Finset.Icc 1 K₀).filter Nat.Prime).card : ℝ) ≤ (K₀ : ℝ) := by
        have : ((Finset.Icc 1 K₀).filter Nat.Prime).card ≤ K₀ :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      exact le_trans (mul_le_mul hinv_le1 hcard (Nat.cast_nonneg _) (by positivity)) (by linarith)
    dsimp only [Dπ]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 K₀).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card,
      mul_nonneg (show (0 : ℝ) ≤ 1 / (Nat.totient d : ℝ) by positivity)
        (Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 K₀).filter Nat.Prime).card)]
  have hg_mono : ∀ k : ℕ, K₀ ≤ k → 0 ≤ g k - g (k + 1) ∧ (k : ℝ) * (g k - g (k + 1)) ≤ 1 / Real.log (K₀ : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hlogk_ge : Real.log (K₀ : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < K₀)) (by exact_mod_cast hk)
    have hlogk_gt1 : 1 < Real.log (k : ℝ) := lt_of_lt_of_le hlogK₀_gt1 hlogk_ge
    have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogk_pos hlogk_le
    have hdiff_nn : 0 ≤ g k - g (k + 1) := by
      dsimp [g]
      linarith [one_div_le_one_div_of_le hlogk_pos hlogk_le]
    refine ⟨hdiff_nn, ?_⟩
    have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have hcast : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [this]; field_simp; ring
      linarith
    have heq : (k : ℝ) * (g k - g (k + 1)) =
        ((k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) /
          (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
      dsimp [g]; field_simp
    rw [heq]
    have hnum_le1 : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hk_pos.le
      have hsimp : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      linarith
    have hden_ge : Real.log (K₀ : ℝ) ≤ Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
      have : 1 ≤ Real.log ((k + 1 : ℕ) : ℝ) := by linarith
      nlinarith
    calc ((k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) /
          (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
        ≤ 1 / (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le1 (by positivity)
      _ ≤ 1 / Real.log (K₀ : ℝ) := one_div_le_one_div_of_le hlogK₀_pos hden_ge
  have hbd_M : |Dθ M * g M| ≤ C * (M : ℝ) / Real.log (K₀ : ℝ) := by
    have hM := hDθ M (Finset.mem_Icc.mpr ⟨hK₀M, le_rfl⟩)
    have hlogM_ge : Real.log (K₀ : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < K₀)) (by exact_mod_cast hK₀M)
    have hgM_nn : 0 ≤ g M := by dsimp [g]; positivity
    rw [abs_mul, abs_of_nonneg hgM_nn]
    calc |Dθ M| * g M ≤ (C * (M : ℝ)) * (1 / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hM hgM_nn
      _ ≤ (C * (M : ℝ)) * (1 / Real.log (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hlogK₀_pos hlogM_ge) (by positivity)
      _ = C * (M : ℝ) / Real.log (K₀ : ℝ) := by ring
  have hbd_K₀ : |Dθ K₀ * g K₀| ≤ C * (M : ℝ) / Real.log (K₀ : ℝ) := by
    have hK := hDθ K₀ (Finset.mem_Icc.mpr ⟨le_rfl, hK₀M⟩)
    have hgK_nn : 0 ≤ g K₀ := by dsimp [g]; positivity
    rw [abs_mul, abs_of_nonneg hgK_nn]
    calc |Dθ K₀| * g K₀ ≤ (C * (K₀ : ℝ)) * (1 / Real.log (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hK hgK_nn
      _ ≤ (C * (M : ℝ)) * (1 / Real.log (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hK₀M) hC) hgK_nn
      _ = C * (M : ℝ) / Real.log (K₀ : ℝ) := by ring
  have hbd_sum : |∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1))| ≤ C * (M : ℝ) / Real.log (K₀ : ℝ) := by
    calc |∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1))|
        ≤ ∑ k ∈ Finset.Ico K₀ M, |Dθ k * (g k - g (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico K₀ M, (C / Real.log (K₀ : ℝ)) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkI := Finset.mem_Ico.mp hk
          have hgm := hg_mono k hkI.1
          rw [abs_mul, abs_of_nonneg hgm.1]
          have hDk := hDθ k (Finset.mem_Icc.mpr ⟨hkI.1, by omega⟩)
          calc |Dθ k| * (g k - g (k + 1))
              ≤ (C * (k : ℝ)) * (g k - g (k + 1)) := mul_le_mul_of_nonneg_right hDk hgm.1
            _ = C * ((k : ℝ) * (g k - g (k + 1))) := by ring
            _ ≤ C * (1 / Real.log (K₀ : ℝ)) := mul_le_mul_of_nonneg_left hgm.2 hC
            _ = C / Real.log (K₀ : ℝ) := by ring
      _ = (((Finset.Ico K₀ M).card : ℕ) : ℝ) * (C / Real.log (K₀ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (C / Real.log (K₀ : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.Ico K₀ M).card ≤ M := by simp only [Nat.card_Ico]; omega
          exact_mod_cast this
      _ = C * (M : ℝ) / Real.log (K₀ : ℝ) := by ring
  have hM_eq : Dπ M = Dπ K₀ + (Dθ M * g M - Dθ K₀ * g K₀ + ∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1))) := by
    linarith [habel M hK₀M]
  change |Dπ M| ≤ (K₀ : ℝ) + 4 * C * (M : ℝ) / Real.log (K₀ : ℝ)
  rw [hM_eq]
  have htri1 := abs_add_le (Dπ K₀) (Dθ M * g M - Dθ K₀ * g K₀ + ∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1)))
  have htri2 := abs_add_le (Dθ M * g M - Dθ K₀ * g K₀) (∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1)))
  have htri3 := abs_sub (Dθ M * g M) (Dθ K₀ * g K₀)
  have hCnn : 0 ≤ C * (M : ℝ) / Real.log (K₀ : ℝ) := by positivity
  have h4eq : 4 * C * (M : ℝ) / Real.log (K₀ : ℝ) = 4 * (C * (M : ℝ) / Real.log (K₀ : ℝ)) := by ring
  linarith

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 A B
  set A₁ : ℕ := A + 4
  set B₁ : ℕ := B + 1
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp (h1 A₁ B₁)
  have hev_half : ∀ᶠ Y : ℝ in atTop,
      Y ^ ((1 : ℝ) / 2) ≤ Y / Real.log Y ^ (A + 2) := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (2 * (A + 2 : ℝ)) by positivity)
    have hbound := hlo.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with Y hY hY1
    have hlog_pos : 0 < Real.log Y := Real.log_pos hY1
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hY
    have hpow : Real.log Y ^ (A + 2) ≤ Y ^ ((1 : ℝ) / 2) := by
      calc Real.log Y ^ (A + 2) ≤ (Y ^ ((1 : ℝ) / (2 * (A + 2 : ℝ)))) ^ (A + 2) :=
            pow_le_pow_left₀ hlog_pos.le hY (A + 2)
        _ = Y ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Y)]
            congr 1
            have hA2 : ((A + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp
    rw [le_div_iff₀ (pow_pos hlog_pos _)]
    calc Y ^ ((1 : ℝ) / 2) * Real.log Y ^ (A + 2)
        ≤ Y ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by linarith) _)
      _ = Y := by rw [← Real.rpow_add (by linarith : 0 < Y)]; norm_num
  have hev_sqrt_small : ∀ᶠ Y : ℝ in atTop,
      ∀ N : ℕ, Y ^ ((1 : ℝ) / 2) - 1 ≤ (N : ℝ) →
        16 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ A₁ ∧
        2 * Real.log (N : ℝ) ^ B₁ * Real.log (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ A₁ := by
    have hlo1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (4 * (A₁ + B₁ + 2 : ℝ)) by positivity)
    have hbound1 := hlo1.bound (show (0 : ℝ) < 1 by norm_num)
    have hev_t : ∀ᶠ t : ℝ in atTop,
        16 * Real.sqrt t * Real.log t ≤ t / Real.log t ^ A₁ ∧
        2 * Real.log t ^ B₁ * Real.log t ≤ t / Real.log t ^ A₁ := by
      filter_upwards [hbound1, eventually_ge_atTop (16 ^ 4 : ℝ)] with t ht ht16
      have ht_pos : 0 < t := by linarith
      have ht1 : 1 < t := by linarith
      have hlog_pos : 0 < Real.log t := Real.log_pos ht1
      rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), one_mul] at ht
      have hpow_le : Real.log t ^ (A₁ + B₁ + 1) ≤ t ^ ((1 : ℝ) / 4) := by
        have h1 : Real.log t ^ (A₁ + B₁ + 1) ≤ (t ^ ((1 : ℝ) / (4 * (A₁ + B₁ + 2 : ℝ)))) ^ (A₁ + B₁ + 1) :=
          pow_le_pow_left₀ hlog_pos.le ht _
        have h2 : (t ^ ((1 : ℝ) / (4 * (A₁ + B₁ + 2 : ℝ)))) ^ (A₁ + B₁ + 1) ≤ t ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
          apply Real.rpow_le_rpow_of_exponent_le ht1.le
          have hden : (0 : ℝ) < 4 * (A₁ + B₁ + 2 : ℝ) := by positivity
          rw [one_div_mul_eq_div, div_le_div_iff₀ hden (by norm_num)]
          push_cast; linarith
        exact le_trans h1 h2
      have h16_le : (16 : ℝ) ≤ t ^ ((1 : ℝ) / 4) := by
        calc (16 : ℝ) = ((16 ^ 4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ t ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) ht16 (by norm_num)
      have hlog_ge1 : 1 ≤ Real.log t := by
        have : Real.exp 1 ≤ t := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) ht16
        have := Real.log_le_log (Real.exp_pos 1) this
        rwa [Real.log_exp] at this
      have hA1_le : Real.log t ^ (A₁ + 1) ≤ t ^ ((1 : ℝ) / 4) :=
        le_trans (pow_le_pow_right₀ hlog_ge1 (by omega)) hpow_le
      have hAB1_le : Real.log t ^ (A₁ + B₁ + 1) ≤ t ^ ((1 : ℝ) / 4) := hpow_le
      have hsqrt_eq : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
      have ht_split : t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 2) = t := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
      constructor
      · rw [le_div_iff₀ (pow_pos hlog_pos _), hsqrt_eq]
        have heq : 16 * t ^ ((1 : ℝ) / 2) * Real.log t * Real.log t ^ A₁ =
            16 * Real.log t ^ (A₁ + 1) * t ^ ((1 : ℝ) / 2) := by
          rw [pow_succ]; ring
        rw [heq]
        calc 16 * Real.log t ^ (A₁ + 1) * t ^ ((1 : ℝ) / 2)
            ≤ t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 2) := by
              have hm1 := mul_le_mul h16_le hA1_le (pow_nonneg hlog_pos.le _) (Real.rpow_nonneg ht_pos.le _)
              exact mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg ht_pos.le _)
          _ = t := ht_split
      · rw [le_div_iff₀ (pow_pos hlog_pos _)]
        have heq : 2 * Real.log t ^ B₁ * Real.log t * Real.log t ^ A₁ =
            2 * Real.log t ^ (A₁ + B₁ + 1) := by
          rw [pow_succ, pow_add]; ring
        rw [heq]
        have h2_le : (2 : ℝ) ≤ t ^ ((1 : ℝ) / 4) := le_trans (by norm_num) h16_le
        have ht12_ge1 : (1 : ℝ) ≤ t ^ ((1 : ℝ) / 2) := Real.one_le_rpow ht1.le (by norm_num)
        calc 2 * Real.log t ^ (A₁ + B₁ + 1)
            ≤ t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) :=
              mul_le_mul h2_le hAB1_le (pow_nonneg hlog_pos.le _) (Real.rpow_nonneg ht_pos.le _)
          _ ≤ t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 2) :=
              le_mul_of_one_le_right (by positivity) ht12_ge1
          _ = t := ht_split
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_t
    have htend : Tendsto (fun Y : ℝ => Y ^ ((1 : ℝ) / 2) - 1) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add tendsto_const_nhds
    filter_upwards [htend.eventually (eventually_ge_atTop T₀)] with Y hY N hN
    exact hT₀ (N : ℝ) (le_trans hY hN)
  have hev_K0_big : ∀ᶠ Y : ℝ in atTop,
      max Y₁ 16 ≤ Y ^ ((1 : ℝ) / 2) - 1 ∧
      (1 / 4 : ℝ) * Real.log Y ≤ Real.log (Y ^ ((1 : ℝ) / 2) - 1) ∧
      (4 : ℝ) ^ B ≤ Real.log (Y ^ ((1 : ℝ) / 2) - 1) ∧
      4 ≤ Real.log Y ^ 2 ∧
      24 * (4 : ℝ) ^ (A₁ + 1) ≤ Real.log Y ^ 5 := by
    have htend_s : Tendsto (fun Y : ℝ => Y ^ ((1 : ℝ) / 2) - 1) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add tendsto_const_nhds
    have htend_ls : Tendsto (fun Y : ℝ => Real.log (Y ^ ((1 : ℝ) / 2) - 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp htend_s
    filter_upwards [htend_s.eventually (eventually_ge_atTop (max Y₁ 16)),
      htend_ls.eventually (eventually_ge_atTop ((4 : ℝ) ^ B)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 4 (24 * (4 : ℝ) ^ (A₁ + 1)))),
      eventually_ge_atTop (16 : ℝ)] with Y hY_s hY_ls hY_log hY16
    have hY_pos : 0 < Y := by linarith
    have hsqrt_ge4 : 4 ≤ Y ^ ((1 : ℝ) / 2) := by
      calc (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ Y ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hY16 (by norm_num)
    have hhalf_s : (1 / 2 : ℝ) * Y ^ ((1 : ℝ) / 2) ≤ Y ^ ((1 : ℝ) / 2) - 1 := by linarith
    have hquarter_log : (1 / 4 : ℝ) * Real.log Y ≤ Real.log (Y ^ ((1 : ℝ) / 2) - 1) := by
      have h1 : Real.log ((1 / 2 : ℝ) * Y ^ ((1 : ℝ) / 2)) ≤ Real.log (Y ^ ((1 : ℝ) / 2) - 1) :=
        Real.log_le_log (by positivity) hhalf_s
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hY_pos _).ne', Real.log_rpow hY_pos] at h1
      have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
        rw [one_div, Real.log_inv]
        have hlog2 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
        linarith
      have hlogY_ge4 : 4 ≤ Real.log Y := le_trans (le_max_left _ _) hY_log
      linarith
    have hlogY_ge4 : 4 ≤ Real.log Y := le_trans (le_max_left _ _) hY_log
    have hlogY_ge12 : 24 * (4 : ℝ) ^ (A₁ + 1) ≤ Real.log Y := le_trans (le_max_right _ _) hY_log
    have hpow5 : Real.log Y ≤ Real.log Y ^ 5 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log Y) (by norm_num : 1 ≤ 5)
      simpa using this
    refine ⟨hY_s, hquarter_log, hY_ls, by nlinarith, by linarith⟩
  filter_upwards [hev_half, hev_sqrt_small, hev_K0_big, eventually_ge_atTop (16 : ℝ)] with
    Y hhalf hsqrt hbig hY16
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  set K₀ : ℕ := ⌊Y / Real.log Y ^ (A + 2)⌋₊
  set M : ℕ := ⌊Y⌋₊
  have hK₀_ge_s : Y ^ ((1 : ℝ) / 2) - 1 ≤ (K₀ : ℝ) := by
    have := Nat.lt_floor_add_one (Y / Real.log Y ^ (A + 2))
    linarith
  have hK₀_ge3 : 3 ≤ K₀ := by
    have : (16 : ℝ) ≤ (K₀ : ℝ) := le_trans (le_trans (le_max_right Y₁ 16) hbig.1) hK₀_ge_s
    have : 16 ≤ K₀ := by exact_mod_cast this
    omega
  have hK₀_le_M : K₀ ≤ M := by
    apply Nat.floor_mono
    apply div_le_self hY_pos.le
    have hlogY_ge1 : 1 ≤ Real.log Y := by
      have : Real.exp 1 ≤ Y := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) hY16
      have := Real.log_le_log (Real.exp_pos 1) this
      rwa [Real.log_exp] at this
    exact one_le_pow₀ hlogY_ge1
  have hlogK₀_ge : (1 / 4 : ℝ) * Real.log Y ≤ Real.log (K₀ : ℝ) :=
    le_trans hbig.2.1 (Real.log_le_log (by linarith [le_max_right Y₁ 16, hbig.1]) hK₀_ge_s)
  have hlogK₀_pos : 0 < Real.log (K₀ : ℝ) := by linarith
  intro d r hd1 hd_le hrd
  have : NeZero d := ⟨by omega⟩
  -- Establish |D_theta(k)| <= (3 / (log K₀)^A₁) * k for all k in [K₀, M]
  have hDθ : ∀ k ∈ Finset.Icc K₀ M,
      |(∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ))| ≤
        (3 / Real.log (K₀ : ℝ) ^ A₁) * (k : ℝ) := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have hk_ge_s : Y ^ ((1 : ℝ) / 2) - 1 ≤ (k : ℝ) := le_trans hK₀_ge_s (by exact_mod_cast hkI.1)
    have hk_ge_Y1 : Y₁ ≤ (k : ℝ) := le_trans (le_trans (le_max_left Y₁ 16) hbig.1) hk_ge_s
    have hk2 : 2 ≤ k := by omega
    have hlogk_ge_K₀ : Real.log (K₀ : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < K₀)) (by exact_mod_cast hkI.1)
    have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlogK₀_pos hlogk_ge_K₀
    have hd_le_k : (d : ℝ) ≤ Real.log (k : ℝ) ^ B₁ := by
      have h4_le : (4 : ℝ) ^ B ≤ Real.log (k : ℝ) :=
        le_trans hbig.2.2.1 (Real.log_le_log (by linarith [le_max_right Y₁ 16, hbig.1]) hk_ge_s)
      calc (d : ℝ) ≤ Real.log Y ^ B := hd_le
        _ ≤ (4 * Real.log (k : ℝ)) ^ B := pow_le_pow_left₀ hlogY_pos.le (by linarith) B
        _ = (4 : ℝ) ^ B * Real.log (k : ℝ) ^ B := mul_pow _ _ _
        _ ≤ Real.log (k : ℝ) * Real.log (k : ℝ) ^ B :=
            mul_le_mul_of_nonneg_right h4_le (pow_nonneg hlogk_pos.le _)
        _ = Real.log (k : ℝ) ^ B₁ := by dsimp [B₁]; rw [pow_succ]; ring
    have hχ_bound : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
          2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by
      intro χ hχ1
      have hq_dvd : χ.conductor ∣ d := χ.conductor_dvd_level
      have hq_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hq_dvd (by omega)
      have : NeZero χ.conductor := ⟨hq_pos.ne'⟩
      have hq_gt1 : 1 < χ.conductor := by
        by_contra hle
        have hq1 : χ.conductor = 1 := by omega
        exact hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hq1)
      have hq_le : (χ.conductor : ℝ) ≤ Real.log (k : ℝ) ^ B₁ :=
        le_trans (by exact_mod_cast Nat.le_of_dvd (by omega) hq_dvd) hd_le_k
      have hprim_is : χ.primitiveCharacter.IsPrimitive := by
        rw [DirichletCharacter.isPrimitive_def,
            ← DirichletCharacter.conductor_changeLevel χ.primitiveCharacter χ.conductor_dvd_level,
            χ.changeLevel_primitiveCharacter]
      have hprim_bd := hY₁ (k : ℝ) hk_ge_Y1 χ.conductor inferInstance hq_gt1 hq_le
        χ.primitiveCharacter hprim_is
      rw [Nat.floor_natCast] at hprim_bd
      have himp_bd := imprimitive_psi_diff_le hd1 (by omega : 1 ≤ k) χ
      have hsmall := (hsqrt k hk_ge_s).2
      have hd_log_le : (d : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by
        have h1 : (d : ℝ) * Real.log (k : ℝ) ≤ Real.log (k : ℝ) ^ B₁ * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right hd_le_k hlogk_pos.le
        have hnn : 0 ≤ Real.log (k : ℝ) ^ B₁ * Real.log (k : ℝ) :=
          mul_nonneg (pow_nonneg hlogk_pos.le _) hlogk_pos.le
        linarith
      have htri : ‖∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
          ‖(∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (∑ n ∈ Finset.Icc 1 k, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖ +
          ‖∑ n ∈ Finset.Icc 1 k, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
        calc ‖∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
            = ‖((∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
                (∑ n ∈ Finset.Icc 1 k, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))) +
              (∑ n ∈ Finset.Icc 1 k, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖ := by
                congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have heq2 : (k : ℝ) / Real.log (k : ℝ) ^ A₁ + (k : ℝ) / Real.log (k : ℝ) ^ A₁ =
          2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by ring
      linarith
    have hpsi_ap := psi_ap_orthogonality_le (N := k) hd1 hrd (by positivity) hχ_bound
    -- Convert psi to theta on both terms via H2 and sum_vonMangoldt_not_coprime_le
    have hsplit_ψ_θ : ∀ (Q : ℕ → Prop) [DecidablePred Q],
        (∑ n ∈ (Finset.Icc 1 k).filter Q, ArithmeticFunction.vonMangoldt n) -
          (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p), Real.log (p : ℝ)) =
        ∑ n ∈ (Finset.Icc 1 k).filter (fun n => Q n ∧ ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
      intro Q _
      have hunion : (Finset.Icc 1 k).filter Q =
          (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p) ∪
          (Finset.Icc 1 k).filter (fun n => Q n ∧ ¬ n.Prime) := by
        ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p))
          ((Finset.Icc 1 k).filter (fun n => Q n ∧ ¬ n.Prime)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.1
      have hpr_eq : ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p), ArithmeticFunction.vonMangoldt p =
          ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p), Real.log (p : ℝ) :=
        Finset.sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1)
      rw [hunion, Finset.sum_union hdisj, hpr_eq]
      ring
    have hpp_bd := h2 k hk2
    have herr1 : |(∑ n ∈ (Finset.Icc 1 k).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ))| ≤
        4 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
      rw [hsplit_ψ_θ (fun n => n ≡ r [MOD d]),
          abs_of_nonneg (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
      have hsub : (Finset.Icc 1 k).filter (fun n => n ≡ r [MOD d] ∧ ¬ n.Prime) ⊆
          (Finset.Icc 1 k).filter (fun n => ¬ n.Prime) := by
        intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) hpp_bd
    have herr2 : |(∑ n ∈ (Finset.Icc 1 k).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d), Real.log (p : ℝ))| ≤
        4 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
      rw [hsplit_ψ_θ (fun n => Nat.Coprime n d),
          abs_of_nonneg (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
      have hsub : (Finset.Icc 1 k).filter (fun n => Nat.Coprime n d ∧ ¬ n.Prime) ⊆
          (Finset.Icc 1 k).filter (fun n => ¬ n.Prime) := by
        intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) hpp_bd
    have herr3 : |(∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d), Real.log (p : ℝ))| ≤
        (d : ℝ) * Real.log (k : ℝ) := by
      have hunion : (Finset.Icc 1 k).filter Nat.Prime =
          (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d) ∪
          (Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d))
          ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      have hconv : ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d), Real.log (p : ℝ) =
          ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d), ArithmeticFunction.vonMangoldt p :=
        Finset.sum_congr rfl (fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm)
      rw [hconv, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
      have hsub : (Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d) ⊆
          (Finset.Icc 1 k).filter (fun p => ¬ Nat.Coprime p d) := by
        intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
        (sum_vonMangoldt_not_coprime_le k d (by omega) hd1)
    have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    have hinv_le1 : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_ge1 (by positivity)
    have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / (Nat.totient d : ℝ) := by positivity
    have hcomb :
        |(∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) * (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ))| ≤
        2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ + 8 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) + (d : ℝ) * Real.log (k : ℝ) := by
      set θ_r := ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)
      set θ_all := ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ)
      set θ_cop := ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d), Real.log (p : ℝ)
      set ψ_r := ∑ n ∈ (Finset.Icc 1 k).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n
      set ψ_cop := ∑ n ∈ (Finset.Icc 1 k).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n
      set φ := (1 : ℝ) / (Nat.totient d : ℝ)
      have hid : θ_r - φ * θ_all = (ψ_r - φ * ψ_cop) - (ψ_r - θ_r) + φ * (ψ_cop - θ_cop) - φ * (θ_all - θ_cop) := by
        ring
      rw [hid]
      have ha1 := abs_sub ((ψ_r - φ * ψ_cop) - (ψ_r - θ_r) + φ * (ψ_cop - θ_cop)) (φ * (θ_all - θ_cop))
      have ha2 := abs_add_le ((ψ_r - φ * ψ_cop) - (ψ_r - θ_r)) (φ * (ψ_cop - θ_cop))
      have ha3 := abs_sub (ψ_r - φ * ψ_cop) (ψ_r - θ_r)
      have hm2 : |φ * (ψ_cop - θ_cop)| ≤ 4 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
        rw [abs_mul, abs_of_nonneg hinv_nn]
        exact le_trans (mul_le_mul hinv_le1 herr2 (abs_nonneg _) (by positivity)) (by linarith)
      have hm3 : |φ * (θ_all - θ_cop)| ≤ (d : ℝ) * Real.log (k : ℝ) := by
        rw [abs_mul, abs_of_nonneg hinv_nn]
        exact le_trans (mul_le_mul hinv_le1 herr3 (abs_nonneg _) (by positivity)) (by linarith)
      linarith
    have hsm1 := (hsqrt k hk_ge_s).1
    have hsm2 := (hsqrt k hk_ge_s).2
    have hd_log_le : (d : ℝ) * Real.log (k : ℝ) ≤ (1 / 2 : ℝ) * ((k : ℝ) / Real.log (k : ℝ) ^ A₁) := by
      have h1 : (d : ℝ) * Real.log (k : ℝ) ≤ Real.log (k : ℝ) ^ B₁ * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right hd_le_k hlogk_pos.le
      linarith
    have h3k : 2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ + 8 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) +
        (d : ℝ) * Real.log (k : ℝ) ≤ (3 / Real.log (K₀ : ℝ) ^ A₁) * (k : ℝ) := by
      have hsum3 : 2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ + 8 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) +
          (d : ℝ) * Real.log (k : ℝ) ≤ 3 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by
        have hring1 : 2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ + (1 / 2 : ℝ) * ((k : ℝ) / Real.log (k : ℝ) ^ A₁) +
            (1 / 2 : ℝ) * ((k : ℝ) / Real.log (k : ℝ) ^ A₁) = 3 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by ring
        linarith
      have hmono : 3 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ ≤ (3 / Real.log (K₀ : ℝ) ^ A₁) * (k : ℝ) := by
        rw [show (3 / Real.log (K₀ : ℝ) ^ A₁) * (k : ℝ) = 3 * (k : ℝ) / Real.log (K₀ : ℝ) ^ A₁ by ring]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlogK₀_pos _)
          (pow_le_pow_left₀ hlogK₀_pos.le hlogk_ge_K₀ A₁)
      exact le_trans hsum3 hmono
    exact le_trans hcomb h3k
  have hpi := abel_theta_to_pi hd1 hK₀_ge3 hK₀_le_M (by positivity) hDθ
  have hK₀_le_Y : (K₀ : ℝ) ≤ Y / (4 * Real.log Y ^ A) := by
    have hfl : (K₀ : ℝ) ≤ Y / Real.log Y ^ (A + 2) := Nat.floor_le (by positivity)
    have hpow : Real.log Y ^ (A + 2) = Real.log Y ^ A * Real.log Y ^ 2 := pow_add _ _ _
    rw [hpow] at hfl
    have h4 : 4 * Real.log Y ^ A ≤ Real.log Y ^ A * Real.log Y ^ 2 := by
      have := hbig.2.2.2.1
      nlinarith [pow_pos hlogY_pos A]
    exact le_trans hfl (div_le_div_of_nonneg_left hY_pos.le (by positivity) h4)
  have hM_le_Y : (M : ℝ) ≤ Y := Nat.floor_le hY_pos.le
  have h2nd_le : 4 * (3 / Real.log (K₀ : ℝ) ^ A₁) * (M : ℝ) / Real.log (K₀ : ℝ) ≤
      Y / (2 * Real.log Y ^ A) := by
    have hrew : 4 * (3 / Real.log (K₀ : ℝ) ^ A₁) * (M : ℝ) / Real.log (K₀ : ℝ) =
        12 * (M : ℝ) / Real.log (K₀ : ℝ) ^ (A₁ + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [hrew]
    have hpow_K₀ : Real.log Y ^ (A₁ + 1) / (4 : ℝ) ^ (A₁ + 1) ≤ Real.log (K₀ : ℝ) ^ (A₁ + 1) := by
      have h1 : (Real.log Y / 4) ^ (A₁ + 1) ≤ Real.log (K₀ : ℝ) ^ (A₁ + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (A₁ + 1)
      rwa [div_pow] at h1
    have hstep1 : 12 * (M : ℝ) / Real.log (K₀ : ℝ) ^ (A₁ + 1) ≤
        12 * (4 : ℝ) ^ (A₁ + 1) * Y / Real.log Y ^ (A₁ + 1) := by
      calc 12 * (M : ℝ) / Real.log (K₀ : ℝ) ^ (A₁ + 1)
          ≤ 12 * Y / Real.log (K₀ : ℝ) ^ (A₁ + 1) :=
            div_le_div_of_nonneg_right (by linarith) (pow_nonneg hlogK₀_pos.le _)
        _ ≤ 12 * Y / (Real.log Y ^ (A₁ + 1) / (4 : ℝ) ^ (A₁ + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_K₀
        _ = 12 * (4 : ℝ) ^ (A₁ + 1) * Y / Real.log Y ^ (A₁ + 1) := by field_simp
    have hstep2 : 12 * (4 : ℝ) ^ (A₁ + 1) * Y / Real.log Y ^ (A₁ + 1) ≤ Y / (2 * Real.log Y ^ A) := by
      have hpowA5 : Real.log Y ^ (A₁ + 1) = Real.log Y ^ A * Real.log Y ^ 5 := by
        dsimp [A₁]; rw [← pow_add]
      rw [hpowA5, div_le_div_iff₀ (by positivity) (by positivity)]
      have h24 := hbig.2.2.2.2
      have hstep_y : 24 * (4 : ℝ) ^ (A₁ + 1) * (Y * Real.log Y ^ A) ≤
          Real.log Y ^ 5 * (Y * Real.log Y ^ A) :=
        mul_le_mul_of_nonneg_right h24 (mul_nonneg hY_pos.le (pow_nonneg hlogY_pos.le A))
      linarith only [hstep_y]
    exact le_trans hstep1 hstep2
  have hsum : Y / (4 * Real.log Y ^ A) + Y / (2 * Real.log Y ^ A) ≤ Y / Real.log Y ^ A := by
    have hnn : 0 ≤ Y / Real.log Y ^ A := by positivity
    have h1 : Y / (4 * Real.log Y ^ A) = (1 / 4 : ℝ) * (Y / Real.log Y ^ A) := by ring
    have h2 : Y / (2 * Real.log Y ^ A) = (1 / 2 : ℝ) * (Y / Real.log Y ^ A) := by ring
    rw [h1, h2]; linarith
  exact le_trans hpi (by linarith)

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

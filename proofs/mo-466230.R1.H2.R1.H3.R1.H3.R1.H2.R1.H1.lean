import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

open Finset Real
open scoped Classical

private noncomputable def aLocal (N p : ℕ) : ℝ :=
  if p = 2 then 1
  else if p = 3 then 2
  else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
  else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
  else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2

private def S317 (N : ℕ) : Finset ℕ :=
  ((range 318).filter Nat.Prime) ∪ N.primeFactors ∪ (N + 2).primeFactors ∪ (N + 4).primeFactors

private lemma summable_inv_prime_sq :
    Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact h.comp_injective Subtype.val_injective

private lemma multipliable_one_add_aLocal (N : ℕ) (hN : 4 ≤ N) :
    Multipliable (fun p : Nat.Primes => 1 + aLocal N (p : ℕ)) := by
  apply Real.multipliable_one_add_of_summable
  refine Summable.of_norm_bounded_eventually
    (g := fun p : Nat.Primes => (16 : ℝ) * ((1 : ℝ) / ((p : ℕ) : ℝ) ^ 2))
    (summable_inv_prime_sq.mul_left 16) ?_
  have hmem : {p : Nat.Primes | N + 4 < (p : ℕ)} ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite]
    refine Set.Finite.subset ((Set.finite_Iic (N + 4)).preimage Subtype.val_injective.injOn) ?_
    intro p hp
    exact Nat.le_of_not_lt hp
  filter_upwards [hmem] with p hgt
  have hp5 : 5 ≤ (p : ℕ) := by omega
  have hp2 : (p : ℕ) ≠ 2 := by omega
  have hp3 : (p : ℕ) ≠ 3 := by omega
  have hnd2 : ¬ (p : ℕ) ∣ N + 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd0 : ¬ (p : ℕ) ∣ N := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd4 : ¬ (p : ℕ) ∣ N + 4 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hval : aLocal N (p : ℕ) = (-4 : ℝ) / (((p : ℕ) : ℝ) - 2) ^ 2 := by
    unfold aLocal
    simp [hp2, hp3, hnd2, hnd0, hnd4]
  rw [hval, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hpR : (5 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp5
  have hpos1 : (0 : ℝ) < (((p : ℕ) : ℝ) - 2) ^ 2 := by nlinarith
  have hpos2 : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 := by positivity
  rw [abs_of_pos hpos1, mul_one_div, div_le_div_iff₀ hpos1 hpos2]
  nlinarith

private lemma prime_of_mem_S317 {N p : ℕ} (hp : p ∈ S317 N) : p.Prime := by
  unfold S317 at hp
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ((⟨_, hpr⟩ | h0) | h2) | h4
  · exact hpr
  · exact Nat.prime_of_mem_primeFactors h0
  · exact Nat.prime_of_mem_primeFactors h2
  · exact Nat.prime_of_mem_primeFactors h4

private lemma one_add_aLocal_le_one_of_not_mem {N : ℕ} (hN : 4 ≤ N) {p : Nat.Primes}
    (hp : (p : ℕ) ∉ S317 N) : 1 + aLocal N (p : ℕ) ≤ 1 := by
  unfold S317 at hp
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, not_or] at hp
  rcases hp with ⟨⟨⟨h318, h0⟩, h2⟩, h4⟩
  have hp318 : 318 ≤ (p : ℕ) := by
    by_contra hlt
    exact h318 ⟨by omega, p.prop⟩
  have hne2 : (p : ℕ) ≠ 2 := by omega
  have hne3 : (p : ℕ) ≠ 3 := by omega
  have hnd0 : ¬ (p : ℕ) ∣ N := fun hd =>
    h0 (Nat.mem_primeFactors.mpr ⟨p.prop, hd, by omega⟩)
  have hnd2 : ¬ (p : ℕ) ∣ N + 2 := fun hd =>
    h2 (Nat.mem_primeFactors.mpr ⟨p.prop, hd, by omega⟩)
  have hnd4 : ¬ (p : ℕ) ∣ N + 4 := fun hd =>
    h4 (Nat.mem_primeFactors.mpr ⟨p.prop, hd, by omega⟩)
  have hval : aLocal N (p : ℕ) = (-4 : ℝ) / (((p : ℕ) : ℝ) - 2) ^ 2 := by
    unfold aLocal
    simp [hne2, hne3, hnd0, hnd2, hnd4]
  rw [hval]
  have hpR : (318 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp318
  have hden : (0 : ℝ) < (((p : ℕ) : ℝ) - 2) ^ 2 := by nlinarith
  have hneg : (-4 : ℝ) / (((p : ℕ) : ℝ) - 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
  linarith

private lemma solve_H1 (N : ℕ) (hN30 : 30004 ≤ N) :
    (∏' p : Nat.Primes, (1 + aLocal N (p : ℕ))) ≤ ∏ p ∈ S317 N, (1 + aLocal N p) := by
  have hN4 : 4 ≤ N := by omega
  let f : Nat.Primes → ℝ := fun p => 1 + aLocal N (p : ℕ)
  have hf : Multipliable f := multipliable_one_add_aLocal N hN4
  have hf_nn : ∀ p : Nat.Primes, (0 : ℝ) ≤ f p :=
    OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1.one_add_aLocal_nonneg N
  let s : Finset Nat.Primes :=
    (S317 N).preimage (Subtype.val : Nat.Primes → ℕ) Subtype.val_injective.injOn
  have hprod_eq : (∏ p ∈ s, f p) = ∏ p ∈ S317 N, (1 + aLocal N p) := by
    refine Finset.prod_nbij (fun p : Nat.Primes => (p : ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_preimage.mp hp
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro p hp
      exact ⟨⟨p, prime_of_mem_S317 hp⟩, Finset.mem_preimage.mpr hp, rfl⟩
    · intro p _
      rfl
  have hFup_nn : (0 : ℝ) ≤ ∏ p ∈ s, f p := Finset.prod_nonneg fun p _ => hf_nn p
  rw [← hprod_eq]
  apply le_of_tendsto hf.hasProd
  change ∀ᶠ t : Finset Nat.Primes in Filter.atTop, (∏ p ∈ t, f p) ≤ ∏ p ∈ s, f p
  rw [Filter.eventually_atTop]
  refine ⟨s, fun t hst => ?_⟩
  rw [← Finset.prod_sdiff hst]
  have hsdiff_le : (∏ p ∈ t \ s, f p) ≤ 1 := by
    refine Finset.prod_le_one (fun p _ => hf_nn p) fun p hp => ?_
    have hnot : p ∉ s := (Finset.mem_sdiff.mp hp).2
    have hnotS : (p : ℕ) ∉ S317 N := fun hmem => hnot (Finset.mem_preimage.mpr hmem)
    exact one_add_aLocal_le_one_of_not_mem hN4 hnotS
  nlinarith

end OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

open scoped Classical in
theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro N hN30 _ _
  exact OMA.P_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1.solve_H1 N hN30

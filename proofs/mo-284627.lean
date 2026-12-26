import OMAStatements.S_mo_284627
import Mathlib

namespace OMA_Helpers

lemma nat_prod (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h : n.primeFactors ⊆ S) : (n : ℚ) * ∏ p ∈ S, padicNorm p n = 1 := by
  have h1 : ∏ p ∈ S, p ^ (n.factorization p) = n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod_of_support_subset _ (by simpa using h) _ (by simp)]
  have h2 : ((∏ p ∈ S, p ^ (n.factorization p) : ℕ) : ℚ) = n := by rw [h1]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h3 : ∏ p ∈ S, padicNorm p n = (n : ℚ)⁻¹ := by
    rw [← h2, Nat.cast_prod, ← Finset.prod_inv_distrib, ← Nat.cast_prod, h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [padicNorm.eq_zpow_of_nonzero hn', padicValRat.of_nat,
      Nat.factorization_def _ (hS p hp)]
    simp
  rw [h3, mul_inv_cancel₀ hn']

lemma norm_split (p : ℕ) (hp : p.Prime) (x : ℚ) :
    padicNorm p x = padicNorm p (x.num.natAbs : ℕ) / padicNorm p (x.den : ℕ) := by
  haveI := Fact.mk hp
  have h : padicNorm p ((x.num.natAbs : ℕ) : ℚ) = padicNorm p (x.num : ℚ) := by
    rw [Nat.cast_natAbs]
    rcases abs_choice x.num with h | h <;> rw [h] <;> simp
  rw [h, ← padicNorm.div, Rat.num_div_den]

lemma rat_prod (x : ℚ) (hx : x ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h : (x.num.natAbs * x.den).primeFactors ⊆ S) :
    |x| * ∏ p ∈ S, padicNorm p x = 1 := by
  have hn : x.num.natAbs ≠ 0 := by simpa using hx
  rw [Nat.primeFactors_mul hn x.den_ne_zero] at h
  have h1 := nat_prod _ hn S hS (Finset.union_subset_left h)
  have h2 := nat_prod _ x.den_ne_zero S hS (Finset.union_subset_right h)
  rw [Finset.prod_congr rfl fun p hp => norm_split p (hS p hp) x, Finset.prod_div_distrib]
  have h3 : |x| = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [abs_div, Nat.cast_natAbs, Int.cast_abs, Nat.abs_cast]
  rw [h3, div_mul_div_comm, h1, h2, div_one]

lemma max_one (a b : ℤ) (hab : IsCoprime a b) (p : ℕ) (hp : p.Prime) :
    max (padicNorm p a) (padicNorm p b) = 1 := by
  haveI := Fact.mk hp
  apply le_antisymm (max_le (padicNorm.of_int a) (padicNorm.of_int b))
  by_cases ha : (p : ℤ) ∣ a
  · have hb : ¬ (p : ℤ) ∣ b := fun hb =>
      (Nat.prime_iff_prime_int.mp hp).not_unit (hab.isUnit_of_dvd' ha hb)
    exact le_max_of_le_right ((padicNorm.int_eq_one_iff b).mpr hb).ge
  · exact le_max_of_le_left ((padicNorm.int_eq_one_iff a).mpr ha).ge

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_284627.main := by
  refine ⟨fun x hx => OMA_Helpers.rat_prod x hx _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
    subset_rfl, ?_, OMA_Helpers.max_one, ?_⟩
  · intro x p hp h
    haveI := Fact.mk hp
    rw [OMA_Helpers.norm_split p hp x,
      (padicNorm.nat_eq_one_iff _).mpr fun h' => h (h'.mul_right _),
      (padicNorm.nat_eq_one_iff _).mpr fun h' => h (h'.mul_left _), div_one]
  · intro a b hab t ht S hS h
    have h1 : ∏ p ∈ S, max (padicNorm p (t * a)) (padicNorm p (t * b)) =
        ∏ p ∈ S, padicNorm p t := by
      refine Finset.prod_congr rfl fun p hp => ?_
      haveI := Fact.mk (hS p hp)
      rw [padicNorm.mul, padicNorm.mul, ← mul_max_of_nonneg _ _ (padicNorm.nonneg t),
        OMA_Helpers.max_one a b hab p (hS p hp), mul_one]
    rw [h1, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg t), mul_right_comm,
      OMA_Helpers.rat_prod t ht S hS h, one_mul]

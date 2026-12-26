import OMAStatements.S_arxiv_2009_13934
import Mathlib

namespace OMA.S_arxiv_2009_13934

open MvPolynomial

lemma act_neg_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    act (-1) (monomial m c) = ((-1 : ℂ) ^ (m 0 + m 1)) • monomial m c := by
  rw [act, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, Units.val_neg, Units.val_one, neg_smul, one_smul,
    algebraMap_eq, smul_eq_C_mul]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, neg_pow, neg_pow,
    map_pow, map_neg, C_1, pow_add]
  ring

lemma coeff_act_neg (p : B) (m : Fin 2 →₀ ℕ) :
    coeff m (act (-1) p) = (-1 : ℂ) ^ (m 0 + m 1) * coeff m p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [act_neg_monomial, coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single m] <;> simp +contextual

lemma memC (p : B) (hp : p ∈ C) (m : Fin 2 →₀ ℕ) (hm : Odd (m 0 + m 1)) : coeff m p = 0 := by
  have h := congr_arg (coeff m) (hp (-1))
  rw [coeff_act_neg, hm.neg_one_pow] at h
  linear_combination -h / 2

lemma mono (m : Fin 2 →₀ ℕ) (c : ℂ) (he : ¬Odd (m 0 + m 1)) :
    monomial m c ∈ Algebra.adjoin ℂ ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set B) := by
  rw [Nat.odd_iff] at he
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    show m 0 = 2 * (m 0 / 2) + m 0 % 2 by omega, show m 1 = 2 * (m 1 / 2) + m 0 % 2 by omega,
    pow_add, pow_add, pow_mul, pow_mul, mul_mul_mul_comm, ← mul_pow]
  exact mul_mem (Subalgebra.algebraMap_mem _ c) (mul_mem (mul_mem
    (pow_mem (Algebra.subset_adjoin (by simp)) _) (pow_mem (Algebra.subset_adjoin (by simp)) _))
    (pow_mem (Algebra.subset_adjoin (by simp)) _))

lemma gens : ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set B) ⊆ C := by
  rintro p (rfl | rfl | rfl) g <;> rcases Int.units_eq_one_or g with rfl | rfl <;> simp [act]

lemma C_eq_adjoin : C = Algebra.adjoin ℂ ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set B) := by
  refine le_antisymm (fun p hp => ?_) (Algebra.adjoin_le gens)
  rw [p.as_sum]
  exact sum_mem fun m hm => mono m _ fun h => mem_support_iff.1 hm (memC p hp m h)

lemma hint (p : B) : IsIntegral C p :=
  p.induction_on (fun a => isIntegral_algebraMap (x := algebraMap ℂ C a)) (fun _ _ => .add)
    fun _ i h => h.mul (.of_pow two_pos (isIntegral_algebraMap
      (x := (⟨X i ^ 2, gens (by fin_cases i <;> simp)⟩ : C))))

lemma icl : IsIntegrallyClosed C := by
  let KB := FractionRing B
  let φ : FractionRing C →+* KB := IsLocalization.map KB (algebraMap C B)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ Subtype.val_injective)
  rw [isIntegrallyClosed_iff (FractionRing C)]
  intro x hx
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hx.map_of_comp_eq (algebraMap C B) φ (by ext; simp [φ]))
  obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors C) x
  have hmap := congr_arg φ hcd
  simp only [φ, map_mul, IsLocalization.map_eq] at hmap hb
  have hmul_B : b * (d : C).1 = c.1 :=
    IsFractionRing.injective B KB (by rw [map_mul, hb]; exact hmap)
  refine ⟨⟨b, fun g => mul_right_cancel₀ (fun h0 => nonZeroDivisors.coe_ne_zero d (Subtype.ext h0))
    ?_⟩, φ.injective ?_⟩
  · have h1 := congr_arg (act g) hmul_B
    rwa [map_mul, d.1.2 g, c.2 g, ← hmul_B] at h1
  · simpa [φ, IsLocalization.map_eq] using hb

lemma nf : ¬ Module.Flat C B := by
  intro
  obtain ⟨k, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := C) (M := B)
    (f := ![⟨X 0 ^ 2, gens (by simp)⟩, ⟨X 0 * X 1, gens (by simp)⟩]) (x := ![X 1, -X 0]) (by
      rw [Fin.sum_univ_two]
      change (X 0 ^ 2 : B) * X 1 + X 0 * X 1 * -X 0 = 0
      ring)
  have := congr_arg (coeff (Finsupp.single 1 1)) (hy 0)
  rw [coeff_sum, Finset.sum_eq_zero] at this
  · simp at this
  intro j _
  have haj := congr_arg Subtype.val (ha j)
  rw [Fin.sum_univ_two] at haj
  change X 0 ^ 2 * (a 0 j).1 + X 0 * X 1 * (a 1 j).1 = 0 at haj
  have hmul : (X 0 : B) * (a 0 j).1 = -(X 1 * (a 1 j).1) :=
    mul_left_cancel₀ (X_ne_zero 0) (by linear_combination haj)
  change coeff _ ((a 0 j).1 * y j) = 0
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, memC _ (a 0 j).2 (Finsupp.single 1 1) (by simp),
    show coeff 0 (a 0 j).1 = 0 by
      simpa [coeff_X_mul', Finsupp.single_apply] using congr_arg (coeff (Finsupp.single 0 1)) hmul]

end OMA.S_arxiv_2009_13934

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_13934.main := by
  have := Algebra.IsIntegral.mk OMA.S_arxiv_2009_13934.hint
  exact ⟨OMA.S_arxiv_2009_13934.C_eq_adjoin, inferInstance, OMA.S_arxiv_2009_13934.icl,
    Algebra.IsIntegral.finite (h' := .of_restrictScalars_finiteType ℂ _ _),
    RingHom.IsIntegral.comap_surjective OMA.S_arxiv_2009_13934.hint Subtype.val_injective,
    OMA.S_arxiv_2009_13934.nf⟩

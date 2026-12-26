import OMAStatements.S_mo_415101
import Mathlib

namespace OMA_Helpers
open Polynomial

variable {k : Type} [Field k]

lemma chart_monic : (OMA.S_mo_415101.chart k).Monic :=
  monic_X_pow_add_C _ (by norm_num)

lemma chart_natDegree : (OMA.S_mo_415101.chart k).natDegree = 3 :=
  natDegree_X_pow_add_C

lemma chart_irreducible (h3 : (3 : k) ≠ 0) : Irreducible (OMA.S_mo_415101.chart k) := by
  have hp : Prime (X - C (-X) : k[X][X]) := prime_X_sub_C _
  have hdeg : (OMA.S_mo_415101.chart k).degree = (3 : ℕ) := by
    rw [degree_eq_natDegree chart_monic.ne_zero, chart_natDegree]
  have hc : (X ^ 3 + C (X ^ 3) : k[X][X]) =
      (X - C (-X)) * (X ^ 2 - C X * X + C X ^ 2) := by
    simp only [C_neg, C_pow]; ring
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {X - C (-X)})
    ((Ideal.span_singleton_prime hp.ne_zero).2 hp) ?_ ?_ ?_ ?_ chart_monic.isPrimitive
  · rw [chart_monic.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hdeg] at hn
    have hn : n < 3 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton, OMA.S_mo_415101.chart, coeff_add, coeff_X_pow, coeff_C,
      if_neg (by omega), zero_add]
    split_ifs
    · exact ⟨_, hc⟩
    · exact dvd_zero _
  · rw [hdeg]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, OMA.S_mo_415101.chart, coeff_add,
      coeff_X_pow, coeff_C, if_neg (by omega), zero_add, if_pos rfl, hc, pow_two]
    intro h
    have h' := dvd_iff_isRoot.1 ((mul_dvd_mul_iff_left hp.ne_zero).1 h)
    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h'
    have h2 : (C 3 * X ^ 2 : k[X]) = 0 := by
      rw [← h', show (C 3 : k[X]) = 3 from rfl]; ring
    simp [h3] at h2

lemma base_regular : RingTheory.Sequence.IsRegular (k[X][X]) [(C X : k[X][X]), X] := by
  have hC : (C X : k[X][X]) ≠ 0 := by simp
  constructor
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨fun a b h => mul_left_cancel₀ hC h, ?_, .nil _ _⟩
    refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 ?_
    intro f hf
    rw [Submodule.mem_smul_pointwise_iff_exists] at hf ⊢
    obtain ⟨g, -, hg⟩ := hf
    simp only [smul_eq_mul] at hg ⊢
    have h1 : (X : k[X][X]) ∣ C X * g := ⟨f, hg⟩
    rw [X_dvd_iff, coeff_C_mul] at h1
    have h2 : g.coeff 0 = 0 := (mul_eq_zero.1 h1).resolve_left X_ne_zero
    obtain ⟨q, rfl⟩ := X_dvd_iff.2 h2
    exact ⟨q, trivial, mul_left_cancel₀ (X_ne_zero) (by rw [← hg]; ring)⟩
  · intro h
    have h1 : (1 : k[X][X]) ∈ Ideal.ofList [(C X : k[X][X]), X] := by
      have : (1 : k[X][X]) ∈ (⊤ : Submodule k[X][X] k[X][X]) := trivial
      rw [h] at this
      simpa using this
    have h2 : Ideal.ofList [(C X : k[X][X]), X] ≤
        RingHom.ker ((evalRingHom (0 : k)).comp (evalRingHom (0 : k[X]))) := by
      rw [Ideal.ofList, Ideal.span_le]
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hz
      rcases hz with rfl | rfl <;> simp [RingHom.mem_ker]
    have h3 := h2 h1
    simp [RingHom.mem_ker] at h3

lemma chart_regular : RingTheory.Sequence.IsRegular (AdjoinRoot (OMA.S_mo_415101.chart k))
    [(C X : k[X][X]), X] := by
  have : Module.Free k[X][X] (AdjoinRoot (OMA.S_mo_415101.chart k)) :=
    chart_monic.free_adjoinRoot
  have : Nontrivial (AdjoinRoot (OMA.S_mo_415101.chart k)) :=
    AdjoinRoot.nontrivial _ (by
      rw [degree_eq_natDegree chart_monic.ne_zero, chart_natDegree]; norm_num)
  have h := (base_regular (k := k)).of_faithfullyFlat
    (S := AdjoinRoot (OMA.S_mo_415101.chart k))
  exact ((AddEquiv.refl _).isRegular_congr <| List.forall₂_map_left_iff.mpr <|
    List.forall₂_same.mpr fun r _ => algebraMap_smul _ r).1 h

lemma two_term {b c : k[X]} (h : b ^ 3 + c ^ 3 = 0) :
    ∃ (g : k[X]) (v w : k), b = C v * g ∧ c = C w * g := by
  by_cases hc : c = 0
  · exact ⟨b, 1, 0, by simp, by simp [hc]⟩
  have hd : c ∣ b :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (n := 3) (by norm_num)).1
      ⟨-1, by linear_combination h⟩
  obtain ⟨d, rfl⟩ := hd
  have h1 : d ^ 3 = -1 := mul_left_cancel₀ (pow_ne_zero 3 hc) (by linear_combination h)
  have hu : IsUnit d := isUnit_of_dvd_one ⟨-d ^ 2, by linear_combination h1⟩
  obtain ⟨r, -, rfl⟩ := isUnit_iff.1 hu
  exact ⟨c, r, 1, by ring, by simp⟩

lemma curves (h3 : (3 : k) ≠ 0) (a b c : k[X]) (h : a ^ 3 + b ^ 3 + c ^ 3 = 0) :
    ∃ (g : k[X]) (u v w : k), a = C u * g ∧ b = C v * g ∧ c = C w * g := by
  by_cases ha : a = 0
  · obtain ⟨g, v, w, hb, hc⟩ := two_term (b := b) (c := c) (by simpa [ha] using h)
    exact ⟨g, 0, v, w, by simp [ha], hb, hc⟩
  by_cases hb : b = 0
  · obtain ⟨g, v, w, ha, hc⟩ := two_term (b := a) (c := c) (by simpa [hb] using h)
    exact ⟨g, v, 0, w, ha, by simp [hb], hc⟩
  by_cases hc : c = 0
  · obtain ⟨g, v, w, ha, hb⟩ := two_term (b := a) (c := b) (by simpa [hc] using h)
    exact ⟨g, v, w, 0, ha, hb, by simp [hc]⟩
  obtain ⟨d, a', b', c', ⟨h1, h2, h4⟩, ua, ub, uc⟩ :=
    fermatLastTheoremWith'_polynomial (k := k) (n := 3) le_rfl (by exact_mod_cast h3)
      a b (-c) ha hb (neg_ne_zero.2 hc) (by linear_combination h)
  obtain ⟨u, -, rfl⟩ := isUnit_iff.1 ua
  obtain ⟨v, -, rfl⟩ := isUnit_iff.1 ub
  obtain ⟨w, -, rfl⟩ := isUnit_iff.1 uc
  exact ⟨d, u, v, -w, h1, h2, by rw [C_neg]; linear_combination -h4⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_415101.main := by
  intro k _ h3
  refine ⟨⟨AdjoinRoot.isDomain_of_prime (OMA_Helpers.chart_irreducible h3).prime,
    OMA_Helpers.chart_monic.free_adjoinRoot, ?_, OMA_Helpers.chart_regular⟩, ?_, ?_,
    OMA_Helpers.curves h3, ?_⟩
  · rw [(AdjoinRoot.powerBasis' OMA_Helpers.chart_monic).finrank, AdjoinRoot.powerBasis'_dim,
      OMA_Helpers.chart_natDegree]
  · intro x y z
    simp [h3]
  · intro x y z w s t h
    refine ⟨by linear_combination s ^ 3 * h, by simp⟩
  · rintro ⟨a, b, c, s, t, l, m, h, hl, hm, h1, -, h4, -, -, h5⟩
    obtain ⟨g, u, v, w, rfl, rfl, rfl⟩ := OMA_Helpers.curves h3 a b c h
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1 h4 h5
    rcases mul_eq_zero.1 h4 with hw | hg
    · rw [hw, zero_mul] at h5
      exact hm (neg_eq_zero.1 h5.symm)
    · rw [hg, mul_zero] at h1
      exact hl h1.symm

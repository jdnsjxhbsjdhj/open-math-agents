import OMAStatements.S_mo_117666
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_117666

lemma restrict_eq {K : Type} [Field K] (G : MvPolynomial (Fin 3) K) :
    restrictCusp G = ∑ d ∈ G.support, C (MvPolynomial.coeff d G) * X ^ (d 0 + 3 * d 2) := by
  unfold restrictCusp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_three, pow_add, pow_mul]

lemma at_eq {K : Type} [Field K] (G : MvPolynomial (Fin 3) K) :
    atCusp G = ∑ d ∈ G.support, MvPolynomial.coeff d G * (0 ^ (d 0) * 0 ^ (d 1)) := by
  unfold atCusp
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_three]

lemma deg_eq {K : Type} [Field K] {m : ℕ} {G : MvPolynomial (Fin 3) K}
    (hG : G.IsHomogeneous m) {d : Fin 3 →₀ ℕ} (hd : d ∈ G.support) :
    d 0 + d 1 + d 2 = m := by
  have h := hG (MvPolynomial.mem_support_iff.mp hd)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_three]

lemma shape {K : Type} [Field K] (m : ℕ) (G : MvPolynomial (Fin 3) K) (hm : 1 ≤ m)
    (hG : G.IsHomogeneous m) :
    (restrictCusp G).natDegree ≤ 3 * m ∧ (restrictCusp G).coeff (3 * m) = atCusp G ∧
      (restrictCusp G).coeff (3 * m - 1) = 0 := by
  rw [restrict_eq, at_eq]
  refine ⟨?_, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    have := deg_eq hG hd
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · rw [finset_sum_coeff]
    refine Finset.sum_congr rfl fun d hd => ?_
    have := deg_eq hG hd
    rw [coeff_C_mul_X_pow]
    by_cases h0 : d 0 = 0
    · by_cases h1 : d 1 = 0
      · rw [if_pos (by omega)]; simp [h0, h1]
      · rw [if_neg (by omega)]; simp [h1]
    · rw [if_neg (by omega)]; simp [h0]
  · rw [finset_sum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    have := deg_eq hG hd
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

lemma surj {K : Type} [Field K] (m : ℕ) (g : K[X]) (hm : 1 ≤ m) (hg : g.natDegree ≤ 3 * m)
    (h0 : g.coeff (3 * m - 1) = 0) :
    ∃ G : MvPolynomial (Fin 3) K, G.IsHomogeneous m ∧ restrictCusp G = g := by
  refine ⟨∑ j ∈ Finset.range (3 * m + 1), MvPolynomial.C (g.coeff j) *
    (MvPolynomial.X 0 ^ (j % 3) * MvPolynomial.X 1 ^ (m - j % 3 - j / 3) *
      MvPolynomial.X 2 ^ (j / 3)), ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hj1 : j = 3 * m - 1
    · rw [hj1, h0]; simpa using MvPolynomial.isHomogeneous_zero _ _ _
    · have h := (MvPolynomial.isHomogeneous_C (Fin 3) (g.coeff j)).mul
        ((((MvPolynomial.isHomogeneous_X K (0 : Fin 3)).pow (j % 3)).mul
          ((MvPolynomial.isHomogeneous_X K (1 : Fin 3)).pow (m - j % 3 - j / 3))).mul
          ((MvPolynomial.isHomogeneous_X K (2 : Fin 3)).pow (j / 3)))
      convert h using 1
      omega
  · conv_rhs => rw [g.as_sum_range_C_mul_X_pow' (n := 3 * m + 1) (by omega)]
    unfold restrictCusp
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one,
      ← pow_mul, ← pow_add, Nat.mod_add_div]
    rfl

lemma root_deg {K : Type} [Field K] (s : Multiset K) :
    (rootPoly s).natDegree = Multiset.card s := by
  unfold rootPoly; exact natDegree_multiset_prod_X_sub_C_eq_card s

lemma root_monic {K : Type} [Field K] (s : Multiset K) : (rootPoly s).Monic := by
  unfold rootPoly; exact monic_multiset_prod_of_monic _ _ fun t _ => monic_X_sub_C t

lemma root_pred {K : Type} [Field K] (s : Multiset K) (h : 0 < Multiset.card s) :
    (rootPoly s).coeff (Multiset.card s - 1) = - s.sum := by
  unfold rootPoly; exact multiset_prod_X_sub_C_coeff_card_pred s h

lemma abel {K : Type} [Field K] (m : ℕ) (G : MvPolynomial (Fin 3) K) (c : K) (s : Multiset K)
    (hm : 1 ≤ m) (hG : G.IsHomogeneous m) (ha : atCusp G ≠ 0) (hc : c ≠ 0)
    (h : restrictCusp G = C c * rootPoly s) : Multiset.card s = 3 * m ∧ s.sum = 0 := by
  obtain ⟨h1, h2, h3⟩ := shape m G hm hG
  have hd : (restrictCusp G).natDegree = 3 * m :=
    le_antisymm h1 (le_natDegree_of_ne_zero (by rwa [h2]))
  have hs : Multiset.card s = 3 * m := by
    rw [← hd, h, natDegree_C_mul hc, root_deg]
  refine ⟨hs, ?_⟩
  rw [h, coeff_C_mul, ← hs, root_pred s (by omega)] at h3
  simpa [hc] using h3

lemma cut {K : Type} [Field K] (m : ℕ) (s : Multiset K) (hm : 1 ≤ m)
    (hs : Multiset.card s = 3 * m) (h0 : s.sum = 0) :
    ∃ G : MvPolynomial (Fin 3) K, G.IsHomogeneous m ∧ atCusp G = 1 ∧
      restrictCusp G = rootPoly s := by
  obtain ⟨G, hG, h⟩ := surj m (rootPoly s) hm (by rw [root_deg, hs])
    (by rw [← hs, root_pred s (by omega), h0, neg_zero])
  refine ⟨G, hG, ?_, h⟩
  rw [← (shape m G hm hG).2.1, h, ← hs, ← root_deg]
  exact root_monic s

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_117666.main := by
  refine ⟨?_, ?_, fun K _ => shape, fun K _ => surj, fun K _ => abel, fun K _ => cut, ?_, ?_⟩
  · intro K _ x y z h
    refine ⟨fun hy => ?_, fun hy => ⟨x / y, ?_, ?_⟩⟩
    · subst hy
      have : x ^ 3 = 0 := by rw [← h]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · field_simp
    · field_simp
      linear_combination h
  · intro K _ G t
    rw [restrict_eq, MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_three, pow_add, pow_mul]
  · intro s hs m G c hm hG ha hc h
    obtain ⟨h1, h2⟩ := abel m G c _ hm hG ha hc h
    rw [Multiset.card_map] at h1
    have h3 : s.sum = 0 := by
      have h4 : ((s.sum : ℝ) : ℂ) = (s.map Complex.ofReal).sum :=
        map_multiset_sum Complex.ofRealHom s
      rw [h2] at h4
      exact_mod_cast h4
    obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card s)
    have := Multiset.single_le_sum (fun x hx => (hs x hx).le) t ht
    linarith [hs t ht]
  · refine cut 4 _ (by norm_num) (by simp) ?_
    rw [Multiset.sum_coe]
    norm_num

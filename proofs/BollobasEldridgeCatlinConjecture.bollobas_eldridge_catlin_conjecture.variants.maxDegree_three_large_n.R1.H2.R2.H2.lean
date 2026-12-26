import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H2

open Finset Finpartition SimpleGraph

private lemma sum_parts_card {n t : ℕ} (parts : Fin t → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcov : ∀ x : Fin n, ∃ i : Fin t, x ∈ parts i) :
    ∑ i : Fin t, (parts i).card = n := by
  have hunion : (Finset.univ : Finset (Fin t)).biUnion parts = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcov x
  have hcard : ((Finset.univ : Finset (Fin t)).biUnion parts).card =
      ∑ i : Fin t, (parts i).card := by
    refine Finset.card_biUnion ?_
    intro i _ j _ hij
    exact hdisj hij
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

private lemma card_adj_from_part {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (A : Finset (Fin n)) :
    (((A ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => H.Adj p.1 p.2).card) =
      ∑ x ∈ A, H.degree x := by
  have heq : ((A ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => H.Adj p.1 p.2) =
      A.biUnion (fun x => (H.neighborFinset x).map ⟨(x, ·), Prod.mk_right_injective x⟩) := by
    ext ⟨x, y⟩
    simp [SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  · intro x _ y _ hxy
    change Disjoint ((H.neighborFinset x).map _) ((H.neighborFinset y).map _)
    rw [Finset.disjoint_left]
    intro p hpx hpy
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hpx hpy
    rcases hpx with ⟨a, _, rfl⟩
    rcases hpy with ⟨b, _, heq_p⟩
    exact hxy (Prod.mk.inj heq_p).1.symm

private lemma card_interedges_of_lt_density {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {A B : Finset (Fin n)} {d : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hlt : (H.edgeDensity A B : ℝ) < d) :
    ((H.interedges A B).card : ℝ) ≤ d * (A.card : ℝ) * (B.card : ℝ) := by
  rw [← SimpleGraph.card_interedges_div_card] at hlt
  push_cast at hlt
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    have h1 : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have h2 : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    positivity
  have hle := ((div_lt_iff₀ hpos).mp hlt).le
  linarith

private lemma bad_part_edge_bound
    {n t : ℕ} {d δ : ℝ}
    (hd_pos : 0 < d) (hδ_pos : 0 < δ)
    (hn_pos : 0 < n) (ht_pos : 0 < t)
    (h3t : 3 * t + 1 ≤ n)
    (ht_δ : (t : ℝ) + 1 ≤ (δ / 8) * (n : ℝ))
    {pcard degR rpart spart bcard ecard : ℕ}
    (hp_ge : n / t ≤ pcard)
    (hdegR_lt : (degR : ℝ) < (3 / 4 - d - δ) * (t : ℝ))
    (he_lower_nat : pcard * (3 * n) ≤ 4 * ecard + pcard)
    (he_sub : ecard ≤ rpart + spart + bcard)
    (hrpart : rpart ≤ degR * (pcard * (n / t + 1)))
    (hspart : (spart : ℝ) ≤ d * (pcard : ℝ) * (n : ℝ)) :
    (1 / 2) * δ * (n : ℝ) ^ 2 ≤ (t : ℝ) * (bcard : ℝ) := by
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hp_nn : (0 : ℝ) ≤ (pcard : ℝ) := Nat.cast_nonneg _
  have he_lower : (pcard : ℝ) * ((3 * (n : ℝ) - 1) / 4) ≤ (ecard : ℝ) := by
    have h4r : ((pcard * (3 * n) : ℕ) : ℝ) ≤ ((4 * ecard + pcard : ℕ) : ℝ) :=
      Nat.cast_le.mpr he_lower_nat
    push_cast at h4r
    linarith
  have hdiv_le : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) :=
    (le_div_iff₀ ht_real_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n t)
  have hrpart_real : (rpart : ℝ) ≤ (pcard : ℝ) * ((3 / 4 - d - δ) * (n : ℝ) + (t : ℝ)) := by
    have h1 : (rpart : ℝ) ≤ (degR : ℝ) * (((n / t : ℕ) : ℝ) + 1) * (pcard : ℝ) := by
      have hc : (rpart : ℝ) ≤ ((degR * (pcard * (n / t + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hrpart
      push_cast at hc
      linarith
    have h_nt1_nn : (0 : ℝ) ≤ ((n / t : ℕ) : ℝ) + 1 := by positivity
    have h34_nn : (0 : ℝ) ≤ (3 / 4 - d - δ) * (t : ℝ) :=
      le_trans (Nat.cast_nonneg _) hdegR_lt.le
    have ha : (degR : ℝ) * (((n / t : ℕ) : ℝ) + 1) ≤
        ((3 / 4 - d - δ) * (t : ℝ)) * (((n / t : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hdegR_lt.le h_nt1_nn
    have hb : ((3 / 4 - d - δ) * (t : ℝ)) * (((n / t : ℕ) : ℝ) + 1) ≤
        ((3 / 4 - d - δ) * (t : ℝ)) * ((n : ℝ) / (t : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) h34_nn
    have hab : (degR : ℝ) * (((n / t : ℕ) : ℝ) + 1) * (pcard : ℝ) ≤
        ((3 / 4 - d - δ) * (t : ℝ)) * ((n : ℝ) / (t : ℝ) + 1) * (pcard : ℝ) :=
      mul_le_mul_of_nonneg_right (ha.trans hb) hp_nn
    have heq_t : ((3 / 4 - d - δ) * (t : ℝ)) * ((n : ℝ) / (t : ℝ) + 1) =
        (3 / 4 - d - δ) * (n : ℝ) + (3 / 4 - d - δ) * (t : ℝ) := by
      have ht_ne : (t : ℝ) ≠ 0 := ht_real_pos.ne'
      field_simp [ht_ne]
    rw [heq_t] at hab
    have h_sub_t : (3 / 4 - d - δ) * (t : ℝ) ≤ (t : ℝ) := by
      have hdt : 0 ≤ (1 / 4 + d + δ) * (t : ℝ) := by positivity
      linarith
    have h_rhs : ((3 / 4 - d - δ) * (n : ℝ) + (3 / 4 - d - δ) * (t : ℝ)) * (pcard : ℝ) ≤
        ((3 / 4 - d - δ) * (n : ℝ) + (t : ℝ)) * (pcard : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hp_nn
    linarith [h1.trans (hab.trans h_rhs)]
  have he_upper : (ecard : ℝ) ≤
      (pcard : ℝ) * ((3 / 4 - d - δ) * (n : ℝ) + (t : ℝ)) +
      d * (pcard : ℝ) * (n : ℝ) + (bcard : ℝ) := by
    have hc : (ecard : ℝ) ≤ ((rpart + spart + bcard : ℕ) : ℝ) := Nat.cast_le.mpr he_sub
    push_cast at hc
    linarith
  have hsub_gap : (pcard : ℝ) * (δ * (n : ℝ) - 1 / 4 - (t : ℝ)) ≤ (bcard : ℝ) := by
    have hring : (pcard : ℝ) * ((3 * (n : ℝ) - 1) / 4) -
        ((pcard : ℝ) * ((3 / 4 - d - δ) * (n : ℝ) + (t : ℝ)) + d * (pcard : ℝ) * (n : ℝ)) =
        (pcard : ℝ) * (δ * (n : ℝ) - 1 / 4 - (t : ℝ)) := by ring
    linarith
  have hgap : (3 / 4) * δ * (n : ℝ) ≤ δ * (n : ℝ) - 1 / 4 - (t : ℝ) := by linarith
  have hB_ge1 : (pcard : ℝ) * ((3 / 4) * δ * (n : ℝ)) ≤ (bcard : ℝ) :=
    (mul_le_mul_of_nonneg_left hgap hp_nn).trans hsub_gap
  have h_div_lower : 2 * (n : ℝ) ≤ 3 * (t : ℝ) * (pcard : ℝ) := by
    have hdiv : n = t * (n / t) + n % t := (Nat.div_add_mod n t).symm
    have hrem : n % t < t := Nat.mod_lt n ht_pos
    have hnat : 2 * n ≤ 3 * (t * (n / t)) := by omega
    have hle_p : 3 * (t * (n / t)) ≤ 3 * (t * pcard) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left t hp_ge)
    have hcast : ((2 * n : ℕ) : ℝ) ≤ ((3 * (t * pcard) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hnat.trans hle_p)
    push_cast at hcast
    linarith
  have hmul_t : (3 * (t : ℝ) * (pcard : ℝ)) * ((1 / 4) * δ * (n : ℝ)) ≤ (t : ℝ) * (bcard : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hB_ge1 ht_real_pos.le
    linarith
  have hmul_n : (2 * (n : ℝ)) * ((1 / 4) * δ * (n : ℝ)) ≤
      (3 * (t : ℝ) * (pcard : ℝ)) * ((1 / 4) * δ * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right h_div_lower (by positivity)
  linarith [hmul_n.trans hmul_t, show (2 * (n : ℝ)) * ((1 / 4) * δ * (n : ℝ)) = (1 / 2) * δ * (n : ℝ) ^ 2 by ring]

private lemma indep_union_card_lower
    {n t icard scard : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 8)
    (ht_pos : 0 < t) (htn : t ≤ n)
    (ht_ε : (t : ℝ) ≤ (ε / 2) * (n : ℝ))
    (hI_ge : (1 / 4 - ε / 2) * (t : ℝ) ≤ (icard : ℝ))
    (hS_nat : icard * (n / t) ≤ scard) :
    (1 / 4 - ε) * (n : ℝ) ≤ (scard : ℝ) := by
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hnt_lower : (n : ℝ) - (t : ℝ) ≤ (t : ℝ) * ((n / t : ℕ) : ℝ) := by
    have hdiv : n = t * (n / t) + n % t := (Nat.div_add_mod n t).symm
    have hrem : n % t < t := Nat.mod_lt n ht_pos
    have hnat : n ≤ t * (n / t) + t := by omega
    have hcast : (n : ℝ) ≤ ((t * (n / t) + t : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  have h_n_sub_t_nn : (0 : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
    have : (t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr htn
    linarith
  have h1 : (icard : ℝ) * ((n : ℝ) - (t : ℝ)) ≤ (t : ℝ) * (scard : ℝ) := by
    have ha : (icard : ℝ) * ((n : ℝ) - (t : ℝ)) ≤
        (icard : ℝ) * ((t : ℝ) * ((n / t : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hnt_lower (Nat.cast_nonneg _)
    have hb : (icard : ℝ) * ((n / t : ℕ) : ℝ) ≤ (scard : ℝ) := by
      exact_mod_cast hS_nat
    have hbt := mul_le_mul_of_nonneg_left hb ht_real_pos.le
    linarith [ha, show (icard : ℝ) * ((t : ℝ) * ((n / t : ℕ) : ℝ)) = (t : ℝ) * ((icard : ℝ) * ((n / t : ℕ) : ℝ)) by ring, hbt]
  have h2 : ((1 / 4 - ε / 2) * (t : ℝ)) * ((n : ℝ) - (t : ℝ)) ≤ (t : ℝ) * (scard : ℝ) :=
    (mul_le_mul_of_nonneg_right hI_ge h_n_sub_t_nn).trans h1
  have h3 : (1 / 4 - ε / 2) * ((n : ℝ) - (t : ℝ)) ≤ (scard : ℝ) := by
    have h2' : (t : ℝ) * ((1 / 4 - ε / 2) * ((n : ℝ) - (t : ℝ))) ≤ (t : ℝ) * (scard : ℝ) := by
      linarith [h2, show ((1 / 4 - ε / 2) * (t : ℝ)) * ((n : ℝ) - (t : ℝ)) = (t : ℝ) * ((1 / 4 - ε / 2) * ((n : ℝ) - (t : ℝ))) by ring]
    exact le_of_mul_le_mul_left h2' ht_real_pos
  have h4 : (1 / 4 - ε) * (n : ℝ) ≤ (1 / 4 - ε / 2) * ((n : ℝ) - (t : ℝ)) := by
    have hcoef : (0 : ℝ) ≤ 1 / 4 - ε / 2 := by linarith
    have hcoef_le1 : 1 / 4 - ε / 2 ≤ 1 := by linarith
    have hsub : (1 / 4 - ε / 2) * (t : ℝ) ≤ 1 * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef_le1 ht_real_pos.le
    linarith
  exact h4.trans h3

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H2

open OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H2

theorem OMA.solution :
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2.H2 := by
  classical
  intro ε d δ η l hε_pos hε_le hd_pos hd_le hδ_pos hδ_le hη_pos hl_ge
  obtain ⟨η', hη'_pos, hη'_le_η, hη'_le_ε, hη'_le_δ⟩ :
      ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ ε / 16 ∧ η' ≤ δ ^ 2 / 32 :=
    ⟨min η (min (ε / 16) (δ ^ 2 / 32)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨l', hl_le_l', hl'_ge1, hl'_ε, hl'_δ⟩ :
      ∃ l' : ℕ, l ≤ l' ∧ 1 ≤ l' ∧ 16 / ε ≤ (l' : ℝ) ∧ 16 / (δ ^ 2) ≤ (l' : ℝ) := by
    let l₀ : ℕ := max l (max (⌈16 / ε⌉₊ + 1) (⌈16 / (δ ^ 2)⌉₊ + 1))
    refine ⟨l₀, le_max_left _ _, hl_ge.trans (le_max_left _ _), ?_, ?_⟩
    · have h1 : ⌈16 / ε⌉₊ ≤ l₀ :=
        (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    · have h1 : ⌈16 / (δ ^ 2)⌉₊ ≤ l₀ :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨T, hlT, hbound_T⟩ : ∃ T : ℕ, l ≤ T ∧ SzemerediRegularity.bound η' l' ≤ T :=
    ⟨max l (SzemerediRegularity.bound η' l'), le_max_left _ _, le_max_right _ _⟩
  refine ⟨T, hlT, ?_⟩
  obtain ⟨n₀, hn₀_l', hn₀_3T, hn₀_ε, hn₀_δ⟩ :
      ∃ n₀ : ℕ, l' ≤ n₀ ∧ 3 * T + 1 ≤ n₀ ∧ ⌈2 * (T : ℝ) / ε⌉₊ ≤ n₀ ∧
        ⌈8 * ((T : ℝ) + 1) / δ⌉₊ ≤ n₀ := by
    let N₀ : ℕ :=
      max l' (max (3 * T + 1) (max (⌈2 * (T : ℝ) / ε⌉₊ + 1) (⌈8 * ((T : ℝ) + 1) / δ⌉₊ + 1)))
    refine ⟨N₀, le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  refine ⟨n₀, ?_⟩
  intro n hn H _ hHdeg hHnonext
  have hn_ge_l' : l' ≤ n := hn₀_l'.trans hn
  have hn_ge_3T : 3 * T + 1 ≤ n := hn₀_3T.trans hn
  have hn_ge_ε : ⌈2 * (T : ℝ) / ε⌉₊ ≤ n := hn₀_ε.trans hn
  have hn_ge_δ : ⌈8 * ((T : ℝ) + 1) / δ⌉₊ ≤ n := hn₀_δ.trans hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (hl'_ge1.trans hn_ge_l')
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hUniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  have hl'_card : l' ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn_ge_l'
  obtain ⟨P, hP_eq, hP_l', hP_bound, hP_uni⟩ := szemeredi_regularity H hη'_pos hl'_card
  let t : ℕ := P.parts.card
  have hlt : l ≤ t := hl_le_l'.trans hP_l'
  have htT : t ≤ T := hP_bound.trans hbound_T
  have ht_pos : 0 < t := Nat.lt_of_lt_of_le Nat.zero_lt_one (hl_ge.trans hlt)
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have ht_le_T_real : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr htT
  let e : Fin t ≃ P.parts := (Finset.equivFin P.parts).symm
  let parts : Fin t → Finset (Fin n) := fun i => (e i).1
  have hparts_mem : ∀ i : Fin t, parts i ∈ P.parts := fun i => (e i).2
  have hparts_ne : ∀ i : Fin t, (parts i).Nonempty :=
    fun i => P.nonempty_of_mem_parts (hparts_mem i)
  have hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)) := by
    intro i j hij
    exact P.disjoint (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  have hcov : ∀ x : Fin n, ∃ i : Fin t, x ∈ parts i := by
    intro x
    obtain ⟨V, hV, hxV⟩ := P.exists_mem (Finset.mem_univ x)
    exact ⟨e.symm ⟨V, hV⟩, by simpa [parts] using hxV⟩
  have hcard_parts : ∀ i : Fin t, n / t ≤ (parts i).card ∧ (parts i).card ≤ n / t + 1 := by
    intro i
    have h1 := hP_eq.average_le_card_part (e i).2
    have h2 := hP_eq.card_part_le_average_add_one (e i).2
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    exact ⟨h1, h2⟩
  let R : SimpleGraph (Fin t) :=
    { Adj := fun i j => i ≠ j ∧ H.IsUniform η' (parts i) (parts j) ∧
        d ≤ (H.edgeDensity (parts i) (parts j) : ℝ)
      symm := ⟨fun i j ⟨hne, hu, hd_ij⟩ =>
        ⟨hne.symm, hu.symm, by rwa [SimpleGraph.edgeDensity_comm]⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩ }
  let U : Finset (Fin t) :=
    Finset.univ.filter fun i : Fin t =>
      (3 / 4 - d - δ) * (t : ℝ) ≤ ((R.neighborFinset i).card : ℝ)
  let BadNonUni : Finset (Fin n × Fin n) :=
    (P.nonUniforms H η').biUnion fun uv => uv.1 ×ˢ uv.2
  let BadDiag : Finset (Fin n × Fin n) := P.parts.biUnion Finset.offDiag
  let BadSparse : Finset (Fin n × Fin n) :=
    (P.sparsePairs H d).biUnion fun uv => H.interedges uv.1 uv.2
  have h_nonuni_lt : (BadNonUni.card : ℝ) ≤ 4 * η' * (n : ℝ) ^ 2 := by
    have h := hP_eq.sum_nonUniforms_lt (𝕜 := ℝ) hUniv_ne hη'_pos hP_uni
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.le
  have h_diag_ε : (BadDiag.card : ℝ) ≤ (ε / 8) * (n : ℝ) ^ 2 := by
    have h4 : 4 / (ε / 4) ≤ (P.parts.card : ℝ) := by
      have h16 : 4 / (ε / 4) = 16 / ε := by ring
      rw [h16]
      exact hl'_ε.trans (Nat.cast_le.mpr hP_l')
    have h := hP_eq.card_biUnion_offDiag_le (𝕜 := ℝ) (by positivity : 0 < ε / 4) h4
    simp only [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have h_diag_δ : (BadDiag.card : ℝ) ≤ (δ ^ 2 / 8) * (n : ℝ) ^ 2 := by
    have h4 : 4 / (δ ^ 2 / 4) ≤ (P.parts.card : ℝ) := by
      have h16 : 4 / (δ ^ 2 / 4) = 16 / (δ ^ 2) := by ring
      rw [h16]
      exact hl'_δ.trans (Nat.cast_le.mpr hP_l')
    have h := hP_eq.card_biUnion_offDiag_le (𝕜 := ℝ) (by positivity : 0 < δ ^ 2 / 4) h4
    simp only [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have h_sparse_le : (BadSparse.card : ℝ) ≤ 4 * d * (n : ℝ) ^ 2 := by
    have h := hP_eq.card_interedges_sparsePairs_le (G := H) (𝕜 := ℝ) hd_pos.le
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have h_bad_δ : ((BadNonUni ∪ BadDiag).card : ℝ) ≤ (δ ^ 2 / 4) * (n : ℝ) ^ 2 := by
    have hcu : ((BadNonUni ∪ BadDiag).card : ℝ) ≤ (BadNonUni.card : ℝ) + (BadDiag.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BadNonUni BadDiag
    have h1 : 4 * η' * (n : ℝ) ^ 2 ≤ (δ ^ 2 / 8) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (n : ℝ))
    linarith
  have h_bad_all_ε :
      (((BadNonUni ∪ BadDiag) ∪ BadSparse).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have hcu1 : (((BadNonUni ∪ BadDiag) ∪ BadSparse).card : ℝ) ≤
        (BadNonUni.card : ℝ) + (BadDiag.card : ℝ) + (BadSparse.card : ℝ) := by
      have h1 := Finset.card_union_le (BadNonUni ∪ BadDiag) BadSparse
      have h2 := Finset.card_union_le BadNonUni BadDiag
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    have h1 : 4 * η' * (n : ℝ) ^ 2 ≤ (ε / 4) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (n : ℝ))
    have h2 : 4 * d * (n : ℝ) ^ 2 ≤ (ε / 4) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (n : ℝ))
    linarith
  have h_nonR_edge : ∀ {i j : Fin t} {x y : Fin n},
      x ∈ parts i → y ∈ parts j → H.Adj x y → ¬ R.Adj i j →
      (x, y) ∈ BadNonUni ∪ BadDiag ∨
        (i ≠ j ∧ (H.edgeDensity (parts i) (parts j) : ℝ) < d ∧
          (x, y) ∈ H.interedges (parts i) (parts j)) := by
    intro i j x y hxi hyj hxy hnotR
    by_cases hij : i = j
    · subst hij
      left
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr
        ⟨parts i, hparts_mem i, Finset.mem_offDiag.mpr ⟨hxi, hyj, H.ne_of_adj hxy⟩⟩
    · have hp_ne : parts i ≠ parts j := fun h => hij (e.injective (Subtype.ext h))
      by_cases huni : H.IsUniform η' (parts i) (parts j)
      · have hd_lt : (H.edgeDensity (parts i) (parts j) : ℝ) < d := by
          by_contra hge
          exact hnotR ⟨hij, huni, le_of_not_gt hge⟩
        right
        exact ⟨hij, hd_lt, H.mk_mem_interedges_iff.mpr ⟨hxi, hyj, hxy⟩⟩
      · left
        refine Finset.mem_union_left _ ?_
        refine Finset.mem_biUnion.mpr ⟨(parts i, parts j), ?_, Finset.mem_product.mpr ⟨hxi, hyj⟩⟩
        exact (P.mk_mem_nonUniforms H).mpr ⟨hparts_mem i, hparts_mem j, hp_ne, huni⟩
  refine ⟨t, parts, R, U, hlt, htT, hdisj, hcov, hcard_parts, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact ⟨SimpleGraph.IsUniform.mono hη'_le_η hij.2.1, hij.2.2⟩
  · let W : Finset (Fin t) := Finset.univ \ U
    have hUW : U.card + W.card = t := by
      rw [add_comm]
      simpa only [W, Finset.card_univ, Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    let B : Fin t → Finset (Fin n × Fin n) :=
      fun i => ((parts i) ×ˢ (Finset.univ : Finset (Fin n))) ∩ (BadNonUni ∪ BadDiag)
    have hB_sum : ∑ i ∈ W, ((B i).card : ℝ) ≤ (δ ^ 2 / 4) * (n : ℝ) ^ 2 := by
      have hdisjB : (W : Set (Fin t)).PairwiseDisjoint B := by
        intro i _ j _ hij
        change Disjoint (B i) (B j)
        rw [Finset.disjoint_left]
        intro p hpi hpj
        have h1 : p.1 ∈ parts i := (Finset.mem_product.mp (Finset.mem_inter.mp hpi).1).1
        have h2 : p.1 ∈ parts j := (Finset.mem_product.mp (Finset.mem_inter.mp hpj).1).1
        exact Finset.disjoint_left.mp (hdisj hij) h1 h2
      have hsubB : W.biUnion B ⊆ BadNonUni ∪ BadDiag := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
        exact (Finset.mem_inter.mp hpi).2
      have hcardB : ∑ i ∈ W, (B i).card ≤ (BadNonUni ∪ BadDiag).card := by
        rw [← Finset.card_biUnion hdisjB]
        exact Finset.card_le_card hsubB
      have hcast : ((∑ i ∈ W, (B i).card : ℕ) : ℝ) ≤ ((BadNonUni ∪ BadDiag).card : ℝ) :=
        Nat.cast_le.mpr hcardB
      push_cast at hcast
      exact hcast.trans h_bad_δ
    have h3t_le_n : 3 * t + 1 ≤ n := by omega
    have h_t_small_δ : (t : ℝ) + 1 ≤ (δ / 8) * (n : ℝ) := by
      have h1 : 8 * ((T : ℝ) + 1) / δ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn_ge_δ)
      have h2 : 8 * ((T : ℝ) + 1) ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
      linarith
    have hB_each : ∀ i ∈ W, (1 / 2) * δ * (n : ℝ) ^ 2 ≤ (t : ℝ) * ((B i).card : ℝ) := by
      intro i hiW
      let RN_i : Finset (Fin t) := R.neighborFinset i
      have hi_notU : i ∉ U := (Finset.mem_sdiff.mp hiW).2
      have hdegR_lt : (RN_i.card : ℝ) < (3 / 4 - d - δ) * (t : ℝ) := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_notU
        exact hi_notU
      let Ei : Finset (Fin n × Fin n) :=
        ((parts i) ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => H.Adj p.1 p.2
      have h4_nat : (parts i).card * (3 * n) ≤ 4 * Ei.card + (parts i).card := by
        rw [card_adj_from_part H (parts i)]
        have hle : ∑ _x ∈ parts i, (3 * n) ≤ ∑ x ∈ parts i, (4 * H.degree x + 1) :=
          Finset.sum_le_sum fun x _ => hHdeg x
        simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hle
        omega
      let SparseJ : Finset (Fin t) :=
        Finset.univ.filter fun j : Fin t => (H.edgeDensity (parts i) (parts j) : ℝ) < d
      let RPart : Finset (Fin n × Fin n) := RN_i.biUnion fun j => (parts i) ×ˢ (parts j)
      let SPart : Finset (Fin n × Fin n) := SparseJ.biUnion fun j => H.interedges (parts i) (parts j)
      have hEi_sub : Ei ⊆ RPart ∪ SPart ∪ B i := by
        rintro ⟨x, y⟩ hxy
        simp only [Ei, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hxy
        obtain ⟨hxi, hAdj⟩ := hxy
        obtain ⟨j, hyj⟩ := hcov y
        by_cases hRij : R.Adj i j
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          refine Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_product.mpr ⟨hxi, hyj⟩⟩
          exact (R.mem_neighborFinset i j).mpr hRij
        · rcases h_nonR_edge hxi hyj hAdj hRij with hbad | ⟨_, hd_lt, hinter⟩
          · refine Finset.mem_union_right _ ?_
            exact Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hxi, Finset.mem_univ y⟩, hbad⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd_lt⟩, hinter⟩
      have he_sub_card : Ei.card ≤ RPart.card + SPart.card + (B i).card := by
        refine (Finset.card_le_card hEi_sub).trans ?_
        refine (Finset.card_union_le (RPart ∪ SPart) (B i)).trans ?_
        exact Nat.add_le_add_right (Finset.card_union_le RPart SPart) _
      have hrpart_card : RPart.card ≤ RN_i.card * ((parts i).card * (n / t + 1)) := by
        have h1 : RPart.card ≤ ∑ _j ∈ RN_i, (parts i).card * (n / t + 1) := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
          rw [Finset.card_product]
          exact Nat.mul_le_mul_left _ (hcard_parts j).2
        simpa using h1
      have hspart_card : (SPart.card : ℝ) ≤ d * ((parts i).card : ℝ) * (n : ℝ) := by
        have h1 : (SPart.card : ℝ) ≤ ∑ j ∈ SparseJ, ((H.interedges (parts i) (parts j)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h2 : ∑ j ∈ SparseJ, ((H.interedges (parts i) (parts j)).card : ℝ) ≤
            ∑ j ∈ SparseJ, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) :=
          Finset.sum_le_sum fun j hj =>
            card_interedges_of_lt_density H (hparts_ne i) (hparts_ne j) (Finset.mem_filter.mp hj).2
        have h3 : ∑ j ∈ SparseJ, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) ≤
            ∑ j : Fin t, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        have h4 : ∑ j : Fin t, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) =
            d * ((parts i).card : ℝ) * (n : ℝ) := by
          rw [← Finset.mul_sum]
          have hsum_n : (∑ j : Fin t, ((parts j).card : ℝ)) = (n : ℝ) := by
            exact_mod_cast sum_parts_card parts hdisj hcov
          rw [hsum_n]
        linarith
      exact bad_part_edge_bound hd_pos hδ_pos hn_pos ht_pos h3t_le_n h_t_small_δ
        (hcard_parts i).1 hdegR_lt h4_nat he_sub_card hrpart_card hspart_card
    have hW_sum_lower :
        (W.card : ℝ) * ((1 / 2) * δ * (n : ℝ) ^ 2) ≤ (t : ℝ) * ∑ i ∈ W, ((B i).card : ℝ) := by
      have h1 : ∑ _i ∈ W, ((1 / 2) * δ * (n : ℝ) ^ 2) ≤ ∑ i ∈ W, (t : ℝ) * ((B i).card : ℝ) :=
        Finset.sum_le_sum fun i hi => hB_each i hi
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
      exact h1
    have hW_bound : (W.card : ℝ) * ((1 / 2) * δ * (n : ℝ) ^ 2) ≤
        (t : ℝ) * ((δ ^ 2 / 4) * (n : ℝ) ^ 2) :=
      hW_sum_lower.trans (mul_le_mul_of_nonneg_left hB_sum ht_real_pos.le)
    have hdn2_pos : (0 : ℝ) < (1 / 2) * δ * (n : ℝ) ^ 2 := by positivity
    have hW_le_half : (W.card : ℝ) ≤ (δ / 2) * (t : ℝ) := by
      have hW_bound' : ((1 / 2) * δ * (n : ℝ) ^ 2) * (W.card : ℝ) ≤
          ((1 / 2) * δ * (n : ℝ) ^ 2) * ((δ / 2) * (t : ℝ)) := by
        linarith [hW_bound,
          show (W.card : ℝ) * ((1 / 2) * δ * (n : ℝ) ^ 2) = ((1 / 2) * δ * (n : ℝ) ^ 2) * (W.card : ℝ) by ring,
          show (t : ℝ) * ((δ ^ 2 / 4) * (n : ℝ) ^ 2) = ((1 / 2) * δ * (n : ℝ) ^ 2) * ((δ / 2) * (t : ℝ)) by ring]
      exact le_of_mul_le_mul_left hW_bound' hdn2_pos
    have hW_le : (W.card : ℝ) ≤ δ * (t : ℝ) := by
      have hhalf : (δ / 2) * (t : ℝ) ≤ δ * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) ht_real_pos.le
      exact hW_le_half.trans hhalf
    have hUWr : (U.card : ℝ) + (W.card : ℝ) = (t : ℝ) := by exact_mod_cast hUW
    linarith
  · intro i hiU
    refine ⟨R.neighborFinset i,
      fun j hj => (R.mem_neighborFinset i j).mp hj, ?_⟩
    exact (Finset.mem_filter.mp hiU).2
  · intro I hI
    by_contra hnot_lt
    have hI_ge : (1 / 4 - ε / 2) * (t : ℝ) ≤ (I.card : ℝ) := le_of_not_gt hnot_lt
    let S : Finset (Fin n) := I.biUnion parts
    have hS_edges_sub :
        ((S ×ˢ S).filter fun p => H.Adj p.1 p.2) ⊆ (BadNonUni ∪ BadDiag) ∪ BadSparse := by
      rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product] at hxy
      obtain ⟨⟨hxS, hyS⟩, hAdj⟩ := hxy
      rcases Finset.mem_biUnion.mp hxS with ⟨i, hiI, hxi⟩
      rcases Finset.mem_biUnion.mp hyS with ⟨j, hjI, hyj⟩
      rcases h_nonR_edge hxi hyj hAdj (hI i hiI j hjI) with hbad | ⟨hij, hd_lt, hinter⟩
      · exact Finset.mem_union_left _ hbad
      · refine Finset.mem_union_right _ ?_
        have hp_ne : parts i ≠ parts j := fun h => hij (e.injective (Subtype.ext h))
        refine Finset.mem_biUnion.mpr ⟨(parts i, parts j), ?_, hinter⟩
        exact (P.mk_mem_sparsePairs H (parts i) (parts j) d).mpr
          ⟨hparts_mem i, hparts_mem j, hp_ne, hd_lt⟩
    have hS_edges_le :
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card hS_edges_sub)).trans h_bad_all_ε
    have hS_card_nat : I.card * (n / t) ≤ S.card := by
      have hdisjI : (I : Set (Fin t)).PairwiseDisjoint parts :=
        fun i _ j _ hij => hdisj hij
      rw [Finset.card_biUnion hdisjI]
      have hsum : ∑ _i ∈ I, (n / t) ≤ ∑ i ∈ I, (parts i).card :=
        Finset.sum_le_sum fun i _ => (hcard_parts i).1
      simpa using hsum
    have h_t_le_εn : (t : ℝ) ≤ (ε / 2) * (n : ℝ) := by
      have h1 : 2 * (T : ℝ) / ε ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn_ge_ε)
      have h2 : 2 * (T : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε_pos).mp h1
      linarith
    have htn : t ≤ n := by omega
    have hS_card_ge : (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) :=
      indep_union_card_lower hε_pos hε_le ht_pos htn h_t_le_εn hI_ge hS_card_nat
    exact not_lt_of_ge hS_edges_le (hHnonext S hS_card_ge)

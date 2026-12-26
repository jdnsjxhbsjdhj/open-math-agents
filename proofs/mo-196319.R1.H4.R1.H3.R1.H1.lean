import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical

namespace Mo196319H1Proof

private lemma inner_eq_of_norm_sq {x y : Space 9} :
    ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
  have h := norm_sub_sq_real x y
  linarith

private lemma norm_sq_sub_eq_one {x y : Space 9} (h : dist x y = 1) :
    ‖x - y‖ ^ 2 = 1 := by
  rw [← dist_eq_norm, h]
  norm_num

private lemma norm_sq_sub_le_one {x y : Space 9} (h : dist x y ≤ 1) :
    ‖x - y‖ ^ 2 ≤ 1 := by
  rw [← dist_eq_norm]
  have h0 : 0 ≤ dist x y := dist_nonneg
  nlinarith

private lemma simplex_center_props
    {K : Finset (Space 9)} (hKcard : K.card = 8)
    (hKdist : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    let cK : Space 9 := (1 / 8 : ℝ) • ∑ k ∈ K, k
    (∑ k ∈ K, (k - cK)) = 0 ∧
    (∀ k ∈ K, ‖k - cK‖ ^ 2 = 7 / 16) ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → ⟪k₁ - cK, k₂ - cK⟫ = -(1 / 16)) := by
  intro cK
  have hsum_zero : ∑ k ∈ K, (k - cK) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hKcard, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [cK, smul_smul]
    norm_num
  have hnorm : ∀ k₀ ∈ K, ‖k₀ - cK‖ ^ 2 = 7 / 16 := by
    intro k₀ hk₀
    have hvec : (8 : ℝ) • (cK - k₀) = ∑ k ∈ K, (k - k₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hKcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub]
      simp only [cK, smul_smul]
      norm_num
    have hinner_pair : ∀ k₁ ∈ K, ∀ k₂ ∈ K,
        ⟪k₁ - k₀, k₂ - k₀⟫ = if k₁ = k₀ ∨ k₂ = k₀ then 0 else if k₁ = k₂ then 1 else 1 / 2 := by
      intro k₁ hk₁ k₂ hk₂
      split_ifs with h0 h12
      · rcases h0 with rfl | rfl <;> simp
      · subst h12
        rw [real_inner_self_eq_norm_sq]
        have hne : k₁ ≠ k₀ := fun h => h0 (Or.inl h)
        exact norm_sq_sub_eq_one (hKdist k₁ hk₁ k₀ hk₀ hne)
      · have h1 : k₁ ≠ k₀ := fun h => h0 (Or.inl h)
        have h2 : k₂ ≠ k₀ := fun h => h0 (Or.inr h)
        have hd1 := norm_sq_sub_eq_one (hKdist k₁ hk₁ k₀ hk₀ h1)
        have hd2 := norm_sq_sub_eq_one (hKdist k₂ hk₂ k₀ hk₀ h2)
        have hd12 := norm_sq_sub_eq_one (hKdist k₁ hk₁ k₂ hk₂ h12)
        have hsub : (k₁ - k₀) - (k₂ - k₀) = k₁ - k₂ := by abel
        rw [inner_eq_of_norm_sq, hsub, hd1, hd2, hd12]
        norm_num
    have hsq_sum : ‖∑ k ∈ K, (k - k₀)‖ ^ 2 = 28 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have h1 : ∀ k₁ ∈ K, ⟪k₁ - k₀, ∑ k₂ ∈ K, (k₂ - k₀)⟫ = if k₁ = k₀ then 0 else 4 := by
        intro k₁ hk₁
        rw [inner_sum]
        by_cases h10 : k₁ = k₀
        · subst h10; simp
        · rw [if_neg h10]
          have hsum_k₂ : ∑ k₂ ∈ K, ⟪k₁ - k₀, k₂ - k₀⟫ =
              ∑ k₂ ∈ K, (if k₂ = k₀ then (0 : ℝ) else if k₁ = k₂ then 1 else 1 / 2) := by
            refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            rw [hinner_pair k₁ hk₁ k₂ hk₂]
            simp [h10]
          rw [hsum_k₂]
          have hsplit : ∑ k₂ ∈ K, (if k₂ = k₀ then (0 : ℝ) else if k₁ = k₂ then 1 else 1 / 2) =
              ∑ k₂ ∈ K.erase k₀, (if k₁ = k₂ then (1 : ℝ) else 1 / 2) := by
            rw [← Finset.add_sum_erase _ _ hk₀]
            simp only [ite_true, zero_add]
            refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            rw [if_neg (Finset.ne_of_mem_erase hk₂)]
          rw [hsplit]
          have hk₁' : k₁ ∈ K.erase k₀ := Finset.mem_erase.mpr ⟨h10, hk₁⟩
          rw [← Finset.add_sum_erase _ _ hk₁']
          simp only [ite_true]
          have hrest : ∑ k₂ ∈ (K.erase k₀).erase k₁, (if k₁ = k₂ then (1 : ℝ) else 1 / 2) =
              ∑ _k₂ ∈ (K.erase k₀).erase k₁, (1 / 2 : ℝ) := by
            refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            rw [if_neg (Finset.ne_of_mem_erase hk₂).symm]
          rw [hrest, Finset.sum_const, nsmul_eq_mul]
          have hcard2 : ((K.erase k₀).erase k₁).card = 6 := by
            rw [Finset.card_erase_of_mem hk₁', Finset.card_erase_of_mem hk₀, hKcard]
          rw [hcard2]
          norm_num
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.add_sum_erase _ _ hk₀]
      simp only [ite_true, zero_add]
      have hrest : ∑ k₁ ∈ K.erase k₀, (if k₁ = k₀ then (0 : ℝ) else (4 : ℝ)) =
          ∑ _k₁ ∈ K.erase k₀, (4 : ℝ) := by
        refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        rw [if_neg (Finset.ne_of_mem_erase hk₁)]
      rw [hrest, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hk₀, hKcard]
      norm_num
    rw [← hvec, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), mul_pow] at hsq_sum
    have hsym : ‖k₀ - cK‖ = ‖cK - k₀‖ := norm_sub_rev k₀ cK
    rw [hsym]
    linarith
  refine ⟨hsum_zero, hnorm, ?_⟩
  intro k₁ hk₁ k₂ hk₂ hne
  have hsub : (k₁ - cK) - (k₂ - cK) = k₁ - k₂ := by abel
  rw [inner_eq_of_norm_sq, hsub, hnorm k₁ hk₁, hnorm k₂ hk₂, norm_sq_sub_eq_one (hKdist k₁ hk₁ k₂ hk₂ hne)]
  norm_num

private lemma outside_orth_and_norm
    {K : Finset (Space 9)} (hKcard : K.card = 8)
    (hKdist : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1)
    {x : Space 9} (hxK : ∀ k ∈ K, dist x k = 1) :
    let cK : Space 9 := (1 / 8 : ℝ) • ∑ k ∈ K, k
    ‖x - cK‖ ^ 2 = 9 / 16 ∧ ∀ k ∈ K, ⟪x - cK, k - cK⟫ = 0 := by
  intro cK
  obtain ⟨hsum_zero, hnorm, _⟩ := simplex_center_props hKcard hKdist
  have hconst : ∀ k ∈ K, ⟪x - cK, k - cK⟫ = (‖x - cK‖ ^ 2 - 9 / 16) / 2 := by
    intro k hk
    have hsub : (x - cK) - (k - cK) = x - k := by abel
    rw [inner_eq_of_norm_sq, hsub, hnorm k hk, norm_sq_sub_eq_one (hxK k hk)]
    ring
  have hsum : ∑ k ∈ K, ⟪x - cK, k - cK⟫ = 0 := by
    rw [← inner_sum, hsum_zero, inner_zero_right]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hKcard, nsmul_eq_mul] at hsum
  have hnx : ‖x - cK‖ ^ 2 = 9 / 16 := by linarith
  refine ⟨hnx, fun k hk => ?_⟩
  rw [hconst k hk, hnx]
  norm_num

private lemma finrank_orth_le_two
    {K : Finset (Space 9)} (hKcard : K.card = 8)
    (hKdist : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    let cK : Space 9 := (1 / 8 : ℝ) • ∑ k ∈ K, k
    let W : Submodule ℝ (Space 9) := Submodule.span ℝ ((fun k => k - cK) '' (K : Set (Space 9)))
    Module.finrank ℝ Wᗮ ≤ 2 := by
  intro cK W
  obtain ⟨_, hnorm, hpair⟩ := simplex_center_props hKcard hKdist
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k₀, hk₀⟩ := hKne
  let K' : Finset (Space 9) := K.erase k₀
  have hK'card : K'.card = 7 := by
    rw [Finset.card_erase_of_mem hk₀, hKcard]
  have hK'sub : ∀ k ∈ K', k ∈ K := fun k hk => Finset.mem_of_mem_erase hk
  let f : K' → W := fun k =>
    ⟨k.1 - cK, Submodule.subset_span ⟨k.1, hK'sub k.1 k.2, rfl⟩⟩
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum0 : ∑ k : K', g k • (k.1 - cK) = 0 := by
      have := congrArg Subtype.val hg
      simpa [f] using this
    have hnorm0 : ‖∑ k : K', g k • (k.1 - cK)‖ ^ 2 = 0 := by
      rw [hsum0]; simp
    have hexpand : ‖∑ k : K', g k • (k.1 - cK)‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ k : K', (g k) ^ 2 - (1 / 16 : ℝ) * (∑ k : K', g k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have h1 : ∀ k₁ : K',
          ⟪g k₁ • (k₁.1 - cK), ∑ k₂ : K', g k₂ • (k₂.1 - cK)⟫ =
          (1 / 2 : ℝ) * (g k₁) ^ 2 - (1 / 16 : ℝ) * g k₁ * ∑ k₂ : K', g k₂ := by
        intro k₁
        rw [inner_sum]
        have hterm : ∀ k₂ : K',
            ⟪g k₁ • (k₁.1 - cK), g k₂ • (k₂.1 - cK)⟫ =
            (if k₁ = k₂ then (1 / 2 : ℝ) * (g k₁) ^ 2 else 0) - (1 / 16 : ℝ) * g k₁ * g k₂ := by
          intro k₂
          rw [inner_smul_left, inner_smul_right]
          simp only [RCLike.conj_to_real]
          by_cases h12 : k₁ = k₂
          · subst h12
            rw [if_pos rfl, real_inner_self_eq_norm_sq, hnorm k₁.1 (hK'sub k₁.1 k₁.2)]
            ring
          · rw [if_neg h12, hpair k₁.1 (hK'sub k₁.1 k₁.2) k₂.1 (hK'sub k₂.1 k₂.2)
              (fun h => h12 (Subtype.ext h))]
            ring
        rw [Finset.sum_congr rfl fun k₂ _ => hterm k₂, Finset.sum_sub_distrib]
        rw [Finset.sum_ite_eq Finset.univ k₁ (fun _ => (1 / 2 : ℝ) * (g k₁) ^ 2)]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun k₁ _ => h1 k₁, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hcs : (∑ k : K', g k) ^ 2 ≤ 7 * ∑ k : K', (g k) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ∑ i : K', ∑ j : K', (g i - g j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp : ∑ i : K', ∑ j : K', (g i - g j) ^ 2 =
          2 * 7 * (∑ k : K', (g k) ^ 2) - 2 * (∑ k : K', g k) ^ 2 := by
        have h1 : ∀ i : K', ∑ j : K', (g i - g j) ^ 2 =
            7 * (g i) ^ 2 - 2 * g i * (∑ j : K', g j) + ∑ j : K', (g j) ^ 2 := by
          intro i
          have hsub : ∀ j : K', (g i - g j) ^ 2 = (g i) ^ 2 - 2 * g i * g j + (g j) ^ 2 := fun j => by ring
          rw [Finset.sum_congr rfl fun j _ => hsub j, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hK'card, nsmul_eq_mul, ← Finset.mul_sum]
          norm_num
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_coe, hK'card, nsmul_eq_mul]
        ring
      linarith
    have hsum_sq_le : ∑ k : K', (g k) ^ 2 ≤ 0 := by
      linarith
    have hsum_sq_eq : ∑ k : K', (g k) ^ 2 = 0 :=
      le_antisymm hsum_sq_le (Finset.sum_nonneg fun k _ => sq_nonneg (g k))
    intro k
    have hk0 : (g k) ^ 2 = 0 := by
      have hle : (g k) ^ 2 ≤ ∑ j : K', (g j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (g j)) (Finset.mem_univ k)
      nlinarith [sq_nonneg (g k)]
    exact sq_eq_zero_iff.mp hk0
  have hrankW : 7 ≤ Module.finrank ℝ W := by
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hK'card] at h
    exact h
  have hadd := Submodule.finrank_add_finrank_orthogonal W
  have hdim9 : Module.finrank ℝ (Space 9) = 9 := by
    simp [Space]
  omega

private lemma no_deg_two_in_orth
    {W : Submodule ℝ (Space 9)} (hdim : Module.finrank ℝ Wᗮ ≤ 2)
    {a b c : Space 9} (haW : a ∈ Wᗮ) (hbW : b ∈ Wᗮ) (hcW : c ∈ Wᗮ)
    (hna : ‖a‖ ^ 2 = 9 / 16) (hnb : ‖b‖ ^ 2 = 9 / 16) (hnc : ‖c‖ ^ 2 = 9 / 16)
    (hab : ‖a - b‖ ^ 2 = 1) (hac : ‖a - c‖ ^ 2 = 1) (hbc : ‖b - c‖ ^ 2 ≤ 1) :
    b = c := by
  have hiab : ⟪a, b⟫ = 1 / 16 := by
    rw [inner_eq_of_norm_sq, hna, hnb, hab]; norm_num
  have hiac : ⟪a, c⟫ = 1 / 16 := by
    rw [inner_eq_of_norm_sq, hna, hnc, hac]; norm_num
  let bPerp : Space 9 := b - (1 / 9 : ℝ) • a
  let cPerp : Space 9 := c - (1 / 9 : ℝ) • a
  have hbPerpW : bPerp ∈ Wᗮ := Wᗮ.sub_mem hbW (Wᗮ.smul_mem _ haW)
  have hcPerpW : cPerp ∈ Wᗮ := Wᗮ.sub_mem hcW (Wᗮ.smul_mem _ haW)
  have habp : ⟪a, bPerp⟫ = 0 := by
    simp only [bPerp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hiab, hna]
    norm_num
  have hacp : ⟪a, cPerp⟫ = 0 := by
    simp only [cPerp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hiac, hna]
    norm_num
  have hnbp : ‖bPerp‖ ^ 2 = 5 / 9 := by
    have h := norm_sub_sq_real b ((1 / 9 : ℝ) • a)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9), mul_pow,
        inner_smul_right, real_inner_comm, hiab, hna, hnb] at h
    linarith
  have hncp : ‖cPerp‖ ^ 2 = 5 / 9 := by
    have h := norm_sub_sq_real c ((1 / 9 : ℝ) • a)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9), mul_pow,
        inner_smul_right, real_inner_comm, hiac, hna, hnc] at h
    linarith
  let vecs : Fin 3 → Wᗮ := ![⟨a, haW⟩, ⟨bPerp, hbPerpW⟩, ⟨cPerp, hcPerpW⟩]
  have hdep : ¬ LinearIndependent ℝ vecs := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hgsum, i₀, hi₀⟩ := hdep
  have hcomb : g 0 • a + g 1 • bPerp + g 2 • cPerp = 0 := by
    have hval := congrArg Subtype.val hgsum
    simp only [Fin.sum_univ_three, vecs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ZeroMemClass.coe_zero] at hval
    exact hval
  have hg0 : g 0 = 0 := by
    have hinner0 : ⟪a, g 0 • a + g 1 • bPerp + g 2 • cPerp⟫ = 0 := by
      rw [hcomb, inner_zero_right]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hna, habp, hacp] at hinner0
    linarith
  have hbc0 : g 1 • bPerp + g 2 • cPerp = 0 := by
    rw [hg0, zero_smul, zero_add] at hcomb
    exact hcomb
  have hnorm_eq : (g 1) ^ 2 * (5 / 9 : ℝ) = (g 2) ^ 2 * (5 / 9 : ℝ) := by
    have h1 : g 1 • bPerp = -(g 2 • cPerp) := eq_neg_of_add_eq_zero_left hbc0
    have h2 : ‖g 1 • bPerp‖ ^ 2 = ‖-(g 2 • cPerp)‖ ^ 2 := congrArg (fun v => ‖v‖ ^ 2) h1
    rw [norm_neg, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, hnbp, hncp] at h2
    exact h2
  have hg_sq : (g 1) ^ 2 = (g 2) ^ 2 := by linarith
  have hg1_ne : g 1 ≠ 0 := by
    intro h1
    have h2 : g 2 = 0 := by nlinarith
    fin_cases i₀
    · exact hi₀ hg0
    · exact hi₀ h1
    · exact hi₀ h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg_sq with h12 | h12
  · have hsum0 : g 1 • (bPerp + cPerp) = 0 := by
      rw [smul_add]
      conv_lhs => rhs; rw [h12]
      exact hbc0
    have hperp_neg : bPerp + cPerp = 0 := (smul_eq_zero.mp hsum0).resolve_left hg1_ne
    have hc_eq : cPerp = -bPerp := eq_neg_of_add_eq_zero_right hperp_neg
    have hdiff : b - c = (2 : ℝ) • bPerp := by
      have : b - c = bPerp - cPerp := by simp only [bPerp, cPerp]; abel
      rw [this, hc_eq, sub_neg_eq_add, two_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, hnbp] at hbc
    linarith
  · have h21 : g 2 = -g 1 := by linarith
    have hsub0 : g 1 • (bPerp - cPerp) = 0 := by
      rw [smul_sub, sub_eq_add_neg, ← neg_smul, ← h21]; exact hbc0
    have hperp_eq : bPerp = cPerp := sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left hg1_ne)
    have : b - c = bPerp - cPerp := by simp only [bPerp, cPerp]; abel
    rw [hperp_eq, sub_self] at this
    exact sub_eq_zero.mp this

end Mo196319H1Proof

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1.H1 := by
  intro F hFdiam ⟨K, hKF, hKcard, hKdist, hFKdist⟩
  let cK : Space 9 := (1 / 8 : ℝ) • ∑ k ∈ K, k
  let W : Submodule ℝ (Space 9) := Submodule.span ℝ ((fun k => k - cK) '' (K : Set (Space 9)))
  have hdim : Module.finrank ℝ Wᗮ ≤ 2 :=
    Mo196319H1Proof.finrank_orth_le_two hKcard hKdist
  have hout : ∀ x ∈ F \ K, x - cK ∈ Wᗮ ∧ ‖x - cK‖ ^ 2 = 9 / 16 := by
    intro x hx
    obtain ⟨hnx, horth⟩ := Mo196319H1Proof.outside_orth_and_norm hKcard hKdist (hFKdist x hx)
    refine ⟨?_, hnx⟩
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, hk, rfl⟩
      rw [real_inner_comm]
      exact horth k hk
    · simp
    · intro u₁ u₂ _ _ hu₁ hu₂
      rw [inner_add_left, hu₁, hu₂, add_zero]
    · intro r u _ hu
      rw [inner_smul_left, hu, mul_zero]
  have hdeg1 : ∀ a ∈ F \ K, ∀ b ∈ F \ K, ∀ c ∈ F \ K,
      dist a b = 1 → dist a c = 1 → b = c := by
    intro a ha b hb c hc hab hac
    have ha' := hout a ha
    have hb' := hout b hb
    have hc' := hout c hc
    have hsub_ab : (a - cK) - (b - cK) = a - b := by abel
    have hsub_ac : (a - cK) - (c - cK) = a - c := by abel
    have hsub_bc : (b - cK) - (c - cK) = b - c := by abel
    have hbc_dist : dist b c ≤ 1 := hFdiam b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1
    have heq := Mo196319H1Proof.no_deg_two_in_orth hdim ha'.1 hb'.1 hc'.1 ha'.2 hb'.2 hc'.2
      (by rw [hsub_ab]; exact Mo196319H1Proof.norm_sq_sub_eq_one hab)
      (by rw [hsub_ac]; exact Mo196319H1Proof.norm_sq_sub_eq_one hac)
      (by rw [hsub_bc]; exact Mo196319H1Proof.norm_sq_sub_le_one hbc_dist)
    exact sub_left_inj.mp heq
  let eK : ↥K ≃ Fin 8 := (Fintype.equivFin ↥K).trans (finCongr (by rw [Fintype.card_coe, hKcard]))
  let Out : Finset (Space 9) := F \ K
  let eOut := Fintype.equivFin ↥Out
  let col : Space 9 → Fin 10 := fun x =>
    if hxK : x ∈ K then
      ⟨(eK ⟨x, hxK⟩).val, by omega⟩
    else if hxOut : x ∈ Out then
      if ∃ y : ↥Out, dist x y.1 = 1 ∧ (eOut y).val < (eOut ⟨x, hxOut⟩).val then
        ⟨9, by omega⟩
      else
        ⟨8, by omega⟩
    else
      ⟨0, by omega⟩
  refine ⟨col, ?_⟩
  intro x hx y hy hxy
  by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
  · simp only [col, hxK, hyK, ↓reduceDIte]
    intro heq
    have hval : (eK ⟨x, hxK⟩).val = (eK ⟨y, hyK⟩).val := by simpa [Fin.ext_iff] using heq
    have hsub : (⟨x, hxK⟩ : ↥K) = ⟨y, hyK⟩ := eK.injective (Fin.ext hval)
    have hxeq : x = y := congrArg Subtype.val hsub
    rw [hxeq, dist_self] at hxy
    norm_num at hxy
  · have hyOut : y ∈ Out := Finset.mem_sdiff.mpr ⟨hy, hyK⟩
    simp only [col, hxK, hyK, hyOut, ↓reduceDIte]
    have hlt : (eK ⟨x, hxK⟩).val < 8 := (eK ⟨x, hxK⟩).isLt
    split_ifs <;> intro heq <;> simp only [Fin.ext_iff] at heq <;> omega
  · have hxOut : x ∈ Out := Finset.mem_sdiff.mpr ⟨hx, hxK⟩
    simp only [col, hxK, hyK, hxOut, ↓reduceDIte]
    have hlt : (eK ⟨y, hyK⟩).val < 8 := (eK ⟨y, hyK⟩).isLt
    split_ifs <;> intro heq <;> simp only [Fin.ext_iff] at heq <;> omega
  · have hxOut : x ∈ Out := Finset.mem_sdiff.mpr ⟨hx, hxK⟩
    have hyOut : y ∈ Out := Finset.mem_sdiff.mpr ⟨hy, hyK⟩
    have hne : x ≠ y := by
      intro h
      rw [h, dist_self] at hxy
      norm_num at hxy
    have hidx_ne : (eOut ⟨x, hxOut⟩).val ≠ (eOut ⟨y, hyOut⟩).val := by
      intro heq
      exact hne (congrArg Subtype.val (eOut.injective (Fin.ext heq)))
    simp only [col, hxK, hyK, hxOut, hyOut, ↓reduceDIte]
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have hy9 : ∃ z : ↥Out, dist y z.1 = 1 ∧ (eOut z).val < (eOut ⟨y, hyOut⟩).val :=
        ⟨⟨x, hxOut⟩, by rwa [dist_comm], hlt⟩
      have hx8 : ¬ ∃ z : ↥Out, dist x z.1 = 1 ∧ (eOut z).val < (eOut ⟨x, hxOut⟩).val := by
        rintro ⟨⟨z, hzOut⟩, hxz, hzlt⟩
        have hzy : z = y := hdeg1 x hxOut z hzOut y hyOut hxz hxy
        subst hzy
        omega
      rw [if_neg hx8, if_pos hy9]
      intro heq
      simp only [Fin.ext_iff] at heq
      omega
    · have hx9 : ∃ z : ↥Out, dist x z.1 = 1 ∧ (eOut z).val < (eOut ⟨x, hxOut⟩).val :=
        ⟨⟨y, hyOut⟩, hxy, hgt⟩
      have hy8 : ¬ ∃ z : ↥Out, dist y z.1 = 1 ∧ (eOut z).val < (eOut ⟨y, hyOut⟩).val := by
        rintro ⟨⟨z, hzOut⟩, hyz, hzlt⟩
        have hzx : z = x := hdeg1 y hyOut z hzOut x hxOut hyz (by rwa [dist_comm])
        subst hzx
        omega
      rw [if_pos hx9, if_neg hy8]
      intro heq
      simp only [Fin.ext_iff] at heq
      omega

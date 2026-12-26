import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
Proof of mo-379489.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1:
Regularization of rectangular prism Convex Wolff tube families via
probabilistic thinning over a finite canonical prism net and maximal
delta-separation.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal BigOperators

private abbrev Space3 := Space 3
private abbrev Dir3 := Direction 3

private def tube (r : ℝ) (p : Dir3 × Space3) : Set Space3 :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space3)) ≤ r}

private def prism (U : Space3 ≃ₗᵢ[ℝ] Space3) (x₀ : Space3) (a₀ a₁ a₂ : ℝ) : Set Space3 :=
  (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}

private def bernW {α : Type*} [DecidableEq α] (T : Finset α) (q : ℝ) (S : Finset α) : ℝ :=
  q ^ S.card * (1 - q) ^ (T \ S).card

private lemma bernW_nonneg {α : Type*} [DecidableEq α] (T : Finset α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (S : Finset α) :
    0 ≤ bernW T q S := by
  unfold bernW
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

private lemma sum_powerset_bern {α : Type*} [DecidableEq α] (T A : Finset α) (q r : ℝ) :
    ∑ S ∈ T.powerset, bernW T q S * r ^ (S ∩ A).card = (1 - q + r * q) ^ (T ∩ A).card := by
  induction T using Finset.induction_on with
  | empty =>
    simp [bernW]
  | @insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h1 : ∑ S ∈ T.powerset, bernW (insert a T) q S * r ^ (S ∩ A).card =
        (1 - q) * ∑ S ∈ T.powerset, bernW T q S * r ^ (S ∩ A).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      have hsdiff : insert a T \ S = insert a (T \ S) := Finset.insert_sdiff_of_notMem T haS
      have haTs : a ∉ T \ S := fun h => ha (Finset.mem_sdiff.mp h).1
      unfold bernW
      rw [hsdiff, Finset.card_insert_of_notMem haTs, pow_succ]
      ring
    by_cases haA : a ∈ A
    · have h2 : ∑ S ∈ T.powerset, bernW (insert a T) q (insert a S) * r ^ (insert a S ∩ A).card =
          (r * q) * ∑ S ∈ T.powerset, bernW T q S * r ^ (S ∩ A).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        have haSA : a ∉ S ∩ A := fun h => haS (Finset.mem_inter.mp h).1
        have hsdiff : insert a T \ insert a S = T \ S := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxT, hne⟩
            · exact False.elim (hne (Or.inl rfl))
            · exact ⟨hxT, fun hxS => hne (Or.inr hxS)⟩
          · rintro ⟨hxT, hxS⟩
            refine ⟨Or.inr hxT, ?_⟩
            rintro (rfl | hx)
            · exact ha hxT
            · exact hxS hx
        have hinter : insert a S ∩ A = insert a (S ∩ A) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hxA⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxA⟩
          · rintro (rfl | ⟨hxS, hxA⟩)
            · exact ⟨Or.inl rfl, haA⟩
            · exact ⟨Or.inr hxS, hxA⟩
        unfold bernW
        rw [Finset.card_insert_of_notMem haS, hsdiff, hinter,
          Finset.card_insert_of_notMem haSA, pow_succ, pow_succ]
        ring
      have hTA : insert a T ∩ A = insert a (T ∩ A) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxT, hxA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxT, hxA⟩
        · rintro (rfl | ⟨hxT, hxA⟩)
          · exact ⟨Or.inl rfl, haA⟩
          · exact ⟨Or.inr hxT, hxA⟩
      have haTA : a ∉ T ∩ A := fun h => ha (Finset.mem_inter.mp h).1
      rw [h1, h2, ih, hTA, Finset.card_insert_of_notMem haTA, pow_succ]
      ring
    · have h2 : ∑ S ∈ T.powerset, bernW (insert a T) q (insert a S) * r ^ (insert a S ∩ A).card =
          q * ∑ S ∈ T.powerset, bernW T q S * r ^ (S ∩ A).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        have hsdiff : insert a T \ insert a S = T \ S := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxT, hne⟩
            · exact False.elim (hne (Or.inl rfl))
            · exact ⟨hxT, fun hxS => hne (Or.inr hxS)⟩
          · rintro ⟨hxT, hxS⟩
            refine ⟨Or.inr hxT, ?_⟩
            rintro (rfl | hx)
            · exact ha hxT
            · exact hxS hx
        have hinter : insert a S ∩ A = S ∩ A := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hxA⟩
            · exact False.elim (haA hxA)
            · exact ⟨hxS, hxA⟩
          · rintro ⟨hxS, hxA⟩
            exact ⟨Or.inr hxS, hxA⟩
        unfold bernW
        rw [Finset.card_insert_of_notMem haS, hsdiff, hinter, pow_succ]
        ring
      have hTA : insert a T ∩ A = T ∩ A := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxT, hxA⟩
          · exact False.elim (haA hxA)
          · exact ⟨hxT, hxA⟩
        · rintro ⟨hxT, hxA⟩
          exact ⟨Or.inr hxT, hxA⟩
      rw [h1, h2, ih, hTA]
      ring

private lemma sum_bernW {α : Type*} [DecidableEq α] (T : Finset α) (q : ℝ) :
    ∑ S ∈ T.powerset, bernW T q S = 1 := by
  have h := sum_powerset_bern T T q 1
  simpa using h

private lemma log_four_sub_one_ge : (1 : ℝ) / 4 ≤ Real.log 4 - 1 := by
  have h1 : (5 : ℝ) / 4 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)]
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (5 / 4 : ℝ) ^ (4 : ℕ) < (4 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h5 : (4 : ℕ) * ((5 : ℝ) / 4) = (5 : ℕ) * (1 : ℝ) := by norm_num
      rw [h5, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := by gcongr
        _ < (4 : ℝ) ^ 4 := by norm_num
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow)
  linarith

private lemma one_sub_log_two_ge : (1 : ℝ) / 4 ≤ 1 - Real.log 2 := by
  have h1 : Real.log 2 ≤ (3 : ℝ) / 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2 : ℝ) ^ (4 : ℕ) < Real.exp (3 / 4 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h3 : (4 : ℕ) * ((3 : ℝ) / 4) = (3 : ℕ) * (1 : ℝ) := by norm_num
      rw [h3, Real.exp_nat_mul]
      calc (2 : ℝ) ^ 4 < (2.71 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := by gcongr
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hpow)
  linarith

private lemma chernoff_upper {α : Type*} [DecidableEq α] (T A : Finset α) {q μ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hAT : A ⊆ T) (hμ : 0 ≤ μ) (hmean : q * (A.card : ℝ) ≤ μ) :
    ∑ S ∈ T.powerset with 2 * μ < ((S ∩ A).card : ℝ), bernW T q S ≤ Real.exp (-μ / 4) := by
  have hmgf : ∑ S ∈ T.powerset, bernW T q S * (2 : ℝ) ^ (S ∩ A).card ≤ Real.exp μ := by
    rw [sum_powerset_bern, Finset.inter_eq_right.mpr hAT]
    have h1q : 1 - q + 2 * q = q + 1 := by ring
    rw [h1q]
    calc (q + 1) ^ A.card
        ≤ (Real.exp q) ^ A.card := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp q) _
      _ = Real.exp ((A.card : ℝ) * q) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (q * (A.card : ℝ)) := by ring_nf
      _ ≤ Real.exp μ := Real.exp_le_exp.mpr hmean
  have hmarkov : Real.exp (Real.log 4 * μ) *
      (∑ S ∈ T.powerset with 2 * μ < ((S ∩ A).card : ℝ), bernW T q S) ≤
      ∑ S ∈ T.powerset, bernW T q S * (2 : ℝ) ^ (S ∩ A).card := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ T.powerset with 2 * μ < ((S ∩ A).card : ℝ),
            Real.exp (Real.log 4 * μ) * bernW T q S
        ≤ ∑ S ∈ T.powerset with 2 * μ < ((S ∩ A).card : ℝ),
            bernW T q S * (2 : ℝ) ^ (S ∩ A).card := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hge : 2 * μ ≤ ((S ∩ A).card : ℝ) := le_of_lt (Finset.mem_filter.mp hS).2
          have hexp : Real.exp (Real.log 4 * μ) ≤ (2 : ℝ) ^ (S ∩ A).card := by
            have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
            calc Real.exp (Real.log 4 * μ)
                = (4 : ℝ) ^ μ := by rw [Real.rpow_def_of_pos (by norm_num)]
              _ = (2 : ℝ) ^ (2 * μ) := by
                  rw [h4, ← Real.rpow_mul (by norm_num)]
              _ ≤ (2 : ℝ) ^ ((S ∩ A).card : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hge
              _ = (2 : ℝ) ^ (S ∩ A).card := Real.rpow_natCast 2 _
          have hw := bernW_nonneg T hq0 hq1 S
          rw [mul_comm (Real.exp _)]
          exact mul_le_mul_of_nonneg_left hexp hw
      _ ≤ ∑ S ∈ T.powerset, bernW T q S * (2 : ℝ) ^ (S ∩ A).card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => ?_
          exact mul_nonneg (bernW_nonneg T hq0 hq1 S) (by positivity)
  have hdiv : ∑ S ∈ T.powerset with 2 * μ < ((S ∩ A).card : ℝ), bernW T q S ≤
      Real.exp μ / Real.exp (Real.log 4 * μ) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmarkov.trans hmgf
  refine hdiv.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have h := log_four_sub_one_ge
  nlinarith

private lemma chernoff_lower {α : Type*} [DecidableEq α] (T : Finset α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let M := q * (T.card : ℝ)
    ∑ S ∈ T.powerset with (S.card : ℝ) < M / 2, bernW T q S ≤ Real.exp (-M / 8) := by
  intro M
  have hM : 0 ≤ M := mul_nonneg hq0 (Nat.cast_nonneg _)
  have hmgf : ∑ S ∈ T.powerset, bernW T q S * ((1 : ℝ) / 2) ^ S.card ≤ Real.exp (-M / 2) := by
    have h := sum_powerset_bern T T q ((1 : ℝ) / 2)
    have hsimp : ∑ S ∈ T.powerset, bernW T q S * ((1 : ℝ) / 2) ^ S.card =
        (1 - q / 2) ^ T.card := by
      have h1 : ∀ S ∈ T.powerset, S ∩ T = S := fun S hS =>
        Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)
      have hsum_eq : ∑ S ∈ T.powerset, bernW T q S * ((1 : ℝ) / 2) ^ S.card =
          ∑ S ∈ T.powerset, bernW T q S * ((1 : ℝ) / 2) ^ (S ∩ T).card :=
        Finset.sum_congr rfl fun S hS => by rw [h1 S hS]
      rw [hsum_eq, h, Finset.inter_self]
      ring_nf
    rw [hsimp]
    calc (1 - q / 2) ^ T.card
        ≤ (Real.exp (-q / 2)) ^ T.card := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          linarith [Real.add_one_le_exp (-q / 2)]
      _ = Real.exp ((T.card : ℝ) * (-q / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-M / 2) := by dsimp [M]; ring_nf
  have hmarkov : Real.exp (-Real.log 2 * (M / 2)) *
      (∑ S ∈ T.powerset with (S.card : ℝ) < M / 2, bernW T q S) ≤
      ∑ S ∈ T.powerset, bernW T q S * ((1 : ℝ) / 2) ^ S.card := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ T.powerset with (S.card : ℝ) < M / 2,
            Real.exp (-Real.log 2 * (M / 2)) * bernW T q S
        ≤ ∑ S ∈ T.powerset with (S.card : ℝ) < M / 2,
            bernW T q S * ((1 : ℝ) / 2) ^ S.card := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hle : (S.card : ℝ) ≤ M / 2 := le_of_lt (Finset.mem_filter.mp hS).2
          have hexp : Real.exp (-Real.log 2 * (M / 2)) ≤ ((1 : ℝ) / 2) ^ S.card := by
            have hhalf : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
              rw [one_div, Real.log_inv]
            calc Real.exp (-Real.log 2 * (M / 2))
                = ((1 : ℝ) / 2) ^ (M / 2) := by
                  rw [Real.rpow_def_of_pos (by norm_num), hhalf]
              _ ≤ ((1 : ℝ) / 2) ^ (S.card : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hle
              _ = ((1 : ℝ) / 2) ^ S.card := Real.rpow_natCast _ _
          have hw := bernW_nonneg T hq0 hq1 S
          rw [mul_comm (Real.exp _)]
          exact mul_le_mul_of_nonneg_left hexp hw
      _ ≤ ∑ S ∈ T.powerset, bernW T q S * ((1 : ℝ) / 2) ^ S.card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => ?_
          exact mul_nonneg (bernW_nonneg T hq0 hq1 S) (by positivity)
  have hdiv : ∑ S ∈ T.powerset with (S.card : ℝ) < M / 2, bernW T q S ≤
      Real.exp (-M / 2) / Real.exp (-Real.log 2 * (M / 2)) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmarkov.trans hmgf
  refine hdiv.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have h := one_sub_log_two_ge
  nlinarith

private lemma exists_maximal_sep_subset (T : Finset (Dir3 × Space3)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Tsep ⊆ T,
      (∀ p ∈ Tsep, ∀ q ∈ Tsep, p ≠ q →
        δ ≤ dist (p.1 : Space3) (q.1 : Space3) ∨ δ ≤ dist p.2 q.2) ∧
      (∀ q ∈ T, ∃ p ∈ Tsep, dist (q.1 : Space3) (p.1 : Space3) < δ ∧ dist q.2 p.2 < δ) := by
  classical
  let IsSep : Finset (Dir3 × Space3) → Prop := fun S =>
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      δ ≤ dist (p.1 : Space3) (q.1 : Space3) ∨ δ ≤ dist p.2 q.2
  let ℱ := T.powerset.filter IsSep
  have hne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T, by simp [IsSep]⟩⟩
  obtain ⟨Tsep, hTsepℱ, hmax⟩ := Finset.exists_max_image ℱ Finset.card hne
  have hTsep_sub : Tsep ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hTsepℱ).1
  have hTsep_sep : IsSep Tsep := (Finset.mem_filter.mp hTsepℱ).2
  refine ⟨Tsep, hTsep_sub, hTsep_sep, ?_⟩
  intro q hq
  by_contra hno
  push Not at hno
  have hqnot : q ∉ Tsep := by
    intro hqmem
    have h := hno q hqmem
    rw [dist_self] at h
    have hle := h hδ
    rw [dist_self] at hle
    linarith
  have hins_sep : IsSep (insert q Tsep) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact False.elim (hab rfl)
    · by_cases h1 : δ ≤ dist (a.1 : Space3) (b.1 : Space3)
      · exact Or.inl h1
      · exact Or.inr (hno b hb' (lt_of_not_ge h1))
    · by_cases h1 : δ ≤ dist (b.1 : Space3) (a.1 : Space3)
      · exact Or.inl (by rwa [dist_comm])
      · exact Or.inr (by rw [dist_comm]; exact hno a ha' (lt_of_not_ge h1))
    · exact hTsep_sep a ha' b hb' hab
  have hins_mem : insert q Tsep ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hq hTsep_sub), hins_sep⟩
  have hle := hmax (insert q Tsep) hins_mem
  rw [Finset.card_insert_of_notMem hqnot] at hle
  omega

private lemma tube_subset_prism_of_near (p : Dir3 × Space3) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    ∃ (U : Space3 ≃ₗᵢ[ℝ] Space3) (x₀ : Space3),
      ∀ q : Dir3 × Space3,
        dist (q.1 : Space3) (p.1 : Space3) ≤ r → dist q.2 p.2 ≤ r →
        tube δ q ⊆ prism U x₀ (1 + 2 * (δ + 2 * r)) (2 * (δ + 2 * r)) (2 * (δ + 2 * r)) := by
  have hv_norm : ‖(p.1 : Space3)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using p.1.2
  have horth : Orthonormal ℝ (({(0 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => (p.1 : Space3))) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact hv_norm
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
      have hi0 : i = 0 := hi
      have hj0 : j = 0 := hj
      exact False.elim (hne (Subtype.ext (hi0.trans hj0.symm)))
  have hcard : Module.finrank ℝ Space3 = Fintype.card (Fin 3) := by
    simp [Space3, Space]
  obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0_eq : b 0 = (p.1 : Space3) := hb0 0 (Set.mem_singleton 0)
  let U : Space3 ≃ₗᵢ[ℝ] Space3 := b.repr.symm
  let ρ : ℝ := δ + 2 * r
  let x₀ : Space3 := p.2 - U (WithLp.equiv 2 (Fin 3 → ℝ) |>.symm (fun _ => ρ))
  refine ⟨U, x₀, ?_⟩
  intro q hq1 hq2 x hx
  rcases hx with ⟨t, ht, hdist⟩
  have hxt : dist x (p.2 + t • (p.1 : Space3)) ≤ ρ := by
    have hstep : dist (q.2 + t • (q.1 : Space3)) (p.2 + t • (p.1 : Space3)) ≤ 2 * r := by
      rw [dist_eq_norm]
      have hrewrite : (q.2 + t • (q.1 : Space3)) - (p.2 + t • (p.1 : Space3)) =
          (q.2 - p.2) + t • ((q.1 : Space3) - (p.1 : Space3)) := by module
      rw [hrewrite]
      calc ‖(q.2 - p.2) + t • ((q.1 : Space3) - (p.1 : Space3))‖
          ≤ ‖q.2 - p.2‖ + ‖t • ((q.1 : Space3) - (p.1 : Space3))‖ := norm_add_le _ _
        _ = dist q.2 p.2 + |t| * dist (q.1 : Space3) (p.1 : Space3) := by
            rw [norm_smul, Real.norm_eq_abs, dist_eq_norm, dist_eq_norm]
        _ ≤ r + 1 * r := by
            have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
            have hmul : |t| * dist (q.1 : Space3) (p.1 : Space3) ≤ 1 * r :=
              mul_le_mul ht_abs hq1 dist_nonneg zero_le_one
            linarith
        _ = 2 * r := by ring
    exact (dist_triangle x (q.2 + t • (q.1 : Space3)) (p.2 + t • (p.1 : Space3))).trans (by linarith)
  refine ⟨U.symm (x - x₀), ?_, by simp⟩
  have hcoord : ∀ i : Fin 3,
      (U.symm (x - x₀)) i = inner ℝ (b i) (x - (p.2 + t • (p.1 : Space3))) +
        t * inner ℝ (b i) (b 0) + ρ := by
    intro i
    have hU : U.symm (x - x₀) = b.repr (x - p.2) + (WithLp.equiv 2 (Fin 3 → ℝ) |>.symm (fun _ => ρ)) := by
      have hsub : x - x₀ = (x - p.2) + U (WithLp.equiv 2 (Fin 3 → ℝ) |>.symm (fun _ => ρ)) := by
        dsimp [x₀]; abel
      rw [hsub, map_add, LinearIsometryEquiv.symm_apply_apply]
      rfl
    rw [hU]
    change b.repr (x - p.2) i + ρ = _
    rw [b.repr_apply_apply]
    have hdecomp : x - p.2 = (x - (p.2 + t • (p.1 : Space3))) + t • b 0 := by
      rw [hb0_eq]; abel
    rw [hdecomp, inner_add_right, inner_smul_right]
  have hbound : ∀ i : Fin 3, |inner ℝ (b i) (x - (p.2 + t • (p.1 : Space3)))| ≤ ρ := by
    intro i
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    calc |inner ℝ (b i) (x - (p.2 + t • (p.1 : Space3)))|
        ≤ ‖b i‖ * ‖x - (p.2 + t • (p.1 : Space3))‖ := abs_real_inner_le_norm _ _
      _ = dist x (p.2 + t • (p.1 : Space3)) := by rw [hbi, one_mul, dist_eq_norm]
      _ ≤ ρ := hxt
  have h0 : (U.symm (x - x₀)) 0 ∈ Icc 0 (1 + 2 * ρ) := by
    rw [hcoord 0, real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, mul_one]
    have hb := abs_le.mp (hbound 0)
    constructor <;> linarith [ht.1, ht.2, hb.1, hb.2]
  have h1 : (U.symm (x - x₀)) 1 ∈ Icc 0 (2 * ρ) := by
    rw [hcoord 1, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero, add_zero]
    have hb := abs_le.mp (hbound 1)
    constructor <;> linarith [hb.1, hb.2]
  have h2 : (U.symm (x - x₀)) 2 ∈ Icc 0 (2 * ρ) := by
    rw [hcoord 2, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero, add_zero]
    have hb := abs_le.mp (hbound 2)
    constructor <;> linarith [hb.1, hb.2]
  exact ⟨h0, h1, h2⟩

private lemma shrink_prism_in_ball {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (x₀ : Space3) (a₀ a₁ a₂ : ℝ)
    (T' : Finset (Dir3 × Space3)) (hT'ne : T'.Nonempty)
    (hT'bd : ∀ p ∈ T', ‖p.2‖ ≤ 2)
    (hT'in : ∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) :
    ∃ (m M : Fin 3 → ℝ),
      (∀ i, -4 ≤ m i) ∧ (∀ i, M i ≤ 4) ∧ (∀ i, m i ≤ M i) ∧
      (∀ i, 2 * δ ≤ M i - m i) ∧
      (M 0 - m 0 ≤ a₀ ∧ M 1 - m 1 ≤ a₁ ∧ M 2 - m 2 ≤ a₂) ∧
      2 * δ ^ 2 ≤ (M 0 - m 0) * (M 1 - m 1) * (M 2 - m 2) ∧
      (∀ p ∈ T', ∀ x ∈ tube δ p,
        ‖x‖ ≤ 4 ∧ ∀ i : Fin 3,
          m i ≤ inner ℝ (U (EuclideanSpace.single i (1 : ℝ))) x ∧
          inner ℝ (U (EuclideanSpace.single i (1 : ℝ))) x ≤ M i) := by
  have he_norm : ∀ i : Fin 3, ‖(EuclideanSpace.single i (1 : ℝ) : Space3)‖ = 1 := by
    intro i
    simpa using (EuclideanSpace.orthonormal_single (ι := Fin 3) (𝕜 := ℝ)).1 i
  obtain ⟨p₀, hp₀⟩ := hT'ne
  let S : Set Space3 := {x ∈ prism U x₀ a₀ a₁ a₂ | ‖x‖ ≤ 4}
  have hT'subS : ∀ p ∈ T', tube δ p ⊆ S := by
    intro p hp x hx
    refine ⟨hT'in p hp hx, ?_⟩
    rcases hx with ⟨t, ht, hdist⟩
    have hv : ‖(p.1 : Space3)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using p.1.2
    have h1 : ‖x‖ ≤ dist x (p.2 + t • (p.1 : Space3)) + ‖p.2 + t • (p.1 : Space3)‖ := by
      rw [dist_eq_norm]
      simpa using norm_le_norm_sub_add x (p.2 + t • (p.1 : Space3))
    have h2 : ‖p.2 + t • (p.1 : Space3)‖ ≤ ‖p.2‖ + |t| * ‖(p.1 : Space3)‖ := by
      calc ‖p.2 + t • (p.1 : Space3)‖
          ≤ ‖p.2‖ + ‖t • (p.1 : Space3)‖ := norm_add_le _ _
        _ = ‖p.2‖ + |t| * ‖(p.1 : Space3)‖ := by rw [norm_smul, Real.norm_eq_abs]
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hpbd := hT'bd p hp
    rw [hv, mul_one] at h2
    linarith
  have hp₀_ball : closedBall p₀.2 δ ⊆ S := by
    intro x hx
    apply hT'subS p₀ hp₀
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa [Metric.mem_closedBall] using hx
  have hp₀_end : p₀.2 + (p₀.1 : Space3) ∈ S := by
    apply hT'subS p₀ hp₀
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp [hδ.le]
  have hp₀_start : p₀.2 ∈ S := hp₀_ball (mem_closedBall_self hδ.le)
  let eU : Fin 3 → Space3 := fun i => U (EuclideanSpace.single i (1 : ℝ))
  have heU_norm : ∀ i : Fin 3, ‖eU i‖ = 1 := fun i => by
    dsimp [eU]; rw [U.norm_map, he_norm i]
  let m : Fin 3 → ℝ := fun i => sInf ((fun x => inner ℝ (eU i) x) '' S)
  let M : Fin 3 → ℝ := fun i => sSup ((fun x => inner ℝ (eU i) x) '' S)
  have hS_ne : ∀ i : Fin 3, ((fun x => inner ℝ (eU i) x) '' S).Nonempty := fun i =>
    ⟨inner ℝ (eU i) p₀.2, p₀.2, hp₀_start, rfl⟩
  have hS_abs : ∀ i : Fin 3, ∀ x ∈ S, |inner ℝ (eU i) x| ≤ 4 := by
    intro i x hx
    calc |inner ℝ (eU i) x|
        ≤ ‖eU i‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [heU_norm i, one_mul]
      _ ≤ 4 := hx.2
  have hS_bddBelow : ∀ i : Fin 3, BddBelow ((fun x => inner ℝ (eU i) x) '' S) := by
    intro i
    refine ⟨-4, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hS_abs i x hx)).1
  have hS_bddAbove : ∀ i : Fin 3, BddAbove ((fun x => inner ℝ (eU i) x) '' S) := by
    intro i
    refine ⟨4, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hS_abs i x hx)).2
  have hm_le : ∀ i : Fin 3, ∀ x ∈ S, m i ≤ inner ℝ (eU i) x := fun i x hx =>
    csInf_le (hS_bddBelow i) ⟨x, hx, rfl⟩
  have hle_M : ∀ i : Fin 3, ∀ x ∈ S, inner ℝ (eU i) x ≤ M i := fun i x hx =>
    le_csSup (hS_bddAbove i) ⟨x, hx, rfl⟩
  have hm_ge_neg4 : ∀ i : Fin 3, -4 ≤ m i := fun i =>
    le_csInf (hS_ne i) (by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hS_abs i x hx)).1)
  have hM_le_4 : ∀ i : Fin 3, M i ≤ 4 := fun i =>
    csSup_le (hS_ne i) (by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hS_abs i x hx)).2)
  have hm_le_M : ∀ i : Fin 3, m i ≤ M i := fun i =>
    (hm_le i p₀.2 hp₀_start).trans (hle_M i p₀.2 hp₀_start)
  have hspan_ge_2d : ∀ i : Fin 3, 2 * δ ≤ M i - m i := by
    intro i
    have hplus : p₀.2 + δ • eU i ∈ S := by
      apply hp₀_ball
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, heU_norm i]
    have hminus : p₀.2 - δ • eU i ∈ S := by
      apply hp₀_ball
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, heU_norm i]
    have hhi := hle_M i _ hplus
    have hlo := hm_le i _ hminus
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heU_norm i] at hhi
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, heU_norm i] at hlo
    linarith
  have hinner_U_eq : ∀ (i : Fin 3) (z : Space3), inner ℝ (eU i) (U z) = z i := by
    intro i z
    dsimp [eU]
    rw [U.inner_map_map, real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  have hspan_le_a : M 0 - m 0 ≤ a₀ ∧ M 1 - m 1 ≤ a₁ ∧ M 2 - m 2 ≤ a₂ := by
    have hbound_i : ∀ (i : Fin 3) (ai : ℝ),
        (∀ x ∈ S, ∃ z : Space3, U z + x₀ = x ∧ z i ∈ Icc 0 ai) → M i - m i ≤ ai := by
      intro i ai hS_in
      have hlo : inner ℝ (eU i) x₀ ≤ m i := by
        refine le_csInf (hS_ne i) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨z, rfl, hz⟩ := hS_in x hx
        dsimp only
        rw [inner_add_right, hinner_U_eq i z]
        linarith [hz.1]
      have hhi : M i ≤ inner ℝ (eU i) x₀ + ai := by
        refine csSup_le (hS_ne i) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨z, rfl, hz⟩ := hS_in x hx
        dsimp only
        rw [inner_add_right, hinner_U_eq i z]
        linarith [hz.2]
      linarith
    refine ⟨hbound_i 0 a₀ ?_, hbound_i 1 a₁ ?_, hbound_i 2 a₂ ?_⟩
    · intro x hx; rcases hx.1 with ⟨z, hz, rfl⟩; exact ⟨z, rfl, hz.1⟩
    · intro x hx; rcases hx.1 with ⟨z, hz, rfl⟩; exact ⟨z, rfl, hz.2.1⟩
    · intro x hx; rcases hx.1 with ⟨z, hz, rfl⟩; exact ⟨z, rfl, hz.2.2⟩
  have hvol_ge : 2 * δ ^ 2 ≤ (M 0 - m 0) * (M 1 - m 1) * (M 2 - m 2) := by
    have hcoord_p1 : ∀ i : Fin 3, |inner ℝ (eU i) (p₀.1 : Space3)| ≤ M i - m i := by
      intro i
      have h1 := hm_le i _ hp₀_start
      have h2 := hle_M i _ hp₀_start
      have h3 := hm_le i _ hp₀_end
      have h4 := hle_M i _ hp₀_end
      rw [inner_add_right] at h3 h4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum_sq : (1 : ℝ) = ∑ i : Fin 3, (inner ℝ (eU i) (p₀.1 : Space3)) ^ 2 := by
      have hv : ‖(p₀.1 : Space3)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using p₀.1.2
      have hnorm_symm : ‖U.symm (p₀.1 : Space3)‖ ^ 2 = 1 := by
        rw [U.symm.norm_map, hv, one_pow]
      rw [← hnorm_symm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : inner ℝ (eU i) (p₀.1 : Space3) = (U.symm (p₀.1 : Space3)) i := by
        have := hinner_U_eq i (U.symm (p₀.1 : Space3))
        simpa using this
      rw [hi, Real.norm_eq_abs, sq_abs]
    have hsq_le : (1 : ℝ) ≤ (M 0 - m 0) ^ 2 + (M 1 - m 1) ^ 2 + (M 2 - m 2) ^ 2 := by
      rw [hsum_sq, Fin.sum_univ_three]
      have h0 : (inner ℝ (eU 0) (p₀.1 : Space3)) ^ 2 ≤ (M 0 - m 0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_p1 0) 2
      have h1 : (inner ℝ (eU 1) (p₀.1 : Space3)) ^ 2 ≤ (M 1 - m 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_p1 1) 2
      have h2 : (inner ℝ (eU 2) (p₀.1 : Space3)) ^ 2 ≤ (M 2 - m 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_p1 2) 2
      linarith
    have hge0 := hspan_ge_2d 0
    have hge1 := hspan_ge_2d 1
    have hge2 := hspan_ge_2d 2
    have hsome : 1 / 2 ≤ M 0 - m 0 ∨ 1 / 2 ≤ M 1 - m 1 ∨ 1 / 2 ≤ M 2 - m 2 := by
      by_contra hlt
      push Not at hlt
      rcases hlt with ⟨h0, h1, h2⟩
      have s0 : (M 0 - m 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
      have s1 : (M 1 - m 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
      have s2 : (M 2 - m 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
      linarith
    rcases hsome with hbig | hbig | hbig
    · calc 2 * δ ^ 2 = (1 / 2) * (2 * δ) * (2 * δ) := by ring
        _ ≤ (M 0 - m 0) * (M 1 - m 1) * (M 2 - m 2) := by
            have hm12 : (2 * δ) * (2 * δ) ≤ (M 1 - m 1) * (M 2 - m 2) :=
              mul_le_mul hge1 hge2 (by positivity) (by linarith)
            calc (1 / 2) * (2 * δ) * (2 * δ) = (1 / 2) * ((2 * δ) * (2 * δ)) := by ring
              _ ≤ (M 0 - m 0) * ((M 1 - m 1) * (M 2 - m 2)) :=
                  mul_le_mul hbig hm12 (by positivity) (by linarith)
              _ = (M 0 - m 0) * (M 1 - m 1) * (M 2 - m 2) := by ring
    · calc 2 * δ ^ 2 = (2 * δ) * (1 / 2) * (2 * δ) := by ring
        _ ≤ (M 0 - m 0) * (M 1 - m 1) * (M 2 - m 2) := by
            have hm01 : (2 * δ) * (1 / 2) ≤ (M 0 - m 0) * (M 1 - m 1) :=
              mul_le_mul hge0 hbig (by norm_num) (by linarith)
            exact mul_le_mul hm01 hge2 (by positivity) (by nlinarith)
    · calc 2 * δ ^ 2 = (2 * δ) * (2 * δ) * (1 / 2) := by ring
        _ ≤ (M 0 - m 0) * (M 1 - m 1) * (M 2 - m 2) := by
            have hm01 : (2 * δ) * (2 * δ) ≤ (M 0 - m 0) * (M 1 - m 1) :=
              mul_le_mul hge0 hge1 (by positivity) (by linarith)
            exact mul_le_mul hm01 hbig (by norm_num) (by nlinarith)
  refine ⟨m, M, hm_ge_neg4, hM_le_4, hm_le_M, hspan_ge_2d, hspan_le_a, hvol_ge, ?_⟩
  intro p hp x hx
  have hxS := hT'subS p hp hx
  exact ⟨hxS.2, fun i => ⟨hm_le i x hxS, hle_M i x hxS⟩⟩

private lemma exists_canonical_prism_net {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ (N : ℕ) (f : Fin N → (Space3 ≃ₗᵢ[ℝ] Space3) × Space3 × ℝ × ℝ × ℝ),
      (N : ℝ) ≤ (202 ^ 9 * 36 ^ 3 * 12 ^ 3 : ℝ) * δ ^ (-15 : ℝ) ∧
      (∀ j : Fin N,
        0 < (f j).2.2.1 ∧ 0 < (f j).2.2.2.1 ∧ 0 < (f j).2.2.2.2 ∧
        2 * δ ^ 2 ≤ (f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2) ∧
      (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (x₀ : Space3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ T' : Finset (Dir3 × Space3), T'.Nonempty →
          (∀ p ∈ T', ‖p.2‖ ≤ 2) →
          (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
          ∃ j : Fin N,
            (∀ p ∈ T', tube δ p ⊆ prism (f j).1 (f j).2.1 (f j).2.2.1 (f j).2.2.2.1 (f j).2.2.2.2) ∧
            (f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2 ≤ 8 * (a₀ * a₁ * a₂)) := by
  classical
  let K₁ : ℕ := ⌈(100 : ℝ) / δ⌉₊
  let K₂ : ℕ := ⌈(16 : ℝ) / δ⌉₊ + 1
  let K₃ : ℕ := ⌈(8 : ℝ) / δ⌉₊ + 2
  let Idx := (Fin 3 × Fin 3 → Fin (2 * K₁ + 2)) × (Fin 3 → Fin (2 * K₂ + 2)) × (Fin 3 → Fin K₃)
  have he_norm : ∀ i : Fin 3, ‖(EuclideanSpace.single i (1 : ℝ) : Space3)‖ = 1 := by
    intro i
    simpa using (EuclideanSpace.orthonormal_single (ι := Fin 3) (𝕜 := ℝ)).1 i
  have hu_coord_bound : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Fin 3),
      |(U (EuclideanSpace.single i (1 : ℝ))) j| ≤ 1 := by
    intro U i j
    have hle := PiLp.norm_apply_le (U (EuclideanSpace.single i (1 : ℝ))) j
    rw [Real.norm_eq_abs, U.norm_map, he_norm i] at hle
    exact hle
  let uCode : (Space3 ≃ₗᵢ[ℝ] Space3) → (Fin 3 × Fin 3 → Fin (2 * K₁ + 2)) := fun U ij =>
    let k : ℤ := ⌊(U (EuclideanSpace.single ij.1 (1 : ℝ))) ij.2 / (δ / 100)⌋
    ⟨(k + (K₁ : ℤ)).toNat, by
      have habs := hu_coord_bound U ij.1 ij.2
      have hdiv : |(U (EuclideanSpace.single ij.1 (1 : ℝ))) ij.2 / (δ / 100)| ≤ (K₁ : ℝ) := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < δ / 100)]
        have h1 : |(U (EuclideanSpace.single ij.1 (1 : ℝ))) ij.2| / (δ / 100) ≤ 100 / δ := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < δ / 100)]
          have hmul : (100 / δ) * (δ / 100) = 1 := by field_simp [hδ.ne']
          linarith
        exact h1.trans (Nat.le_ceil _)
      have hlo : -((K₁ : ℤ) : ℝ) ≤ (U (EuclideanSpace.single ij.1 (1 : ℝ))) ij.2 / (δ / 100) := by
        simpa using (abs_le.mp hdiv).1
      have hhi : (U (EuclideanSpace.single ij.1 (1 : ℝ))) ij.2 / (δ / 100) ≤ ((K₁ : ℤ) : ℝ) := by
        simpa using (abs_le.mp hdiv).2
      have hk_lo : -(K₁ : ℤ) ≤ k := Int.le_floor.mpr (by push_cast; exact hlo)
      have hk_hi : k ≤ (K₁ : ℤ) := by
        have hfloor : (k : ℝ) ≤ ((K₁ : ℤ) : ℝ) := (Int.floor_le _).trans hhi
        exact_mod_cast hfloor
      omega⟩
  let goodIdx : Idx → Prop := fun idx =>
    (∃ U : Space3 ≃ₗᵢ[ℝ] Space3, uCode U = idx.1) ∧
    (∀ i : Fin 3, 0 < (idx.2.2 i : ℕ)) ∧
    2 * δ ^ 2 ≤ ((idx.2.2 0 : ℕ) : ℝ) * δ * (((idx.2.2 1 : ℕ) : ℝ) * δ) * (((idx.2.2 2 : ℕ) : ℝ) * δ)
  let 𝒢 : Finset Idx := Finset.univ.filter goodIdx
  let N : ℕ := 𝒢.card
  let e𝒢 : 𝒢 ≃ Fin N := 𝒢.equivFin
  let build : (idx : Idx) → goodIdx idx → (Space3 ≃ₗᵢ[ℝ] Space3) × Space3 × ℝ × ℝ × ℝ :=
    fun idx hgood =>
      let U' : Space3 ≃ₗᵢ[ℝ] Space3 := Classical.choose hgood.1
      let x₀' : Space3 := ∑ i : Fin 3,
        ((((idx.2.1 i : ℕ) : ℝ) - (K₂ : ℝ)) * (δ / 4)) • U' (EuclideanSpace.single i (1 : ℝ))
      (U', x₀', ((idx.2.2 0 : ℕ) : ℝ) * δ, ((idx.2.2 1 : ℕ) : ℝ) * δ, ((idx.2.2 2 : ℕ) : ℝ) * δ)
  let f : Fin N → (Space3 ≃ₗᵢ[ℝ] Space3) × Space3 × ℝ × ℝ × ℝ := fun j =>
    build (e𝒢.symm j).1 (Finset.mem_filter.mp (e𝒢.symm j).2).2
  refine ⟨N, f, ?_, ?_, ?_⟩
  · have hcard_le : (N : ℝ) ≤ (Fintype.card Idx : ℝ) := by
      exact_mod_cast Finset.card_le_univ 𝒢
    have hcard_idx : (Fintype.card Idx : ℝ) =
        ((2 * K₁ + 2 : ℕ) : ℝ) ^ 9 * ((2 * K₂ + 2 : ℕ) : ℝ) ^ 3 * (K₃ : ℝ) ^ 3 := by
      simp [Idx, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
      ring
    have hK1 : ((2 * K₁ + 2 : ℕ) : ℝ) ≤ 202 / δ := by
      have hceil : (K₁ : ℝ) < 100 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2d : (4 : ℝ) ≤ 2 / δ := by
        rw [le_div_iff₀ hδ]; linarith
      have hsplit : (202 : ℝ) / δ = 2 * (100 / δ) + 2 / δ := by ring
      push_cast
      linarith
    have hK2 : ((2 * K₂ + 2 : ℕ) : ℝ) ≤ 36 / δ := by
      have hceil : (⌈(16 : ℝ) / δ⌉₊ : ℝ) < 16 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h6d : (6 : ℝ) ≤ 4 / δ := by
        rw [le_div_iff₀ hδ]; linarith
      have hsplit : (36 : ℝ) / δ = 2 * (16 / δ) + 4 / δ := by ring
      dsimp [K₂]
      push_cast
      linarith
    have hK3 : (K₃ : ℝ) ≤ 12 / δ := by
      have hceil : (⌈(8 : ℝ) / δ⌉₊ : ℝ) < 8 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3d : (3 : ℝ) ≤ 4 / δ := by
        rw [le_div_iff₀ hδ]; linarith
      have hsplit : (12 : ℝ) / δ = 8 / δ + 4 / δ := by ring
      dsimp [K₃]
      push_cast
      linarith
    refine hcard_le.trans ?_
    rw [hcard_idx]
    calc ((2 * K₁ + 2 : ℕ) : ℝ) ^ 9 * ((2 * K₂ + 2 : ℕ) : ℝ) ^ 3 * (K₃ : ℝ) ^ 3
        ≤ (202 / δ) ^ 9 * (36 / δ) ^ 3 * (12 / δ) ^ 3 := by
          gcongr
      _ = (202 ^ 9 * 36 ^ 3 * 12 ^ 3 : ℝ) * (δ ^ (15 : ℕ))⁻¹ := by
          field_simp [hδ.ne']
      _ = (202 ^ 9 * 36 ^ 3 * 12 ^ 3 : ℝ) * δ ^ (-15 : ℝ) := by
          congr 1
          rw [Real.rpow_neg hδ.le, show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · intro j
    have hgood := (Finset.mem_filter.mp (e𝒢.symm j).2).2
    dsimp [f, build]
    refine ⟨?_, ?_, ?_, hgood.2.2⟩
    · exact mul_pos (Nat.cast_pos.mpr (hgood.2.1 0)) hδ
    · exact mul_pos (Nat.cast_pos.mpr (hgood.2.1 1)) hδ
    · exact mul_pos (Nat.cast_pos.mpr (hgood.2.1 2)) hδ
  · intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'ne hT'bd hT'in
    obtain ⟨m, M, hm_ge_neg4, hM_le_4, hm_le_M, hspan_ge_2d, hspan_le_a, hvol_ge, hS_mem⟩ :=
      shrink_prism_in_ball hδ hδhalf U x₀ a₀ a₁ a₂ T' hT'ne hT'bd hT'in
    let eU : Fin 3 → Space3 := fun i => U (EuclideanSpace.single i (1 : ℝ))
    -- Construct the index idx ∈ 𝒢
    let cm : Fin 3 → Fin (2 * K₂ + 2) := fun i =>
      let ki : ℤ := ⌊4 * m i / δ⌋ - 1
      ⟨(ki + (K₂ : ℤ)).toNat, by
        have hm_lo : -4 ≤ m i := hm_ge_neg4 i
        have hm_hi : m i ≤ 4 := (hm_le_M i).trans (hM_le_4 i)
        have hlo : -((⌈(16 : ℝ) / δ⌉₊ : ℤ) : ℝ) ≤ 4 * m i / δ := by
          have h1 : -(16 / δ) ≤ 4 * m i / δ := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hδ.le
          have h2 : (16 / δ : ℝ) ≤ (⌈(16 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
          push_cast; linarith
        have hhi : 4 * m i / δ ≤ ((⌈(16 : ℝ) / δ⌉₊ : ℤ) : ℝ) := by
          have h1 : 4 * m i / δ ≤ 16 / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
          have h2 : (16 / δ : ℝ) ≤ (⌈(16 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
          push_cast; linarith
        have hf_lo : -(⌈(16 : ℝ) / δ⌉₊ : ℤ) ≤ ⌊4 * m i / δ⌋ :=
          Int.le_floor.mpr (by push_cast; exact hlo)
        have hf_hi : ⌊4 * m i / δ⌋ ≤ (⌈(16 : ℝ) / δ⌉₊ : ℤ) := by
          have : (⌊4 * m i / δ⌋ : ℝ) ≤ ((⌈(16 : ℝ) / δ⌉₊ : ℤ) : ℝ) := (Int.floor_le _).trans hhi
          exact_mod_cast this
        dsimp [K₂]
        omega⟩
    let cb : Fin 3 → Fin K₃ := fun i =>
      ⟨⌈(M i - m i + δ) / δ⌉₊, by
        have hle8 : M i - m i ≤ 8 := by linarith [hm_ge_neg4 i, hM_le_4 i]
        have hdiv : (M i - m i + δ) / δ ≤ (⌈(8 : ℝ) / δ⌉₊ + 1 : ℕ) := by
          have h1 : (M i - m i + δ) / δ ≤ 8 / δ + 1 := by
            rw [add_div, div_self hδ.ne']
            linarith [div_le_div_of_nonneg_right hle8 hδ.le]
          have h2 : (8 / δ : ℝ) ≤ (⌈(8 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
          push_cast; linarith
        have hceil_le : ⌈(M i - m i + δ) / δ⌉₊ ≤ ⌈(8 : ℝ) / δ⌉₊ + 1 :=
          Nat.ceil_le.mpr hdiv
        dsimp [K₃]; omega⟩
    let idx : Idx := (uCode U, cm, cb)
    have hcb_ge : ∀ i : Fin 3, M i - m i + δ ≤ ((cb i : ℕ) : ℝ) * δ := by
      intro i
      have h := Nat.le_ceil ((M i - m i + δ) / δ)
      have hmul := (div_le_iff₀ hδ).mp h
      simpa [cb] using hmul
    have hcb_lt : ∀ i : Fin 3, ((cb i : ℕ) : ℝ) * δ < M i - m i + 2 * δ := by
      intro i
      have hpos : 0 ≤ (M i - m i + δ) / δ := div_nonneg (by linarith [hspan_ge_2d i]) hδ.le
      have h := Nat.ceil_lt_add_one hpos
      have hmul : (⌈(M i - m i + δ) / δ⌉₊ : ℝ) * δ < ((M i - m i + δ) / δ + 1) * δ :=
        mul_lt_mul_of_pos_right h hδ
      have hrhs : ((M i - m i + δ) / δ + 1) * δ = M i - m i + 2 * δ := by
        field_simp [hδ.ne']; ring
      rw [hrhs] at hmul
      simpa [cb] using hmul
    have hcb_le2 : ∀ i : Fin 3, ((cb i : ℕ) : ℝ) * δ ≤ 2 * (M i - m i) := by
      intro i
      linarith [hcb_lt i, hspan_ge_2d i]
    have hidx_good : goodIdx idx := by
      refine ⟨⟨U, rfl⟩, ?_, ?_⟩
      · intro i
        have hpos : 0 < ((cb i : ℕ) : ℝ) * δ := by linarith [hcb_ge i, hspan_ge_2d i]
        have : (0 : ℝ) < (cb i : ℕ) := by nlinarith
        exact_mod_cast this
      · have h0 : M 0 - m 0 ≤ ((cb 0 : ℕ) : ℝ) * δ := by linarith [hcb_ge 0]
        have h1 : M 1 - m 1 ≤ ((cb 1 : ℕ) : ℝ) * δ := by linarith [hcb_ge 1]
        have h2 : M 2 - m 2 ≤ ((cb 2 : ℕ) : ℝ) * δ := by linarith [hcb_ge 2]
        have hp0 : 0 ≤ M 0 - m 0 := by linarith [hspan_ge_2d 0]
        have hp1 : 0 ≤ M 1 - m 1 := by linarith [hspan_ge_2d 1]
        have hp2 : 0 ≤ M 2 - m 2 := by linarith [hspan_ge_2d 2]
        refine hvol_ge.trans ?_
        have h01 : (M 0 - m 0) * (M 1 - m 1) ≤ (((cb 0 : ℕ) : ℝ) * δ) * (((cb 1 : ℕ) : ℝ) * δ) :=
          mul_le_mul h0 h1 hp1 (by linarith)
        exact mul_le_mul h01 h2 hp2 (by positivity)
    have hidx_mem : idx ∈ 𝒢 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_good⟩
    let j : Fin N := e𝒢 ⟨idx, hidx_mem⟩
    refine ⟨j, ?_, ?_⟩
    · -- Inclusion: tube δ p ⊆ prism (f j)
      have hfj : f j = build idx hidx_good := by
        dsimp [f, j]
        simp
      rw [hfj]
      dsimp [build]
      set U' : Space3 ≃ₗᵢ[ℝ] Space3 := Classical.choose hidx_good.1
      have hU'_code : uCode U' = uCode U := Classical.choose_spec hidx_good.1
      let eU' : Fin 3 → Space3 := fun i => U' (EuclideanSpace.single i (1 : ℝ))
      have heU_close : ∀ i : Fin 3, ‖eU' i - eU i‖ ≤ 2 * δ / 100 := by
        intro i
        have hcoord_diff : ∀ l : Fin 3, |(eU' i) l - (eU i) l| ≤ δ / 100 := by
          intro l
          have hcode_eq : (uCode U' (i, l)).val = (uCode U (i, l)).val := by
            rw [hU'_code]
          dsimp [uCode] at hcode_eq
          have hfl_eq : ⌊(eU' i) l / (δ / 100)⌋ = ⌊(eU i) l / (δ / 100)⌋ := by
            have habs' := hu_coord_bound U' i l
            have habs := hu_coord_bound U i l
            have hbound_val : ∀ v : ℝ, |v| ≤ 1 → -(K₁ : ℤ) ≤ ⌊v / (δ / 100)⌋ := by
              intro v hv
              apply Int.le_floor.mpr
              have hdiv : |v / (δ / 100)| ≤ (K₁ : ℝ) := by
                rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < δ / 100)]
                have h1 : |v| / (δ / 100) ≤ 100 / δ := by
                  rw [div_le_iff₀ (by linarith : (0 : ℝ) < δ / 100)]
                  have hmul : (100 / δ) * (δ / 100) = 1 := by field_simp [hδ.ne']
                  linarith
                exact h1.trans (Nat.le_ceil _)
              simpa using (abs_le.mp hdiv).1
            have h1 := hbound_val ((eU' i) l) habs'
            have h2 := hbound_val ((eU i) l) habs
            dsimp only [eU', eU] at h1 h2 ⊢
            omega
          have ha1 := Int.floor_le ((eU' i) l / (δ / 100))
          have ha2 := Int.lt_floor_add_one ((eU' i) l / (δ / 100))
          have hb1 := Int.floor_le ((eU i) l / (δ / 100))
          have hb2 := Int.lt_floor_add_one ((eU i) l / (δ / 100))
          rw [hfl_eq] at ha1 ha2
          have hsub : |(eU' i) l / (δ / 100) - (eU i) l / (δ / 100)| ≤ 1 := by
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < δ / 100),
            div_le_one (by linarith : (0 : ℝ) < δ / 100)] at hsub
          exact hsub
        have hsq : ‖eU' i - eU i‖ ^ 2 ≤ (2 * δ / 100) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have h0 : ‖(eU' i - eU i) 0‖ ^ 2 ≤ (δ / 100) ^ 2 := by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff 0) 2
          have h1 : ‖(eU' i - eU i) 1‖ ^ 2 ≤ (δ / 100) ^ 2 := by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff 1) 2
          have h2 : ‖(eU' i - eU i) 2‖ ^ 2 ≤ (δ / 100) ^ 2 := by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff 2) 2
          nlinarith
        nlinarith [norm_nonneg (eU' i - eU i)]
      let m' : Fin 3 → ℝ := fun i => (((cm i : ℕ) : ℝ) - (K₂ : ℝ)) * (δ / 4)
      have hm'_bounds : ∀ i : Fin 3, m i - δ / 2 < m' i ∧ m' i ≤ m i - δ / 4 := by
        intro i
        have hcm_eq : (((cm i : ℕ) : ℝ) - (K₂ : ℝ)) = ((⌊4 * m i / δ⌋ - 1 : ℤ) : ℝ) := by
          have hm_lo : -4 ≤ m i := hm_ge_neg4 i
          have hlo : -((⌈(16 : ℝ) / δ⌉₊ : ℤ) : ℝ) ≤ 4 * m i / δ := by
            have h1 : -(16 / δ) ≤ 4 * m i / δ := by
              rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hδ.le
            have h2 : (16 / δ : ℝ) ≤ (⌈(16 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
            push_cast; linarith
          have hf_lo : -(⌈(16 : ℝ) / δ⌉₊ : ℤ) ≤ ⌊4 * m i / δ⌋ :=
            Int.le_floor.mpr (by push_cast; exact hlo)
          have hnonneg : (0 : ℤ) ≤ ⌊4 * m i / δ⌋ - 1 + (K₂ : ℤ) := by dsimp [K₂]; omega
          have htoNat : (((⌊4 * m i / δ⌋ - 1 + (K₂ : ℤ)).toNat : ℤ) : ℝ) =
              ((⌊4 * m i / δ⌋ - 1 + (K₂ : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnonneg
          dsimp [cm]
          push_cast at htoNat ⊢
          linarith
        dsimp [m']
        rw [hcm_eq]
        have hf1 := Int.floor_le (4 * m i / δ)
        have hf2 := Int.lt_floor_add_one (4 * m i / δ)
        push_cast
        constructor
        · have h1 : 4 * m i / δ - 2 < (⌊4 * m i / δ⌋ : ℝ) - 1 := by linarith
          have h2 : (4 * m i / δ - 2) * (δ / 4) < ((⌊4 * m i / δ⌋ : ℝ) - 1) * (δ / 4) :=
            mul_lt_mul_of_pos_right h1 (by linarith)
          have hlhs : (4 * m i / δ - 2) * (δ / 4) = m i - δ / 2 := by field_simp [hδ.ne']; ring
          linarith
        · have h1 : (⌊4 * m i / δ⌋ : ℝ) - 1 ≤ 4 * m i / δ - 1 := by linarith
          have h2 : ((⌊4 * m i / δ⌋ : ℝ) - 1) * (δ / 4) ≤ (4 * m i / δ - 1) * (δ / 4) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
          have hrhs : (4 * m i / δ - 1) * (δ / 4) = m i - δ / 4 := by field_simp [hδ.ne']
          linarith
      let x₀' : Space3 := ∑ i : Fin 3, m' i • eU' i
      intro p hp x hx
      obtain ⟨hxnorm, hxinner⟩ := hS_mem p hp x hx
      refine ⟨U'.symm (x - x₀'), ?_, ?_⟩
      · have hcoord_U' : ∀ i : Fin 3, (U'.symm (x - x₀')) i = inner ℝ (eU' i) x - m' i := by
          intro i
          have h1 : inner ℝ (eU' i) (U' (U'.symm (x - x₀'))) = (U'.symm (x - x₀')) i := by
            dsimp [eU']
            rw [U'.inner_map_map, real_inner_comm, EuclideanSpace.inner_single_right]
            simp
          rw [← h1, LinearIsometryEquiv.apply_symm_apply, inner_sub_right]
          congr 1
          dsimp [x₀']
          rw [inner_sum]
          have hterm : ∀ l : Fin 3, inner ℝ (eU' i) (m' l • eU' l) = if l = i then m' i else 0 := by
            intro l
            rw [inner_smul_right]
            dsimp [eU']
            rw [U'.inner_map_map]
            by_cases hli : l = i
            · subst hli
              rw [real_inner_self_eq_norm_sq, he_norm l, one_pow, mul_one, if_pos rfl]
            · rw [(EuclideanSpace.orthonormal_single (ι := Fin 3) (𝕜 := ℝ)).2 (Ne.symm hli),
                mul_zero, if_neg hli]
          simp [hterm]
        have hinner_diff : ∀ i : Fin 3, |inner ℝ (eU' i) x - inner ℝ (eU i) x| ≤ 8 * δ / 100 := by
          intro i
          rw [← inner_sub_left]
          calc |inner ℝ (eU' i - eU i) x|
              ≤ ‖eU' i - eU i‖ * ‖x‖ := abs_real_inner_le_norm _ _
            _ ≤ (2 * δ / 100) * 4 := mul_le_mul (heU_close i) hxnorm (norm_nonneg x) (by positivity)
            _ = 8 * δ / 100 := by ring
        have hin_i : ∀ i : Fin 3, (U'.symm (x - x₀')) i ∈ Icc 0 (((cb i : ℕ) : ℝ) * δ) := by
          intro i
          rw [hcoord_U' i]
          have hd := abs_le.mp (hinner_diff i)
          have hxm := (hxinner i).1
          have hxM := (hxinner i).2
          have hm'b := hm'_bounds i
          have hcb := hcb_ge i
          constructor <;> linarith
        exact ⟨hin_i 0, hin_i 1, hin_i 2⟩
      · dsimp only
        rw [LinearIsometryEquiv.apply_symm_apply]
        change x - x₀' + x₀' = x
        abel
    · -- Volume bound: a₀' * a₁' * a₂' ≤ 8 * (a₀ * a₁ * a₂)
      have hfj : f j = build idx hidx_good := by
        dsimp [f, j]
        simp
      rw [hfj]
      dsimp [build]
      have h0 : ((cb 0 : ℕ) : ℝ) * δ ≤ 2 * a₀ := (hcb_le2 0).trans (by linarith [hspan_le_a.1])
      have h1 : ((cb 1 : ℕ) : ℝ) * δ ≤ 2 * a₁ := (hcb_le2 1).trans (by linarith [hspan_le_a.2.1])
      have h2 : ((cb 2 : ℕ) : ℝ) * δ ≤ 2 * a₂ := (hcb_le2 2).trans (by linarith [hspan_le_a.2.2])
      have hp0 : 0 ≤ ((cb 0 : ℕ) : ℝ) * δ := by positivity
      have hp1 : 0 ≤ ((cb 1 : ℕ) : ℝ) * δ := by positivity
      have hp2 : 0 ≤ ((cb 2 : ℕ) : ℝ) * δ := by positivity
      calc (((cb 0 : ℕ) : ℝ) * δ) * (((cb 1 : ℕ) : ℝ) * δ) * (((cb 2 : ℕ) : ℝ) * δ)
          ≤ (2 * a₀) * (2 * a₁) * (2 * a₂) := by
            have h01 : (((cb 0 : ℕ) : ℝ) * δ) * (((cb 1 : ℕ) : ℝ) * δ) ≤ (2 * a₀) * (2 * a₁) :=
              mul_le_mul h0 h1 hp1 (by linarith)
            exact mul_le_mul h01 h2 hp2 (by positivity)
        _ = 8 * (a₀ * a₁ * a₂) := by ring

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (by linarith)

private lemma exists_small_delta_for_h1 {η₁ : ℝ} (hη₁ : 0 < η₁) :
    let η : ℝ := η₁ / 10
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 6 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        (202 ^ 9 * 36 ^ 3 * 12 ^ 3 : ℝ) * δ ^ (-15 : ℝ) * Real.exp (-(δ ^ (-2 * η)) / 2) < 1 / 4 ∧
        Real.exp (-(δ ^ (-2 - η)) / 8) < 1 / 4 ∧
        Real.exp (-(δ ^ (-2 - η)) / 4) < 1 / 4 ∧
        147456 * δ ^ (-3 * η) ≤ δ ^ (-η₁) ∧
        2 * δ ^ (-η) ≤ δ ^ (-η₁) := by
  intro η
  have hη : 0 < η := by dsimp [η]; linarith
  let Cnet : ℝ := (202 ^ 9 * 36 ^ 3 * 12 ^ 3 : ℝ)
  have hCnet : 0 < Cnet := by dsimp [Cnet]; positivity
  let n : ℕ := ⌈(15 : ℝ) / (2 * η)⌉₊ + 1
  have hβ : 0 < 2 * η * (n : ℝ) - 15 := by
    have hceil : 15 / (2 * η) ≤ (⌈(15 : ℝ) / (2 * η)⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : 15 ≤ 2 * η * (⌈(15 : ℝ) / (2 * η)⌉₊ : ℝ) := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * η)).mp hceil
      linarith
    dsimp [n]
    push_cast
    linarith
  let β : ℝ := 2 * η * (n : ℝ) - 15
  let K : ℝ := Cnet * (n.factorial : ℝ) * 2 ^ n
  have hK : 0 < K := by
    dsimp [K]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  let d1 : ℝ := (1 / (8 * K)) ^ (1 / β)
  let d2 : ℝ := (1 / (147456 : ℝ)) ^ (1 / (7 * η))
  let d3 : ℝ := (1 / (2 : ℝ)) ^ (1 / (9 * η))
  let δ₀ : ℝ := min (1 / 6 : ℝ) (min d1 (min d2 d3))
  have hd1 : 0 < d1 := Real.rpow_pos_of_pos (by positivity) _
  have hd2 : 0 < d2 := Real.rpow_pos_of_pos (by positivity) _
  have hd3 : 0 < d3 := Real.rpow_pos_of_pos (by positivity) _
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min hd1 (lt_min hd2 hd3))
  have hδ₀_sixth : δ₀ ≤ 1 / 6 := min_le_left _ _
  refine ⟨δ₀, hδ₀_pos, hδ₀_sixth, ?_⟩
  intro δ hδpos hδle
  have hδ_sixth : δ ≤ 1 / 6 := hδle.trans hδ₀_sixth
  have hδ_d1 : δ ≤ d1 := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_d2 : δ ≤ d2 := ((hδle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_d3 : δ ≤ d3 := ((hδle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_le1 : δ ≤ 1 := hδ_sixth.trans (by norm_num)
  have hM_ge36 : (36 : ℝ) ≤ δ ^ (-2 - η) := by
    have h1 : δ ^ (-2 : ℝ) ≤ δ ^ (-2 - η) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (by linarith)
    have h2 : (36 : ℝ) ≤ δ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hδpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        le_inv_comm₀ (by norm_num : (0 : ℝ) < 36) (sq_pos_of_pos hδpos)]
      nlinarith
    exact h2.trans h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Chernoff union bound
    let y : ℝ := δ ^ (-2 * η) / 2
    have hy : 0 < y := by dsimp [y]; positivity
    have hfac_exp : y ^ n / (n.factorial : ℝ) ≤ Real.exp y :=
      Real.pow_div_factorial_le_exp y hy.le n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hexp_neg : Real.exp (-y) ≤ (n.factorial : ℝ) * 2 ^ n * δ ^ (2 * η * (n : ℝ)) := by
      rw [Real.exp_neg]
      have hinv : (Real.exp y)⁻¹ ≤ (y ^ n / (n.factorial : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hfac_exp
      refine hinv.trans_eq ?_
      rw [inv_div]
      have hyn : y ^ n = (δ ^ (-2 * η * (n : ℝ))) / 2 ^ n := by
        dsimp [y]
        rw [div_pow, ← Real.rpow_natCast (δ ^ (-2 * η)) n, ← Real.rpow_mul hδpos.le]
      rw [hyn, div_div_eq_mul_div, div_eq_mul_inv,
        show (-2 : ℝ) * η * (n : ℝ) = -(2 * η * (n : ℝ)) by ring,
        Real.rpow_neg hδpos.le, inv_inv]
    have hpow_d1 : δ ^ β ≤ 1 / (8 * K) := by
      calc δ ^ β ≤ d1 ^ β := Real.rpow_le_rpow hδpos.le hδ_d1 hβ.le
        _ = (1 / (8 * K)) ^ ((1 / β) * β) := (Real.rpow_mul (by positivity) _ _).symm
        _ = (1 / (8 * K)) ^ (1 : ℝ) := by rw [one_div_mul_cancel hβ.ne']
        _ = 1 / (8 * K) := Real.rpow_one _
    calc Cnet * δ ^ (-15 : ℝ) * Real.exp (-(δ ^ (-2 * η)) / 2)
        = Cnet * δ ^ (-15 : ℝ) * Real.exp (-y) := by dsimp [y]; ring_nf
      _ ≤ Cnet * δ ^ (-15 : ℝ) * ((n.factorial : ℝ) * 2 ^ n * δ ^ (2 * η * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_neg (by positivity)
      _ = K * (δ ^ (-15 : ℝ) * δ ^ (2 * η * (n : ℝ))) := by dsimp [K]; ring
      _ = K * δ ^ β := by
          rw [← Real.rpow_add hδpos]; congr 2; dsimp [β]; ring
      _ ≤ K * (1 / (8 * K)) := mul_le_mul_of_nonneg_left hpow_d1 hK.le
      _ = 1 / 8 := by field_simp [hK.ne']
      _ < 1 / 4 := by norm_num
  · -- Lower tail
    have harg : (4.5 : ℝ) ≤ δ ^ (-2 - η) / 8 := by linarith
    have hexp_ge : (5.5 : ℝ) ≤ Real.exp (δ ^ (-2 - η) / 8) := by
      have h1 := Real.add_one_le_exp (δ ^ (-2 - η) / 8)
      linarith
    rw [neg_div, Real.exp_neg]
    calc (Real.exp (δ ^ (-2 - η) / 8))⁻¹ ≤ (5.5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
      _ < 1 / 4 := by norm_num
  · -- Upper tail
    have harg : (9 : ℝ) ≤ δ ^ (-2 - η) / 4 := by linarith
    have hexp_ge : (10 : ℝ) ≤ Real.exp (δ ^ (-2 - η) / 4) := by
      have h1 := Real.add_one_le_exp (δ ^ (-2 - η) / 4)
      linarith
    rw [neg_div, Real.exp_neg]
    calc (Real.exp (δ ^ (-2 - η) / 4))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
      _ < 1 / 4 := by norm_num
  · -- CWA inheritance
    have h7η : 0 < 7 * η := by linarith
    have hpow_d2 : δ ^ (7 * η) ≤ 1 / 147456 := by
      calc δ ^ (7 * η) ≤ d2 ^ (7 * η) := Real.rpow_le_rpow hδpos.le hδ_d2 h7η.le
        _ = (1 / (147456 : ℝ)) ^ ((1 / (7 * η)) * (7 * η)) :=
            (Real.rpow_mul (by norm_num) _ _).symm
        _ = (1 / (147456 : ℝ)) ^ (1 : ℝ) := by rw [one_div_mul_cancel h7η.ne']
        _ = 1 / 147456 := Real.rpow_one _
    have h147 : (147456 : ℝ) ≤ δ ^ (-7 * η) := by
      rw [show (-7 : ℝ) * η = -(7 * η) by ring, Real.rpow_neg hδpos.le,
        le_inv_comm₀ (by norm_num : (0 : ℝ) < 147456) (Real.rpow_pos_of_pos hδpos _)]
      simpa [one_div] using hpow_d2
    calc 147456 * δ ^ (-3 * η)
        ≤ δ ^ (-7 * η) * δ ^ (-3 * η) :=
          mul_le_mul_of_nonneg_right h147 (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (-η₁) := by
          rw [← Real.rpow_add hδpos]; congr 1; dsimp [η]; ring
  · -- Cardinality bound
    have h9η : 0 < 9 * η := by linarith
    have hpow_d3 : δ ^ (9 * η) ≤ 1 / 2 := by
      calc δ ^ (9 * η) ≤ d3 ^ (9 * η) := Real.rpow_le_rpow hδpos.le hδ_d3 h9η.le
        _ = (1 / (2 : ℝ)) ^ ((1 / (9 * η)) * (9 * η)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (1 / (2 : ℝ)) ^ (1 : ℝ) := by rw [one_div_mul_cancel h9η.ne']
        _ = 1 / 2 := Real.rpow_one _
    have h2le : (2 : ℝ) ≤ δ ^ (-9 * η) := by
      rw [show (-9 : ℝ) * η = -(9 * η) by ring, Real.rpow_neg hδpos.le,
        le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) (Real.rpow_pos_of_pos hδpos _)]
      simpa [one_div] using hpow_d3
    calc 2 * δ ^ (-η)
        ≤ δ ^ (-9 * η) * δ ^ (-η) :=
          mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (-η₁) := by
          rw [← Real.rpow_add hδpos]; congr 1; dsimp [η]; ring

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  classical
  open OMA.S_mo_379489 OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1 MeasureTheory Set Metric in
  intro ε hε hNorm
  obtain ⟨η₁, hη₁, δ₁, hδ₁, C₁, hC₁, hbound⟩ := hNorm
  let η : ℝ := η₁ / 10
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sixth, hsmall⟩ := exists_small_delta_for_h1 hη₁
  refine ⟨η, hη, min δ₁ δ₂, lt_min hδ₁ hδ₂_pos, C₁, hC₁, ?_⟩
  intro δ hδpos hδle T V ⟨hVmeas, hTne, hTbd, hTwolff, hTshade⟩
  have hδ_δ₁ : δ ≤ δ₁ := hδle.trans (min_le_left _ _)
  have hδ_δ₂ : δ ≤ δ₂ := hδle.trans (min_le_right _ _)
  have hδ_sixth : δ ≤ 1 / 6 := hδ_δ₂.trans hδ₂_sixth
  have hδ_half : δ ≤ 1 / 2 := hδ_sixth.trans (by norm_num)
  have hδ_le1 : δ ≤ 1 := hδ_half.trans (by norm_num)
  obtain ⟨hunion_lt, hlow_lt, hhigh_lt, hcwa_const, hcard_const⟩ := hsmall δ hδpos hδ_δ₂
  let M : ℝ := δ ^ (-2 - η)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hδpos _
  -- Step 1: Extract Tsub ⊆ T with Tsub.Nonempty, |Tsub| ≤ 2 * M, and CWA with factor 32 * δ^(-η)
  have hsub_exists : ∃ Tsub ⊆ T, Tsub.Nonempty ∧ (Tsub.card : ℝ) ≤ 2 * M ∧
      ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ T' ⊆ Tsub, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
          (T'.card : ℝ) ≤ 32 * δ ^ (-η) * (a₀ * a₁ * a₂) * (Tsub.card : ℝ) := by
    by_cases hTcard_le : (T.card : ℝ) ≤ M
    · refine ⟨T, Subset.rfl, hTne, by linarith, ?_⟩
      intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
      have hw := hTwolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
      have hnn : 0 ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by positivity
      linarith
    · push Not at hTcard_le
      have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := lt_trans hM_pos hTcard_le
      let q : ℝ := M / (T.card : ℝ)
      have hq0 : 0 ≤ q := div_nonneg hM_pos.le hTcard_pos.le
      have hq1 : q ≤ 1 := (div_le_one hTcard_pos).mpr hTcard_le.le
      have hqT : q * (T.card : ℝ) = M := div_mul_cancel₀ M hTcard_pos.ne'
      obtain ⟨N, f, hN_le, hf_pos, hf_cover⟩ := exists_canonical_prism_net hδpos hδ_half
      let Blow : Finset (Finset (Direction 3 × Space 3)) :=
        T.powerset.filter (fun S => (S.card : ℝ) < M / 2)
      let Bhigh : Finset (Finset (Direction 3 × Space 3)) :=
        T.powerset.filter (fun S => 2 * M < ((S ∩ T).card : ℝ))
      let Aj : Fin N → Finset (Direction 3 × Space 3) := fun j =>
        T.filter (fun p =>
          tube δ p ⊆ prism (f j).1 (f j).2.1 (f j).2.2.1 (f j).2.2.2.1 (f j).2.2.2.2)
      let μj : Fin N → ℝ := fun j =>
        δ ^ (-η) * ((f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2) * M
      let Bj : Fin N → Finset (Finset (Direction 3 × Space 3)) := fun j =>
        T.powerset.filter (fun S => 2 * μj j < ((S ∩ Aj j).card : ℝ))
      let Bad : Finset (Finset (Direction 3 × Space 3)) :=
        Blow ∪ Bhigh ∪ Finset.univ.biUnion Bj
      have hBad_sub : Bad ⊆ T.powerset := by
        intro S hS
        rcases Finset.mem_union.mp hS with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        · rcases Finset.mem_biUnion.mp h3 with ⟨j, _, hj⟩
          exact (Finset.mem_filter.mp hj).1
      have hsum_Blow : ∑ S ∈ Blow, bernW T q S < 1 / 4 := by
        have h := chernoff_lower T hq0 hq1
        rw [hqT] at h
        exact h.trans_lt hlow_lt
      have hsum_Bhigh : ∑ S ∈ Bhigh, bernW T q S < 1 / 4 := by
        have h := chernoff_upper T T hq0 hq1 Subset.rfl hM_pos.le hqT.le
        exact h.trans_lt hhigh_lt
      have hsum_Bj : ∀ j : Fin N, ∑ S ∈ Bj j, bernW T q S ≤ Real.exp (-(δ ^ (-2 * η)) / 2) := by
        intro j
        obtain ⟨ha₀, ha₁, ha₂, hvol⟩ := hf_pos j
        have hAj_sub : Aj j ⊆ T := Finset.filter_subset _ _
        have hAj_cwa : ((Aj j).card : ℝ) ≤
            δ ^ (-η) * ((f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2) * (T.card : ℝ) := by
          apply hTwolff (f j).1 (f j).2.1 (f j).2.2.1 (f j).2.2.2.1 (f j).2.2.2.2
            ha₀ ha₁ ha₂ (Aj j) hAj_sub
          intro p hp
          exact (Finset.mem_filter.mp hp).2
        have hmean : q * ((Aj j).card : ℝ) ≤ μj j := by
          calc q * ((Aj j).card : ℝ)
              ≤ q * (δ ^ (-η) * ((f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2) * (T.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hAj_cwa hq0
            _ = δ ^ (-η) * ((f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2) * (q * (T.card : ℝ)) := by
                ring
            _ = μj j := by rw [hqT]
        have hμ_ge : 2 * δ ^ (-2 * η) ≤ μj j := by
          calc 2 * δ ^ (-2 * η)
              = δ ^ (-η) * (2 * δ ^ 2) * δ ^ (-2 - η) := by
                have hexp : δ ^ (-η) * δ ^ (2 : ℝ) * δ ^ (-2 - η) = δ ^ (-2 * η) := by
                  rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
                  congr 1; ring
                have hsq : δ ^ (2 : ℕ) = δ ^ (2 : ℝ) := (Real.rpow_natCast δ 2).symm
                rw [hsq]; linarith
            _ ≤ δ ^ (-η) * ((f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2) * M := by
                dsimp [M]
                have h1 := mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hδpos.le (-η))
                exact mul_le_mul_of_nonneg_right h1 hM_pos.le
        have hμ_nonneg : 0 ≤ μj j := le_trans (by positivity) hμ_ge
        have hch := chernoff_upper T (Aj j) hq0 hq1 hAj_sub hμ_nonneg hmean
        refine hch.trans (Real.exp_le_exp.mpr ?_)
        linarith
      have hsum_Bad : ∑ S ∈ Bad, bernW T q S < 1 := by
        have h1 : ∑ S ∈ Bad, bernW T q S ≤
            (∑ S ∈ Blow, bernW T q S) + (∑ S ∈ Bhigh, bernW T q S) +
              ∑ S ∈ Finset.univ.biUnion Bj, bernW T q S := by
          have ha := sum_union_le_of_nonneg (s₁ := Blow ∪ Bhigh) (s₂ := Finset.univ.biUnion Bj)
            (f := bernW T q) (fun S => bernW_nonneg T hq0 hq1 S)
          have hb := sum_union_le_of_nonneg (s₁ := Blow) (s₂ := Bhigh)
            (f := bernW T q) (fun S => bernW_nonneg T hq0 hq1 S)
          linarith
        have h2 : ∑ S ∈ Finset.univ.biUnion Bj, bernW T q S ≤
            ∑ j : Fin N, ∑ S ∈ Bj j, bernW T q S :=
          sum_biUnion_le_of_nonneg (f := bernW T q) (fun S => bernW_nonneg T hq0 hq1 S)
        have h3 : ∑ j : Fin N, ∑ S ∈ Bj j, bernW T q S ≤
            (N : ℝ) * Real.exp (-(δ ^ (-2 * η)) / 2) := by
          calc ∑ j : Fin N, ∑ S ∈ Bj j, bernW T q S
              ≤ ∑ _j : Fin N, Real.exp (-(δ ^ (-2 * η)) / 2) :=
                Finset.sum_le_sum fun j _ => hsum_Bj j
            _ = (N : ℝ) * Real.exp (-(δ ^ (-2 * η)) / 2) := by simp
        have h4 : (N : ℝ) * Real.exp (-(δ ^ (-2 * η)) / 2) < 1 / 4 :=
          (mul_le_mul_of_nonneg_right hN_le (Real.exp_pos _).le).trans_lt hunion_lt
        linarith
      have hgood_exists : ∃ Tsub ∈ T.powerset, Tsub ∉ Bad := by
        by_contra hall
        push Not at hall
        have hsub : T.powerset ⊆ Bad := fun S hS => hall S hS
        have heq : Bad = T.powerset := Finset.Subset.antisymm hBad_sub hsub
        rw [heq, sum_bernW] at hsum_Bad
        linarith
      obtain ⟨Tsub, hTsub_pow, hTsub_notBad⟩ := hgood_exists
      have hTsub_sub : Tsub ⊆ T := Finset.mem_powerset.mp hTsub_pow
      have hnot_low : Tsub ∉ Blow := fun h =>
        hTsub_notBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnot_high : Tsub ∉ Bhigh := fun h =>
        hTsub_notBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnot_Bj : ∀ j : Fin N, Tsub ∉ Bj j := fun j h =>
        hTsub_notBad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩))
      have hTsub_ge : M / 2 ≤ (Tsub.card : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact hnot_low (Finset.mem_filter.mpr ⟨hTsub_pow, hlt⟩)
      have hTsub_le : (Tsub.card : ℝ) ≤ 2 * M := by
        by_contra hgt
        push Not at hgt
        have hinter : Tsub ∩ T = Tsub := Finset.inter_eq_left.mpr hTsub_sub
        exact hnot_high (Finset.mem_filter.mpr ⟨hTsub_pow, by rw [hinter]; exact hgt⟩)
      have hTsub_ne : Tsub.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty, Nat.cast_zero] at hTsub_ge
        linarith
      refine ⟨Tsub, hTsub_sub, hTsub_ne, hTsub_le, ?_⟩
      intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
      by_cases hT'ne : T'.Nonempty
      · obtain ⟨j, hj_in, hj_vol⟩ := hf_cover U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'ne
          (fun p hp => hTbd p (hTsub_sub (hT'sub hp))) hT'in
        have hT'_sub_inter : T' ⊆ Tsub ∩ Aj j := by
          intro p hp
          refine Finset.mem_inter.mpr ⟨hT'sub hp, ?_⟩
          exact Finset.mem_filter.mpr ⟨hTsub_sub (hT'sub hp), hj_in p hp⟩
        have hcard_inter : ((Tsub ∩ Aj j).card : ℝ) ≤ 2 * μj j := by
          by_contra hgt
          push Not at hgt
          exact hnot_Bj j (Finset.mem_filter.mpr ⟨hTsub_pow, hgt⟩)
        have hT'_le : (T'.card : ℝ) ≤ ((Tsub ∩ Aj j).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hT'_sub_inter
        calc (T'.card : ℝ)
            ≤ 2 * μj j := hT'_le.trans hcard_inter
          _ = 2 * δ ^ (-η) * ((f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2) * M := by
              dsimp [μj]; ring
          _ ≤ 2 * δ ^ (-η) * (8 * (a₀ * a₁ * a₂)) * (2 * (Tsub.card : ℝ)) := by
              have h1 : 2 * δ ^ (-η) * ((f j).2.2.1 * (f j).2.2.2.1 * (f j).2.2.2.2) ≤
                  2 * δ ^ (-η) * (8 * (a₀ * a₁ * a₂)) :=
                mul_le_mul_of_nonneg_left hj_vol (by positivity)
              have h2 : M ≤ 2 * (Tsub.card : ℝ) := by linarith
              exact mul_le_mul h1 h2 hM_pos.le (by positivity)
          _ = 32 * δ ^ (-η) * (a₀ * a₁ * a₂) * (Tsub.card : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hT'ne
        rw [hT'ne, Finset.card_empty, Nat.cast_zero]
        positivity
  -- Step 2: Maximal δ-separated subset Tsep ⊆ Tsub
  obtain ⟨Tsub, hTsub_sub, hTsub_ne, hTsub_le, hTsub_wolff⟩ := hsub_exists
  obtain ⟨Tsep, hTsep_sub, hTsep_sep, hTsep_cover⟩ := exists_maximal_sep_subset Tsub hδpos
  let Ball : (Direction 3 × Space 3) → Finset (Direction 3 × Space 3) := fun p =>
    Tsub.filter (fun q => dist (q.1 : Space 3) (p.1 : Space 3) ≤ δ ∧ dist q.2 p.2 ≤ δ)
  have hcover_biUnion : Tsub ⊆ Tsep.biUnion Ball := by
    intro q hq
    obtain ⟨p, hp, h1, h2⟩ := hTsep_cover q hq
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hq, h1.le, h2.le⟩⟩
  have hBall_card : ∀ p ∈ Tsep,
      ((Ball p).card : ℝ) ≤ 2304 * δ ^ (2 - η) * (Tsub.card : ℝ) := by
    intro p _
    obtain ⟨U, x₀, hU⟩ := tube_subset_prism_of_near p hδpos hδpos.le
    have hBall_sub : Ball p ⊆ Tsub := Finset.filter_subset _ _
    have hBall_in : ∀ q ∈ Ball p,
        tube δ q ⊆ prism U x₀ (1 + 2 * (δ + 2 * δ)) (2 * (δ + 2 * δ)) (2 * (δ + 2 * δ)) := by
      intro q hq
      have hmem := (Finset.mem_filter.mp hq).2
      exact hU q hmem.1 hmem.2
    have hw := hTsub_wolff U x₀ (1 + 2 * (δ + 2 * δ)) (2 * (δ + 2 * δ)) (2 * (δ + 2 * δ))
      (by linarith) (by linarith) (by linarith) (Ball p) hBall_sub hBall_in
    have hvol_le : (1 + 2 * (δ + 2 * δ)) * (2 * (δ + 2 * δ)) * (2 * (δ + 2 * δ)) ≤ 72 * δ ^ 2 := by
      have h1 : 1 + 2 * (δ + 2 * δ) ≤ 2 := by linarith
      have h2 : (2 * (δ + 2 * δ)) * (2 * (δ + 2 * δ)) = 36 * δ ^ 2 := by ring
      rw [mul_assoc, h2]
      nlinarith [sq_nonneg δ]
    have hmul : 32 * δ ^ (-η) *
        ((1 + 2 * (δ + 2 * δ)) * (2 * (δ + 2 * δ)) * (2 * (δ + 2 * δ))) * (Tsub.card : ℝ) ≤
        32 * δ ^ (-η) * (72 * δ ^ 2) * (Tsub.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hvol_le (by positivity : 0 ≤ 32 * δ ^ (-η))
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    refine (hw.trans hmul).trans_eq ?_
    have hexp : δ ^ (-η) * δ ^ (2 : ℕ) = δ ^ (2 - η) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδpos]; congr 1; ring
    calc 32 * δ ^ (-η) * (72 * δ ^ 2) * (Tsub.card : ℝ)
        = 2304 * (δ ^ (-η) * δ ^ 2) * (Tsub.card : ℝ) := by ring
      _ = 2304 * δ ^ (2 - η) * (Tsub.card : ℝ) := by rw [hexp]
  have hTsub_le_sep : (Tsub.card : ℝ) ≤ (Tsep.card : ℝ) * (2304 * δ ^ (2 - η) * (Tsub.card : ℝ)) := by
    calc (Tsub.card : ℝ)
        ≤ ((Tsep.biUnion Ball).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover_biUnion
      _ ≤ ∑ p ∈ Tsep, ((Ball p).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Tsep, (2304 * δ ^ (2 - η) * (Tsub.card : ℝ)) :=
          Finset.sum_le_sum fun p hp => hBall_card p hp
      _ = (Tsep.card : ℝ) * (2304 * δ ^ (2 - η) * (Tsub.card : ℝ)) := by simp
  have hTsub_pos : (0 : ℝ) < (Tsub.card : ℝ) := Nat.cast_pos.mpr hTsub_ne.card_pos
  have h1_le_sep : (1 : ℝ) ≤ (Tsep.card : ℝ) * (2304 * δ ^ (2 - η)) := by
    have hmul : 1 * (Tsub.card : ℝ) ≤ ((Tsep.card : ℝ) * (2304 * δ ^ (2 - η))) * (Tsub.card : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hTsub_pos
  have hTsep_ne : Tsep.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul] at h1_le_sep
    linarith
  have hTsub_ratio : (Tsub.card : ℝ) ≤ 4608 * δ ^ (-2 * η) * (Tsep.card : ℝ) := by
    calc (Tsub.card : ℝ)
        ≤ 2 * δ ^ (-2 - η) := hTsub_le
      _ = (2 * δ ^ (-2 - η)) * 1 := by ring
      _ ≤ (2 * δ ^ (-2 - η)) * ((Tsep.card : ℝ) * (2304 * δ ^ (2 - η))) :=
          mul_le_mul_of_nonneg_left h1_le_sep (by positivity)
      _ = 4608 * (δ ^ (-2 - η) * δ ^ (2 - η)) * (Tsep.card : ℝ) := by ring
      _ = 4608 * δ ^ (-2 * η) * (Tsep.card : ℝ) := by
          rw [← Real.rpow_add hδpos, show (-2 - η) + (2 - η) = -2 * η by ring]
  -- Step 3: Verify all NormCWA conditions for Tsep and invoke hbound
  have hTsep_card : (Tsep.card : ℝ) ≤ δ ^ (-η₁) / δ ^ 2 := by
    have hle1 : (Tsep.card : ℝ) ≤ (Tsub.card : ℝ) := by exact_mod_cast Finset.card_le_card hTsep_sub
    have hle2 : 2 * δ ^ (-2 - η) = 2 * δ ^ (-η) / δ ^ 2 := by
      have hexp : δ ^ (-2 - η) = δ ^ (-η) / δ ^ 2 := by
        have hsq : δ ^ (2 : ℕ) = δ ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [div_eq_mul_inv, hsq, ← Real.rpow_neg hδpos.le, ← Real.rpow_add hδpos,
          show -η + -(2 : ℝ) = -2 - η by ring]
      rw [hexp]; ring
    calc (Tsep.card : ℝ) ≤ 2 * δ ^ (-2 - η) := hle1.trans hTsub_le
      _ = 2 * δ ^ (-η) / δ ^ 2 := hle2
      _ ≤ δ ^ (-η₁) / δ ^ 2 := div_le_div_of_nonneg_right hcard_const (sq_nonneg δ)
  have hTsep_wolff :
      ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ T' ⊆ Tsep, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
          (T'.card : ℝ) ≤ δ ^ (-η₁) * (a₀ * a₁ * a₂) * (Tsep.card : ℝ) := by
    intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
    have hw := hTsub_wolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' (hT'sub.trans hTsep_sub) hT'in
    calc (T'.card : ℝ)
        ≤ 32 * δ ^ (-η) * (a₀ * a₁ * a₂) * (Tsub.card : ℝ) := hw
      _ ≤ 32 * δ ^ (-η) * (a₀ * a₁ * a₂) * (4608 * δ ^ (-2 * η) * (Tsep.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hTsub_ratio (by positivity)
      _ = 147456 * (δ ^ (-η) * δ ^ (-2 * η)) * (a₀ * a₁ * a₂) * (Tsep.card : ℝ) := by ring
      _ = (147456 * δ ^ (-3 * η)) * ((a₀ * a₁ * a₂) * (Tsep.card : ℝ)) := by
          rw [← Real.rpow_add hδpos, show -η + -2 * η = -3 * η by ring]
          ring
      _ ≤ δ ^ (-η₁) * ((a₀ * a₁ * a₂) * (Tsep.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hcwa_const (by positivity)
      _ = δ ^ (-η₁) * (a₀ * a₁ * a₂) * (Tsep.card : ℝ) := by ring
  have hTsep_shade : ∀ p ∈ Tsep, ENNReal.ofReal (δ ^ η₁ * δ ^ 2) ≤ volume (tube δ p ∩ V) := by
    intro p hp
    have hpow : δ ^ η₁ ≤ δ ^ η :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (by dsimp [η]; linarith)
    have hle : ENNReal.ofReal (δ ^ η₁ * δ ^ 2) ≤ ENNReal.ofReal (δ ^ η * δ ^ 2) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg δ))
    exact hle.trans (hTshade p (hTsub_sub (hTsep_sub hp)))
  exact hbound δ hδpos hδ_δ₁ Tsep V
    ⟨hVmeas, hTsep_ne, fun p hp => hTbd p (hTsub_sub (hTsep_sub hp)), hTsep_wolff, hTsep_shade⟩
    hTsep_sep hTsep_card

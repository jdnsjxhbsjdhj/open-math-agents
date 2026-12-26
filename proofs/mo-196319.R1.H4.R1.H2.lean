import OMAReductions.R_mo_196319_R1_H4_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_196319_R1_H4_R1_H2

open Finset
open scoped RealInnerProductSpace

theorem main : OMA.R_mo_196319_R1_H4_R1.H2 := by
  classical
  intro K hdist
  by_cases hK : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hK
    let S : Finset (OMA.S_mo_196319.Space 9) := K.erase x₀
    let v : S → OMA.S_mo_196319.Space 9 := fun x => x.1 - x₀
    have hv_norm : ∀ x : S, ‖v x‖ = 1 := by
      intro x
      have hx_mem : x.1 ∈ K := (mem_erase.mp x.2).2
      have hx_ne : x.1 ≠ x₀ := (mem_erase.mp x.2).1
      simpa [v, dist_eq_norm] using hdist x.1 hx_mem x₀ hx₀ hx_ne
    have hv_inner : ∀ x y : S, ⟪v x, v y⟫ = if x = y then (1 : ℝ) else 1 / 2 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl, real_inner_self_eq_norm_sq, hv_norm x]
        norm_num
      · rw [if_neg hxy]
        have hx_mem : x.1 ∈ K := (mem_erase.mp x.2).2
        have hy_mem : y.1 ∈ K := (mem_erase.mp y.2).2
        have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        have hdiff : ‖v x - v y‖ = 1 := by
          have hsub : v x - v y = x.1 - y.1 := by simp [v]
          rw [hsub, ← dist_eq_norm]
          exact hdist x.1 hx_mem y.1 hy_mem hne
        have hsq := norm_sub_sq_real (v x) (v y)
        rw [hdiff, hv_norm x, hv_norm y] at hsq
        linarith
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hzero : ⟪∑ i : S, g i • v i, ∑ j : S, g j • v j⟫ = 0 := by
        rw [hg, inner_zero_left]
      have hexpand :
          ⟪∑ i : S, g i • v i, ∑ j : S, g j • v j⟫ =
            ∑ i : S, ∑ j : S, g i * g j * (if i = j then (1 : ℝ) else 1 / 2) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_smul_right, hv_inner i j]
        simp only [conj_trivial]
        ring
      have hsplit :
          (∑ i : S, ∑ j : S, g i * g j * (if i = j then (1 : ℝ) else 1 / 2)) =
            (1 / 2 : ℝ) * (∑ i : S, g i ^ 2) + (1 / 2 : ℝ) * (∑ i : S, g i) ^ 2 := by
        have h1 : ∀ i : S,
            (∑ j : S, g i * g j * (if i = j then (1 : ℝ) else 1 / 2)) =
              (1 / 2 : ℝ) * g i ^ 2 + (1 / 2 : ℝ) * (g i * ∑ j : S, g j) := by
          intro i
          have hterm : ∀ j : S,
              g i * g j * (if i = j then (1 : ℝ) else 1 / 2) =
                (if j = i then (1 / 2 : ℝ) * g i ^ 2 else 0) + (1 / 2 : ℝ) * (g i * g j) := by
            intro j
            by_cases hij : i = j
            · subst hij
              simp only [ite_true]
              ring
            · have hji : j ≠ i := Ne.symm hij
              simp only [hij, hji, ite_false, zero_add]
              ring
          rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', mem_univ, ite_true, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      have hsum_sq_le : ∑ i : S, g i ^ 2 ≤ 0 := by
        have hsq_nn : 0 ≤ (∑ i : S, g i) ^ 2 := sq_nonneg _
        linarith
      have hsum_sq_eq : ∑ i : S, g i ^ 2 = 0 :=
        le_antisymm hsum_sq_le (Finset.sum_nonneg fun i _ => sq_nonneg (g i))
      intro i
      have hi_sq : g i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (g j)).mp hsum_sq_eq i (mem_univ i)
      exact sq_eq_zero_iff.mp hi_sq
    have hcard_le : Fintype.card S ≤ Module.finrank ℝ (OMA.S_mo_196319.Space 9) :=
      hli.fintype_card_le_finrank
    have hfinrank : Module.finrank ℝ (OMA.S_mo_196319.Space 9) = 9 := by
      simp [OMA.S_mo_196319.Space]
    have hS_card : S.card ≤ 9 := by
      simpa [Fintype.card_coe, hfinrank] using hcard_le
    have hK_card : S.card + 1 = K.card := Finset.card_erase_add_one hx₀
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK]
    simp

end OMA.P_mo_196319_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1.H2 := OMA.P_mo_196319_R1_H4_R1_H2.main

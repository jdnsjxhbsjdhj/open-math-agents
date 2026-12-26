import OMAStatements.S_mo_340075
import Mathlib

open OMA.S_mo_340075

theorem OMA.solution : type_of% @OMA.S_mo_340075.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Comparison angle bounds and equality cases
    intro a b c ha hb hc hcab habc hbac
    have hden : 0 < 2 * a * b := by positivity
    unfold cosAngle
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hden]; nlinarith
    · rw [div_le_iff₀ hden]; nlinarith
    · rw [div_eq_iff hden.ne']
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · rw [div_eq_iff hden.ne']
      constructor
      · intro h
        have hsq : c ^ 2 = (a - b) ^ 2 := by nlinarith
        have hsq' : c ^ 2 = |a - b| ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (a - b)]
      · intro h
        have hsq : c ^ 2 = (a - b) ^ 2 := by rw [h, sq_abs]
        linarith
  · -- (2) Euclidean (m, 0)-strainer at the origin
    intro m i j
    dsimp only
    have hsingle_norm : ∀ k : Fin m, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k => by simp
    have hinner_eq : ∀ k l : Fin m,
        inner ℝ (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) =
        if k = l then 1 else 0 := fun k l => by
      simp [EuclideanSpace.inner_single_left]
    refine ⟨hsingle_norm i, by rw [norm_neg, hsingle_norm i], ?_, fun hij => ?_⟩
    · rw [inner_neg_right, hinner_eq i i]; simp
    · refine ⟨by simp [hinner_eq i j, hij], ?_, ?_⟩
      · rw [inner_neg_right, hinner_eq i j]; simp [hij]
      · rw [inner_neg_left, inner_neg_right, neg_neg, hinner_eq i j]; simp [hij]
  · -- (3) Almost-orthogonal unit vectors in R^n are linearly independent, so m <= n
    intro n m hm u hnorm hsmall
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hli : LinearIndependent ℝ u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      push Not at hne
      obtain ⟨k₀, hk₀⟩ := hne
      have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
      obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m => |c j|) hne_univ
      have hci_pos : 0 < |c i| :=
        lt_of_lt_of_le (abs_pos.mpr hk₀) (hmax k₀ (Finset.mem_univ k₀))
      have hinner0 : inner ℝ (u i) (∑ j : Fin m, c j • u j) = 0 := by rw [hc, inner_zero_right]
      rw [inner_sum] at hinner0
      have hsplit : inner ℝ (u i) (c i • u i) +
          ∑ j ∈ Finset.univ.erase i, inner ℝ (u i) (c j • u j) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hinner0
        exact hinner0
      have hdiag : inner ℝ (u i) (c i • u i) = c i := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm i]; ring
      rw [hdiag] at hsplit
      have hci_eq : |c i| = |∑ j ∈ Finset.univ.erase i, c j * inner ℝ (u i) (u j)| := by
        have hsum_eq : c i = -(∑ j ∈ Finset.univ.erase i, c j * inner ℝ (u i) (u j)) := by
          have : ∑ j ∈ Finset.univ.erase i, inner ℝ (u i) (c j • u j) =
              ∑ j ∈ Finset.univ.erase i, c j * inner ℝ (u i) (u j) :=
            Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _
          linarith
        rw [hsum_eq, abs_neg]
      have hbound : |∑ j ∈ Finset.univ.erase i, c j * inner ℝ (u i) (u j)| < |c i| := by
        calc |∑ j ∈ Finset.univ.erase i, c j * inner ℝ (u i) (u j)|
            ≤ ∑ j ∈ Finset.univ.erase i, |c j * inner ℝ (u i) (u j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase i, |c j| * |inner ℝ (u i) (u j)| :=
              Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, |c i| * (1 / (m : ℝ)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              exact mul_le_mul (hmax j (Finset.mem_univ j)) (hsmall i j hji).le
                (abs_nonneg _) hci_pos.le
          _ = ((Finset.univ.erase i).card : ℝ) * (|c i| * (1 / (m : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * |c i| := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              ring
          _ < 1 * |c i| := by
              have hlt1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) < 1 := by
                rw [div_lt_one hm_pos]
                have : m - 1 < m := by omega
                exact_mod_cast this
              exact mul_lt_mul_of_pos_right hlt1 hci_pos
          _ = |c i| := one_mul _
      linarith
    refine ⟨hli, ?_⟩
    have hcard := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard

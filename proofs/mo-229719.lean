import OMAStatements.S_mo_229719
import Mathlib

open OMA.S_mo_229719

theorem OMA.solution : type_of% @OMA.S_mo_229719.main := by
  classical
  intro n A V _ _ _ _ _ _ e ε d hsq hanti hlinear hcomm
  have square (v : V) : cliffordDirac e d (cliffordDirac e d v) =
      ∑ k : Fin n, ε k • d k (d k v) := by
    let F (j k : Fin n) : V := (e j * e k) • d j (d k v)
    let G (j k : Fin n) : V := if j = k then 0 else F j k
    have hdiag (j : Fin n) : F j j = ε j • d j (d j v) := by
      dsimp [F]
      rw [hsq, smul_assoc, one_smul]
    have hpair (j k : Fin n) : G j k + G k j = 0 := by
      by_cases hjk : j = k
      · subst k
        simp [G]
      · simp only [G, if_neg hjk, if_neg (Ne.symm hjk), F]
        rw [← hcomm j k v, ← add_smul, hanti j k hjk, zero_smul]
    have hzero : (∑ j, ∑ k, G j k) = 0 := by
      let s : V := ∑ j, ∑ k, G j k
      have hswap : (∑ j, ∑ k, G k j) = s := Finset.sum_comm
      have htwo : (2 : ℝ) • s = 0 := by
        rw [two_smul]
        calc
          s + s = (∑ j, ∑ k, (G j k + G k j)) := by
            simp only [Finset.sum_add_distrib, hswap, s]
          _ = 0 := by simp [hpair]
      calc
        s = (2 : ℝ)⁻¹ • ((2 : ℝ) • s) := (inv_smul_smul₀ (by norm_num) s).symm
        _ = 0 := by rw [htwo, smul_zero]
    calc
      cliffordDirac e d (cliffordDirac e d v) = ∑ j, ∑ k, F j k := by
        simp only [cliffordDirac, map_sum, Finset.smul_sum, hlinear, mul_smul, F]
      _ = ∑ j, ∑ k, ((if j = k then F j j else 0) + G j k) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        by_cases hjk : j = k
        · subst k
          simp [G]
        · simp [G, hjk]
      _ = ∑ j, ε j • d j (d j v) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          hdiag, hzero, add_zero]
  refine ⟨square, ?_⟩
  intro hsign d₀ hlinear₀ hcomm₀ v
  have hplus (x y : V) : cliffordDirac e d (x + y) =
      cliffordDirac e d x + cliffordDirac e d y := by
    simp only [cliffordDirac, map_add, smul_add, Finset.sum_add_distrib]
  have hminus (x y : V) : cliffordDirac e d (x - y) =
      cliffordDirac e d x - cliffordDirac e d y := by
    simp only [cliffordDirac, map_sub, smul_sub, Finset.sum_sub_distrib]
  have hcross : d₀ (cliffordDirac e d v) = cliffordDirac e d (d₀ v) := by
    simp only [cliffordDirac, map_sum, hlinear₀, hcomm₀]
  have hneg : cliffordDirac e d (cliffordDirac e d v) = -(∑ k, d k (d k v)) := by
    simp only [square v, hsign, neg_one_smul, Finset.sum_neg_distrib]
  constructor
  · rw [map_sub, hminus, hcross, hneg]
    abel
  · rw [map_add, hplus, hcross, hneg]
    abel

import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H2

open OMA.R_mo_336798_R1_H3_R1_H3_R1

private lemma sum_indicator {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∑ v : Fin n, (if P v then (1 : ℤ) else 0)) = ({v : Fin n | P v}.ncard : ℤ) := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  exact_mod_cast congrArg Finset.card
    (by ext v; simp : Finset.univ.filter P = {v : Fin n | P v}.toFinset)

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1.H2 := by
  classical
  intro n m G hmen
  rcases hmen with ⟨hm0, hn, hdeg, hpair, htri⟩
  have hm2 : (1 : ℤ) ≤ m ^ 2 := by
    have hpos : 0 < m ^ 2 := sq_pos_of_ne_zero hm0
    omega
  have hn2 : 2 ≤ n := by
    have : (16 : ℤ) ≤ n := by linarith
    omega
  have hsym_val : ∀ u v : Fin n,
      (if G.Adj u v then (-1 : ℤ) else 1) = (if G.Adj v u then (-1 : ℤ) else 1) := by
    intro u v
    simp [G.adj_comm]
  have hsq_val : ∀ u v : Fin n,
      (if G.Adj u v then (-1 : ℤ) else 1) * (if G.Adj u v then (-1 : ℤ) else 1) = 1 := by
    intro u v
    by_cases h : G.Adj u v <;> simp [h]
  have hrow : ∀ u : Fin n, ∑ w : Fin n, (if G.Adj u w then (-1 : ℤ) else 1) = 4 * m := by
    intro u
    have hrew : ∀ w : Fin n,
        (if G.Adj u w then (-1 : ℤ) else 1) = 1 - 2 * (if G.Adj w u then (1 : ℤ) else 0) := by
      intro w
      rw [hsym_val u w]
      by_cases h : G.Adj w u <;> simp [h]
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      OMA.P_mo_336798_R1_H3_R1_H3_R1_H2.sum_indicator, hdeg u, hn]
    ring
  refine ⟨hn2, 2 * m, fun x y => if G.Adj x y then (-1 : ℤ) else 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · intro x y
    by_cases h : G.Adj x y <;> simp [h]
  · intro x
    simp
  · intro x y
    exact hsym_val x y
  · intro x y
    by_cases h : G.Adj x y <;> simp [h]
  · intro x
    rw [hrow x]
    ring
  · intro x y
    by_cases hxy : x = y
    · subst hxy
      simp [hsq_val]
    · simp only [hxy, ↓reduceIte]
      have hrew : ∀ w : Fin n,
          (if G.Adj x w then (-1 : ℤ) else 1) * (if G.Adj y w then (-1 : ℤ) else 1) =
            1 - 2 * (if G.Adj w x then (1 : ℤ) else 0) - 2 * (if G.Adj w y then (1 : ℤ) else 0) +
              4 * (if G.Adj w x ∧ G.Adj w y then (1 : ℤ) else 0) := by
        intro w
        rw [hsym_val x w, hsym_val y w]
        by_cases hx : G.Adj w x <;> by_cases hy : G.Adj w y <;> simp [hx, hy]
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H2.sum_indicator, hdeg x, hdeg y, hpair x y hxy, hn]
      ring
  · intro x y z
    by_cases hxy : x = y
    · subst hxy
      have hlhs : ∑ w : Fin n,
          (if G.Adj x w then (-1 : ℤ) else 1) * (if G.Adj x w then (-1 : ℤ) else 1) *
            (if G.Adj z w then (-1 : ℤ) else 1) = 4 * m := by
        simp_rw [hsq_val, one_mul, hrow z]
      rw [hlhs]
      simp only [G.irrefl, ↓reduceIte, mul_one]
      rw [hsym_val z x, mul_assoc, hsq_val x z]
      ring
    · by_cases hyz : y = z
      · subst hyz
        have hlhs : ∑ w : Fin n,
            (if G.Adj x w then (-1 : ℤ) else 1) * (if G.Adj y w then (-1 : ℤ) else 1) *
              (if G.Adj y w then (-1 : ℤ) else 1) = 4 * m := by
          simp_rw [mul_assoc, hsq_val, mul_one, hrow x]
        rw [hlhs]
        simp only [G.irrefl, ↓reduceIte, mul_one]
        rw [hsym_val y x, mul_assoc, hsq_val x y]
        ring
      · by_cases hxz : x = z
        · subst hxz
          have hlhs : ∑ w : Fin n,
              (if G.Adj x w then (-1 : ℤ) else 1) * (if G.Adj y w then (-1 : ℤ) else 1) *
                (if G.Adj x w then (-1 : ℤ) else 1) = 4 * m := by
            have hterm : ∀ w : Fin n,
                (if G.Adj x w then (-1 : ℤ) else 1) * (if G.Adj y w then (-1 : ℤ) else 1) *
                  (if G.Adj x w then (-1 : ℤ) else 1) = (if G.Adj y w then (-1 : ℤ) else 1) := by
              intro w
              calc (if G.Adj x w then (-1 : ℤ) else 1) * (if G.Adj y w then (-1 : ℤ) else 1) *
                    (if G.Adj x w then (-1 : ℤ) else 1)
                  = ((if G.Adj x w then (-1 : ℤ) else 1) * (if G.Adj x w then (-1 : ℤ) else 1)) *
                    (if G.Adj y w then (-1 : ℤ) else 1) := by ring
                _ = (if G.Adj y w then (-1 : ℤ) else 1) := by rw [hsq_val, one_mul]
            simp_rw [hterm, hrow y]
          rw [hlhs]
          simp only [G.irrefl, ↓reduceIte, mul_one]
          rw [hsym_val y x, mul_assoc, hsq_val x y]
          ring
        · have hrew : ∀ w : Fin n,
              (if G.Adj x w then (-1 : ℤ) else 1) * (if G.Adj y w then (-1 : ℤ) else 1) *
                (if G.Adj z w then (-1 : ℤ) else 1) =
              1 - 2 * (if G.Adj w x then (1 : ℤ) else 0) -
                2 * (if G.Adj w y then (1 : ℤ) else 0) -
                2 * (if G.Adj w z then (1 : ℤ) else 0) +
                4 * (if G.Adj w x ∧ G.Adj w y then (1 : ℤ) else 0) +
                4 * (if G.Adj w y ∧ G.Adj w z then (1 : ℤ) else 0) +
                4 * (if G.Adj w x ∧ G.Adj w z then (1 : ℤ) else 0) -
                8 * (if G.Adj w x ∧ G.Adj w y ∧ G.Adj w z then (1 : ℤ) else 0) := by
            intro w
            rw [hsym_val x w, hsym_val y w, hsym_val z w]
            by_cases hx : G.Adj w x <;> by_cases hy : G.Adj w y <;> by_cases hz : G.Adj w z <;>
              simp [hx, hy, hz]
          simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, OMA.P_mo_336798_R1_H3_R1_H3_R1_H2.sum_indicator,
            hdeg x, hdeg y, hdeg z, hpair x y hxy, hpair y z hyz, hpair x z hxz, hn]
          rcases htri x y z hxy hyz hxz with ⟨heven, hodd⟩
          rw [hsym_val z x]
          by_cases e1 : G.Adj x y <;> by_cases e2 : G.Adj y z <;> by_cases e3 : G.Adj x z
          · rw [hodd (Or.inr (Or.inr (Or.inr ⟨e1, e2, e3⟩)))]; simp [e1, e2, e3]; ring
          · rw [heven (Or.inr (Or.inl ⟨e1, e2, e3⟩))]; simp [e1, e2, e3]; ring
          · rw [heven (Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩)))]; simp [e1, e2, e3]; ring
          · rw [hodd (Or.inl ⟨e1, e2, e3⟩)]; simp [e1, e2, e3]; ring
          · rw [heven (Or.inr (Or.inr (Or.inr ⟨e1, e2, e3⟩)))]; simp [e1, e2, e3]; ring
          · rw [hodd (Or.inr (Or.inl ⟨e1, e2, e3⟩))]; simp [e1, e2, e3]; ring
          · rw [hodd (Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩)))]; simp [e1, e2, e3]; ring
          · rw [heven (Or.inl ⟨e1, e2, e3⟩)]; simp [e1, e2, e3]; ring

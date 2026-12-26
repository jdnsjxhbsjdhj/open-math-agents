import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @justinehler

open scoped Classical

private lemma ncard_eq_sum_ite {n : ℕ} (P : Fin n → Prop) :
    ({v : Fin n | P v}.ncard : ℤ) = ∑ v : Fin n, if P v then (1 : ℤ) else 0 := by
  have hset : {v : Fin n | P v} = ((Finset.univ.filter P : Finset (Fin n)) : Set (Fin n)) := by
    ext v
    simp
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.sum_boole]

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m H G hadj hm hn hpm _hdiag hsym hrow horth hst hasym
  have hind : ∀ u v : Fin n, (if G.Adj v u then (2 : ℤ) else 0) = 1 - H u v := by
    intro u v
    by_cases h : G.Adj v u
    · have hH : H u v = -1 := by
        rw [hsym u v]
        exact (hadj v u).mp h
      rw [if_pos h, hH]
      norm_num
    · have hne : H u v ≠ -1 := fun h' => h ((hadj v u).mpr (by rw [hsym v u]; exact h'))
      rcases hpm u v with h1 | h1
      · rw [if_neg h, h1]
        norm_num
      · exact absurd h1 hne
  have htriple : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → G.Adj x y → G.Adj y z →
      8 * ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) =
        16 * m ^ 2 - 12 * m - 4 * m * H x z := by
    intro x y z hxy hyz hxz haxy hayz
    have hHxy : H x y = -1 := (hadj x y).mp haxy
    have hHyz : H y z = -1 := (hadj y z).mp hayz
    have hval : ∑ v : Fin n, (1 - H x v) * (1 - H y v) * (1 - H z v) =
        16 * m ^ 2 - 12 * m - 4 * m * H x z := by
      have hexp : ∀ v : Fin n,
          (1 - H x v) * (1 - H y v) * (1 - H z v) =
            1 - H x v - H y v - H z v + H x v * H y v + H x v * H z v + H y v * H z v -
              H x v * H y v * H z v := fun v => by ring
      simp_rw [hexp]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hconst : ∑ _v : Fin n, (1 : ℤ) = (n : ℤ) := by simp
      rw [hconst, hn, hrow x, hrow y, hrow z,
        horth x y hxy, horth x z hxz, horth y z hyz,
        hst x y z hxy hyz hxz hHxy hHyz]
      ring
    have hmul : 8 * ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) =
        ∑ v : Fin n, (1 - H x v) * (1 - H y v) * (1 - H z v) := by
      rw [ncard_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hind x v, ← hind y v, ← hind z v]
      split_ifs <;> simp_all
    rw [hmul, hval]
  refine ⟨?_, hm, hn, ?_, ?_, ?_, ?_⟩
  · intro f v
    have hH : ∀ x y : Fin n, H (f x) (f y) = H x y := by
      intro x y
      have hiff : H (f x) (f y) = -1 ↔ H x y = -1 := by
        rw [← hadj (f x) (f y), ← hadj x y]
        exact f.map_rel_iff'
      rcases hpm (f x) (f y) with h1 | h1 <;> rcases hpm x y with h2 | h2
      · rw [h1, h2]
      · exact absurd (hiff.mpr h2) (by rw [h1]; omega)
      · exact absurd (hiff.mp h1) (by rw [h2]; omega)
      · rw [h1, h2]
    exact hasym f.toEquiv hH v
  · intro x
    have hval : ∑ v : Fin n, (1 - H x v) = 16 * m ^ 2 - 4 * m := by
      calc ∑ v : Fin n, (1 - H x v)
          = ∑ _v : Fin n, (1 : ℤ) - ∑ v : Fin n, H x v := by rw [Finset.sum_sub_distrib]
        _ = (n : ℤ) - 4 * m := by simp [hrow x]
        _ = 16 * m ^ 2 - 4 * m := by rw [hn]
    have hmul : 2 * ({v : Fin n | G.Adj v x}.ncard : ℤ) = ∑ v : Fin n, (1 - H x v) := by
      rw [ncard_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hind x v]
      split_ifs <;> simp_all
    linarith
  · intro x y hxy
    have hval : ∑ v : Fin n, (1 - H x v) * (1 - H y v) = 16 * m ^ 2 - 8 * m := by
      have hexp : ∀ v : Fin n,
          (1 - H x v) * (1 - H y v) = 1 - H x v - H y v + H x v * H y v := fun v => by ring
      simp_rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hconst : ∑ _v : Fin n, (1 : ℤ) = (n : ℤ) := by simp
      rw [hconst, hn, hrow x, hrow y, horth x y hxy]
      ring
    have hmul : 4 * ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) =
        ∑ v : Fin n, (1 - H x v) * (1 - H y v) := by
      rw [ncard_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hind x v, ← hind y v]
      split_ifs <;> simp_all
    linarith
  · intro x y z hxy hyz hxz haxy hayz haxz
    have h := htriple x y z hxy hyz hxz haxy hayz
    rw [(hadj x z).mp haxz] at h
    linarith
  · intro x y z hxy hyz hxz haxy hayz haxz
    have h := htriple x y z hxy hyz hxz haxy hayz
    have hHxz : H x z = 1 := by
      rcases hpm x z with h1 | h1
      · exact h1
      · exact absurd ((hadj x z).mpr h1) haxz
    rw [hHxz] at h
    linarith

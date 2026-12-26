import OMAStatements.S_mo_310357

open OMA.S_mo_310357
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_310357.main := by
  classical
  intro k G V _ _ _ _ _ _ _ d hn _ hd
  let c : k := (Fintype.card G : k)⁻¹
  let avg : V → V := fun v => c • ∑ g : G, g • v
  have hconst (v : V) : c • (∑ _ : G, v) = v := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
    simp [c, hn]
  have hinv (v : V) (g : G) : g • avg v = avg v := by
    change g • (c • ∑ h : G, h • v) = c • ∑ h : G, h • v
    rw [smul_comm, Finset.smul_sum]
    simp only [← mul_smul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hmap (v : V) : d (avg v) = avg (d v) := by
    simp [avg, map_sum, hd]
  constructor
  · rintro v hv ⟨u, rfl⟩
    refine ⟨avg u, hinv u, ?_⟩
    rw [hmap]
    simpa only [avg, hv] using hconst (d u)
  · intro v hz hv
    choose u hu using hv
    refine ⟨avg v, hinv v, ?_, -(c • ∑ g : G, u g), ?_⟩
    · simp [hmap, hz, avg]
    · have hsum : (∑ g : G, d (u g)) = (∑ g : G, g • v) - ∑ _ : G, v := by
        simp only [← hu, Finset.sum_sub_distrib]
      rw [map_neg, map_smul, map_sum, hsum, smul_sub, hconst, neg_sub]

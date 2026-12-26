import OMAStatements.S_mo_152360
import Mathlib

open OMA.S_mo_152360 in
theorem OMA.solution : type_of% @OMA.S_mo_152360.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ _ K _ _ _
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hp0 : algebraMap R K p ≠ 0 := by
      intro h
      exact hp.ne_zero (hinj (by rw [h, map_zero]))
    refine ⟨⟨Units.mk0 _ hp0, ?_⟩, ⟨(algebraMap R K p)⁻¹, ?_⟩, ?_⟩
    · intro v hv
      have h : (v : R) = p := hinj hv
      exact hp.not_isUnit (h ▸ v.isUnit)
    · intro r hr
      have h : p * r = 1 := by
        apply hinj
        rw [map_mul, hr, map_one, mul_inv_cancel₀ hp0]
      exact hp.not_isUnit (IsUnit.of_mul_eq_one _ h)
    · intro n hn z hz
      have hi : IsIntegral R z := by
        apply IsIntegral.of_pow hn
        rw [hz]
        exact isIntegral_one
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
      refine ⟨r, ⟨?_, hr⟩, ?_⟩
      · apply hinj
        rw [map_pow, hr, hz, map_one]
      · rintro s ⟨_, hs⟩
        exact hinj (hs.trans hr.symm)
  · intro V _ n hn
    refine ⟨?_, ?_⟩
    · intro c
      have h : ∑ i, twist n c i = - ∑ i, twist n c i := by
        conv_lhs => unfold twist
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold twist
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hn j i]
        ring
      omega
    · rintro ⟨i, j, hij, hpos⟩
      classical
      refine Set.infinite_of_injective_forall_mem
        (f := fun t : ℤ => twist n (fun x => if x = i then t else 0)) ?_ (fun t => ⟨_, rfl⟩)
      intro s t hst
      have key : ∀ t : ℤ, twist n (fun x => if x = i then t else 0) j = (n i j : ℤ) * t := by
        intro t
        simp [twist, hij.symm, hn j i]
      have h := congrFun hst j
      simp only [key] at h
      have h0 : (n i j : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact mul_left_cancel₀ h0 h
  · intro k hk d a
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    have ht : ∀ c : Bool → ℤ, twist (twoComp k) c true = k * (c false - c true) := by
      intro c; simp [twist, twoComp]
    have hf : ∀ c : Bool → ℤ, twist (twoComp k) c false = - (k * (c false - c true)) := by
      intro c; simp [twist, twoComp]; ring
    have h1 := Int.emod_add_mul_ediv (d true - a) k
    have h2 := Int.emod_nonneg (d true - a) hk'.ne'
    have h3 := Int.emod_lt_of_pos (d true - a) hk'
    refine ⟨_, ⟨⟨fun b => if b then (d true - a) / k else 0, rfl⟩, ?_, ?_⟩, ?_⟩
    · simp only [ht]
      simp
      linarith
    · simp only [ht]
      simp
      linarith
    · rintro e ⟨⟨c, rfl⟩, h4, h5⟩
      simp only [ht] at h4 h5
      have hm : c false - c true = - ((d true - a) / k) := by
        have h6 : c false - c true + (d true - a) / k < 1 := by
          by_contra h
          nlinarith
        have h7 : -1 < c false - c true + (d true - a) / k := by
          by_contra h
          nlinarith
        omega
      funext b
      cases b
      · simp only [hf, hm]
        simp
      · simp only [ht, hm]
        simp

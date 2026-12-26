import OMAStatements.S_mo_410253
import Mathlib

open OMA.S_mo_410253

theorem OMA.solution : type_of% @OMA.S_mo_410253.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ G _ _ V _ _ _ _ hcard
    have hmem : ∀ v : V, reynolds k G V v ∈ invSub k G V := by
      intro v h
      change h • ((Fintype.card G : k)⁻¹ • ∑ g : G, g • v) =
        (Fintype.card G : k)⁻¹ • ∑ g : G, g • v
      rw [smul_comm, Finset.smul_sum]
      congr 1
      simp_rw [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • v)
    have hfix : ∀ v ∈ invSub k G V, reynolds k G V v = v := by
      intro v hv
      change (Fintype.card G : k)⁻¹ • ∑ g : G, g • v = v
      have hsum : ∑ g : G, g • v = ∑ _g : G, v :=
        Finset.sum_congr rfl (fun g _ => hv g)
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        inv_mul_cancel₀ hcard, one_smul]
    have hidem : (reynolds k G V).comp (reynolds k G V) = reynolds k G V := by
      apply LinearMap.ext; intro v; exact hfix _ (hmem v)
    let e : V ≃ₗ[k] (invSub k G V × LinearMap.ker (reynolds k G V)) :=
      { toFun := fun v => (⟨reynolds k G V v, hmem v⟩,
          ⟨v - reynolds k G V v, by rw [LinearMap.mem_ker, map_sub, hfix _ (hmem v), sub_self]⟩)
        invFun := fun q => q.1.1 + q.2.1
        map_add' := fun u v => by ext <;> simp [map_add] <;> abel
        map_smul' := fun c v => by ext <;> simp [map_smul, smul_sub]
        left_inv := fun v => by simp
        right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
          rw [LinearMap.mem_ker] at hb
          ext
          · simp [map_add, hfix a ha, hb]
          · simp [map_add, hfix a ha, hb] }
    exact ⟨hmem, hfix, hidem, ⟨e⟩⟩
  · intro k _ G _ _ V W _ _ _ _ _ _ _ _ f hcard heq hsurj w hw
    obtain ⟨u, rfl⟩ := hsurj w
    have hmem : reynolds k G V u ∈ invSub k G V := by
      intro h
      change h • ((Fintype.card G : k)⁻¹ • ∑ g : G, g • u) =
        (Fintype.card G : k)⁻¹ • ∑ g : G, g • u
      rw [smul_comm, Finset.smul_sum]
      congr 1
      simp_rw [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • u)
    refine ⟨reynolds k G V u, hmem, ?_⟩
    change f ((Fintype.card G : k)⁻¹ • ∑ g : G, g • u) = f u
    rw [map_smul, map_sum]
    have hsum : ∑ g : G, f (g • u) = ∑ _g : G, f u :=
      Finset.sum_congr rfl (fun g _ => (heq g u).trans (hw g))
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  · decide

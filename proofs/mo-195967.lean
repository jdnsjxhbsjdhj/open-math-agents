import OMAStatements.S_mo_195967
import Mathlib

open OMA.S_mo_195967

theorem OMA.solution : type_of% @OMA.S_mo_195967.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Primary and secondary obstruction 2-cocycle closure
    intro K _ L1 L2 L3 _ _ _ _ _ _ d1 d2 br11 br12 br21 hleib _ _
    refine ⟨fun θ1 h1 => ?_, fun θ1 θ2 h1 h2 hjac => ?_⟩
    · rw [hleib θ1 θ1, h1, map_zero, LinearMap.zero_apply, map_zero, sub_self]
    · rw [hleib θ1 θ2, h1, h2, map_zero, LinearMap.zero_apply, map_neg, map_smul,
          hjac, smul_zero, neg_zero, sub_self]
  · -- (2) Exact order-by-order Maurer-Cartan expansion up to t^6
    intro K _ L1 L2 _ _ _ _ d1 br θ1 θ2 θ3 t h2 hsym
    dsimp only
    have h2inv : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by field_simp [h2]; ring
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hsym θ2 θ1, hsym θ3 θ1, hsym θ3 θ2, smul_add, smul_smul]
    calc _ = t • d1 θ1 + t ^ 2 • d1 θ2 + t ^ 3 • d1 θ3 +
            ((2 : K)⁻¹ * (t * t)) • br θ1 θ1 +
            ((2 : K)⁻¹ * (t * t ^ 2) + (2 : K)⁻¹ * (t ^ 2 * t)) • br θ1 θ2 +
            ((2 : K)⁻¹ * (t * t ^ 3) + (2 : K)⁻¹ * (t ^ 3 * t)) • br θ1 θ3 +
            ((2 : K)⁻¹ * (t ^ 2 * t ^ 2)) • br θ2 θ2 +
            ((2 : K)⁻¹ * (t ^ 2 * t ^ 3) + (2 : K)⁻¹ * (t ^ 3 * t ^ 2)) • br θ2 θ3 +
            ((2 : K)⁻¹ * (t ^ 3 * t ^ 3)) • br θ3 θ3 := by
          simp only [add_smul]; abel
      _ = t • d1 θ1 + t ^ 2 • d1 θ2 + t ^ 3 • d1 θ3 +
            (t ^ 2 * (2 : K)⁻¹) • br θ1 θ1 +
            t ^ 3 • br θ1 θ2 +
            t ^ 4 • br θ1 θ3 +
            (t ^ 4 * (2 : K)⁻¹) • br θ2 θ2 +
            t ^ 5 • br θ2 θ3 +
            (t ^ 6 * (2 : K)⁻¹) • br θ3 θ3 := by
          rw [show (2 : K)⁻¹ * (t * t) = t ^ 2 * (2 : K)⁻¹ by ring,
              show (2 : K)⁻¹ * (t * t ^ 2) + (2 : K)⁻¹ * (t ^ 2 * t) = t ^ 3 by
                linear_combination t ^ 3 * h2inv,
              show (2 : K)⁻¹ * (t * t ^ 3) + (2 : K)⁻¹ * (t ^ 3 * t) = t ^ 4 by
                linear_combination t ^ 4 * h2inv,
              show (2 : K)⁻¹ * (t ^ 2 * t ^ 2) = t ^ 4 * (2 : K)⁻¹ by ring,
              show (2 : K)⁻¹ * (t ^ 2 * t ^ 3) + (2 : K)⁻¹ * (t ^ 3 * t ^ 2) = t ^ 5 by
                linear_combination t ^ 5 * h2inv,
              show (2 : K)⁻¹ * (t ^ 3 * t ^ 3) = t ^ 6 * (2 : K)⁻¹ by ring]
      _ = _ := by
          abel
  · -- (3) Abelian DGLA unobstructedness
    intro K _ L1 L2 _ _ _ _ d1 θ1 t h1
    simp [map_smul, h1]

import OMAStatements.S_mo_248322
import Mathlib

namespace OMA.P_mo_248322

open OMA.S_mo_248322

end OMA.P_mo_248322

open OMA.P_mo_248322 OMA.S_mo_248322 in
theorem OMA.solution : type_of% @OMA.S_mo_248322.main := by
  intro G _ f δ u n
  have hnorm : (s1Subgroup G).Normal := MonoidHom.normal_ker _
  have hsurj : Function.Surjective (MonoidHom.fst G (Multiplicative ℤ)) :=
    fun g => ⟨(g, 1), rfl⟩
  refine ⟨hnorm, ⟨QuotientGroup.quotientKerEquivOfSurjective _ hsurj⟩,
    fun _ _ => by ext <;> simp,
    fun g => ⟨rfl, fun x => by ext <;> simp⟩,
    ⟨by rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero],
     ⟨fun h => by have := congrArg (fun t => t - f) h; simpa using this,
      fun h => by rw [h, add_zero]⟩,
     ⟨δ - f, by abel⟩⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h1 : u.1 * v.1 + u.2 * v.2 = 1 := congrArg Prod.fst hv
    have h2 : u.1 * v.2 + u.2 * v.1 = 0 := congrArg Prod.snd hv
    have haug : (u.1 + u.2) * (v.1 + v.2) = 1 := by linarith
    have hsgn : (u.1 - u.2) * (v.1 - v.2) = 1 := by linarith
    have ha : u.1 + u.2 = 1 ∨ u.1 + u.2 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one haug
    have hs : u.1 - u.2 = 1 ∨ u.1 - u.2 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hsgn
    have hsq : zgMul u u = (1, 0) := by
      unfold zgMul
      rcases ha with ha | ha <;> rcases hs with hs | hs
      · have h1u : u.1 = 1 := by omega
        have h2u : u.2 = 0 := by omega
        simp [h1u, h2u]
      · have h1u : u.1 = 0 := by omega
        have h2u : u.2 = 1 := by omega
        simp [h1u, h2u]
      · have h1u : u.1 = 0 := by omega
        have h2u : u.2 = -1 := by omega
        simp [h1u, h2u]
      · have h1u : u.1 = -1 := by omega
        have h2u : u.2 = 0 := by omega
        simp [h1u, h2u]
    refine ⟨hsq, by rw [hsq]; decide⟩
  · intro hn
    unfold surgeryChiShift
    constructor
    · intro hev
      have hodd : Odd (n - 1) := by rcases hev with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      rw [hodd.neg_one_pow]; norm_num
    · intro hodd
      have hev : Even (n - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
      rw [hev.neg_one_pow]; norm_num

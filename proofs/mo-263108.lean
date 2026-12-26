import OMAStatements.S_mo_263108
import Mathlib

open OMA.S_mo_263108

theorem OMA.solution : type_of% @OMA.S_mo_263108.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Xj Xi f pj pi hfp
    constructor
    · intro hmap
      ext x
      constructor
      · intro hx
        by_contra hne
        exact hmap hne hx
      · intro hx
        rw [Set.mem_singleton_iff.mp hx]
        exact hfp
    · intro hpre x hx hfx
      have : x ∈ f ⁻¹' {pi} := hfx
      rw [hpre] at this
      exact hx this
  · intro Xk Xj Xi g f Zi
    exact ⟨fun _ hx => hx, rfl⟩
  · intro k _ _ hmap
    obtain ⟨a, ha⟩ := exists_ne (0 : k)
    have hmem : ((0 : k), a) ∈ ({((0 : k), (0 : k))}ᶜ : Set (k × k)) := by
      intro heq
      exact ha (congrArg Prod.snd heq)
    exact hmap hmem rfl
  · intro k _ A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      a1 a2 a3 a4 b1 b2 b3 b4 f1 f2 f3 f4 f5
      ha12 ha23 ha34 hb12 hb23 hb34 hc1 hc2 hc3 hc4 hf1 hf2 hf4 hf5
    have h1 : ∀ x, f2 (a1 x) = b1 (f1 x) := fun x => congrArg (fun φ => φ x) hc1
    have h2 : ∀ x, f3 (a2 x) = b2 (f2 x) := fun x => congrArg (fun φ => φ x) hc2
    have h3 : ∀ x, f4 (a3 x) = b3 (f3 x) := fun x => congrArg (fun φ => φ x) hc3
    have h4 : ∀ x, f5 (a4 x) = b4 (f4 x) := fun x => congrArg (fun φ => φ x) hc4
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hba : b3 (f3 x) = 0 := by rw [hx, map_zero]
      have ha3x : a3 x = 0 := hf4.1 (by rw [h3 x, hba, map_zero])
      have hxker : x ∈ a2.range := by
        rw [ha23]
        exact ha3x
      obtain ⟨y, rfl⟩ := hxker
      have hbf2 : f2 y ∈ b1.range := by
        rw [hb12]
        change b2 (f2 y) = 0
        rw [← h2 y, hx]
      obtain ⟨z, hz⟩ := hbf2
      obtain ⟨w, rfl⟩ := hf1 z
      have hy : y = a1 w := hf2.1 (by rw [h1 w, hz])
      rw [hy]
      have : a1 w ∈ a2.ker := by
        rw [← ha12]
        exact LinearMap.mem_range_self a1 w
      exact this
    · intro y
      obtain ⟨x4, hx4⟩ := hf4.2 (b3 y)
      have hfx4 : f5 (a4 x4) = 0 := by
        rw [h4 x4, hx4]
        have : b3 y ∈ b4.ker := by
          rw [← hb34]
          exact LinearMap.mem_range_self b3 y
        exact this
      have ha4 : a4 x4 = 0 := hf5 (by rw [hfx4, map_zero])
      have hx4ker : x4 ∈ a3.range := by
        rw [ha34]
        exact ha4
      obtain ⟨x3, rfl⟩ := hx4ker
      have hdiff : y - f3 x3 ∈ b2.range := by
        rw [hb23]
        change b3 (y - f3 x3) = 0
        rw [map_sub, ← h3 x3, hx4, sub_self]
      obtain ⟨z2, hz2⟩ := hdiff
      obtain ⟨x2, rfl⟩ := hf2.2 z2
      refine ⟨x3 + a2 x2, ?_⟩
      rw [map_add, h2 x2, hz2]
      abel

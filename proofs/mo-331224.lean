import OMAStatements.S_mo_331224
import Mathlib

open OMA.S_mo_331224

theorem OMA.solution : type_of% @OMA.S_mo_331224.main := by
  refine ⟨?_, ?_⟩
  · intro k _ E10 E01 E20 H1 H2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d2 i1 p1 i2 hi1 hp1 hex hi2
    dsimp only
    set edge1 : H1 →ₗ[k] E01 := (LinearMap.ker d2).subtype.comp p1
    set edge2 : E20 →ₗ[k] H2 := i2.comp (Submodule.mkQ (LinearMap.range d2))
    have hker1 : LinearMap.range i1 = LinearMap.ker edge1 := by
      rw [hex]; ext x
      simp only [edge1, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    have hrange1 : LinearMap.range edge1 = LinearMap.ker d2 := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩; exact (p1 x).2
      · intro hy
        obtain ⟨x, hx⟩ := hp1 ⟨y, hy⟩
        exact ⟨x, congrArg Subtype.val hx⟩
    have hker2 : LinearMap.range d2 = LinearMap.ker edge2 := by
      ext z
      simp only [edge2, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
      constructor
      · intro hz; rw [(Submodule.Quotient.mk_eq_zero _).mpr hz, map_zero]
      · intro hz
        have h0 : Submodule.Quotient.mk (p := LinearMap.range d2) z = 0 :=
          hi2 (by rw [hz, map_zero])
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
    have hrk1 : Module.finrank k H1 = Module.finrank k E10 + Module.finrank k (LinearMap.ker d2) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker p1
      rw [LinearMap.range_eq_top.mpr hp1, finrank_top, ← hex,
        LinearMap.finrank_range_of_inj hi1] at hrn
      omega
    have hrk2 : Module.finrank k (E20 ⧸ LinearMap.range d2) ≤ Module.finrank k H2 :=
      LinearMap.finrank_le_finrank_of_injective hi2
    have hdeg : d2 = 0 ↔ Function.Surjective edge1 := by
      rw [← LinearMap.range_eq_top, hrange1, LinearMap.ker_eq_top]
    have hdeg_rk : d2 = 0 →
        Module.finrank k H1 = Module.finrank k E10 + Module.finrank k E01 ∧
        Module.finrank k E20 ≤ Module.finrank k H2 := by
      intro hd0
      have hkt : LinearMap.ker d2 = ⊤ := LinearMap.ker_eq_top.mpr hd0
      have hrb : LinearMap.range d2 = ⊥ := by rw [hd0]; exact LinearMap.range_zero
      refine ⟨?_, ?_⟩
      · rw [hrk1, hkt, finrank_top]
      · have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range d2)
        rw [hrb, finrank_bot, add_zero] at hq
        rw [← hq, ← hrb]; exact hrk2
    exact ⟨hker1, hrange1, hker2, hrk1, hrk2, hdeg, hdeg_rk⟩
  · intro K L _ _ _ _
    have hnorm : ∀ x : K, Algebra.norm K (algebraMap K L x) = x ^ Module.finrank K L :=
      fun x => Algebra.norm_algebraMap x
    refine ⟨hnorm, fun u hu => ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← hnorm u.val]
    exact hu

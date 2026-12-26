import OMAStatements.S_mo_49039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_49039.main := by
  intro R _ _ M _ _ _ N t
  have : Module.IsTorsionFree R M := Module.Flat.isTorsionFree
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsDedekindDomain.flat_iff_torsion_eq_bot]
    ext ⟨x, hx⟩
    simp only [Submodule.mem_torsion_iff, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨r, hr⟩, hrx⟩
      have h0 : r • x = 0 := congrArg Subtype.val hrx
      have hreg : IsSMulRegular M r :=
        (isRegular_iff_ne_zero.mpr (nonZeroDivisors.ne_zero hr)).isSMulRegular
      have hx0 : x = 0 := hreg (show r • x = r • 0 by rw [h0, smul_zero])
      exact Subtype.ext hx0
    · intro h
      have hx0 : x = 0 := congrArg Subtype.val h
      exact ⟨1, Subtype.ext (by simp [hx0])⟩
  · intro m
    rw [LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk (1 : Submonoid.powers t)]
    rw [LocalizedModule.mk_eq]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff c.1 t).mp c.2
      exact ⟨k, by simpa [Submonoid.smul_def, hk] using hc⟩
    · rintro ⟨k, hk⟩
      exact ⟨⟨t ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers t) k⟩,
             by simpa [Submonoid.smul_def] using hk⟩
  · intro ht
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hker : ∃ k : ℕ, t ^ k • m = 0 := by
      rw [LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk (1 : Submonoid.powers t)] at hm
      obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp hm
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff c.1 t).mp c.2
      exact ⟨k, by simpa [Submonoid.smul_def, hk] using hc⟩
    obtain ⟨k, hk⟩ := hker
    have hreg : IsSMulRegular M (t ^ k) :=
      (isRegular_iff_ne_zero.mpr (pow_ne_zero k ht)).isSMulRegular
    exact hreg (show t ^ k • m = t ^ k • 0 by rw [hk, smul_zero])
  · intro x
    refine x.induction_on fun m c ↦ ?_
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff c.1 t).mp c.2
    refine ⟨m, k, ?_⟩
    rw [hk]
    change (c : R) • LocalizedModule.mk m c = LocalizedModule.mk m 1
    rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def]⟩

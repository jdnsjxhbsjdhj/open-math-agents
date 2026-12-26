import OMAStatements.S_mo_483047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483047.main := by
  intro K V _ _ _ _ B hsym hndV NS hndNS
  dsimp only
  let T : Submodule K V :=
    { carrier := {v | ∀ w ∈ NS, B v w = 0}
      add_mem' := fun ha hb w hw ↦ by rw [map_add, LinearMap.add_apply, ha w hw, hb w hw, add_zero]
      zero_mem' := fun w _ ↦ by simp
      smul_mem' := fun c x hx w hw ↦ by rw [map_smul, LinearMap.smul_apply, hx w hw, smul_zero] }
  have hdisj : Disjoint NS T := by
    rw [disjoint_iff]; ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hvNS, hvT⟩; exact hndNS v hvNS hvT
    · rintro rfl; exact ⟨NS.zero_mem, T.zero_mem⟩
  let φ : V →ₗ[K] Module.Dual K NS :=
    { toFun := fun v ↦ (B v).comp NS.subtype
      map_add' := fun x y ↦ by ext w; simp
      map_smul' := fun c x ↦ by ext w; simp }
  have hker : LinearMap.ker φ = T := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    rfl
  have hinj_res : Function.Injective (φ.comp NS.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨x, hx⟩ h0
    apply Subtype.ext
    refine hndNS x hx fun y hy ↦ ?_
    exact congrArg (fun f : Module.Dual K NS ↦ f ⟨y, hy⟩) h0
  have hdim_dual : Module.finrank K (Module.Dual K NS) = Module.finrank K NS :=
    Subspace.dual_finrank_eq
  have hsurj : Function.Surjective φ := by
    have hsurj_res : Function.Surjective (φ.comp NS.subtype) :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dual.symm |>.mp hinj_res
    intro f
    obtain ⟨w, hw⟩ := hsurj_res f
    exact ⟨w.1, hw⟩
  have hrk : Module.finrank K NS + Module.finrank K T = Module.finrank K V := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim_dual, hker] at h
    exact h
  have hcodisj : Codisjoint NS T := by
    rw [codisjoint_iff]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq NS T
    rw [hdisj.eq_bot, finrank_bot, add_zero, hrk] at hsup
    exact hsup
  have hcompl : IsCompl NS T := ⟨hdisj, hcodisj⟩
  have hndT : ∀ v ∈ T, (∀ w ∈ T, B v w = 0) → v = 0 := by
    intro v hvT hvw
    refine hndV v fun y ↦ ?_
    have hy : y ∈ NS ⊔ T := by rw [hcodisj.eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, hvT a ha, hvw b hb, add_zero]
  refine ⟨hcompl, hrk, hndT, fun h22 h1 h20 ↦ ⟨by change 2 ≤ Module.finrank K T; omega, by change Module.finrank K T ≤ 21; omega⟩, by decide⟩

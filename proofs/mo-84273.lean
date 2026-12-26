import OMAStatements.S_mo_84273
import Mathlib
-- ID: mo-84273
-- UTC: 2026-12-25T17:03:39Z
-- SHA: f6f560546c5acbc42518d27a34999c4a86354bef
-- Model: GPT-6
open OMA.S_mo_84273
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_84273.main := by
  have general :
    (∀ (W M E : Type) [CommRing W] [AddCommGroup M] [Module W M] [AddCommGroup E] [Module W E] (p : W),
      (∀ e : E, p • e = 0 → e = 0) →
      -- 1. the graphs of p φ are lifts
      (∀ φ : M →ₗ[W] E, IsLift p (p • φ).graph) ∧
      -- 2. every lift is one of them, for exactly one φ
      (∀ L : Submodule W (M × E), IsLift p L → ∃! φ : M →ₗ[W] E, L = (p • φ).graph) ∧
      -- 3. the split lift is the case φ = 0
      (∀ φ : M →ₗ[W] E, (p • φ).graph = (0 : M →ₗ[W] E).graph ↔ φ = 0) ∧
      -- 4. the comparison isomorphism over M exists and is unique, but it respects the inclusions in D only if L = L'
      (∀ L L' : Submodule W (M × E), IsLift p L → IsLift p L' →
        (∃! e : L ≃ₗ[W] L', ∀ x : L, (e x : M × E).1 = (x : M × E).1) ∧
        ((∃ e : L ≃ₗ[W] L', (∀ x : L, (e x : M × E).1 = (x : M × E).1) ∧
            ∀ x : L, (e x : M × E) = (x : M × E)) ↔ L = L'))) := by
    intro W M E _ _ _ _ _ p hp
    have inj : Function.Injective (fun e : E => p • e) := by
      intro a b h
      exact sub_eq_zero.mp (hp _ (by rw [smul_sub]; exact sub_eq_zero.mpr h))
    have graphs : Function.Injective (fun f : M →ₗ[W] E => (p • f).graph) := by
      intro f g h
      ext x
      apply inj
      have hx : (x, p • f x) ∈ (p • f).graph := rfl
      rw [show (p • f).graph = (p • g).graph from h] at hx
      exact hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f
      constructor
      · constructor
        · intro x y h
          apply Subtype.ext
          exact Prod.ext h ((show x.val.2 = p • f x.val.1 from x.property).trans
            ((congrArg (fun m => p • f m) h).trans (show y.val.2 = p • f y.val.1 from y.property).symm))
        · exact fun m => ⟨⟨(m, p • f m), rfl⟩, rfl⟩
      · constructor
        · rintro ⟨m,e⟩ (h : e = p • f m)
          exact ⟨(m,0), rfl, (0,f m), by simp [h]⟩
        · rintro ⟨m,e⟩ (h : e = 0)
          exact ⟨(m,p • f m), rfl, (0,-f m), by simp [h]⟩
    · intro L h
      have ex (m : M) : ∃ e : E, (m,p • e) ∈ L := by
        obtain ⟨⟨⟨a,b⟩,hab⟩, rfl⟩ := h.1.2 m
        obtain ⟨⟨u,v⟩,hv,⟨s,t⟩,he⟩ := h.2.1 _ hab
        change v = 0 at hv
        have hb : b = p • t := by simpa [hv] using congrArg Prod.snd he
        exact ⟨t, by simpa only [← hb] using hab⟩
      choose f hf using ex
      have uniq (m : M) (e : E) (he : (m,e) ∈ L) : e = p • f m :=
        congrArg (fun z : L => z.val.2) (h.1.1 (a₁ := ⟨(m,e),he⟩) (a₂ := ⟨(m,p • f m), hf m⟩) rfl)
      let F : M →ₗ[W] E :=
        { toFun := f
          map_add' := by
            intro a b
            apply inj
            change p • f (a + b) = p • (f a + f b)
            rw [smul_add]
            exact (uniq _ _ (L.add_mem (hf a) (hf b))).symm
          map_smul' := by
            intro c a
            apply inj
            change p • f (c • a) = p • c • f a
            rw [smul_comm p c]
            exact (uniq _ _ (L.smul_mem c (hf a))).symm }
      have eq : L = (p • F).graph := by
        ext ⟨m,e⟩
        change (m,e) ∈ L ↔ e = p • f m
        exact ⟨uniq m e, fun he => he.symm ▸ hf m⟩
      exact ⟨F, eq, fun g hg => graphs (hg.symm.trans eq)⟩
    · intro f
      simpa only [smul_zero] using (graphs.eq_iff (a := f) (b := 0))
    · intro L K h k
      let a := LinearEquiv.ofBijective ((LinearMap.fst W M E).comp L.subtype) h.1
      let b := LinearEquiv.ofBijective ((LinearMap.fst W M E).comp K.subtype) k.1
      constructor
      · refine ⟨a.trans b.symm, fun x => b.apply_symm_apply (a x), ?_⟩
        intro e he
        apply LinearEquiv.ext
        intro x
        exact b.injective ((he x).trans (b.apply_symm_apply (a x)).symm)
      · constructor
        · rintro ⟨e,_,he⟩
          apply le_antisymm
          · intro x hx
            rw [← show (e ⟨x,hx⟩).val = x from he ⟨x,hx⟩]
            exact (e ⟨x,hx⟩).property
          · intro x hx
            obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
            have hh := he y
            rw [hy] at hh
            rw [show x = y.val from hh]
            exact y.property
        · rintro rfl
          exact ⟨LinearEquiv.refl W L, fun _ => rfl, fun _ => rfl⟩
  refine ⟨general, ?_⟩
  intro q hq
  have g := general (PadicInt q) (PadicInt q) (PadicInt q) q
    (fun e he => (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hq.out.ne_zero))
  refine ⟨fun a => g.1 _, ?_, ?_⟩
  · intro L h
    obtain ⟨f,hf,hu⟩ := g.2.1 L h
    have eq : f 1 • (LinearMap.id : PadicInt q →ₗ[PadicInt q] PadicInt q) = f := by
      ext
      simp
    refine ⟨f 1, by dsimp only; rw [eq]; exact hf, ?_⟩
    intro a ha
    simpa using DFunLike.congr_fun (hu (a • LinearMap.id) ha) 1
  · intro he
    have hh := (g.2.2.1 LinearMap.id).mp he
    exact one_ne_zero (show (1 : PadicInt q) = 0 from DFunLike.congr_fun hh 1)

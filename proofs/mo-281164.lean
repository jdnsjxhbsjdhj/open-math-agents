import OMAStatements.S_mo_281164

open OMA.S_mo_281164

namespace OMA.P_mo_281164

variable {k : Type} [Field k] {obj : ℕ → Type}
  [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
  {C : ChainComplex k obj}

lemma boundary_cycle (n : ℕ) (x : obj (n + 1)) : C.d n x ∈ cycles C n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n => exact LinearMap.congr_fun (C.d_comp_d n) x

lemma exists_formality (C : ChainComplex k obj) : Nonempty (FormalityMorphism C) := by
  classical
  choose F hF using fun n => (boundariesInCycles C n).mkQ.exists_extend
  have hval (n : ℕ) (x : cycles C n) :
      F n (x : obj n) = (boundariesInCycles C n).mkQ x :=
    LinearMap.congr_fun (hF n) x
  have hchain (n : ℕ) : (F n).comp (C.d n) = 0 := by
    apply LinearMap.ext
    intro x
    let z : cycles C n := ⟨C.d n x, boundary_cycle n x⟩
    change F n (z : obj n) = 0
    rw [hval]
    exact (Submodule.Quotient.mk_eq_zero (boundariesInCycles C n)).mpr ⟨x, rfl⟩
  refine ⟨⟨F, hchain, fun n => ?_⟩⟩
  have hid : inducedHomology C F hchain n = LinearMap.id := by
    apply Submodule.linearMap_qext
    exact hF n
  rw [hid]
  exact Function.bijective_id

lemma factor_through {M N P : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
    (d : M →ₗ[k] N) (u : M →ₗ[k] P) (hu : LinearMap.ker d ≤ LinearMap.ker u) :
    ∃ h : N →ₗ[k] P, u = h.comp d := by
  let v := ((LinearMap.ker d).liftQ u hu).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨h, hh⟩ := v.exists_extend
  refine ⟨h, ?_⟩
  apply LinearMap.ext
  intro x
  let z : LinearMap.range d := ⟨d x, ⟨x, rfl⟩⟩
  change u x = h (z : N)
  rw [show h (z : N) = v z from LinearMap.congr_fun hh z]
  change u x = (LinearMap.ker d).liftQ u hu (d.quotKerEquivRange.symm z)
  rw [show d.quotKerEquivRange.symm z = (LinearMap.ker d).mkQ x from
    d.quotKerEquivRange_symm_apply_image x z.property]
  rfl

lemma aut_mk (f : FormalityMorphism C) (n : ℕ) (x : cycles C n) :
    inducedAut f n ((boundariesInCycles C n).mkQ x) = f.toFun n (x : obj n) := rfl

lemma homotopic_iff (f g : FormalityMorphism C) :
    ChainHomotopic f g ↔ ∀ n, inducedAut f n = inducedAut g n := by
  constructor
  · rintro ⟨h, h0, hs⟩ n
    apply LinearEquiv.ext
    intro q
    obtain ⟨x, rfl⟩ := (boundariesInCycles C n).mkQ_surjective q
    rw [aut_mk, aut_mk]
    cases n with
    | zero => rw [h0]
    | succ n =>
      have hx : C.d n (x : obj (n + 1)) = 0 := x.property
      have he := LinearMap.congr_fun (hs n) (x : obj (n + 1))
      apply sub_eq_zero.mp
      simpa only [LinearMap.sub_apply, LinearMap.comp_apply, hx, map_zero] using he
  · intro H
    have hz (n : ℕ) (x : cycles C n) : f.toFun n (x : obj n) = g.toFun n (x : obj n) := by
      rw [← aut_mk f, ← aut_mk g, H n]
    have hs (n : ℕ) : ∃ h : obj n →ₗ[k] Homology C (n + 1),
        f.toFun (n + 1) - g.toFun (n + 1) = h.comp (C.d n) := by
      apply factor_through
      intro x hx
      exact sub_eq_zero.mpr (hz (n + 1) ⟨x, hx⟩)
    choose h hh using hs
    refine ⟨h, LinearMap.ext fun x => ?_, hh⟩
    exact hz 0 ⟨x, Submodule.mem_top⟩

lemma aut_action (φ : ∀ n, Homology C n ≃ₗ[k] Homology C n)
    (f : FormalityMorphism C) (n : ℕ) (q : Homology C n) :
    inducedAut (actFormality C φ f) n q = φ n (inducedAut f n q) := by
  obtain ⟨x, rfl⟩ := (boundariesInCycles C n).mkQ_surjective q
  rw [aut_mk, aut_mk]
  rfl

lemma unique_action (x y : Quotient (chainHomotopySetoid C)) :
    ∃! φ : ∀ n, Homology C n ≃ₗ[k] Homology C n, actHomotopyClass C φ x = y := by
  refine Quotient.inductionOn₂ x y ?_
  intro f g
  let φ (n : ℕ) := (inducedAut f n).symm.trans (inducedAut g n)
  refine ⟨φ, ?_, ?_⟩
  · apply Quotient.sound
    apply (homotopic_iff _ _).mpr
    intro n
    apply LinearEquiv.ext
    intro q
    rw [aut_action]
    exact congrArg (inducedAut g n) ((inducedAut f n).symm_apply_apply q)
  · intro ψ hψ
    have hrel : ChainHomotopic (actFormality C ψ f) g := Quotient.exact hψ
    have he := (homotopic_iff _ _).mp hrel
    funext n
    apply LinearEquiv.ext
    intro q
    obtain ⟨z, rfl⟩ := (inducedAut f n).surjective q
    rw [← aut_action ψ f, he n]
    exact (congrArg (inducedAut g n) ((inducedAut f n).symm_apply_apply z)).symm

end OMA.P_mo_281164

open OMA.P_mo_281164

theorem OMA.solution : type_of% @OMA.S_mo_281164.main := by
  intro k _ obj _ _ C
  refine ⟨exists_formality C, homotopic_iff, unique_action, ?_⟩
  intro A actA V hA hid hAunique hequiv
  constructor
  · intro a b hab
    obtain ⟨φ, hφ, _⟩ := hAunique a b
    have hVφ : actHomotopyClass C φ (V a) = V b := by
      rw [← hequiv, hφ]
    have hVid : actHomotopyClass C (fun _ => LinearEquiv.refl k _) (V a) = V b := by
      rw [← hequiv, hid, hab]
    have he := (unique_action (V a) (V b)).unique hVφ hVid
    rw [he, hid] at hφ
    exact hφ
  · intro y
    obtain ⟨a⟩ := hA
    obtain ⟨φ, hφ, _⟩ := unique_action (V a) y
    exact ⟨actA φ a, (hequiv φ a).trans hφ⟩

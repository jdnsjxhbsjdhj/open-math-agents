import OMAStatements.S_mo_381568

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_381568
open Filter Topology

namespace OMA.P_mo_381568

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem cancel_apply {B : Op F} (h : IsUnit B) (v : F) :
    B (Ring.inverse B v) = v :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel B h) v

theorem inverse_apply {B : Op F} (h : IsUnit B) (v : F) :
    Ring.inverse B (B v) = v :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel B h) v

theorem fixed_iff {Q : Op F} {W : Submodule ℂ F} (h : Projects Q W) (v : F) :
    Q v = v ↔ v ∈ W :=
  ⟨fun he => he ▸ h.1 v, h.2 v⟩

theorem ev_unit {B : E → Op F} {x : E} (h : DifferentiableAt ℂ B x) (hx : IsUnit (B x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (B y) :=
  h.continuousAt (Units.isOpen.mem_nhds (show B x ∈ {T : Op F | IsUnit T} from hx))

theorem hol_iff (W : E → Submodule ℂ F) (x : E) : HolSub W x ↔
    ∃ Q : E → Op F, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y) := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨V, hV⟩ := (W x).exists_isCompl
    let R : Op F := ((W x).projection V hV).toContinuousLinearMap
    have hR : Projects R (W x) :=
      ⟨Submodule.projection_apply_mem hV, fun _ hv => Submodule.projection_apply_of_mem_left hV hv⟩
    refine ⟨fun y => B y * R * Ring.inverse (B y), ?_⟩
    filter_upwards [hB] with y ⟨hd, hu, hw⟩
    refine ⟨(hd.mul_const R).mul (hd.inverse hu), ?_, ?_⟩
    · intro v
      exact (hw _).2 (hR.1 _)
    · intro v hv
      have hm := (hw (Ring.inverse (B y) v)).1 (by rwa [cancel_apply hu])
      change B y (R (Ring.inverse (B y) v)) = v
      rw [hR.2 _ hm, cancel_apply hu]
  · rintro ⟨Q, hQ⟩
    let B : E → Op F := fun y => Q y * Q x + (1 - Q y) * (1 - Q x)
    have hdiff (y : E) (h : DifferentiableAt ℂ Q y) : DifferentiableAt ℂ B y :=
      (h.mul_const (Q x)).add (((differentiableAt_const (c := (1 : Op F))).sub h).mul_const _)
    have hid {y : E} (h : Projects (Q y) (W y)) : Q y * Q y = Q y :=
      ContinuousLinearMap.ext fun v => h.2 _ (h.1 v)
    have hx := hQ.self_of_nhds
    have hBx : B x = 1 := by
      change Q x * Q x + (1 - Q x) * (1 - Q x) = 1
      simp only [sub_mul, mul_sub, one_mul, mul_one, hid hx.2]
      abel
    refine ⟨B, ?_⟩
    filter_upwards [hQ, ev_unit (hdiff x hx.1) (by rw [hBx]; exact isUnit_one)] with y hy hu
    refine ⟨hdiff y hy.1, hu, fun v => ?_⟩
    have hcomm : Q y * B y = B y * Q x := by
      calc
        Q y * B y = Q y * Q x := by
          dsimp only [B]
          have hz : Q y * (1 - Q y) = 0 := by rw [mul_sub, mul_one, hid hy.2, sub_self]
          rw [mul_add, ← mul_assoc, hid hy.2, ← mul_assoc, hz, zero_mul, add_zero]
        _ = B y * Q x := by
          dsimp only [B]
          have hz : (1 - Q x) * Q x = 0 := by rw [sub_mul, one_mul, hid hx.2, sub_self]
          rw [add_mul, mul_assoc, hid hx.2, mul_assoc, hz, mul_zero, add_zero]
    rw [← fixed_iff hy.2, ← fixed_iff hx.2]
    change (Q y * B y) v = B y v ↔ Q x v = v
    rw [hcomm]
    change B y (Q x v) = B y v ↔ Q x v = v
    exact ⟨fun he => by simpa only [inverse_apply hu] using congrArg (fun w : F => Ring.inverse (B y) w) he,
      congrArg (B y)⟩

theorem spectral_forward {ι : Type} [Fintype ι] (x : E)
    (A : E → Op F) (μ : ι → E → ℂ) (P : ι → E → Op F)
    (hP : ∀ᶠ y in 𝓝 x, Spectral A μ P y)
    (h : ∀ i, HolSub (eig A (μ i)) x) :
    ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (P i) y := by
  classical
  choose C hC using h
  have hCa := eventually_all.2 hC
  have hCx := hCa.self_of_nhds
  have hPx := hP.self_of_nhds
  let D (j : ι) (y : E) := C j y * Ring.inverse (C j x)
  let B (y : E) := ∑ j, D j y * P j x
  have hBx : B x = 1 := by
    simpa only [B, D, Ring.mul_inverse_cancel _ (hCx _).2.1, one_mul] using hPx.1
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y := by
    filter_upwards [hCa] with y hy
    exact DifferentiableAt.fun_sum fun j _ => ((hy j).1.mul_const _).mul_const _
  have hu := ev_unit hd.self_of_nhds (by rw [hBx]; exact isUnit_one)
  intro i
  have he : P i =ᶠ[𝓝 x] (fun y => B y * P i x * Ring.inverse (B y)) := by
    filter_upwards [hP, hCa, hu] with y hy hCy huy
    have hm (j : ι) (v : F) : (D j y * P j x) v ∈ eig A (μ j) y := by
      apply ((hCy j).2.2 (Ring.inverse (C j x) (P j x v))).2
      apply (hCx j).2.2 (Ring.inverse (C j x) (P j x v)) |>.mp
      rw [cancel_apply (hCx j).2.1]
      exact (hPx.2.1 j).1 v
    have hl : P i y * B y = D i y * P i x := by
      unfold B
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact ContinuousLinearMap.ext fun v => (hy.2.1 i).2 _ (hm i v)
      · intro j _ hj
        exact ContinuousLinearMap.ext fun v => hy.2.2 i j (Ne.symm hj) _ (hm j v)
      · simp
    have hr : B y * P i x = D i y * P i x := by
      unfold B
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · apply ContinuousLinearMap.ext
        intro v
        change D i y (P i x (P i x v)) = D i y (P i x v)
        rw [(hPx.2.1 i).2 _ ((hPx.2.1 i).1 v)]
      · intro j _ hj
        apply ContinuousLinearMap.ext
        intro v
        change D j y (P j x (P i x v)) = 0
        rw [hPx.2.2 j i hj _ ((hPx.2.1 i).1 v), map_zero]
      · simp
    rw [hr, ← hl, Ring.mul_inverse_cancel_right _ _ huy]
  filter_upwards [hd, hu, he.eventuallyEq_nhds] with y hdy huy hey
  exact ((hdy.mul_const _).mul (hdy.inverse huy)).congr_of_eventuallyEq hey

end OMA.P_mo_381568

open OMA.P_mo_381568

theorem OMA.solution : type_of% @OMA.S_mo_381568.main := by
  intro E F _ _ _ _ _ x
  constructor
  · intro W
    exact hol_iff W x
  · intro ι _ A μ P hP
    refine ⟨spectral_forward x A μ P hP, fun h i => (hol_iff (eig A (μ i)) x).2 ⟨P i, ?_⟩⟩
    filter_upwards [h i, hP] with y hdy hy
    exact ⟨hdy, hy.2.1 i⟩

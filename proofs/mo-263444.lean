import OMAStatements.S_mo_263444

-- Credit: @pankajarm

open OMA.S_mo_263444
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_263444.main := by
  classical
  intro p hp K _ _ V q _ hker hq hf
  obtain ⟨f, hsurj, hsmul⟩ := hf
  let I := Fin (p - 1)
  let e (i : I) : I → K := Pi.single i 1
  let g : (I → K) →ₗ[K] (I → K) :=
    ∑ i : I, (LinearMap.proj (R := K) (φ := fun _ : I => K) i).smulRight (f (e i))
  have hfactor (v : I → K) : g (fun i => v i ^ p) = f v := by
    have hv : (∑ i : I, v i • e i) = v := by
      simpa only [e, ← Pi.single_smul, smul_eq_mul, mul_one] using
        (LinearMap.sum_single_apply (fun _ : I => K) v)
    calc
      g (fun i => v i ^ p) = ∑ i : I, f (v i • e i) := by
        simp only [g, LinearMap.sum_apply, LinearMap.smulRight_apply,
          LinearMap.proj_apply, hsmul]
      _ = f v := by rw [← map_sum, hv]
  have hg : Function.Injective g := LinearMap.injective_iff_surjective.mpr (by
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    exact ⟨fun i => w i ^ p, (hfactor w).trans hw⟩)
  let i : I := ⟨0, by change 0 < p - 1; omega⟩
  obtain ⟨x, hx⟩ := hq (e i)
  obtain ⟨w, hw⟩ := hsurj (g (fun _ => x))
  have hwx : (fun j : I => w j ^ p) = fun _ => x :=
    hg ((hfactor w).trans hw)
  have hx0 : q x = 0 := (hker x).mpr ⟨w i, congrFun hwx i⟩
  have he0 : e i = 0 := hx.symm.trans hx0
  have hi : (1 : K) = 0 := by simpa [e] using congrFun he0 i
  exact one_ne_zero hi

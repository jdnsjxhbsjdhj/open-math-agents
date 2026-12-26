import OMAStatements.S_mo_445375
import Mathlib

open OMA.S_mo_445375

theorem OMA.solution : type_of% @OMA.S_mo_445375.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Symmetry stabilizer subgroup
    intro G J _ _ S
    refine ⟨{
      carrier := {g : G | (∀ s ∈ S, g • s ∈ S) ∧ (∀ s ∈ S, g⁻¹ • s ∈ S)}
      one_mem' := ⟨fun s hs => by simpa using hs, fun s hs => by simpa using hs⟩
      mul_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
        ⟨fun s hs => by rw [mul_smul]; exact ha1 _ (hb1 s hs),
         fun s hs => by rw [mul_inv_rev, mul_smul]; exact hb2 _ (ha2 s hs)⟩
      inv_mem' := fun {a} ⟨ha1, ha2⟩ => ⟨ha2, fun s hs => by rw [inv_inv]; exact ha1 s hs⟩
    }, fun _ => Iff.rfl⟩
  · -- (2) 2nd-order prolongation of affine scaling symmetries
    intro u a b c x ha hu hd2
    dsimp only
    have haff : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => (τ - b) / a) a⁻¹ s := fun s => by
      simpa [one_div] using ((hasDerivAt_id' s).sub_const b).div_const a
    have hc_aff : Continuous (fun τ : ℝ => (τ - b) / a) := by fun_prop
    have hd1_ev : deriv (fun s : ℝ => c * u ((s - b) / a)) =ᶠ[nhds x]
        fun s : ℝ => (c / a) * deriv u ((s - b) / a) := by
      have hev : ∀ᶠ s in nhds x, DifferentiableAt ℝ u ((s - b) / a) :=
        hc_aff.continuousAt.eventually hu
      filter_upwards [hev] with s hs
      have h := (hs.hasDerivAt.comp s (haff s)).const_mul c
      have hv : c * (deriv u ((s - b) / a) * a⁻¹) = (c / a) * deriv u ((s - b) / a) := by
        field_simp [ha]
      exact (hv ▸ h).deriv
    have hd1 : deriv (fun s : ℝ => c * u ((s - b) / a)) x = (c / a) * deriv u ((x - b) / a) :=
      hd1_ev.self_of_nhds
    have hd2_eq : deriv (deriv (fun s : ℝ => c * u ((s - b) / a))) x =
        (c / a ^ 2) * deriv (deriv u) ((x - b) / a) := by
      rw [hd1_ev.deriv_eq]
      have h := (hd2.hasDerivAt.comp x (haff x)).const_mul (c / a)
      have hv : c / a * (deriv (deriv u) ((x - b) / a) * a⁻¹) =
          c / a ^ 2 * deriv (deriv u) ((x - b) / a) := by
        field_simp [ha]
      exact (hv ▸ h).deriv
    refine ⟨hd1, hd2_eq, fun hc hdu => ?_⟩
    rw [hd1, hd2_eq]
    field_simp [ha, hc, hdu]
  · -- (3) Heisenberg left-translation and dilation invariance of dz - y dx = 0
    intro x y z t a b c lam hx hy hz hhor
    refine ⟨?_, ?_⟩
    · have hl : HasDerivAt (fun s : ℝ => z s + c + b * x s) (deriv z t + b * deriv x t) t :=
        ((hz.hasDerivAt.add_const c).fun_add (hx.hasDerivAt.const_mul b))
      have hr : HasDerivAt (fun s : ℝ => x s + a) (deriv x t) t := hx.hasDerivAt.add_const a
      rw [hl.deriv, hr.deriv, hhor]; ring
    · have hl : HasDerivAt (fun s : ℝ => lam ^ 2 * z s) (lam ^ 2 * deriv z t) t :=
        hz.hasDerivAt.const_mul (lam ^ 2)
      have hr : HasDerivAt (fun s : ℝ => lam * x s) (lam * deriv x t) t :=
        hx.hasDerivAt.const_mul lam
      rw [hl.deriv, hr.deriv, hhor]; ring
  · -- (4) Frobenius non-integrability [X, Y] = (0, 0, -1) and det = -1
    intro p
    refine ⟨funext fun j => ?_, ?_⟩
    · fin_cases j
      · have h1 : (fun s : ℝ => heisY (p + s • heisX p) ⟨0, by omega⟩) = fun _ => (0 : ℝ) := rfl
        have h2 : (fun s : ℝ => heisX (p + s • heisY p) ⟨0, by omega⟩) = fun _ => (1 : ℝ) := rfl
        rw [h1, h2]; simp [deriv_const]
      · have h1 : (fun s : ℝ => heisY (p + s • heisX p) ⟨1, by omega⟩) = fun _ => (1 : ℝ) := rfl
        have h2 : (fun s : ℝ => heisX (p + s • heisY p) ⟨1, by omega⟩) = fun _ => (0 : ℝ) := rfl
        rw [h1, h2]; simp [deriv_const]
      · have h1 : (fun s : ℝ => heisY (p + s • heisX p) ⟨2, by omega⟩) = fun _ => (0 : ℝ) := rfl
        have h2 : (fun s : ℝ => heisX (p + s • heisY p) ⟨2, by omega⟩) = fun s => p 1 + s :=
          funext fun s => by simp [heisX, heisY]
        have hr : (![0, 0, (-1 : ℝ)] : Fin 3 → ℝ) ⟨2, by omega⟩ = -1 := rfl
        rw [h1, h2, hr, deriv_const, show deriv (fun s : ℝ => p 1 + s) 0 = 1 by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (p 1)).deriv]
        norm_num
    · rw [Matrix.det_fin_three]; simp [heisX, heisY]

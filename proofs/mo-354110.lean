import OMAStatements.S_mo_354110

open OMA.S_mo_354110

namespace OMA.P_mo_354110

variable {A : Type} [Ring A] [Algebra ℚ A]
variable (𝒜 : ℤ → Submodule ℚ A) [DirectSum.Decomposition 𝒜]

def scaleDegrees (w : ℤ → ℚ) : A →ₗ[ℚ] A :=
  (DirectSum.toModule ℚ ℤ A (fun i ↦ w i • (𝒜 i).subtype)).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

lemma scaleDegrees_apply (w : ℤ → ℚ) {n : ℤ} {x : A} (hx : x ∈ 𝒜 n) :
    scaleDegrees 𝒜 w x = w n • x := by
  let y : 𝒜 n := ⟨x, hx⟩
  change scaleDegrees 𝒜 w (y : A) = w n • (y : A)
  simp [scaleDegrees, DirectSum.toModule_lof]

lemma scaleDegrees_preserves (w : ℤ → ℚ) (n : ℤ) (x : A) (hx : x ∈ 𝒜 n) :
    scaleDegrees 𝒜 w x ∈ 𝒜 n := by
  rw [scaleDegrees_apply 𝒜 w hx]
  exact (𝒜 n).smul_mem _ hx

lemma scaleDegrees_inverse (v w : ℤ → ℚ) (hv : ∀ n, v n * w n = 1) (x : A) :
    scaleDegrees 𝒜 v (scaleDegrees 𝒜 w x) = x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    rw [scaleDegrees_apply 𝒜 w x.property, map_smul,
      scaleDegrees_apply 𝒜 v x.property, smul_smul, mul_comm, hv, one_smul]
  | add x y hx hy => simp [map_add, hx, hy]

lemma scaledDifferential {d : A →ₗ[ℚ] A} (hd : IsDifferential 𝒜 d) (a : ℚ) :
    IsDifferential 𝒜 (a • d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x hx
    exact (𝒜 (n + 1)).smul_mem _ (hd.1 n x hx)
  · intro x
    simp [map_smul, hd.2.1]
  · intro n x y hx
    simp only [LinearMap.smul_apply, hd.2.2 n x y hx, smul_add, smul_mul_assoc,
      mul_smul_comm]
    rw [smul_comm a]

lemma scaledEquiv {d : A →ₗ[ℚ] A} (hd : IsDifferential 𝒜 d) {a : ℚ} (ha : a ≠ 0) :
    IsChainHomotopyEquiv 𝒜 d (a • d) := by
  let w : ℤ → ℚ := fun n ↦ a ^ n
  let v : ℤ → ℚ := fun n ↦ (w n)⁻¹
  let f := scaleDegrees 𝒜 w
  let g := scaleDegrees 𝒜 v
  have hvw (n : ℤ) : v n * w n = 1 := inv_mul_cancel₀ (zpow_ne_zero n ha)
  have hgf (x : A) : g (f x) = x := scaleDegrees_inverse 𝒜 v w hvw x
  have hfg (x : A) : f (g x) = x :=
    scaleDegrees_inverse 𝒜 w v (fun n ↦ (mul_comm _ _).trans (hvw n)) x
  have hf (x : A) : f (d x) = (a • d) (f x) := by
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous x =>
      change scaleDegrees 𝒜 w (d (x : A)) = (a • d) (scaleDegrees 𝒜 w (x : A))
      rw [scaleDegrees_apply 𝒜 w (hd.1 _ _ x.property),
        scaleDegrees_apply 𝒜 w x.property, LinearMap.smul_apply, map_smul, smul_smul]
      simp only [w, zpow_add_one₀ ha, mul_comm a]
    | add x y hx hy => simp [map_add, hx, hy]
  refine ⟨f, g, 0, 0, scaleDegrees_preserves 𝒜 w, scaleDegrees_preserves 𝒜 v,
    ?_, ?_, hf, ?_, ?_, ?_⟩
  · intro n x hx
    exact (𝒜 (n - 1)).zero_mem
  · intro n x hx
    exact (𝒜 (n - 1)).zero_mem
  · intro x
    have h := congrArg g (hf (g x))
    rw [hgf, hfg] at h
    exact h.symm
  · intro x
    simp [hgf]
  · intro x
    simp [hfg]

end OMA.P_mo_354110

open OMA.P_mo_354110

theorem OMA.solution : type_of% @OMA.S_mo_354110.main := by
  intro A _ _ 𝒜 _ d hd hne
  let family : ℕ → A →ₗ[ℚ] A := fun n ↦ ((n : ℚ) + 1) • d
  have hf : Function.Injective family := by
    intro m n h
    have he := smul_left_injective ℚ hne h
    have hc : (m : ℚ) = (n : ℚ) := add_right_cancel he
    exact_mod_cast hc
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨n, rfl⟩
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  exact ⟨scaledDifferential 𝒜 hd _, scaledEquiv 𝒜 hd hn⟩

import OMAStatements.S_mo_65233

open OMA.S_mo_65233 Polynomial

namespace OMA.P65233

variable {p : ℕ} [Fact p.Prime]

theorem toZMod_eq_zero_iff (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem unit_of (z : ℤ_[p]) (h : IsUnit (PadicInt.toZMod z)) : IsUnit z := by
  rw [PadicInt.isUnit_iff]
  by_contra hne
  have h1 : ‖z‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one z) hne
  rw [← toZMod_eq_zero_iff] at h1
  rw [h1] at h
  exact not_isUnit_zero h

theorem lift_spec (x : ZMod p) : PadicInt.toZMod (((x.val : ℕ) : ℤ_[p])) = x := by
  rw [map_natCast, ZMod.natCast_zmod_val]

end OMA.P65233

open OMA.P65233 in
theorem OMA.solution : type_of% @OMA.S_mo_65233.main := by
  intro p _ W hW
  let L : ZMod p → ℤ_[p] := fun x => ((x.val : ℕ) : ℤ_[p])
  have hL : ∀ x, PadicInt.toZMod (L x) = x := fun x => lift_spec x
  let W' : WeierstrassCurve ℤ_[p] := ⟨L W.a₁, L W.a₂, L W.a₃, L W.a₄, L W.a₆⟩
  have hmap : W'.map PadicInt.toZMod = W := by
    simp only [W', WeierstrassCurve.map, hL]
  have hΔ : IsUnit W'.Δ := by
    apply unit_of
    rw [← WeierstrassCurve.map_Δ, hmap]
    exact hW
  refine ⟨W', hmap, hΔ, ?_⟩
  intro x0 y0 heq hder x hx
  have h1 : PadicInt.toZMod W'.a₁ = W.a₁ := hL _
  have h2 : PadicInt.toZMod W'.a₂ = W.a₂ := hL _
  have h3 : PadicInt.toZMod W'.a₃ = W.a₃ := hL _
  have h4 : PadicInt.toZMod W'.a₄ = W.a₄ := hL _
  have h6 : PadicInt.toZMod W'.a₆ = W.a₆ := hL _
  set B : ℤ_[p] := W'.a₁ * x + W'.a₃ with hB
  set D : ℤ_[p] := x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆ with hD
  let F : Polynomial ℤ_[p] := X ^ 2 + C B * X - C D
  have hF : ∀ y : ℤ_[p], F.aeval y = y ^ 2 + B * y - D := by
    intro y
    simp [F]
  have hF' : ∀ y : ℤ_[p], F.derivative.aeval y = 2 * y + B := by
    intro y
    simp [F, derivative_X_pow]
    left
    norm_num
  set y1 : ℤ_[p] := L y0 with hy1
  have hy1' : PadicInt.toZMod y1 = y0 := hL y0
  have hval : PadicInt.toZMod (F.aeval y1) = 0 := by
    rw [hF]
    simp only [hB, hD, map_add, map_mul, map_sub, map_pow, h1, h2, h3, h4, h6, hx, hy1']
    linear_combination heq
  have hdval : PadicInt.toZMod (F.derivative.aeval y1) = 2 * y0 + W.a₁ * x0 + W.a₃ := by
    rw [hF']
    simp only [hB, map_add, map_mul, map_ofNat, h1, h3, hx, hy1']
    ring
  have hdn : ‖F.derivative.aeval y1‖ = 1 := by
    rw [← PadicInt.isUnit_iff]
    apply unit_of
    rw [hdval]
    exact isUnit_iff_ne_zero.2 hder
  have hnorm : ‖F.aeval y1‖ < ‖F.derivative.aeval y1‖ ^ 2 := by
    rw [hdn, one_pow, ← toZMod_eq_zero_iff]
    exact hval
  obtain ⟨z, hz, hzn, -, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · rw [hdn, ← toZMod_eq_zero_iff, map_sub, hy1', sub_eq_zero] at hzn
    exact hzn
  · rw [hF] at hz
    simp only [hB, hD] at hz
    linear_combination hz

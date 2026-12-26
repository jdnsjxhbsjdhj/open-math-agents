import OMAStatements.S_mo_312273

open OMA.S_mo_312273

private theorem poly_derivs (f : ℝ → ℝ) (a b c d : ℝ)
    (h : ∀ s, f s = a * s ^ 3 + b * s ^ 2 + c * s + d) (t : ℝ) :
    deriv f t = 3 * a * t ^ 2 + 2 * b * t + c ∧
      deriv (deriv f) t = 6 * a * t + 2 * b := by
  have first (s : ℝ) : deriv f s = 3 * a * s ^ 2 + 2 * b * s + c := by
    rw [funext h]
    have hi := hasDerivAt_id s
    have hh := ((((hi.pow 3).const_mul a).add ((hi.pow 2).const_mul b)).add
      (hi.const_mul c)).add_const d
    change HasDerivAt (fun z => a * z ^ 3 + b * z ^ 2 + c * z + d)
      (a * ((3 : ℝ) * s ^ (3 - 1) * 1) + b * ((2 : ℝ) * s ^ (2 - 1) * 1) + c * 1) s at hh
    rw [hh.deriv] <;> ring
  refine ⟨first t, ?_⟩
  rw [funext first]
  have hi := hasDerivAt_id t
  have hh := (((hi.pow 2).const_mul (3 * a)).add (hi.const_mul (2 * b))).add_const c
  change HasDerivAt (fun z => 3 * a * z ^ 2 + 2 * b * z + c)
    (3 * a * ((2 : ℝ) * t ^ (2 - 1) * 1) + 2 * b * 1) t at hh
  rw [hh.deriv] <;> ring

private theorem pressure_deriv (f : ℝ → ℝ) (a : ℝ)
    (h : ∀ s, f s = -(a - s ^ 2) ^ 3 / 6) (t : ℝ) :
    deriv f t = t * (a - t ^ 2) ^ 2 := by
  rw [funext h]
  have hh := ((((hasDerivAt_const t a).sub ((hasDerivAt_id t).pow 2)).pow 3).neg).div_const 6
  change HasDerivAt (fun z => -(a - z ^ 2) ^ 3 / 6)
    (-((3 : ℝ) * (a - t ^ 2) ^ (3 - 1) * (0 - (2 : ℝ) * t ^ (2 - 1) * 1)) / 6) t at hh
  rw [hh.deriv] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_312273.main := by
  intro u1 u2 p h1 h2 hp
  have ux (x y : ℝ) := poly_derivs (fun s => u1 s y) 0 y 0 ((y ^ 2 - 1) * y)
    (fun s => by rw [h1]; ring) x
  have uy (x y : ℝ) := poly_derivs (fun t => u1 x t) 1 0 (x ^ 2 - 1) 0
    (fun t => by rw [h1]; ring) y
  have vx (x y : ℝ) := poly_derivs (fun s => u2 s y) (-1) 0 (1 - y ^ 2) 0
    (fun s => by rw [h2]; ring) x
  have vy (x y : ℝ) := poly_derivs (fun t => u2 x t) 0 (-x) 0 ((1 - x ^ 2) * x)
    (fun t => by rw [h2]; ring) y
  have px (x y : ℝ) := pressure_deriv (fun s => p s y) (1 - y ^ 2)
    (fun s => by rw [hp]; ring) x
  have py (x y : ℝ) := pressure_deriv (fun t => p x t) (1 - x ^ 2)
    (fun t => hp x t) y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have hz : 1 - x ^ 2 - y ^ 2 = 0 := by linarith
    simp [h1, h2, hz]
  · intro x y
    rw [(ux x y).1, (vy x y).1]
    ring
  · intro x y
    rw [(ux x y).2, (uy x y).2, (ux x y).1, (uy x y).1, h1, h2, px x y]
    ring
  · intro x y
    rw [(vx x y).2, (vy x y).2, (vx x y).1, (vy x y).1, h1, h2, py x y]
    ring
  · intro x y h
    rw [(ux x y).1, (uy x y).1, (vx x y).1, (vy x y).1]
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hxy := sq_nonneg (x - y)
    have hyx := sq_nonneg (x + y)
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩,
      abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith only [h, hx, hy, hxy, hyx]
  · rw [(uy 0 1).1]
    norm_num

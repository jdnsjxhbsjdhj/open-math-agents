import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R1

-- Credit: @kumagi
/-!
Source: Trevor D. Wooley, Sums of three cubes, II, §§2,5,7
https://arxiv.org/abs/1502.01944 (especially (2.2), (5.4)–(5.7)).

Take φ=0.124357834, t=5.392938. Split the absolute value of F₁
into a capped term and the positive excess over P^1.1891054151.
This avoids any boundary conventions for the arcs. The proof below
performs the interpolation and checks the exponents with exact arithmetic.
-/

namespace OMA.R_Erdos325_erdos_325_variants_wooley_R1_H2_R2
open MeasureTheory Filter Finset

/-- Differencing as in (5.4), with the diagonal term separated. -/
def H1 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ δ → ∀ᶠ P : ℕ in atTop,
  let X : ℝ := P
  let M := X ^ (0.124357834 : ℝ)
  let R := X ^ η
  let f (w : ℝ) := ‖∑ b ∈ (⌊2 * X / M⌋₊ : ℕ).smoothNumbersUpTo (⌊R⌋₊ + 1),
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)^3 * w)‖
  let g (w : ℝ) := ‖∑ z ∈ Icc (1 : ℕ) (2 * P), ∑ h ∈ Icc (1 : ℕ) ⌊X / M^3⌋₊,
    ∑ m ∈ Ioc ⌊M⌋₊ ⌊M * R⌋₊, Complex.exp (2 * Real.pi * Complex.I * (2 * (w : ℂ)) *
      (h : ℂ) * (3 * (z : ℂ)^2 + (h : ℂ)^2 * (m : ℂ)^6))‖
  let s := Icc 1 P
  let t := P.smoothNumbersUpTo (⌊(P : ℝ) ^ η⌋₊ + 1)
  (∫ z in (0 : ℝ)..1, ‖∑ a ∈ s, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)^3 * z)‖^2 *
    ‖∑ b ∈ t, Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)^3 * z)‖^4) ≤
    X ^ (0.3730735021 : ℝ) *
      (X ^ (2.875642166 : ℝ) + ∫ z in (0 : ℝ)..1, g z * (f z)^4)

/-- Smooth moment at scale 2P/M with associated exponent 0.14963020. -/
def H2 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ δ → ∀ᶠ P : ℕ in atTop,
  let X : ℝ := P
  let M := X ^ (0.124357834 : ℝ)
  let R := X ^ η
  let f (w : ℝ) := ‖∑ b ∈ (⌊2 * X / M⌋₊ : ℕ).smoothNumbersUpTo (⌊R⌋₊ + 1),
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)^3 * w)‖
  (∫ z in (0 : ℝ)..1, (f z) ^ (5.392938 : ℝ)) ≤ X ^ (2.4921644683 : ℝ)

/-- Second moment of the auxiliary sum F₁, on the scale PMH. -/
def H3 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ δ → ∀ᶠ P : ℕ in atTop,
  let X : ℝ := P
  let M := X ^ (0.124357834 : ℝ)
  let R := X ^ η
  let g (w : ℝ) := ‖∑ z ∈ Icc (1 : ℕ) (2 * P), ∑ h ∈ Icc (1 : ℕ) ⌊X / M^3⌋₊,
    ∑ m ∈ Ioc ⌊M⌋₊ ⌊M * R⌋₊, Complex.exp (2 * Real.pi * Complex.I * (2 * (w : ℂ)) *
      (h : ℂ) * (3 * (z : ℂ)^2 + (h : ℂ)^2 * (m : ℂ)^6))‖
  (∫ z in (0 : ℝ)..1, (g z)^2) ≤ X ^ (1.7512843321 : ℝ)

/-- Large values of F₁ beyond the minor arc threshold, cf. (5.5)–(5.7). -/
def H4 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ δ → ∀ᶠ P : ℕ in atTop,
  let X : ℝ := P
  let M := X ^ (0.124357834 : ℝ)
  let R := X ^ η
  let f (w : ℝ) := ‖∑ b ∈ (⌊2 * X / M⌋₊ : ℕ).smoothNumbersUpTo (⌊R⌋₊ + 1),
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)^3 * w)‖
  let g (w : ℝ) := ‖∑ z ∈ Icc (1 : ℕ) (2 * P), ∑ h ∈ Icc (1 : ℕ) ⌊X / M^3⌋₊,
    ∑ m ∈ Ioc ⌊M⌋₊ ⌊M * R⌋₊, Complex.exp (2 * Real.pi * Complex.I * (2 * (w : ℂ)) *
      (h : ℂ) * (3 * (z : ℂ)^2 + (h : ℂ)^2 * (m : ℂ)^6))‖
  (∫ z in (0 : ℝ)..1, max (g z - X ^ (1.1891054151 : ℝ)) 0 * (f z)^4) ≤
    X ^ (2.8756421661 : ℝ)

theorem interpolate {x f y s T E A a b c t : ℝ}
    (hx : 1 ≤ x) (hf : 0 ≤ f) (hy : 0 ≤ y) (hcap : y ≤ x ^ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ab : a + b = 1)
    (cb : c + 2 * b = 1) (ta : t * a = 4)
    (budget : s * c ≤ (A - T) * a + (A - E) * b) :
    y * f ^ 4 ≤ f ^ t * x ^ (A - T) + y ^ 2 * x ^ (A - E) := by
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have yc : y ^ c ≤ x ^ ((A - T) * a + (A - E) * b) := by
    apply (Real.rpow_le_rpow hy hcap hc).trans
    rw [← Real.rpow_mul xp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx budget
  have h₂ : y ^ ((2 : ℝ) * b) = (y ^ 2) ^ b := by
    simpa using Real.rpow_natCast_mul hy 2 b
  calc
    y * f ^ 4 = y ^ c * y ^ ((2 : ℝ) * b) * f ^ (t * a) := by
      rw [← Real.rpow_add_of_nonneg hy hc (by positivity), cb, Real.rpow_one, ta]
      norm_num
    _ ≤ x ^ ((A - T) * a + (A - E) * b) * y ^ ((2 : ℝ) * b) * f ^ (t * a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right yc (by positivity)) (by positivity)
    _ = (f ^ t * x ^ (A - T)) ^ a * (y ^ 2 * x ^ (A - E)) ^ b := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), Real.rpow_add xp,
        Real.rpow_mul xp.le, Real.rpow_mul xp.le, Real.rpow_mul hf, h₂]
      ring
    _ ≤ a * (f ^ t * x ^ (A - T)) + b * (y ^ 2 * x ^ (A - E)) :=
      Real.geom_mean_le_arith_mean2_weighted ha hb (by positivity) (by positivity) ab
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (by positivity) (by linarith))
      (mul_le_of_le_one_left (by positivity) (by linarith))

theorem split_bound {x f g : ℝ} (hx : 1 ≤ x) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    g * f ^ 4 ≤ f ^ (5.392938 : ℝ) * x ^ (2.8756421661 - 2.4921644683 : ℝ) +
      g ^ 2 * x ^ (2.8756421661 - 1.7512843321 : ℝ) +
      max (g - x ^ (1.1891054151 : ℝ)) 0 * f ^ 4 := by
  let L := x ^ (1.1891054151 : ℝ)
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy : 0 ≤ min g L := le_min hg (by unfold L; positivity)
  have he : g = min g L + max (g - L) 0 := by
    rcases le_total g L with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  calc
    g * f ^ 4 = min g L * f ^ 4 + max (g - L) 0 * f ^ 4 := by rw [← add_mul, ← he]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      refine (interpolate (t := 5.392938) (A := 2.8756421661) (T := 2.4921644683)
        (E := 1.7512843321) (s := 1.1891054151) (a := 4 / 5.392938)
        (b := 1 - 4 / 5.392938) (c := 2 * (4 / 5.392938) - 1)
        hx hf hy (min_le_right g L) ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
      all_goals try solve | norm_num
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hy (min_le_left _ _) 2) (by positivity))

theorem moment_bound {X : ℝ} (hX : 1 ≤ X) (f g : ℝ → ℝ)
    (cf : Continuous f) (cg : Continuous g) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (ht : (∫ z in (0 : ℝ)..1, (f z) ^ (5.392938 : ℝ)) ≤ X ^ (2.4921644683 : ℝ))
    (he : (∫ z in (0 : ℝ)..1, (g z)^2) ≤ X ^ (1.7512843321 : ℝ))
    (hr : (∫ z in (0 : ℝ)..1, max (g z - X ^ (1.1891054151 : ℝ)) 0 * (f z)^4) ≤
      X ^ (2.8756421661 : ℝ)) :
    (∫ z in (0 : ℝ)..1, g z * (f z)^4) ≤ 3 * X ^ (2.8756421661 : ℝ) := by
  let A : ℝ := 2.8756421661
  let T : ℝ := 2.4921644683
  let E : ℝ := 1.7512843321
  have xp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have cu : Continuous (fun z => (f z) ^ (5.392938 : ℝ) * X ^ (A - T)) :=
    (cf.rpow_const (fun _ => Or.inr (by norm_num))).mul continuous_const
  have cv : Continuous (fun z => (g z)^2 * X ^ (A - E)) :=
    (cg.pow 2).mul continuous_const
  have cr : Continuous (fun z => max (g z - X ^ (1.1891054151 : ℝ)) 0 * (f z)^4) :=
    ((cg.sub continuous_const).max continuous_const).mul (cf.pow 4)
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((cg.mul (cf.pow 4)).intervalIntegrable 0 1)
    (((cu.add cv).add cr).intervalIntegrable 0 1)
    (fun z _ => split_bound hX (hf z) (hg z))).trans ?_
  erw [intervalIntegral.integral_add ((cu.add cv).intervalIntegrable _ _) (cr.intervalIntegrable _ _),
    intervalIntegral.integral_add (cu.intervalIntegrable _ _) (cv.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have weighted {u V : ℝ} (h : u ≤ X ^ V) : u * X ^ (A - V) ≤ X ^ A := by
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ X ^ (A - V))).trans
    rw [← Real.rpow_add xp, show V + (A - V) = A by ring]
  exact (add_le_add (add_le_add (weighted ht) (weighted he)) hr).trans
    (by change X ^ A + X ^ A + X ^ A ≤ 3 * X ^ A; linarith)

theorem scale_bound {X u v : ℝ} (hx : 1 ≤ X)
    (hu : u ≤ X ^ (0.3730735021 : ℝ) * (X ^ (2.875642166 : ℝ) + v))
    (hv : v ≤ 3 * X ^ (2.8756421661 : ℝ)) :
    u ≤ 4 * X ^ (3.24871567 : ℝ) := by
  have xp : 0 < X := lt_of_lt_of_le zero_lt_one hx
  calc
    u ≤ X ^ (0.3730735021 : ℝ) * (X ^ (2.8756421661 : ℝ) +
        3 * X ^ (2.8756421661 : ℝ)) :=
      hu.trans (mul_le_mul_of_nonneg_left
        (add_le_add (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hv) (by positivity))
    _ = 4 * X ^ (0.3730735021 + 2.8756421661 : ℝ) := by rw [Real.rpow_add xp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
      (by norm_num)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos325_erdos_325_variants_wooley_R1.H2 := by
  rintro ⟨d₁, hd₁, w₁⟩ ⟨d₂, hd₂, w₂⟩ ⟨d₃, hd₃, w₃⟩ ⟨d₄, hd₄, w₄⟩
  let η := min (min d₁ d₂) (min d₃ d₄)
  have pos : 0 < η := by unfold η; positivity
  refine ⟨η, 4, pos, by norm_num, ?_⟩
  filter_upwards [w₁ η pos ((min_le_left _ _).trans (min_le_left _ _)),
    w₂ η pos ((min_le_left _ _).trans (min_le_right _ _)),
    w₃ η pos ((min_le_right _ _).trans (min_le_left _ _)),
    w₄ η pos ((min_le_right _ _).trans (min_le_right _ _)),
    eventually_ge_atTop 1] with P h₁ h₂ h₃ h₄ hp
  let X : ℝ := P
  let M := X ^ (0.124357834 : ℝ)
  let R := X ^ η
  let f (w : ℝ) := ‖∑ b ∈ (⌊2 * X / M⌋₊ : ℕ).smoothNumbersUpTo (⌊R⌋₊ + 1),
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)^3 * w)‖
  let g (w : ℝ) := ‖∑ z ∈ Icc (1 : ℕ) (2 * P), ∑ h ∈ Icc (1 : ℕ) ⌊X / M^3⌋₊,
    ∑ m ∈ Ioc ⌊M⌋₊ ⌊M * R⌋₊, Complex.exp (2 * Real.pi * Complex.I * (2 * (w : ℂ)) *
      (h : ℂ) * (3 * (z : ℂ)^2 + (h : ℂ)^2 * (m : ℂ)^6))‖
  have hx : 1 ≤ X := by unfold X; exact_mod_cast hp
  have cf : Continuous f := by
    unfold f
    apply Continuous.norm
    apply continuous_finsetSum
    intro b _
    fun_prop
  have cg : Continuous g := by
    unfold g
    apply Continuous.norm
    apply continuous_finsetSum
    intro z _
    apply continuous_finsetSum
    intro h _
    apply continuous_finsetSum
    intro m _
    fun_prop
  exact scale_bound hx h₁ (moment_bound hx f g cf cg (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) h₂ h₃ h₄)


end OMA.R_Erdos325_erdos_325_variants_wooley_R1_H2_R2

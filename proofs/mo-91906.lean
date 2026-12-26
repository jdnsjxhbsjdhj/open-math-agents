import OMAStatements.S_mo_91906
import Mathlib

open OMA.S_mo_91906

namespace OMA_Helpers

lemma part1 (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (α : V →ₗ[ℝ] ℝ)
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : IsPair α ω) : ∃! R, IsReeb α ω R := by
  obtain ⟨halt, hn, hk⟩ := h
  let A : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) := ω + α.smulRight α
  have hA (v w : V) : A v w = ω v w + α v * α w := by simp [A]
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro v hv
    have h1 (w : V) : ω v w + α v * α w = 0 := by rw [← hA, hv]; rfl
    have hz : α v = 0 := by simpa [halt] using h1 v
    exact hk v hz (fun w _ => by simpa [hz] using h1 w)
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hi
  obtain ⟨v, hv⟩ := hs α
  have he (w : V) : ω v w + α v * α w = α w := by rw [← hA, hv]
  have h1 : α v = 1 := by
    have hh := he v
    rw [halt, zero_add] at hh
    rcases mul_eq_zero.mp (show α v * (α v - 1) = 0 by linear_combination hh) with h | h
    · have h0 := hk v h (fun w hw => by simpa [hw] using he w)
      subst h0
      exact (hn (by rw [← hv, map_zero])).elim
    · exact sub_eq_zero.mp h
  refine ⟨v, ⟨h1, fun w => by simpa [h1] using he w⟩, ?_⟩
  rintro r ⟨hr1, hr2⟩
  apply hi
  ext w
  rw [hA, hv, hr1, hr2]; ring

/-- c times the volume form contracted with r. -/
def vol (c : ℝ) (r : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w => c * (r 0 * (u 1 * w 2 - u 2 * w 1) + r 1 * (u 2 * w 0 - u 0 * w 2)
    + r 2 * (u 0 * w 1 - u 1 * w 0)))
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma vol_apply (c : ℝ) (r u w : E) : vol c r u w =
    c * (r 0 * (u 1 * w 2 - u 2 * w 1) + r 1 * (u 2 * w 0 - u 0 * w 2)
    + r 2 * (u 0 * w 1 - u 1 * w 0)) := rfl

lemma form_eq (a : E →ₗ[ℝ] ℝ) (u : E) :
    a u = u 0 * a (Pi.single 0 1) + u 1 * a (Pi.single 1 1) + u 2 * a (Pi.single 2 1) := by
  have h : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

lemma vol_pair (a : E →ₗ[ℝ] ℝ) (c : ℝ) (r : E) (hc : c ≠ 0) (h : a r = 1) :
    IsPair a (vol c r) ∧ IsReeb a (vol c r) r := by
  refine ⟨⟨fun v => by rw [vol_apply]; ring, ?_, ?_⟩, h, fun w => by rw [vol_apply]; ring⟩
  · rintro rfl; simp at h
  · intro u hu hw
    have key (w : E) : r 0 * (u 1 * w 2 - u 2 * w 1) + r 1 * (u 2 * w 0 - u 0 * w 2)
        + r 2 * (u 0 * w 1 - u 1 * w 0) = 0 := by
      have h1 := hw (w - a w • r) (by simp [h])
      have h2 : vol c r u r = 0 := by rw [vol_apply]; ring
      rw [map_sub, map_smul, h2, smul_zero, sub_zero, vol_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc
    have k0 := key ![1, 0, 0]
    have k1 := key ![0, 1, 0]
    have k2 := key ![0, 0, 1]
    simp at k0 k1 k2
    rw [form_eq] at h hu
    ext i
    fin_cases i
    · change u 0 = 0
      linear_combination (-u 0) * h + r 0 * hu - a (Pi.single 1 1) * k2 + a (Pi.single 2 1) * k1
    · change u 1 = 0
      linear_combination (-u 1) * h + r 1 * hu + a (Pi.single 0 1) * k2 - a (Pi.single 2 1) * k0
    · change u 2 = 0
      linear_combination (-u 2) * h + r 2 * hu - a (Pi.single 0 1) * k1 + a (Pi.single 1 1) * k0

lemma sq_ne (r : E) (h : r ≠ 0) : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 ≠ 0 := by
  intro h0
  apply h
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]

/-- dot product with r as a form -/
def dot (r : E) : E →ₗ[ℝ] ℝ :=
  r 0 • LinearMap.proj 0 + r 1 • LinearMap.proj 1 + r 2 • LinearMap.proj 2

lemma dot_apply (r u : E) : dot r u = r 0 * u 0 + r 1 * u 1 + r 2 * u 2 := by simp [dot]

/-- the coefficient of a two-form with respect to r -/
noncomputable def coef (w : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r : E) : ℝ :=
  (w (Pi.single 1 1) (Pi.single 2 1) * r 0 + w (Pi.single 2 1) (Pi.single 0 1) * r 1
    + w (Pi.single 0 1) (Pi.single 1 1) * r 2) / (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)

lemma vol_coef (a : E →ₗ[ℝ] ℝ) (w : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r : E) (hr : r ≠ 0)
    (hp : IsPair a w) (h : IsReeb a w r) : vol (coef w r) r = w := by
  have hs := sq_ne r hr
  have alt := hp.1
  have anti (u v : E) : w u v = - w v u := by
    have := alt (u + v)
    simp only [map_add, LinearMap.add_apply, alt] at this
    linarith
  have hrr := h.2
  have e (u v : E) : w u v = u 0 * w (Pi.single 0 1) v + u 1 * w (Pi.single 1 1) v
      + u 2 * w (Pi.single 2 1) v := form_eq (w.flip v) u
  have k0 := hrr (Pi.single 0 1)
  have k1 := hrr (Pi.single 1 1)
  have k2 := hrr (Pi.single 2 1)
  rw [e, alt] at k0 k1 k2
  rw [anti (Pi.single 1 1) (Pi.single 0 1)] at k0
  rw [anti (Pi.single 2 1) (Pi.single 1 1)] at k1
  rw [anti (Pi.single 0 1) (Pi.single 2 1)] at k2
  have fA : coef w r * r 0 = w (Pi.single 1 1) (Pi.single 2 1) := by
    rw [coef, div_mul_eq_mul_div, div_eq_iff hs]
    linear_combination (-r 1) * k2 + r 2 * k1
  have fB : coef w r * r 1 = w (Pi.single 2 1) (Pi.single 0 1) := by
    rw [coef, div_mul_eq_mul_div, div_eq_iff hs]
    linear_combination r 0 * k2 - r 2 * k0
  have fC : coef w r * r 2 = w (Pi.single 0 1) (Pi.single 1 1) := by
    rw [coef, div_mul_eq_mul_div, div_eq_iff hs]
    linear_combination (-r 0) * k1 + r 1 * k0
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [vol_apply, e u v, form_eq (w (Pi.single 0 1)) v, form_eq (w (Pi.single 1 1)) v,
    form_eq (w (Pi.single 2 1)) v]
  simp only [alt]
  rw [anti (Pi.single 1 1) (Pi.single 0 1), anti (Pi.single 2 1) (Pi.single 1 1),
    anti (Pi.single 0 1) (Pi.single 2 1)]
  linear_combination (u 1 * v 2 - u 2 * v 1) * fA + (u 2 * v 0 - u 0 * v 2) * fB
    + (u 0 * v 1 - u 1 * v 0) * fC

lemma part2 (α₀ : E → E →ₗ[ℝ] ℝ) (ω₀ : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : ℝ → E → E)
    (h : IsDeformation (fun _ => α₀) (fun _ => ω₀) (fun _ => R 0)) (hR : IsField R)
    (hn : ∀ t p, R t p ≠ 0) : ∃ α ω, IsDeformation α ω R ∧ α 0 = α₀ ∧ ω 0 = ω₀ := by
  obtain ⟨⟨ha, ha'⟩, ⟨hw, hw'⟩, hp⟩ := h
  obtain ⟨hr, hr'⟩ := hR
  have hc (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => R x.1 x.2 i := contDiff_pi.mp hr i
  have hc0 (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => R 0 x.2 i :=
    (hc i).comp (contDiff_const.prodMk contDiff_snd)
  have hs (t p) := sq_ne _ (hn t p)
  have hv (p) := vol_coef _ _ _ (hn 0 p) (hp 0 p).1 (hp 0 p).2
  have hcoef (p) : coef (ω₀ p) (R 0 p) ≠ 0 := by
    intro h0
    have h1 := hv p
    simp only [h0] at h1
    have hz (u v) : ω₀ p u v = 0 := by
      have : ω₀ p u v = vol 0 (R 0 p) u v := by rw [h1]
      rw [this, vol_apply, zero_mul]
    have hk := (hp 0 p).1.2.2
    have hh (u) (hu : α₀ p u = 0) : u = 0 := hk u hu (fun w _ => hz u w)
    have a1 := hh (α₀ p (Pi.single 1 1) • Pi.single 0 1 - α₀ p (Pi.single 0 1) • Pi.single 1 1)
      (by simp only [map_sub, map_smul, smul_eq_mul]; ring)
    have a2 := hh (α₀ p (Pi.single 2 1) • Pi.single 0 1 - α₀ p (Pi.single 0 1) • Pi.single 2 1)
      (by simp only [map_sub, map_smul, smul_eq_mul]; ring)
    have b1 := congrFun a1 0
    have b2 := congrFun a1 1
    have b3 := congrFun a2 0
    simp at b1 b2 b3
    have : α₀ p (R 0 p) = 1 := (hp 0 p).2.1
    rw [form_eq, b1, b2, b3] at this
    simp at this
  refine ⟨fun t p => α₀ p + ((1 - α₀ p (R t p)) / (R t p 0 ^ 2 + R t p 1 ^ 2 + R t p 2 ^ 2)) •
      dot (R t p), fun t p => vol (coef (ω₀ p) (R 0 p)) (R t p), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro u
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_apply]
    have : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × E => α₀ x.2 (R x.1 x.2) := by
      simp_rw [form_eq (α₀ _) (R _ _)]
      exact (((hc 0).mul (ha _)).add ((hc 1).mul (ha _))).add ((hc 2).mul (ha _))
    refine (ha u).add (((contDiff_const.sub this).div ?_ fun x => hs x.1 x.2).mul ?_)
    · exact (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
    · exact (((hc 0).mul contDiff_const).add ((hc 1).mul contDiff_const)).add
        ((hc 2).mul contDiff_const)
  · intro t n p
    have : α₀ (shift n p) = α₀ p := ha' 0 n p
    simp only [this, hr']
  · intro u w
    simp only [vol_apply, coef]
    refine ContDiff.mul (ContDiff.div ?_ ?_ fun x => hs 0 x.2) ?_
    · exact (((hw _ _).mul (hc0 0)).add ((hw _ _).mul (hc0 1))).add ((hw _ _).mul (hc0 2))
    · exact (((hc0 0).pow 2).add ((hc0 1).pow 2)).add ((hc0 2).pow 2)
    · exact (((hc 0).mul contDiff_const).add ((hc 1).mul contDiff_const)).add
        ((hc 2).mul contDiff_const)
  · intro t n p
    have : ω₀ (shift n p) = ω₀ p := hw' 0 n p
    simp only [this, hr']
  · intro t p
    refine vol_pair _ _ _ (hcoef p) ?_
    have := hs t p
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_apply]
    rw [← pow_two, ← pow_two, ← pow_two, div_mul_cancel₀ _ this]
    ring
  · funext p
    have : α₀ p (R 0 p) = 1 := (hp 0 p).2.1
    simp [this]
  · funext p
    exact hv p

lemma scal_unique (x : ℝ → ℝ) (h : ∀ t, HasDerivAt x (Real.sin (2 * Real.pi * x t)) t)
    (h0 : Real.sin (2 * Real.pi * x 0) = 0) (t : ℝ) : x t = x 0 := by
  have hl : LipschitzWith (1 * ‖2 * Real.pi‖₊) (fun y : ℝ => Real.sin (2 * Real.pi * y)) :=
    Real.lipschitzWith_sin.comp (lipschitzWith_smul (2 * Real.pi))
  have := ODE_solution_unique_univ (v := fun _ y => Real.sin (2 * Real.pi * y))
    (s := fun _ => Set.univ) (f := x) (g := fun _ => x 0) (t₀ := 0) (K := 1 * ‖2 * Real.pi‖₊)
    (fun _ => hl.lipschitzOnWith) (fun t => ⟨h t, trivial⟩)
    (fun t => ⟨by simpa [h0] using hasDerivAt_const t (x 0), trivial⟩) rfl
  exact congrFun this t

lemma sin_zero_iff (x : ℝ) : Real.sin (2 * Real.pi * x) = 0 ↔
    ∃ (a : Fin 2) (m : ℤ), x = m + ((a : ℕ) : ℝ) / 2 := by
  rw [Real.sin_eq_zero_iff]
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨n, hn⟩
    have hx : x = n / 2 := by
      have : Real.pi * (n - 2 * x) = 0 := by linear_combination hn
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hpi.ne'
      · linarith
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact ⟨0, k, by rw [hx]; push_cast; simp⟩
    · exact ⟨1, k, by rw [hx]; push_cast; simp; ring⟩
  · rintro ⟨a, m, rfl⟩
    exact ⟨2 * m + (a : ℕ), by push_cast; ring⟩

lemma X_circle {a b : Fin 2} {p : E} (hp : p ∈ circle a b) :
    Real.sin (2 * Real.pi * p 0) = 0 ∧ Real.sin (2 * Real.pi * p 1) = 0 := by
  obtain ⟨m, n, h0, h1⟩ := hp
  exact ⟨(sin_zero_iff _).2 ⟨a, m, h0⟩, (sin_zero_iff _).2 ⟨b, n, h1⟩⟩

lemma line_orbit {a b : Fin 2} {p : E} (hp : p ∈ circle a b) : IsOrbit X (line p) := by
  intro t
  obtain ⟨h0, h1⟩ := X_circle hp
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [X, line, h0] using hasDerivAt_const t (p 0)
  · simpa [X, line, h1] using hasDerivAt_const t (p 1)
  · simpa [X, line] using (hasDerivAt_id t).const_add (p 2)

lemma circle_closed (a b : Fin 2) : IsClosed (circle a b) := by
  have : circle a b = (fun p : E => p 0 - ((a : ℕ) : ℝ) / 2) ⁻¹' (Set.range ((↑) : ℤ → ℝ)) ∩
      (fun p : E => p 1 - ((b : ℕ) : ℝ) / 2) ⁻¹' (Set.range ((↑) : ℤ → ℝ)) := by
    ext p
    constructor
    · rintro ⟨m, n, h0, h1⟩
      exact ⟨⟨m, by simp [h0]⟩, ⟨n, by simp [h1]⟩⟩
    · rintro ⟨⟨m, h0⟩, ⟨n, h1⟩⟩
      exact ⟨m, n, by simp only at h0; linarith, by simp only at h1; linarith⟩
  rw [this]
  have hz : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  exact (hz.preimage (by fun_prop)).inter (hz.preimage (by fun_prop))

lemma circle_inv (a b : Fin 2) : IsInvariant X (circle a b) := by
  refine ⟨⟨![((a : ℕ) : ℝ) / 2, ((b : ℕ) : ℝ) / 2, 0], 0, 0, by simp, by simp⟩,
    circle_closed a b, ?_, ?_, ?_⟩
  · rintro k p ⟨m, n, h0, h1⟩
    exact ⟨m + k 0, n + k 1, by simp only [shift, h0]; push_cast; ring,
      by simp only [shift, h1]; push_cast; ring⟩
  · intro p hp
    refine ⟨line p, line_orbit hp, ?_⟩
    ext i
    fin_cases i <;> simp [line]
  · intro γ hγ h0 t
    obtain ⟨s0, s1⟩ := X_circle h0
    have hd (i : Fin 3) (t : ℝ) := (hasDerivAt_pi.mp (hγ t)) i
    have e0 : γ t 0 = γ 0 0 :=
      scal_unique (fun t => γ t 0) (fun t => by simpa [X] using hd 0 t) s0 t
    have e1 : γ t 1 = γ 0 1 :=
      scal_unique (fun t => γ t 1) (fun t => by simpa [X] using hd 1 t) s1 t
    obtain ⟨m, n, h0, h1⟩ := h0
    exact ⟨m, n, by rw [e0, h0], by rw [e1, h1]⟩

lemma circle_sub {a b : Fin 2} {S : Set E} (hS : IsInvariant X S) {p : E} (hp : p ∈ circle a b)
    (hpS : p ∈ S) : circle a b ⊆ S := by
  intro q hq
  have h1 : line p (q 2 - p 2) ∈ S := by
    refine hS.2.2.2.2 (line p) (line_orbit hp) ?_ _
    have : line p 0 = p := by ext i; fin_cases i <;> simp [line]
    rwa [this]
  obtain ⟨m, n, h0, h1'⟩ := hp
  obtain ⟨m', n', h0', h1''⟩ := hq
  have := hS.2.2.1 ![m' - m, n' - n, 0] _ h1
  convert this using 1
  ext i
  fin_cases i
  · simp [shift, line, h0, h0']; ring
  · simp [shift, line, h1', h1'']; ring
  · simp [shift, line]

lemma exists_circle {S : Set E} (hS : IsInvariant X S) : ∃ a b, circle a b ⊆ S := by
  let V : E → ℝ := fun p => Real.cos (2 * Real.pi * p 0) + Real.cos (2 * Real.pi * p 1)
  have hVc : Continuous V := by fun_prop
  have hK : IsCompact (S ∩ Set.Icc (0 : E) 1) := isCompact_Icc.inter_left hS.2.1
  have hred (p : E) (hp : p ∈ S) : ∃ q ∈ S ∩ Set.Icc (0 : E) 1, V q = V p := by
    refine ⟨shift (fun i => -⌊p i⌋) p, ⟨hS.2.2.1 _ _ hp, ?_, ?_⟩, ?_⟩
    · intro i
      have := Int.floor_le (p i)
      simpa [shift] using this
    · intro i
      have := Int.lt_floor_add_one (p i)
      simp [shift]; linarith
    · have hh (y : ℝ) (k : ℤ) : Real.cos (2 * Real.pi * (y + ((-k : ℤ) : ℝ))) =
          Real.cos (2 * Real.pi * y) := by
        rw [← Real.cos_sub_int_mul_two_pi (2 * Real.pi * y) k]
        congr 1; push_cast; ring
      simp only [V, shift, hh]
  obtain ⟨p0, hp0⟩ := hS.1
  obtain ⟨q0, hq0, _⟩ := hred p0 hp0
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨q0, hq0⟩ hVc.continuousOn
  have hmin' (q : E) (hq : q ∈ S) : V p ≤ V q := by
    obtain ⟨r, hr, e⟩ := hred q hq
    rw [← e]; exact hmin hr
  obtain ⟨γ, hγ, h0⟩ := hS.2.2.2.1 p hp.1
  have hin := hS.2.2.2.2 γ hγ (h0 ▸ hp.1)
  have hloc : IsLocalMin (fun t => V (γ t)) 0 :=
    Filter.Eventually.of_forall fun t => by simp only [h0]; exact hmin' _ (hin t)
  have hd (i : Fin 3) := (hasDerivAt_pi.mp (hγ 0)) i
  have d0 := ((hd 0).const_mul (2 * Real.pi)).cos
  have d1 := ((hd 1).const_mul (2 * Real.pi)).cos
  have hz := hloc.hasDerivAt_eq_zero (d0.add d1)
  simp only [h0, X, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
  have hpi := Real.pi_pos
  have hz' : Real.sin (2 * Real.pi * p 0) ^ 2 + Real.sin (2 * Real.pi * p 1) ^ 2 = 0 := by
    have : 2 * Real.pi * (Real.sin (2 * Real.pi * p 0) ^ 2 + Real.sin (2 * Real.pi * p 1) ^ 2) = 0 := by
      linear_combination -hz
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have s0 : Real.sin (2 * Real.pi * p 0) = 0 := by
    nlinarith [sq_nonneg (Real.sin (2 * Real.pi * p 0)), sq_nonneg (Real.sin (2 * Real.pi * p 1))]
  have s1 : Real.sin (2 * Real.pi * p 1) = 0 := by
    nlinarith [sq_nonneg (Real.sin (2 * Real.pi * p 0)), sq_nonneg (Real.sin (2 * Real.pi * p 1))]
  obtain ⟨a, m, ha⟩ := (sin_zero_iff _).1 s0
  obtain ⟨b, n, hb⟩ := (sin_zero_iff _).1 s1
  exact ⟨a, b, circle_sub hS ⟨m, n, ha, hb⟩ hp.1⟩

lemma minimal_iff (S : Set E) : IsMinimalSet X S ↔ ∃ a b, S = circle a b := by
  constructor
  · rintro ⟨hS, hm⟩
    obtain ⟨a, b, h⟩ := exists_circle hS
    exact ⟨a, b, (hm _ (circle_inv a b) h).symm⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨circle_inv a b, fun S' hS' hsub => hsub.antisymm ?_⟩
    obtain ⟨p, hp⟩ := hS'.1
    exact circle_sub hS' (hsub hp) hp

lemma lin_zero (y : ℝ → ℝ) (l : ℝ) (hl : l ≠ 0) (h : ∀ t, HasDerivAt y (l * y t) t)
    (h1 : y 1 = y 0) (t : ℝ) : y t = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun t => y t * Real.exp (-l * t)) 0 t := by
    have := (h t).mul (((hasDerivAt_id t).const_mul (-l)).exp)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
  have e1 := hc 1 0
  have et := hc t 0
  simp only [mul_zero, Real.exp_zero, mul_one, h1] at e1 et
  have hy : y 0 = 0 := by
    by_contra hy
    have : Real.exp (-l) = 1 := mul_left_cancel₀ hy (by rw [e1, mul_one])
    rw [Real.exp_eq_one_iff] at this
    exact hl (by linarith)
  rw [hy] at et
  exact (mul_eq_zero.mp et).resolve_right (Real.exp_pos _).ne'

lemma lineDeriv_X (p w : E) : lineDeriv ℝ X p w =
    ![2 * Real.pi * Real.cos (2 * Real.pi * p 0) * w 0,
      2 * Real.pi * Real.cos (2 * Real.pi * p 1) * w 1, 0] := by
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt
  rw [hasDerivAt_pi]
  have hh (i : Fin 3) : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (p i + t * w i)))
      (2 * Real.pi * Real.cos (2 * Real.pi * p i) * w i) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (p i)).const_mul
      (2 * Real.pi)).sin
    refine this.congr_deriv ?_
    simp only [id, zero_mul, add_zero]
    ring
  intro i
  fin_cases i
  · simpa [X] using hh 0
  · simpa [X] using hh 1
  · simpa [X] using hasDerivAt_const (0 : ℝ) (1 : ℝ)

lemma nondeg {a b : Fin 2} {p : E} (hp : p ∈ circle a b) (W : ℝ → E)
    (hW : ∀ t, HasDerivAt W (lineDeriv ℝ X (line p t) (W t)) t) (h1 : W 1 = W 0) :
    ∃ c : ℝ, ∀ t, W t = c • X (line p t) := by
  obtain ⟨s0, s1⟩ := X_circle hp
  have hpi := Real.pi_pos
  have hcos (y : ℝ) (h : Real.sin y = 0) : 2 * Real.pi * Real.cos y ≠ 0 := by
    intro hc
    have : Real.cos y = 0 := (mul_eq_zero.mp hc).resolve_left (by positivity)
    have := Real.sin_sq_add_cos_sq y
    simp_all
  simp only [lineDeriv_X] at hW
  have hd (i : Fin 3) (t : ℝ) := (hasDerivAt_pi.mp (hW t)) i
  have z0 := lin_zero (fun t => W t 0) _ (hcos _ s0) (fun t => by simpa [line] using hd 0 t)
    (by simp [h1])
  have z1 := lin_zero (fun t => W t 1) _ (hcos _ s1) (fun t => by simpa [line] using hd 1 t)
    (by simp [h1])
  have hd2 (t : ℝ) : HasDerivAt (fun t => W t 2) 0 t := by simpa using hd 2 t
  have z2 := is_const_of_deriv_eq_zero (fun t => (hd2 t).differentiableAt) (fun t => (hd2 t).deriv)
  refine ⟨W 0 2, fun t => ?_⟩
  ext i
  fin_cases i
  · simpa [X, line, s0] using z0 t
  · simpa [X, line, s1] using z1 t
  · simpa [X, line] using z2 t 0

/-- the homotopy of fields in the example -/
noncomputable def Rt (t : ℝ) (p : E) : E :=
  ![t * Real.sin (2 * Real.pi * p 0), t * Real.sin (2 * Real.pi * p 1), 1]

lemma sin_shift (y : ℝ) (k : ℤ) :
    Real.sin (2 * Real.pi * (y + k)) = Real.sin (2 * Real.pi * y) := by
  rw [← Real.sin_add_int_mul_two_pi (2 * Real.pi * y) k]
  congr 1; ring

lemma ex_def : IsDeformation (fun _ _ => LinearMap.proj 2) (fun t p => vol 1 (Rt t p)) Rt := by
  refine ⟨⟨fun u => contDiff_const, fun _ _ _ => rfl⟩, ⟨fun u w => ?_, fun t n p => ?_⟩,
    fun t p => vol_pair _ _ _ one_ne_zero (by simp [Rt])⟩
  · simp only [vol_apply, Rt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fun_prop
  · simp only [Rt, shift, sin_shift]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_91906.main := by
  refine ⟨part1, part2, fun _ _ => LinearMap.proj 2, fun t p => vol 1 (Rt t p), Rt, ex_def,
    fun p u w => ⟨rfl, ?_⟩, ?_, minimal_iff, fun a b p hp => ⟨line_orbit hp, ?_, nondeg hp⟩⟩
  · simp [vol_apply, Rt]
  · funext p
    simp [Rt, X]
  · ext i
    fin_cases i <;> simp [line, shift]

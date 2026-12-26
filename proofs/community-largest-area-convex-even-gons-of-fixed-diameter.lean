import OMAStatements.S_community_largest_area_convex_even_gons_of_fixed_diameter

open OMA.S_community_largest_area_convex_even_gons_of_fixed_diameter

namespace OMA.P_community_largest_area_convex_even_gons_of_fixed_diameter

section Helpers

/-- Construct a point in `ℝ²` from Cartesian coordinates. -/
noncomputable def mkPt (x y : ℝ) : Pt :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![x, y]

@[simp] lemma mkPt_zero (x y : ℝ) : (mkPt x y) 0 = x := rfl
@[simp] lemma mkPt_one (x y : ℝ) : (mkPt x y) 1 = y := rfl

lemma dist_sq_eq (a b : Pt) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]

lemma dist_eq_sqrt (a b : Pt) :
    dist a b = Real.sqrt ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by
  rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]

lemma dist_mkPt (x1 y1 x2 y2 : ℝ) :
    dist (mkPt x1 y1) (mkPt x2 y2) = Real.sqrt ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
  simp [dist_eq_sqrt]

lemma orient_translate (a b c w : Pt) :
    orient (a + w) (b + w) (c + w) = orient a b c := by
  simp [orient]

lemma area_translate (v : Fin 14 → Pt) (w : Pt) :
    area (fun i => v i + w) = area v := by
  unfold area
  congr 1
  have hterm : ∀ i : Fin 14,
      ((v i + w) 0 * (v (i + 1) + w) 1 - (v (i + 1) + w) 0 * (v i + w) 1) -
      ((v i) 0 * (v (i + 1)) 1 - (v (i + 1)) 0 * (v i) 1) =
      ((v i) 0 * w 1 - (v (i + 1)) 0 * w 1) + ((v (i + 1)) 1 * w 0 - (v i) 1 * w 0) := by
    intro i; simp; ring
  have hsum : ∑ i : Fin 14,
      (((v i + w) 0 * (v (i + 1) + w) 1 - (v (i + 1) + w) 0 * (v i + w) 1) -
      ((v i) 0 * (v (i + 1)) 1 - (v (i + 1)) 0 * (v i) 1)) = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin 14, (v (i + 1)) 0 * w 1 = ∑ i : Fin 14, (v i) 0 * w 1 :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin 14)) (fun i => (v i) 0 * w 1)
    have h2 : ∑ i : Fin 14, (v (i + 1)) 1 * w 0 = ∑ i : Fin 14, (v i) 1 * w 0 :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin 14)) (fun i => (v i) 1 * w 0)
    linarith
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- Translating any subset `S` of vertices by `t • w` changes `area` affinely in `t`. -/
lemma area_translate_subset (v : Fin 14 → Pt) (S : Finset (Fin 14)) (w : Pt) :
    ∃ c : ℝ, ∀ t : ℝ,
      area (fun i => if i ∈ S then v i + t • w else v i) = area v + c * t := by
  let Δ : Fin 14 → Pt := fun i => if i ∈ S then w else 0
  have hrew : ∀ t : ℝ, (fun i => if i ∈ S then v i + t • w else v i) =
      fun i => v i + t • Δ i := by
    intro t; ext i j; by_cases hi : i ∈ S <;> simp [Δ, hi]
  refine ⟨(∑ i : Fin 14, ((v i) 0 * (Δ (i + 1)) 1 + (Δ i) 0 * (v (i + 1)) 1 -
      (v (i + 1)) 0 * (Δ i) 1 - (Δ (i + 1)) 0 * (v i) 1)) / 2, fun t => ?_⟩
  rw [hrew t]
  unfold area
  have hquad : ∀ i : Fin 14, (Δ i) 0 * (Δ (i + 1)) 1 - (Δ (i + 1)) 0 * (Δ i) 1 = 0 := by
    intro i
    by_cases h1 : i ∈ S <;> by_cases h2 : i + 1 ∈ S <;> simp [Δ, h1, h2]
  have hlin : ∀ i : Fin 14,
      (v i + t • Δ i) 0 * (v (i + 1) + t • Δ (i + 1)) 1 -
      (v (i + 1) + t • Δ (i + 1)) 0 * (v i + t • Δ i) 1 =
      ((v i) 0 * (v (i + 1)) 1 - (v (i + 1)) 0 * (v i) 1) +
      ((v i) 0 * (Δ (i + 1)) 1 + (Δ i) 0 * (v (i + 1)) 1 -
        (v (i + 1)) 0 * (Δ i) 1 - (Δ (i + 1)) 0 * (v i) 1) * t := by
    intro i
    have hq := hquad i
    simp
    linear_combination t ^ 2 * hq
  simp_rw [hlin, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- The derivative vector (outward normal to chord `v (i-1) v (i+1)`) of `area` at vertex `i`. -/
noncomputable def areaGrad (v : Fin 14 → Pt) (i : Fin 14) : Pt :=
  mkPt (((v (i + 1)) 1 - (v (i - 1)) 1) / 2) (-((v (i + 1)) 0 - (v (i - 1)) 0) / 2)

/-- Moving a single vertex `i` by `δ` changes `area` exactly linearly (no quadratic term!). -/
lemma area_update_single (v : Fin 14 → Pt) (i : Fin 14) (δ : Pt) :
    area (Function.update v i (v i + δ)) =
      area v + ((areaGrad v i) 0 * δ 0 + (areaGrad v i) 1 * δ 1) := by
  let Δ : Fin 14 → Pt := fun j => if j = i then δ else 0
  have hrew : Function.update v i (v i + δ) = fun j => v j + Δ j := by
    ext j k; by_cases hj : j = i <;> simp [Δ, hj, Function.update]
  rw [hrew]
  unfold area
  have hterm : ∀ j : Fin 14,
      ((v j + Δ j) 0 * (v (j + 1) + Δ (j + 1)) 1 - (v (j + 1) + Δ (j + 1)) 0 * (v j + Δ j) 1) =
      ((v j) 0 * (v (j + 1)) 1 - (v (j + 1)) 0 * (v j) 1) +
      ((Δ j) 0 * (v (j + 1)) 1 - (Δ j) 1 * (v (j + 1)) 0) +
      ((Δ (j + 1)) 1 * (v j) 0 - (Δ (j + 1)) 0 * (v j) 1) := by
    intro j
    have hq : (Δ j) 0 * (Δ (j + 1)) 1 - (Δ (j + 1)) 0 * (Δ j) 1 = 0 := by
      have hne : j ≠ j + 1 := by
        intro h
        have h1 : (1 : Fin 14) = 0 := by
          have := congrArg (fun x => x - j) h; simpa using this.symm
        exact absurd h1 (by decide)
      by_cases h1 : j = i <;> by_cases h2 : j + 1 = i
      · exact absurd (h1.trans h2.symm) hne
      · simp [Δ, h1]
      · simp [Δ, h1, h2]
      · simp [Δ, h1, h2]
    simp
    linear_combination hq
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : ∑ j : Fin 14, ((Δ j) 0 * (v (j + 1)) 1 - (Δ j) 1 * (v (j + 1)) 0) =
      δ 0 * (v (i + 1)) 1 - δ 1 * (v (i + 1)) 0 := by
    rw [Finset.sum_eq_single i]
    · simp [Δ]
    · intro j _ hj; simp [Δ, hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hs2 : ∑ j : Fin 14, ((Δ (j + 1)) 1 * (v j) 0 - (Δ (j + 1)) 0 * (v j) 1) =
      δ 1 * (v (i - 1)) 0 - δ 0 * (v (i - 1)) 1 := by
    rw [Finset.sum_eq_single (i - 1)]
    · simp [Δ]
    · intro j _ hj
      have hne : j + 1 ≠ i := by
        intro h; apply hj; rw [← h]; simp
      simp [Δ, hne]
    · intro h; exact absurd (Finset.mem_univ (i - 1)) h
  rw [hs1, hs2]
  simp [areaGrad]
  ring

/-- In any convex polygon, `areaGrad v i` strictly pushes `v i` outward from chord `v (i-1) v (i+1)`. -/
lemma orient_areaGrad_pos {v : Fin 14 → Pt} (hv : IsConvexPolygon v) (i : Fin 14) :
    0 < (areaGrad v i) 0 * (v i - v (i - 1)) 0 + (areaGrad v i) 1 * (v i - v (i - 1)) 1 := by
  have h1 : i ≠ i - 1 := by
    intro h; have : (1 : Fin 14) = 0 := by
      have := congrArg (fun x => x - (i - 1)) h; simp at this
    exact absurd this (by decide)
  have h2 : i + 1 ≠ i - 1 := by
    intro h; have : (2 : Fin 14) = 0 := by
      have := congrArg (fun x => x - (i - 1)) h
      have heq : i + 1 - (i - 1) = (2 : Fin 14) := by abel
      rw [heq] at this; simp at this
    exact absurd this (by decide)
  have hor' : 0 < orient (v (i - 1)) (v i) (v (i + 1)) := by
    have := hv (i - 1) (i + 1) h2 (by simp)
    simpa using this
  have heq : (areaGrad v i) 0 * (v i - v (i - 1)) 0 + (areaGrad v i) 1 * (v i - v (i - 1)) 1 =
      orient (v (i - 1)) (v i) (v (i + 1)) / 2 := by
    simp [areaGrad, orient]; ring
  rw [heq]; linarith

lemma areaGrad_ne_zero {v : Fin 14 → Pt} (hv : IsConvexPolygon v) (i : Fin 14) :
    areaGrad v i ≠ 0 := by
  intro h
  have hp := orient_areaGrad_pos hv i
  simp [h] at hp

/-!
## Helper Section 2: Elementary Proof of Firey's Reuleaux `k`-gon Area Bound

Pure algebraic telescoping proof (no integrals, no Fourier series!):
For any `0 < s < t < π` and `a, b ∈ ℝ`:
`((a+b)^2/2) * tan((t-s)/2) - ((b-a)^2/2) * cot((t-s)/2) ≤ a^2 * cot s - b^2 * cot t`.
-/

/-- The quadratic term on a single arc interval `[s, t]`. -/
noncomputable def fireyQ (a b θ : ℝ) : ℝ :=
  (a + b) ^ 2 / 2 * Real.tan (θ / 2) - (b - a) ^ 2 / 2 * (Real.tan (θ / 2))⁻¹

lemma cos_eq_cos_sq_sub_sin_sq (x : ℝ) :
    Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
  have h1 := Real.cos_two_mul x
  have h2 := Real.sin_sq_add_cos_sq x
  linarith

/-- Exact sum-of-squares identity establishing the telescoping Wirtinger bound. -/
lemma fireyQ_le_cot_diff {s t a b : ℝ} (hs0 : 0 < s) (hst : s < t) (htpi : t < Real.pi) :
    fireyQ a b (t - s) ≤ a ^ 2 / Real.tan s - b ^ 2 / Real.tan t := by
  have hθ0 : 0 < t - s := by linarith
  have hθpi : t - s < Real.pi := by linarith
  have hsin_s : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith)
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith) htpi
  have hsin_ts : 0 < Real.sin (t - s) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsin_h : 0 < Real.sin ((t - s) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_h : 0 < Real.cos ((t - s) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htan_eq : Real.tan ((t - s) / 2) = Real.sin ((t - s) / 2) / Real.cos ((t - s) / 2) :=
    Real.tan_eq_sin_div_cos _
  have hsin_dbl : Real.sin (t - s) = 2 * Real.sin ((t - s) / 2) * Real.cos ((t - s) / 2) := by
    have := Real.sin_two_mul ((t - s) / 2)
    rwa [show 2 * ((t - s) / 2) = t - s by ring] at this
  have hcos_dbl : Real.cos (t - s) = Real.cos ((t - s) / 2) ^ 2 - Real.sin ((t - s) / 2) ^ 2 := by
    have := cos_eq_cos_sq_sub_sin_sq ((t - s) / 2)
    rwa [show 2 * ((t - s) / 2) = t - s by ring] at this
  have hpyth := Real.sin_sq_add_cos_sq ((t - s) / 2)
  have hQ_rew : fireyQ a b (t - s) =
      -(a ^ 2 + b ^ 2) * (Real.cos (t - s) / Real.sin (t - s)) +
      2 * a * b / Real.sin (t - s) := by
    unfold fireyQ
    rw [htan_eq, inv_div, hsin_dbl, hcos_dbl]
    field_simp [hsin_h.ne', hcos_h.ne']
    linear_combination 2 * a * b * hpyth
  rw [hQ_rew, Real.tan_eq_sin_div_cos s, Real.tan_eq_sin_div_cos t, div_div_eq_mul_div,
    div_div_eq_mul_div]
  have hdiff : (a ^ 2 * Real.cos s / Real.sin s - b ^ 2 * Real.cos t / Real.sin t) -
      (-(a ^ 2 + b ^ 2) * (Real.cos (t - s) / Real.sin (t - s)) + 2 * a * b / Real.sin (t - s)) =
      (a * Real.sin t - b * Real.sin s) ^ 2 / (Real.sin s * Real.sin t * Real.sin (t - s)) := by
    have hadd1 : Real.cos s * Real.sin (t - s) + Real.sin s * Real.cos (t - s) = Real.sin t := by
      have := Real.sin_add s (t - s); simp only [add_sub_cancel] at this; linarith
    have hadd2 : Real.sin t * Real.cos (t - s) - Real.cos t * Real.sin (t - s) = Real.sin s := by
      have := Real.sin_sub t (t - s); simp only [sub_sub_cancel] at this; linarith
    field_simp [hsin_s.ne', hsin_t.ne', hsin_ts.ne']
    linear_combination a ^ 2 * Real.sin t * hadd1 + b ^ 2 * Real.sin s * hadd2
  have hpos : 0 ≤ (a * Real.sin t - b * Real.sin s) ^ 2 /
      (Real.sin s * Real.sin t * Real.sin (t - s)) := by
    positivity
  linarith

/-- First-interval equality (`t_0 = 0`, `g_0 = 0`). -/
lemma fireyQ_first {t b : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    fireyQ 0 b t = -(b ^ 2 / Real.tan t) := by
  have hsin_h : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_h : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_dbl : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have := Real.sin_two_mul (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at this
  have hcos_dbl : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    have := cos_eq_cos_sq_sub_sin_sq (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at this
  unfold fireyQ
  rw [Real.tan_eq_sin_div_cos (t / 2), Real.tan_eq_sin_div_cos t, inv_div,
    div_div_eq_mul_div, hsin_dbl, hcos_dbl]
  field_simp [hsin_h.ne', hcos_h.ne']
  ring

/-- Last-interval equality (`t_k = π`, `g_k = 0`). -/
lemma fireyQ_last {s a : ℝ} (hs0 : 0 < s) (hspi : s < Real.pi) :
    fireyQ a 0 (Real.pi - s) = a ^ 2 / Real.tan s := by
  have hsin_h : 0 < Real.sin ((Real.pi - s) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_h : 0 < Real.cos ((Real.pi - s) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_dbl : Real.sin (Real.pi - s) =
      2 * Real.sin ((Real.pi - s) / 2) * Real.cos ((Real.pi - s) / 2) := by
    have := Real.sin_two_mul ((Real.pi - s) / 2)
    rwa [show 2 * ((Real.pi - s) / 2) = Real.pi - s by ring] at this
  have hcos_dbl : Real.cos (Real.pi - s) =
      Real.cos ((Real.pi - s) / 2) ^ 2 - Real.sin ((Real.pi - s) / 2) ^ 2 := by
    have := cos_eq_cos_sq_sub_sin_sq ((Real.pi - s) / 2)
    rwa [show 2 * ((Real.pi - s) / 2) = Real.pi - s by ring] at this
  have hs : Real.sin (Real.pi - s) = Real.sin s := Real.sin_pi_sub s
  have hc : Real.cos (Real.pi - s) = -Real.cos s := Real.cos_pi_sub s
  unfold fireyQ
  rw [Real.tan_eq_sin_div_cos ((Real.pi - s) / 2), Real.tan_eq_sin_div_cos s, inv_div,
    div_div_eq_mul_div, ← hs, show Real.cos s = -Real.cos (Real.pi - s) by linarith,
    hsin_dbl, hcos_dbl]
  field_simp [hsin_h.ne', hcos_h.ne']
  ring

/-- The complete Wirtinger-Firey quadratic inequality for any `k ≥ 3` switch angles
`0 = t_0 < t_1 < ... < t_{k-1} < π` and values `g : ℕ → ℝ` with `g 0 = g k = 0`. -/
theorem fireyQ_sum_nonpos {k : ℕ} (hk : 3 ≤ k)
    (t g : ℕ → ℝ) (ht0 : t 0 = 0) (htk : t k = Real.pi)
    (hmono : ∀ i < k, t i < t (i + 1)) (hg0 : g 0 = 0) (hgk : g k = 0) :
    ∑ i ∈ Finset.range k, fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) ≤ 0 := by
  have hpos : ∀ i, 1 ≤ i → i < k → 0 < t i := by
    intro i hi hik
    have : t 0 < t i := by
      clear hg0 hgk htk
      induction i with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; exact hmono 0 (by omega)
        · exact (ih (by omega) (by omega)).trans (hmono m (by omega))
    linarith
  have hlt_pi : ∀ i, i < k → t i < Real.pi := by
    intro i hik
    have : t i < t k := by
      have aux : ∀ d, i + d < k → t i < t (i + d + 1) := by
        intro d hd
        induction d with
        | zero => simpa using hmono i (by omega)
        | succ d ih => exact (ih (by omega)).trans (hmono (i + d + 1) (by omega))
      have := aux (k - i - 1) (by omega)
      have heq : i + (k - i - 1) + 1 = k := by omega
      rwa [heq] at this
    linarith
  have hsum_split : ∑ i ∈ Finset.range k, fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) =
      fireyQ (g 0) (g 1) (t 1 - t 0) +
      (∑ i ∈ Finset.Ico 1 (k - 1), fireyQ (g i) (g (i + 1)) (t (i + 1) - t i)) +
      fireyQ (g (k - 1)) (g k) (t k - t (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, Finset.sum_range_succ]
    have hsplit0 : ∑ i ∈ Finset.range (k - 1), fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) =
        fireyQ (g 0) (g 1) (t 1 - t 0) +
        ∑ i ∈ Finset.Ico 1 (k - 1), fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) := by
      have : Finset.range (k - 1) = insert 0 (Finset.Ico 1 (k - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [this, Finset.sum_insert (by simp)]
    rw [hsplit0, ← hk1]
  rw [hsum_split, hg0, ht0, sub_zero, hgk, htk]
  rw [fireyQ_first (hpos 1 (by omega) (by omega)) (hlt_pi 1 (by omega))]
  rw [fireyQ_last (hpos (k - 1) (by omega) (by omega)) (hlt_pi (k - 1) (by omega))]
  have hmid : ∑ i ∈ Finset.Ico 1 (k - 1), fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) ≤
      ∑ i ∈ Finset.Ico 1 (k - 1), (g i ^ 2 / Real.tan (t i) - g (i + 1) ^ 2 / Real.tan (t (i + 1))) := by
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_Ico] at hi
    exact fireyQ_le_cot_diff (hpos i hi.1 (by omega)) (hmono i (by omega)) (hlt_pi (i + 1) (by omega))
  have htel : ∀ m, 1 ≤ m →
      ∑ i ∈ Finset.Ico 1 m, (g i ^ 2 / Real.tan (t i) - g (i + 1) ^ 2 / Real.tan (t (i + 1))) =
      g 1 ^ 2 / Real.tan (t 1) - g m ^ 2 / Real.tan (t m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ih]
      ring
  rw [htel (k - 1) (by omega)] at hmid
  linarith

/-- Convexity of `θ ↦ tan (θ / 2)` on `[0, π)`. -/
lemma convexOn_tan_half :
    ConvexOn ℝ (Set.Ico (0 : ℝ) Real.pi) (fun θ => Real.tan (θ / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) Real.pi,
      HasDerivAt (fun θ => Real.tan (θ / 2)) ((1 / 2) / Real.cos (x / 2) ^ 2) x := by
    intro x hx
    have hcos : Real.cos (x / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
    have h := (Real.hasDerivAt_tan hcos).comp x ((hasDerivAt_id x).div_const 2)
    refine h.congr_deriv ?_
    ring
  have hmono : MonotoneOn (fun x => (1 / 2) / Real.cos (x / 2) ^ 2) (Set.Ico (0 : ℝ) Real.pi) := by
    intro x hx y hy hxy
    have hcos_y : 0 < Real.cos (y / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hcos_le : Real.cos (y / 2) ≤ Real.cos (x / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
        (by linarith)
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hcos_y)
      (pow_le_pow_left₀ hcos_y.le hcos_le 2)
  exact MonotoneOn.convexOn_of_deriv (convex_Ico 0 Real.pi)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx y hy hxy => by
      rw [(hderiv x (interior_subset hx)).deriv, (hderiv y (interior_subset hy)).deriv]
      exact hmono (interior_subset hx) (interior_subset hy) hxy)

/-- Jensen lower bound for `∑ tan(θ_i / 2)` when `θ_i ∈ [0, π)` and `∑ θ_i = π`. -/
lemma sum_tan_half_ge {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Ico (0 : ℝ) Real.pi)
    (hsum : ∑ i : Fin k, θ i = Real.pi) :
    (k : ℝ) * Real.tan (Real.pi / (2 * k)) ≤ ∑ i : Fin k, Real.tan (θ i / 2) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj := convexOn_tan_half.map_sum_le
    (t := (Finset.univ : Finset (Fin k)))
    (w := fun _ => (1 : ℝ) / k)
    (fun _ _ => by positivity)
    (by simp [hk.ne'])
    (fun i _ => hθ i)
  have havg : (∑ i : Fin k, ((1 : ℝ) / k) • θ i) = Real.pi / k := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum]; ring
  have havg2 : (∑ i : Fin k, ((1 : ℝ) / k) • Real.tan (θ i / 2)) =
      (∑ i : Fin k, Real.tan (θ i / 2)) / k := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum]; ring
  rw [havg, havg2] at hj
  have heq : Real.pi / k / 2 = Real.pi / (2 * k) := by ring
  rw [heq] at hj
  have := mul_le_mul_of_nonneg_left hj hkpos.le
  field_simp [hkpos.ne'] at this ⊢
  linarith

/-- Convexity of the circular cap area `α ↦ (α - sin α) / 2` on `[0, π]`. -/
lemma convexOn_cap :
    ConvexOn ℝ (Set.Icc (0 : ℝ) Real.pi) (fun α => (α - Real.sin α) / 2) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun α => (α - Real.sin α) / 2) ((1 - Real.cos x) / 2) x :=
    fun x => ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).div_const 2
  have hmono : MonotoneOn (fun x => (1 - Real.cos x) / 2) (Set.Icc (0 : ℝ) Real.pi) := by
    intro x hx y hy hxy
    have hcos_le : Real.cos y ≤ Real.cos x :=
      Real.strictAntiOn_cos.antitoneOn hx hy hxy
    linarith
  exact MonotoneOn.convexOn_of_deriv (convex_Icc 0 Real.pi)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx y hy hxy => by
      rw [(hderiv x).deriv, (hderiv y).deriv]
      exact hmono (interior_subset hx) (interior_subset hy) hxy)

/-- Jensen lower bound for the sum of 14 circular cap areas with `∑ α_i = π`. -/
lemma sum_cap_ge (α : Fin 14 → ℝ)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) Real.pi)
    (hsum : ∑ i : Fin 14, α i = Real.pi) :
    7 * (Real.pi / 14 - Real.sin (Real.pi / 14)) ≤ ∑ i : Fin 14, (α i - Real.sin (α i)) / 2 := by
  have hj := convexOn_cap.map_sum_le
    (t := (Finset.univ : Finset (Fin 14)))
    (w := fun _ => (1 : ℝ) / 14)
    (fun _ _ => by norm_num)
    (by simp)
    (fun i _ => hα i)
  have havg : (∑ i : Fin 14, ((1 : ℝ) / 14) • α i) = Real.pi / 14 := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum]; ring
  have havg2 : (∑ i : Fin 14, ((1 : ℝ) / 14) • ((α i - Real.sin (α i)) / 2)) =
      (∑ i : Fin 14, (α i - Real.sin (α i)) / 2) / 14 := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum]; ring
  rw [havg, havg2] at hj
  linarith

/-!
## Helper Section 3: Elementary Taylor Bounds & Numerical Elimination of `k = 3, 5, 7, 9, 11`
-/

lemma cos_ge_taylor2 (x : ℝ) (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
    · intro t ht
      have hdt : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin t + t) t := by
        have h1 := Real.hasDerivAt_cos t
        have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
            (by push_cast; ring)
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hdt.deriv]
      linarith [Real.sin_le (interior_subset ht)]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

lemma sin_ge_taylor3 (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_sin.sub (by fun_prop)).differentiableOn
    · intro t ht
      have hdt : HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t :=
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv
            (by push_cast; ring)
        exact h1.sub h2
      rw [hdt.deriv]
      linarith [cos_ge_taylor2 t (interior_subset ht)]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

lemma cos_le_taylor4 (x : ℝ) (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24).sub
        Real.continuous_cos).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24).sub
        Real.differentiable_cos).differentiableOn
    · intro t ht
      have hdt : HasDerivAt (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
        have h1 := Real.hasDerivAt_cos t
        have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by push_cast; ring)
        exact (h2.sub h1).congr_deriv (by ring)
      rw [hdt.deriv]
      linarith [sin_ge_taylor3 t (interior_subset ht)]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

lemma sin_le_taylor5 (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((by fun_prop : Continuous fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120).sub
        Real.continuous_sin).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120).sub
        Real.differentiable_sin).differentiableOn
    · intro t ht
      have hdt : HasDerivAt (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
          ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
            (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
          (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by push_cast; ring)
        exact h2.sub h1
      rw [hdt.deriv]
      linarith [cos_le_taylor4 t (interior_subset ht)]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

/-- Lower bound on `tan x` for `x ∈ [0, π/2)` via `sin_ge_taylor3` / `cos_le_taylor4`. -/
lemma tan_ge_of_bounds {x lo hi : ℝ} (hx0 : 0 ≤ lo) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hhpi : hi < Real.pi / 2) :
    (lo - lo ^ 3 / 6) / (1 - lo ^ 2 / 2 + lo ^ 4 / 24) ≤ Real.tan x := by
  have htan_mono : Real.tan lo ≤ Real.tan x :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hlo
  have hcos_pos : 0 < Real.cos lo :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_nn : 0 ≤ lo - lo ^ 3 / 6 := by
    have hsq : lo ^ 2 ≤ 4 := by nlinarith [Real.pi_lt_four]
    nlinarith
  have hsin := sin_ge_taylor3 lo hx0
  have hcos := cos_le_taylor4 lo hx0
  have h1 : (lo - lo ^ 3 / 6) / (1 - lo ^ 2 / 2 + lo ^ 4 / 24) ≤ Real.sin lo / Real.cos lo := by
    calc (lo - lo ^ 3 / 6) / (1 - lo ^ 2 / 2 + lo ^ 4 / 24)
        ≤ (lo - lo ^ 3 / 6) / Real.cos lo :=
          div_le_div_of_nonneg_left hsin_nn hcos_pos hcos
      _ ≤ Real.sin lo / Real.cos lo :=
          div_le_div_of_nonneg_right hsin hcos_pos.le
  rw [← Real.tan_eq_sin_div_cos] at h1
  exact h1.trans htan_mono

/-- Upper bound on `tan x` for `x ∈ [0, 1]` via `sin_le_taylor5` / `cos_ge_taylor2`. -/
lemma tan_le_of_bounds {x hi : ℝ} (hx0 : 0 ≤ x) (hhi : x ≤ hi) (hhlt : hi < 1) :
    Real.tan x ≤ (hi - hi ^ 3 / 6 + hi ^ 5 / 120) / (1 - hi ^ 2 / 2) := by
  have hhi0 : 0 ≤ hi := hx0.trans hhi
  have hhpi : hi < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have htan_mono : Real.tan x ≤ Real.tan hi :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hhi
  have hcos_lb : 0 < 1 - hi ^ 2 / 2 := by nlinarith
  have hsin := sin_le_taylor5 hi hhi0
  have hcos := cos_ge_taylor2 hi hhi0
  have h1 : Real.sin hi / Real.cos hi ≤ (hi - hi ^ 3 / 6 + hi ^ 5 / 120) / (1 - hi ^ 2 / 2) := by
    have hsin_hi_nn : 0 ≤ hi - hi ^ 3 / 6 + hi ^ 5 / 120 := by
      nlinarith [pow_nonneg hhi0 3, pow_nonneg hhi0 5]
    have hcos_hi_pos : 0 < Real.cos hi := lt_of_lt_of_le hcos_lb hcos
    calc Real.sin hi / Real.cos hi
        ≤ (hi - hi ^ 3 / 6 + hi ^ 5 / 120) / Real.cos hi :=
          div_le_div_of_nonneg_right hsin hcos_hi_pos.le
      _ ≤ (hi - hi ^ 3 / 6 + hi ^ 5 / 120) / (1 - hi ^ 2 / 2) :=
          div_le_div_of_nonneg_left hsin_hi_nn hcos_lb hcos
  rw [← Real.tan_eq_sin_div_cos] at h1
  exact htan_mono.trans h1

/-- Explicit witness value: `6 * sin(π/13) + sin(π/26) - (13/2) * tan(π/26)`. -/
noncomputable def witnessArea : ℝ :=
  6 * Real.sin (Real.pi / 13) + Real.sin (Real.pi / 26) - 13 / 2 * Real.tan (Real.pi / 26)

/-- Lower bound on `witnessArea`: `0.7671 < witnessArea`. -/
lemma witnessArea_gt : (0.7671 : ℝ) < witnessArea := by
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.14160 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsin13 : (3.14159 / 13 : ℝ) - (3.14159 / 13) ^ 3 / 6 ≤ Real.sin (Real.pi / 13) := by
    have h1 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (show (3.14159 / 13 : ℝ) ≤ Real.pi / 13 by linarith)
    exact (sin_ge_taylor3 _ (by norm_num)).trans h1
  have hsin26 : (3.14159 / 26 : ℝ) - (3.14159 / 26) ^ 3 / 6 ≤ Real.sin (Real.pi / 26) := by
    have h1 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (show (3.14159 / 26 : ℝ) ≤ Real.pi / 26 by linarith)
    exact (sin_ge_taylor3 _ (by norm_num)).trans h1
  have htan26 : Real.tan (Real.pi / 26) ≤
      ((3.14160 / 26 : ℝ) - (3.14160 / 26) ^ 3 / 6 + (3.14160 / 26) ^ 5 / 120) /
      (1 - (3.14160 / 26) ^ 2 / 2) :=
    tan_le_of_bounds (by positivity) (by linarith) (by norm_num)
  unfold witnessArea
  norm_num at hsin13 hsin26 htan26 ⊢
  linarith

/-- Strict elimination inequality for every odd `k ∈ {3, 5, 7, 9, 11}`:
`FireyBound(k) - CapMin(14) = 7 * sin(π/14) - (k/2) * tan(π/(2k)) < witnessArea`. -/
lemma odd_cycle_bound_lt_witness {k : ℕ} (hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11) :
    (k : ℝ) / 2 * (Real.pi / k - Real.tan (Real.pi / (2 * k))) -
      7 * (Real.pi / 14 - Real.sin (Real.pi / 14)) < witnessArea := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsin14_raw : Real.sin (Real.pi / 14) ≤
      (3.1416 / 14 : ℝ) - (3.1416 / 14) ^ 3 / 6 + (3.1416 / 14) ^ 5 / 120 := by
    have h1 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (show Real.pi / 14 ≤ 3.1416 / 14 by linarith)
    exact h1.trans (sin_le_taylor5 _ (by norm_num))
  have hsin14 : Real.sin (Real.pi / 14) ≤ (0.22253 : ℝ) := by
    have hval : (3.1416 / 14 : ℝ) - (3.1416 / 14) ^ 3 / 6 + (3.1416 / 14) ^ 5 / 120 ≤ 0.22253 := by
      norm_num
    exact hsin14_raw.trans hval
  have hcap : (0.01304 : ℝ) ≤ 7 * (Real.pi / 14 - Real.sin (Real.pi / 14)) := by linarith
  have hw := witnessArea_gt
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · have htan := tan_ge_of_bounds (x := Real.pi / 6) (lo := 3.1415 / 6) (hi := 3.1416 / 6)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have ht : (0.5769 : ℝ) ≤ Real.tan (Real.pi / 6) :=
      le_trans (by norm_num) htan
    push_cast; linarith
  · have htan := tan_ge_of_bounds (x := Real.pi / 10) (lo := 3.1415 / 10) (hi := 3.1416 / 10)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have ht : (0.3248 : ℝ) ≤ Real.tan (Real.pi / 10) :=
      le_trans (by norm_num) htan
    push_cast; linarith
  · have htan := tan_ge_of_bounds (x := Real.pi / 14) (lo := 3.1415 / 14) (hi := 3.1416 / 14)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have ht : (0.2282 : ℝ) ≤ Real.tan (Real.pi / 14) :=
      le_trans (by norm_num) htan
    push_cast; linarith
  · have htan := tan_ge_of_bounds (x := Real.pi / 18) (lo := 3.1415 / 18) (hi := 3.1416 / 18)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have ht : (0.1763 : ℝ) ≤ Real.tan (Real.pi / 18) :=
      le_trans (by norm_num) htan
    push_cast; linarith
  · have htan := tan_ge_of_bounds (x := Real.pi / 22) (lo := 3.1415 / 22) (hi := 3.1416 / 22)
      (by norm_num) (by linarith) (by linarith) (by linarith)
    have ht : (0.14377 : ℝ) ≤ Real.tan (Real.pi / 22) :=
      le_trans (by norm_num) htan
    push_cast; linarith

/-!
## Helper Section 4: Explicit Admissible Witness `witness` (`C_13 + pendant`)
-/

/-- Circumradius of the regular 13-gon of unit diameter. -/
noncomputable def regR : ℝ := 1 / (2 * Real.cos (Real.pi / 26))

lemma regR_pos : 0 < regR := by
  unfold regR
  have : 0 < Real.cos (Real.pi / 26) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

lemma regR_lt_one : regR < 1 := by
  unfold regR
  have hcos : (1 / 2 : ℝ) < Real.cos (Real.pi / 26) := by
    have h1 : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 26) :=
      Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at h1
    exact h1
  rw [div_lt_one (by linarith)]
  linarith

/-- Vertices of the regular 13-gon of unit diameter. -/
noncomputable def reg13 (m : ℕ) : Pt :=
  mkPt (regR * Real.cos (2 * Real.pi * m / 13)) (regR * Real.sin (2 * Real.pi * m / 13))

/-- The pendant vertex at the midpoint of the unit arc opposite `reg13 0`. -/
noncomputable def pendantPt : Pt := mkPt (regR - 1) 0

/-- The explicit 14-gon witness: `reg13 0..6`, `pendantPt`, `reg13 7..12` in CCW order. -/
noncomputable def witness (i : Fin 14) : Pt :=
  if i.val ≤ 6 then reg13 i.val
  else if i.val = 7 then pendantPt
  else reg13 (i.val - 1)

lemma dist_reg13 (m n : ℕ) :
    dist (reg13 m) (reg13 n) = 2 * regR * |Real.sin (Real.pi * (m - n : ℝ) / 13)| := by
  unfold reg13
  rw [dist_mkPt]
  have hsq : (regR * Real.cos (2 * Real.pi * m / 13) - regR * Real.cos (2 * Real.pi * n / 13)) ^ 2 +
      (regR * Real.sin (2 * Real.pi * m / 13) - regR * Real.sin (2 * Real.pi * n / 13)) ^ 2 =
      (2 * regR * Real.sin (Real.pi * (m - n : ℝ) / 13)) ^ 2 := by
    have hc := Real.sin_sq_add_cos_sq (2 * Real.pi * m / 13)
    have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * n / 13)
    have hsub : Real.cos (2 * Real.pi * m / 13 - 2 * Real.pi * n / 13) =
        Real.cos (2 * Real.pi * m / 13) * Real.cos (2 * Real.pi * n / 13) +
        Real.sin (2 * Real.pi * m / 13) * Real.sin (2 * Real.pi * n / 13) :=
      Real.cos_sub _ _
    have h2sin : Real.cos (2 * Real.pi * m / 13 - 2 * Real.pi * n / 13) =
        1 - 2 * Real.sin (Real.pi * (m - n : ℝ) / 13) ^ 2 := by
      have heq : 2 * Real.pi * m / 13 - 2 * Real.pi * n / 13 =
          2 * (Real.pi * (m - n : ℝ) / 13) := by ring
      rw [heq, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (m - n : ℝ) / 13)]
    linear_combination regR ^ 2 * (hc + hs) + 2 * regR ^ 2 * (hsub - h2sin)
  rw [hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by linarith [regR_pos])]

lemma dist_pendant_reg13_sq (m : ℕ) :
    dist pendantPt (reg13 m) ^ 2 =
      1 - 2 * regR * (1 - regR) * (1 - Real.cos (2 * Real.pi * m / 13)) := by
  rw [dist_sq_eq]
  simp [pendantPt, reg13]
  have hp := Real.sin_sq_add_cos_sq (2 * Real.pi * m / 13)
  linear_combination regR ^ 2 * hp

lemma dist_pendant_reg13_le_one (m : ℕ) : dist pendantPt (reg13 m) ≤ 1 := by
  have h1 : dist pendantPt (reg13 m) ^ 2 ≤ 1 ^ 2 := by
    rw [dist_pendant_reg13_sq]
    have hcos : Real.cos (2 * Real.pi * m / 13) ≤ 1 := Real.cos_le_one _
    have hpos : 0 ≤ 2 * regR * (1 - regR) := by nlinarith [regR_pos, regR_lt_one]
    nlinarith
  nlinarith [dist_nonneg (x := pendantPt) (y := reg13 m)]

lemma witness_hasUnitDiameter : HasUnitDiameter witness := by
  refine ⟨?_, ⟨0, 6, ?_⟩⟩
  · intro i j
    have hreg_le : ∀ m n : ℕ, m < 13 → n < 13 → dist (reg13 m) (reg13 n) ≤ 1 := by
      intro m n hm hn
      rw [dist_reg13]
      have hsin_le : |Real.sin (Real.pi * (m - n : ℝ) / 13)| ≤ Real.cos (Real.pi / 26) := by
        have hcos_eq : Real.cos (Real.pi / 26) = Real.sin (6 * Real.pi / 13) := by
          rw [← Real.cos_pi_div_two_sub]; congr 1; ring
        rw [hcos_eq]
        have hcase : ∀ d : ℕ, d ≤ 12 → |Real.sin (Real.pi * (d : ℝ) / 13)| ≤ Real.sin (6 * Real.pi / 13) := by
          intro d hd
          have hnn : 0 ≤ Real.sin (Real.pi * (d : ℝ) / 13) :=
            Real.sin_nonneg_of_nonneg_of_le_pi
              (by positivity)
              (by have hd12 : (d : ℝ) ≤ 12 := Nat.cast_le.mpr hd; nlinarith only [Real.pi_pos, hd12])
          rw [abs_of_nonneg hnn]
          by_cases h6 : d ≤ 6
          · have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            have hd6 : (d : ℝ) ≤ 6 := Nat.cast_le.mpr h6
            apply Real.strictMonoOn_sin.monotoneOn
              ⟨by nlinarith only [Real.pi_pos, hd0], by nlinarith only [Real.pi_pos, hd6]⟩
              ⟨by nlinarith only [Real.pi_pos], by nlinarith only [Real.pi_pos]⟩
            nlinarith only [Real.pi_pos, hd6]
          · have hd_lt : 13 - d ≤ 6 := by omega
            have heq : Real.sin (Real.pi * (d : ℝ) / 13) =
                Real.sin (Real.pi * ((13 - d : ℕ) : ℝ) / 13) := by
              rw [← Real.sin_pi_sub]; congr 1
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [heq]
            have h0 : (0 : ℝ) ≤ (13 - d : ℕ) := Nat.cast_nonneg _
            have h6' : ((13 - d : ℕ) : ℝ) ≤ 6 := Nat.cast_le.mpr hd_lt
            apply Real.strictMonoOn_sin.monotoneOn
              ⟨by nlinarith only [Real.pi_pos, h0], by nlinarith only [Real.pi_pos, h6']⟩
              ⟨by nlinarith only [Real.pi_pos], by nlinarith only [Real.pi_pos]⟩
            nlinarith only [Real.pi_pos, h6']
        by_cases hmn : n ≤ m
        · have := hcase (m - n) (by omega)
          rwa [Nat.cast_sub hmn] at this
        · have hsym : |Real.sin (Real.pi * (m - n : ℝ) / 13)| =
              |Real.sin (Real.pi * ((n - m : ℕ) : ℝ) / 13)| := by
            rw [Nat.cast_sub (by omega)]
            have : Real.pi * ((m : ℝ) - n) / 13 = -(Real.pi * ((n : ℝ) - m) / 13) := by ring
            rw [this, Real.sin_neg, abs_neg]
          rw [hsym]
          exact hcase (n - m) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hsin_le (by linarith [regR_pos] : 0 ≤ 2 * regR)
      have h1 : 2 * regR * Real.cos (Real.pi / 26) = 1 := by
        unfold regR
        have hcos : Real.cos (Real.pi / 26) ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
        field_simp [hcos]
      linarith
    unfold witness
    split_ifs with h1 h2 h3 h4
    · exact hreg_le i.val j.val (by omega) (by omega)
    · rw [dist_comm]; exact dist_pendant_reg13_le_one i.val
    · exact hreg_le i.val (j.val - 1) (by omega) (by omega)
    · exact dist_pendant_reg13_le_one j.val
    · exact (dist_self pendantPt).le.trans (by norm_num)
    · exact dist_pendant_reg13_le_one (j.val - 1)
    · exact hreg_le (i.val - 1) j.val (by omega) (by omega)
    · rw [dist_comm]; exact dist_pendant_reg13_le_one (i.val - 1)
    · exact hreg_le (i.val - 1) (j.val - 1) (by omega) (by omega)
  · simp [witness, dist_reg13]
    have hcos_eq : Real.sin (-(Real.pi * 6) / 13) = -Real.cos (Real.pi / 26) := by
      rw [neg_div, Real.sin_neg, ← Real.cos_pi_div_two_sub]; congr 1; ring
    rw [hcos_eq, abs_neg]
    have hcp : 0 < Real.cos (Real.pi / 26) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [abs_of_pos hcp]
    unfold regR
    field_simp [hcp.ne']

lemma reg13_cross_succ (m : ℕ) :
    (reg13 m) 0 * (reg13 (m + 1)) 1 - (reg13 (m + 1)) 0 * (reg13 m) 1 =
      regR ^ 2 * Real.sin (2 * Real.pi / 13) := by
  simp only [reg13, mkPt_zero, mkPt_one]
  have hsub := Real.sin_sub (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / 13) (2 * Real.pi * (m : ℝ) / 13)
  have heq : 2 * Real.pi * ((m + 1 : ℕ) : ℝ) / 13 - 2 * Real.pi * (m : ℝ) / 13 =
      2 * Real.pi / 13 := by push_cast; ring
  rw [heq] at hsub
  linear_combination -regR ^ 2 * hsub

lemma witness_area : area witness = witnessArea := by
  unfold area
  have hsum : ∑ i : Fin 14, ((witness i) 0 * (witness (i + 1)) 1 -
      (witness (i + 1)) 0 * (witness i) 1) =
      12 * (regR ^ 2 * Real.sin (2 * Real.pi / 13)) +
      2 * (regR * (1 - regR) * Real.sin (Real.pi / 13)) := by
    have hsum14 : ∀ f : Fin 14 → ℝ, ∑ i : Fin 14, f i =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + f 13)))))))))))) = _
      ring
    rw [hsum14]
    have hc : ∀ m : ℕ, (reg13 m) 0 * (reg13 (m + 1)) 1 - (reg13 (m + 1)) 0 * (reg13 m) 1 =
        regR ^ 2 * Real.sin (2 * Real.pi / 13) := reg13_cross_succ
    have h13_0 : reg13 13 = reg13 0 := by
      unfold reg13
      have h1 : 2 * Real.pi * (13 : ℕ) / 13 = 2 * Real.pi := by norm_num
      have h0 : 2 * Real.pi * (0 : ℕ) / 13 = 0 := by norm_num
      simp only [h1, h0, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    have h6p : (reg13 6) 0 * pendantPt 1 - pendantPt 0 * (reg13 6) 1 =
        regR * (1 - regR) * Real.sin (Real.pi / 13) := by
      simp only [reg13, pendantPt, mkPt_zero, mkPt_one]
      have hs : Real.sin (2 * Real.pi * (6 : ℕ) / 13) = Real.sin (Real.pi / 13) := by
        rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
      rw [hs]; ring
    have hp7 : pendantPt 0 * (reg13 7) 1 - (reg13 7) 0 * pendantPt 1 =
        regR * (1 - regR) * Real.sin (Real.pi / 13) := by
      simp only [reg13, pendantPt, mkPt_zero, mkPt_one]
      have hs : Real.sin (2 * Real.pi * (7 : ℕ) / 13) = -Real.sin (Real.pi / 13) := by
        have : 2 * Real.pi * (7 : ℕ) / 13 = Real.pi / 13 + Real.pi := by push_cast; ring
        rw [this, Real.sin_add_pi]
      rw [hs]; ring
    dsimp [witness]
    simp only [hc, h6p, hp7]
    have h12 : (reg13 12) 0 * (reg13 0) 1 - (reg13 0) 0 * (reg13 12) 1 =
        regR ^ 2 * Real.sin (2 * Real.pi / 13) := by
      rw [← h13_0]; exact hc 12
    rw [h12]; ring
  rw [hsum]
  have hcos_pos : 0 < Real.cos (Real.pi / 26) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs13 : Real.sin (Real.pi / 13) = 2 * Real.sin (Real.pi / 26) * Real.cos (Real.pi / 26) := by
    have := Real.sin_two_mul (Real.pi / 26)
    rwa [show 2 * (Real.pi / 26) = Real.pi / 13 by ring] at this
  have hs26 : Real.sin (2 * Real.pi / 13) = 2 * Real.sin (Real.pi / 13) * Real.cos (Real.pi / 13) := by
    have := Real.sin_two_mul (Real.pi / 13)
    rwa [show 2 * (Real.pi / 13) = 2 * Real.pi / 13 by ring] at this
  have hc13 : Real.cos (Real.pi / 13) = 2 * Real.cos (Real.pi / 26) ^ 2 - 1 := by
    have := Real.cos_two_mul (Real.pi / 26)
    rwa [show 2 * (Real.pi / 26) = Real.pi / 13 by ring] at this
  have hid1 : regR ^ 2 * Real.sin (2 * Real.pi / 13) =
      Real.sin (Real.pi / 13) - Real.tan (Real.pi / 26) := by
    unfold regR
    rw [Real.tan_eq_sin_div_cos, hs26, hs13, hc13]
    field_simp [hcos_pos.ne']
  have hid2 : regR * (1 - regR) * Real.sin (Real.pi / 13) =
      Real.sin (Real.pi / 26) - Real.tan (Real.pi / 26) / 2 := by
    unfold regR
    rw [Real.tan_eq_sin_div_cos, hs13]
    field_simp [hcos_pos.ne']
  rw [hid1, hid2]
  unfold witnessArea
  ring

lemma regR_gt_half : (1 / 2 : ℝ) < regR := by
  unfold regR
  have hcos_lt : Real.cos (Real.pi / 26) < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 26)
    simpa using this
  have hcos_pos : 0 < Real.cos (Real.pi / 26) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

lemma regR_cos_lt_sub : regR * Real.cos (Real.pi / 13) < 1 - regR := by
  have hcos_pos : 0 < Real.cos (Real.pi / 26) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_lt : Real.cos (Real.pi / 26) < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 26)
    simpa using this
  have hc13 : Real.cos (Real.pi / 13) = 2 * Real.cos (Real.pi / 26) ^ 2 - 1 := by
    have := Real.cos_two_mul (Real.pi / 26)
    rwa [show 2 * (Real.pi / 26) = Real.pi / 13 by ring] at this
  unfold regR
  rw [hc13]
  field_simp [hcos_pos.ne']
  nlinarith

/-- Orientation of three points on the circle of radius `regR`. -/
lemma orient_circle (α β γ : ℝ) :
    orient (mkPt (regR * Real.cos α) (regR * Real.sin α))
           (mkPt (regR * Real.cos β) (regR * Real.sin β))
           (mkPt (regR * Real.cos γ) (regR * Real.sin γ)) =
    4 * regR ^ 2 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
  simp only [orient, mkPt_zero, mkPt_one]
  have h1 := Real.sin_sub β α
  have h2 := Real.sin_sub γ β
  have h3 := Real.sin_sub α γ
  have hsum : (regR * Real.cos β - regR * Real.cos α) * (regR * Real.sin γ - regR * Real.sin α) -
      (regR * Real.sin β - regR * Real.sin α) * (regR * Real.cos γ - regR * Real.cos α) =
      regR ^ 2 * (Real.sin (β - α) + Real.sin (γ - β) + Real.sin (α - γ)) := by
    linear_combination -regR ^ 2 * (h1 + h2 + h3)
  rw [hsum]
  set u := (β - α) / 2
  set v := (γ - β) / 2
  have hba : β - α = 2 * u := by ring
  have hcb : γ - β = 2 * v := by ring
  have hca : (γ - α) / 2 = u + v := by ring
  have hac : α - γ = -(2 * (u + v)) := by ring
  rw [hba, hcb, hca, hac, Real.sin_neg, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
      Real.sin_add, Real.cos_add]
  have hu := Real.sin_sq_add_cos_sq u
  have hv := Real.sin_sq_add_cos_sq v
  linear_combination (-2 * regR ^ 2 * Real.sin u * Real.cos u) * hv +
    (-2 * regR ^ 2 * Real.sin v * Real.cos v) * hu

lemma orient_circle_pos {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * Real.pi) :
    0 < orient (mkPt (regR * Real.cos α) (regR * Real.sin α))
               (mkPt (regR * Real.cos β) (regR * Real.sin β))
               (mkPt (regR * Real.cos γ) (regR * Real.sin γ)) := by
  rw [orient_circle]
  have hs1 : 0 < Real.sin ((β - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin ((γ - β) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin ((γ - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hR : 0 < regR := regR_pos
  positivity

lemma reg13_add_13 (m : ℕ) : reg13 (m + 13) = reg13 m := by
  unfold reg13
  have h : 2 * Real.pi * ((m + 13 : ℕ) : ℝ) / 13 = 2 * Real.pi * (m : ℝ) / 13 + 2 * Real.pi := by
    push_cast; ring
  rw [show ((m + 13 : ℕ) : ℝ) = (m : ℝ) + 13 by push_cast; ring]
  have h' : 2 * Real.pi * ((m : ℝ) + 13) / 13 = 2 * Real.pi * (m : ℝ) / 13 + 2 * Real.pi := by ring
  rw [h', Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma orient_reg13_pos {a b c : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < a + 13) :
    0 < orient (reg13 a) (reg13 b) (reg13 c) := by
  unfold reg13
  apply orient_circle_pos
  · have : (a : ℝ) < b := Nat.cast_lt.mpr h1; nlinarith [Real.pi_pos]
  · have : (b : ℝ) < c := Nat.cast_lt.mpr h2; nlinarith [Real.pi_pos]
  · have : (c : ℝ) < a + 13 := by exact_mod_cast h3
    nlinarith [Real.pi_pos]

lemma orient_reg13_pos_mod {a b c : ℕ} (ha : a < 13) (hb : b < 13) (hc : c < 13)
    (hord : (b + 13 - a) % 13 < (c + 13 - a) % 13) (hbne : b ≠ a) :
    0 < orient (reg13 a) (reg13 b) (reg13 c) := by
  set b' := a + (b + 13 - a) % 13
  set c' := a + (c + 13 - a) % 13
  have hbmod : reg13 b' = reg13 b := by
    by_cases h : a ≤ b
    · have : (b + 13 - a) % 13 = b - a := by omega
      simp [b', this, Nat.add_sub_cancel' h]
    · have : (b + 13 - a) % 13 = b + 13 - a := by omega
      have heq : b' = b + 13 := by omega
      rw [heq, reg13_add_13]
  have hcmod : reg13 c' = reg13 c := by
    by_cases h : a ≤ c
    · have : (c + 13 - a) % 13 = c - a := by omega
      simp [c', this, Nat.add_sub_cancel' h]
    · have : (c + 13 - a) % 13 = c + 13 - a := by omega
      have heq : c' = c + 13 := by omega
      rw [heq, reg13_add_13]
  rw [← hbmod, ← hcmod]
  have hbp : 0 < (b + 13 - a) % 13 := by omega
  have hclt : (c + 13 - a) % 13 < 13 := Nat.mod_lt _ (by omega)
  exact orient_reg13_pos (by omega) (by omega) (by omega)

lemma witness_isConvex : IsConvexPolygon witness := by
  have hr_pos : 0 < 1 - regR := by linarith [regR_lt_one]
  have hr_lt : 1 - regR < regR := by linarith [regR_gt_half]
  set q : Pt := mkPt (-regR) 0
  have hq_eq : q = mkPt (regR * Real.cos Real.pi) (regR * Real.sin Real.pi) := by
    simp [q, Real.cos_pi, Real.sin_pi]
  have hp_convex : ∀ a c : Pt,
      orient a c pendantPt =
      ((1 - regR) / regR) * orient a c q + (1 - (1 - regR) / regR) * orient a c 0 := by
    intro a c
    have hR : regR ≠ 0 := regR_pos.ne'
    simp only [orient, pendantPt, q, mkPt_zero, mkPt_one, PiLp.zero_apply]
    field_simp [hR]; ring
  have hp_convex_mid : ∀ a c : Pt,
      orient a pendantPt c =
      ((1 - regR) / regR) * orient a q c + (1 - (1 - regR) / regR) * orient a 0 c := by
    intro a c
    have hR : regR ≠ 0 := regR_pos.ne'
    simp only [orient, pendantPt, q, mkPt_zero, mkPt_one, PiLp.zero_apply]
    field_simp [hR]; ring
  have hw1 : 0 < (1 - regR) / regR := div_pos hr_pos regR_pos
  have hw2 : 0 < 1 - (1 - regR) / regR := by
    rw [sub_pos, div_lt_one regR_pos]; exact hr_lt
  have hreg_edge_0 : ∀ m : ℕ, 0 < orient (reg13 m) (reg13 (m + 1)) 0 := by
    intro m
    simp only [orient, reg13, mkPt_zero, mkPt_one, PiLp.zero_apply]
    have hc := reg13_cross_succ m
    simp only [reg13, mkPt_zero, mkPt_one] at hc
    have hpos : 0 < regR ^ 2 * Real.sin (2 * Real.pi / 13) := by
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos] : 0 < 2 * Real.pi / 13)
        (by linarith [Real.pi_pos])
      have hR := regR_pos; positivity
    linarith
  have hreg_edge_p : ∀ m : ℕ, m < 13 → m ≠ 6 → 0 < orient (reg13 m) (reg13 (m + 1)) pendantPt := by
    intro m hm hne6
    rw [hp_convex]
    have h0 := hreg_edge_0 m
    have hq_pos : 0 < orient (reg13 m) (reg13 (m + 1)) q := by
      rw [hq_eq]
      by_cases hlt : m < 6
      · unfold reg13
        apply orient_circle_pos
        · push_cast; nlinarith only [Real.pi_pos]
        · have hm6 : ((m + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (Nat.succ_le_of_lt hlt)
          nlinarith only [Real.pi_pos, hm6]
        · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith only [Real.pi_pos, hm0]
      · have hgt : 7 ≤ m := by omega
        have heq_m : reg13 m = mkPt (regR * Real.cos (2 * Real.pi * (m : ℝ) / 13 - 2 * Real.pi))
            (regR * Real.sin (2 * Real.pi * (m : ℝ) / 13 - 2 * Real.pi)) := by
          unfold reg13; simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
        have heq_m1 : reg13 (m + 1) =
            mkPt (regR * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / 13 - 2 * Real.pi))
                 (regR * Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / 13 - 2 * Real.pi)) := by
          unfold reg13; simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
        rw [heq_m, heq_m1]
        apply orient_circle_pos
        · push_cast; nlinarith only [Real.pi_pos]
        · have hm13 : ((m + 1 : ℕ) : ℝ) ≤ 13 := by exact_mod_cast (show m + 1 ≤ 13 by omega)
          nlinarith only [Real.pi_pos, hm13]
        · have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hgt
          nlinarith only [Real.pi_pos, hm7]
    exact add_pos (mul_pos hw1 hq_pos) (mul_pos hw2 h0)
  have h6_p_m : ∀ m : ℕ, m < 13 → m ≠ 6 → 0 < orient (reg13 6) pendantPt (reg13 m) := by
    intro m hm hne6
    by_cases hlt : m < 6
    · rw [hp_convex_mid]
      have hq_pos : 0 < orient (reg13 6) q (reg13 m) := by
        rw [hq_eq]
        have hm_eq : reg13 m = mkPt (regR * Real.cos (2 * Real.pi * (m : ℝ) / 13 + 2 * Real.pi))
            (regR * Real.sin (2 * Real.pi * (m : ℝ) / 13 + 2 * Real.pi)) := by
          unfold reg13; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [hm_eq]; unfold reg13
        apply orient_circle_pos
        · nlinarith only [Real.pi_pos]
        · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith only [Real.pi_pos, hm0]
        · have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
          nlinarith only [Real.pi_pos, hm5]
      have h0_pos : 0 < orient (reg13 6) 0 (reg13 m) := by
        simp only [orient, reg13, mkPt_zero, mkPt_one, PiLp.zero_apply]
        have hsub := Real.sin_sub (2 * Real.pi * (6 : ℕ) / 13) (2 * Real.pi * (m : ℝ) / 13)
        have hpos : 0 < Real.sin (2 * Real.pi * (6 : ℕ) / 13 - 2 * Real.pi * (m : ℝ) / 13) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · have hm6 : (m : ℝ) < 6 := Nat.cast_lt.mpr hlt; nlinarith only [Real.pi_pos, hm6]
          · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith only [Real.pi_pos, hm0]
        have hR := regR_pos
        have : (0 - regR * Real.cos (2 * Real.pi * (6 : ℕ) / 13)) *
            (regR * Real.sin (2 * Real.pi * (m : ℝ) / 13) - regR * Real.sin (2 * Real.pi * (6 : ℕ) / 13)) -
            (0 - regR * Real.sin (2 * Real.pi * (6 : ℕ) / 13)) *
            (regR * Real.cos (2 * Real.pi * (m : ℝ) / 13) - regR * Real.cos (2 * Real.pi * (6 : ℕ) / 13)) =
            regR ^ 2 * Real.sin (2 * Real.pi * (6 : ℕ) / 13 - 2 * Real.pi * (m : ℝ) / 13) := by
          linear_combination -regR ^ 2 * hsub
        rw [this]; positivity
      exact add_pos (mul_pos hw1 hq_pos) (mul_pos hw2 h0_pos)
    · have hgt : 7 ≤ m := by omega
      have hmid_eq : (reg13 6) 0 = -regR * Real.cos (Real.pi / 13) ∧
          (reg13 7) 0 = -regR * Real.cos (Real.pi / 13) ∧
          (reg13 6) 1 = regR * Real.sin (Real.pi / 13) ∧
          (reg13 7) 1 = -regR * Real.sin (Real.pi / 13) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [reg13, mkPt_zero, mkPt_one]
        · have : 2 * Real.pi * (6 : ℕ) / 13 = Real.pi - Real.pi / 13 := by push_cast; ring
          rw [this, Real.cos_pi_sub]; ring
        · have : 2 * Real.pi * (7 : ℕ) / 13 = Real.pi / 13 + Real.pi := by push_cast; ring
          rw [this, Real.cos_add_pi]; ring
        · have : 2 * Real.pi * (6 : ℕ) / 13 = Real.pi - Real.pi / 13 := by push_cast; ring
          rw [this, Real.sin_pi_sub]
        · have : 2 * Real.pi * (7 : ℕ) / 13 = Real.pi / 13 + Real.pi := by push_cast; ring
          rw [this, Real.sin_add_pi]; ring
      have hs_pos : 0 < (1 - regR) - regR * Real.cos (Real.pi / 13) := by
        linarith [regR_cos_lt_sub]
      have hsplit : orient (reg13 6) pendantPt (reg13 m) =
          orient (reg13 6) (reg13 7) (reg13 m) / 2 +
          ((1 - regR) - regR * Real.cos (Real.pi / 13)) * ((reg13 6) 1 - (reg13 m) 1) := by
        simp only [orient, pendantPt, mkPt_zero, mkPt_one, hmid_eq.1, hmid_eq.2.1, hmid_eq.2.2.1,
          hmid_eq.2.2.2]
        ring
      rw [hsplit]
      have hnn : 0 ≤ orient (reg13 6) (reg13 7) (reg13 m) := by
        by_cases h7 : m = 7
        · subst h7; simp [orient]; linarith
        · exact (orient_reg13_pos (a := 6) (b := 7) (c := m) (by omega) (by omega) (by omega)).le
      have hy6 : 0 < (reg13 6) 1 := by
        rw [hmid_eq.2.2.1]
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos] : 0 < Real.pi / 13)
          (by linarith [Real.pi_pos])
        have hR := regR_pos; positivity
      have hym : (reg13 m) 1 < 0 := by
        simp only [reg13, mkPt_one]
        have hneg : Real.sin (2 * Real.pi * (m : ℝ) / 13) < 0 := by
          have : 2 * Real.pi * (m : ℝ) / 13 = (2 * Real.pi * (m : ℝ) / 13 - Real.pi) + Real.pi := by ring
          rw [this, Real.sin_add_pi, neg_lt_zero]
          apply Real.sin_pos_of_pos_of_lt_pi
          · have h7m : (7 : ℝ) ≤ m := by exact_mod_cast hgt
            nlinarith only [Real.pi_pos, h7m]
          · have hm12 : (m : ℝ) ≤ 12 := by exact_mod_cast (show m ≤ 12 by omega)
            nlinarith only [Real.pi_pos, hm12]
        exact mul_neg_of_pos_of_neg regR_pos hneg
      exact add_pos_of_nonneg_of_pos (by linarith only [hnn]) (mul_pos hs_pos (by linarith only [hy6, hym]))
  have hp_7_m : ∀ m : ℕ, m < 13 → m ≠ 7 → 0 < orient pendantPt (reg13 7) (reg13 m) := by
    intro m hm hne7
    set m' := (13 - m) % 13
    have hm'_lt : m' < 13 := Nat.mod_lt _ (by omega)
    have hm'_ne6 : m' ≠ 6 := by omega
    have hpos := h6_p_m m' hm'_lt hm'_ne6
    have href : ∀ k : ℕ, k < 13 → (reg13 ((13 - k) % 13)) 0 = (reg13 k) 0 ∧
        (reg13 ((13 - k) % 13)) 1 = -(reg13 k) 1 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [reg13]
      · have hm_eq : (13 - k) % 13 = 13 - k := Nat.mod_eq_of_lt (by omega)
        have harg : 2 * Real.pi * (((13 - k : ℕ) : ℝ)) / 13 =
            2 * Real.pi - 2 * Real.pi * (k : ℝ) / 13 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        simp only [reg13, mkPt_zero, mkPt_one, hm_eq, harg, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
        exact ⟨trivial, by ring⟩
    have h67 : (reg13 6) 0 = (reg13 7) 0 ∧ (reg13 6) 1 = -(reg13 7) 1 := by
      have := href 7 (by omega); simpa using this
    have hmref := href m hm
    have heq : orient (reg13 6) pendantPt (reg13 m') = orient pendantPt (reg13 7) (reg13 m) := by
      simp only [orient, pendantPt, mkPt_zero, mkPt_one, h67.1, h67.2]
      have hm0 : (reg13 m') 0 = (reg13 m) 0 := hmref.1
      have hm1 : (reg13 m') 1 = -(reg13 m) 1 := hmref.2
      rw [hm0, hm1]; ring
    linarith
  intro i k hki hki1
  have hmap_val : ∀ j : Fin 14,
      (j.val = 7 ∧ witness j = pendantPt) ∨
      (j.val ≠ 7 ∧ witness j = reg13 (if j.val ≤ 6 then j.val else j.val - 1)) := by
    intro j
    unfold witness
    by_cases h1 : j.val ≤ 6
    · right; exact ⟨by omega, by simp [h1]⟩
    · by_cases h2 : j.val = 7
      · left; exact ⟨h2, by simp [h2]⟩
      · right; exact ⟨h2, by simp [h1, h2]⟩
  rcases hmap_val i with ⟨hi7, hwi⟩ | ⟨hi7, hwi⟩
  · have hi1 : (i + 1).val = 8 := by omega
    have hwi1 : witness (i + 1) = reg13 7 := by unfold witness; simp [hi1]
    rcases hmap_val k with ⟨hk7, _⟩ | ⟨hk7, hwk⟩
    · exact absurd (Fin.ext (hk7.trans hi7.symm)) hki
    · rw [hwi, hwi1, hwk]
      set m := if k.val ≤ 6 then k.val else k.val - 1
      have hm_lt : m < 13 := by simp only [m]; split_ifs <;> omega
      have hm_ne7 : m ≠ 7 := by
        intro h; apply hki1; ext; simp only [m] at h; split_ifs at h <;> omega
      exact hp_7_m m hm_lt hm_ne7
  · by_cases hi6 : i.val = 6
    · have hi1 : (i + 1).val = 7 := by omega
      have hwi1 : witness (i + 1) = pendantPt := by unfold witness; simp [hi1]
      rcases hmap_val k with ⟨hk7, _⟩ | ⟨hk7, hwk⟩
      · exact absurd (Fin.ext (hk7.trans hi1.symm)) hki1
      · rw [hwi, hwi1, hwk]
        have hm_i : (if i.val ≤ 6 then i.val else i.val - 1) = 6 := by simp [hi6]
        rw [hm_i]
        set m := if k.val ≤ 6 then k.val else k.val - 1
        have hm_lt : m < 13 := by simp only [m]; split_ifs <;> omega
        have hm_ne6 : m ≠ 6 := by
          intro h; apply hki; ext; simp only [m] at h; split_ifs at h <;> omega
        exact h6_p_m m hm_lt hm_ne6
    · set a := if i.val ≤ 6 then i.val else i.val - 1
      have ha_lt : a < 13 := by simp only [a]; split_ifs <;> omega
      have ha_ne6 : a ≠ 6 := by simp only [a]; split_ifs <;> omega
      have hwi1 : witness (i + 1) = reg13 (a + 1) := by
        unfold witness
        by_cases hi13 : i.val = 13
        · have : (i + 1).val = 0 := by omega
          simp [this, a, hi13, show reg13 13 = reg13 0 by simpa using reg13_add_13 0]
        · have : (i + 1).val = i.val + 1 := by omega
          by_cases h5 : i.val ≤ 5
          · simp [this, a, show i.val + 1 ≤ 6 by omega, show i.val ≤ 6 by omega]
          · simp [this, a, show ¬(i.val + 1 ≤ 6) by omega, show ¬(i.val + 1 = 7) by omega,
              show ¬(i.val ≤ 6) by omega]; congr 1; omega
      rcases hmap_val k with ⟨hk7, hwk⟩ | ⟨hk7, hwk⟩
      · rw [hwi, hwi1, hwk]
        exact hreg_edge_p a ha_lt ha_ne6
      · rw [hwi, hwi1, hwk]
        set c := if k.val ≤ 6 then k.val else k.val - 1
        have hc_lt : c < 13 := by simp only [c]; split_ifs <;> omega
        have hc_nea : c ≠ a := by
          intro h; apply hki; ext; simp only [a, c] at h; split_ifs at h <;> omega
        have hc_nea1 : c ≠ (a + 1) % 13 := by
          intro h; apply hki1; ext; simp only [a, c] at h; split_ifs at h <;> omega
        have hreg_b : reg13 (a + 1) = reg13 ((a + 1) % 13) := by
          by_cases h12 : a = 12
          · rw [h12]; simpa using reg13_add_13 0
          · simp [Nat.mod_eq_of_lt (show a + 1 < 13 by omega)]
        rw [hreg_b]
        exact orient_reg13_pos_mod ha_lt (Nat.mod_lt _ (by omega)) hc_lt (by omega) (by omega)

lemma witness_admissible : Admissible witness :=
  ⟨witness_isConvex, witness_hasUnitDiameter⟩

lemma dist_reg13_eq_one_iff {m n : ℕ} (hm : m < 13) (hn : n < 13) :
    dist (reg13 m) (reg13 n) = 1 ↔ (m + 13 - n) % 13 = 6 ∨ (m + 13 - n) % 13 = 7 := by
  rw [dist_reg13]
  have hcos_pos : 0 < Real.cos (Real.pi / 26) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq : 2 * regR * |Real.sin (Real.pi * ((m : ℝ) - n) / 13)| = 1 ↔
      |Real.sin (Real.pi * ((m : ℝ) - n) / 13)| = Real.sin (6 * Real.pi / 13) := by
    have hs : Real.sin (6 * Real.pi / 13) = Real.cos (Real.pi / 26) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    rw [hs]; unfold regR
    constructor <;> intro h
    · field_simp [hcos_pos.ne'] at h; linarith
    · rw [h]; field_simp [hcos_pos.ne']
  rw [heq]
  set d := (m + 13 - n) % 13
  have hd_lt : d < 13 := Nat.mod_lt _ (by omega)
  have habs_eq : |Real.sin (Real.pi * ((m : ℝ) - n) / 13)| = Real.sin (Real.pi * (d : ℝ) / 13) := by
    have hnn : 0 ≤ Real.sin (Real.pi * (d : ℝ) / 13) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by have hd12 : (d : ℝ) ≤ 12 := by exact_mod_cast (show d ≤ 12 by omega)
            nlinarith [Real.pi_pos])
    rw [← abs_of_nonneg hnn]
    by_cases hnm : n ≤ m
    · have hd_val : d = m - n := by omega
      rw [hd_val, Nat.cast_sub hnm]
    · have hd_val : d = m + 13 - n := by omega
      have harg : Real.pi * ((m : ℝ) - n) / 13 = Real.pi * (d : ℝ) / 13 - Real.pi := by
        rw [hd_val, Nat.cast_sub (by omega)]; push_cast; ring
      rw [harg, Real.sin_sub_pi, abs_neg]
  rw [habs_eq]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hlt : Real.sin (Real.pi * (d : ℝ) / 13) < Real.sin (6 * Real.pi / 13) := by
      by_cases h6 : d ≤ 5
      · have hd5 : (d : ℝ) ≤ 5 := Nat.cast_le.mpr h6
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        apply Real.strictMonoOn_sin
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        nlinarith [Real.pi_pos]
      · have hge8 : 8 ≤ d := by omega
        have heq_s : Real.sin (Real.pi * (d : ℝ) / 13) =
            Real.sin (Real.pi * ((13 - d : ℕ) : ℝ) / 13) := by
          rw [← Real.sin_pi_sub]; congr 1
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [heq_s]
        have hd5 : ((13 - d : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show 13 - d ≤ 5 by omega)
        have hd0 : (0 : ℝ) ≤ (13 - d : ℕ) := Nat.cast_nonneg _
        apply Real.strictMonoOn_sin
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        nlinarith [Real.pi_pos]
    linarith
  · rintro (h6 | h7)
    · rw [h6]; congr 1; push_cast; ring
    · rw [h7]; rw [← Real.sin_pi_sub]; congr 1; push_cast; ring

lemma dist_pendant_reg13_eq_one_iff {m : ℕ} (hm : m < 13) :
    dist pendantPt (reg13 m) = 1 ↔ m = 0 := by
  constructor
  · intro h
    have hsq : dist pendantPt (reg13 m) ^ 2 = 1 := by rw [h]; norm_num
    rw [dist_pendant_reg13_sq] at hsq
    have hpos : 0 < 2 * regR * (1 - regR) := by nlinarith [regR_pos, regR_lt_one]
    have hcos : Real.cos (2 * Real.pi * (m : ℝ) / 13) = 1 := by nlinarith
    by_contra hm0
    have hm1 : 1 ≤ m := by omega
    have hlt : Real.cos (2 * Real.pi * (m : ℝ) / 13) < 1 := by
      by_cases h6 : m ≤ 6
      · have hm6 : (m : ℝ) ≤ 6 := Nat.cast_le.mpr h6
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi * (m : ℝ) / 13)
        rwa [Real.cos_zero] at this
      · have heq : Real.cos (2 * Real.pi * (m : ℝ) / 13) =
            Real.cos (2 * Real.pi * ((13 - m : ℕ) : ℝ) / 13) := by
          rw [show 2 * Real.pi * ((13 - m : ℕ) : ℝ) / 13 =
              2 * Real.pi - 2 * Real.pi * (m : ℝ) / 13 by rw [Nat.cast_sub (by omega)]; push_cast; ring]
          rw [Real.cos_two_pi_sub]
        rw [heq]
        have hm6 : ((13 - m : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show 13 - m ≤ 6 by omega)
        have hm0 : (0 : ℝ) < (13 - m : ℕ) := Nat.cast_pos.mpr (by omega)
        have := Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi * ((13 - m : ℕ) : ℝ) / 13)
        rwa [Real.cos_zero] at this
    linarith
  · rintro rfl
    have hsq : dist pendantPt (reg13 0) ^ 2 = 1 := by rw [dist_pendant_reg13_sq]; simp
    nlinarith [dist_nonneg (x := pendantPt) (y := reg13 0)]

def witnessIsoEquiv : Fin 14 ≃ Fin 14 where
  toFun a :=
    if a.val = 13 then ⟨7, by omega⟩
    else let m := (6 * a.val) % 13; if m ≤ 6 then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩
  invFun i :=
    if i.val = 7 then ⟨13, by omega⟩
    else let m := if i.val ≤ 6 then i.val else i.val - 1; ⟨(11 * m) % 13, by omega⟩
  left_inv a := by fin_cases a <;> decide
  right_inv i := by fin_cases i <;> decide

def CyclicOrder (i j k : Fin 14) : Prop :=
  i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ (j - i).val < (k - i).val

lemma fin14_sub_val (a b : Fin 14) : (a - b).val = (a.val + 14 - b.val) % 14 := by
  rw [Fin.val_sub]; have := b.isLt; omega

lemma mod14_sub_lt {a b c : ℕ} (ha : a < 14) (hb : b < 14) (hc : c < 14)
    (h : (c < a ∧ a < b) ∨ (a < b ∧ b < c) ∨ (b < c ∧ c < a)) :
    (a + 14 - c) % 14 < (b + 14 - c) % 14 := by omega

lemma mod14_sub_lt_iff {a b c : ℕ} (ha : a < 14) (hb : b < 14) (hc : c < 14)
    (_hab : a ≠ b) (_hbc : b ≠ c) (hca : c ≠ a) :
    (a + 14 - c) % 14 < (b + 14 - c) % 14 ↔
      (c < a ∧ a < b) ∨ (a < b ∧ b < c) ∨ (b < c ∧ c < a) := by omega

lemma cyclicOrder_rot {i j k : Fin 14} (h : CyclicOrder i j k) : CyclicOrder j k i := by
  rcases h with ⟨hij, hjk, hki, hlt⟩
  refine ⟨hjk, hki, hij, ?_⟩
  rw [fin14_sub_val] at hlt ⊢
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  have h1 : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have h2 : j.val ≠ k.val := fun e => hjk (Fin.ext e)
  have h3 : k.val ≠ i.val := fun e => hki (Fin.ext e)
  omega

lemma cyclicOrder_sub_const {u a b c : Fin 14} (h : CyclicOrder a b c) :
    CyclicOrder (a - u) (b - u) (c - u) := by
  rcases h with ⟨hab, hbc, hca, hlt⟩
  refine ⟨fun e => hab (sub_left_injective e), fun e => hbc (sub_left_injective e),
          fun e => hca (sub_left_injective e), ?_⟩
  simpa only [sub_sub_sub_cancel_right] using hlt

lemma cyclicOrder_of_val_lt {a b c : Fin 14} (h1 : a.val < b.val) (h2 : b.val < c.val) :
    CyclicOrder a b c := by
  refine ⟨fun e => (ne_of_lt h1) (congrArg Fin.val e),
          fun e => (ne_of_lt h2) (congrArg Fin.val e),
          fun e => (ne_of_gt (h1.trans h2)) (congrArg Fin.val e), ?_⟩
  rw [fin14_sub_val, fin14_sub_val]
  have hc := c.isLt
  have hba : (b.val + 14 - a.val) % 14 = b.val - a.val := by
    rw [show b.val + 14 - a.val = (b.val - a.val) + 14 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hca : (c.val + 14 - a.val) % 14 = c.val - a.val := by
    rw [show c.val + 14 - a.val = (c.val - a.val) + 14 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hba, hca]; omega

lemma cyclicOrder_of_sub_lt {u a b c : Fin 14}
    (h1 : (a - u).val < (b - u).val) (h2 : (b - u).val < (c - u).val) :
    CyclicOrder a b c := by
  have h := cyclicOrder_sub_const (u := -u) (cyclicOrder_of_val_lt h1 h2)
  simpa only [sub_neg_eq_add, sub_add_cancel] using h

lemma cyclicOrder_of_sub_lt_origin {u a b : Fin 14}
    (h0 : 0 < (a - u).val) (h1 : (a - u).val < (b - u).val) :
    CyclicOrder a b u := by
  refine ⟨fun e => (ne_of_lt h1) (congrArg (fun x => (x - u).val) e),
          fun e => by have : (b - u).val = 0 := by rw [e, sub_self]; rfl
                      exact absurd this (by omega),
          fun e => by have : (a - u).val = 0 := by rw [e, sub_self]; rfl
                      exact absurd this (by omega), ?_⟩
  have hsub := cyclicOrder_of_val_lt (a := u - u) (b := a - u) (c := b - u)
    (by simpa only [sub_self, Fin.val_zero] using h0) h1
  have hrot := cyclicOrder_rot hsub
  have hback := cyclicOrder_sub_const (u := -u) hrot
  simpa only [sub_neg_eq_add, sub_add_cancel] using hback.2.2.2

lemma cyclicOrder_dichotomy {i j k : Fin 14} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    CyclicOrder i j k ∨ CyclicOrder i k j := by
  have hne : (j - i).val ≠ (k - i).val := by
    intro heq
    apply hjk
    have : j - i = k - i := Fin.ext heq
    simpa using congrArg (· + i) this
  rcases lt_or_gt_of_ne hne with h | h
  · left; exact ⟨hij, hjk, hki, h⟩
  · right; exact ⟨hki.symm, hjk.symm, hij.symm, h⟩

lemma cyclicOrder_trans {i a b c : Fin 14} (h1 : CyclicOrder i a b) (h2 : CyclicOrder i b c) :
    CyclicOrder i a c := by
  refine ⟨h1.1, ?_, h2.2.2.1, lt_trans h1.2.2.2 h2.2.2.2⟩
  intro heq; subst heq
  exact lt_irrefl _ (lt_trans h1.2.2.2 h2.2.2.2)

lemma orient_cyclic (a b c : Pt) : orient a b c = orient b c a := by
  simp [orient]; ring

lemma orient_swap (a b c : Pt) : orient a c b = -orient a b c := by
  simp [orient]; ring

lemma orient_self_left (a b : Pt) : orient a a b = 0 := by simp [orient]
lemma orient_self_right (a b : Pt) : orient a b b = 0 := by simp [orient]; ring
lemma orient_self_outer (a b : Pt) : orient a b a = 0 := by simp [orient]

/-- In a strictly convex polygon, every CCW cyclic triple has strictly positive orientation. -/
lemma isConvex_to_cyclic {v : Fin 14 → Pt} (hv : IsConvexPolygon v)
    {i j k : Fin 14} (h : CyclicOrder i j k) : 0 < orient (v i) (v j) (v k) := by
  set d1 : ℕ := (j - i).val
  set d2 : ℕ := (k - i).val
  have hd1_pos : 0 < d1 := by
    by_contra h0
    have : j - i = 0 := Fin.ext (by omega)
    exact h.1 (by simpa using congrArg (· + i) this.symm)
  have hd12 : d1 < d2 := h.2.2.2
  have hd2_lt : d2 < 14 := (k - i).isLt
  have hj_eq : j = i + ⟨d1, by omega⟩ := by
    ext; simp only [d1, Fin.val_add, fin14_sub_val]; have := i.isLt; have := j.isLt; omega
  have hk_eq : k = i + ⟨d2, by omega⟩ := by
    ext; simp only [d2, Fin.val_add, fin14_sub_val]; have := i.isLt; have := k.isLt; omega
  by_cases h1 : d1 = 1
  · have hj1 : j = i + 1 := by
      have : j - i = 1 := Fin.ext h1
      simpa [add_comm] using congrArg (· + i) this
    rw [hj1]
    exact hv i k h.2.2.1 (by rw [← hj1]; exact h.2.1.symm)
  · -- Basis `(e, e^⊥)` with `e = v (i + 1) - v i`
    let e : Pt := v (i + 1) - v i
    have he_ne : e ≠ 0 := by
      intro he0
      have hi2 : (i + 2 : Fin 14) ≠ i := by
        intro h; have : (2 : Fin 14) = 0 := by
          have := congrArg (· - i) h; rwa [add_sub_cancel_left, sub_self] at this
        exact absurd this (by decide)
      have hi21 : (i + 2 : Fin 14) ≠ i + 1 := by
        intro h; have : (2 : Fin 14) = 1 := by
          have := congrArg (· - i) h; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
        exact absurd this (by decide)
      have hpos := hv i (i + 2) hi2 hi21
      have hveq : v (i + 1) = v i := sub_eq_zero.mp he0
      rw [hveq, orient_self_left] at hpos
      linarith
    have he_sq : 0 < e 0 ^ 2 + e 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : e 0 = 0 := by nlinarith
      have h1' : e 1 = 0 := by nlinarith
      exact he_ne (by ext c; fin_cases c <;> [exact h0; exact h1'])
    let idx : ℕ → Fin 14 := fun r => i + ⟨r % 14, Nat.mod_lt _ (by omega)⟩
    let x : ℕ → ℝ := fun r =>
      (v (idx r) 0 - v i 0) * e 0 + (v (idx r) 1 - v i 1) * e 1
    let y : ℕ → ℝ := fun r => orient (v i) (v (i + 1)) (v (idx r))
    have hy_pos : ∀ r : ℕ, 2 ≤ r → r ≤ 13 → 0 < y r := by
      intro r hr1 hr2
      apply hv i (idx r)
      · intro heq
        have : (⟨r % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = 0 := by
          simpa [idx] using congrArg (· - i) heq
        have : r % 14 = 0 := congrArg Fin.val this; omega
      · intro heq
        have : (⟨r % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = 1 := by
          simpa [idx] using congrArg (· - i) heq
        have : r % 14 = 1 := congrArg Fin.val this; omega
    have hdet : ∀ r s : ℕ,
        (e 0 ^ 2 + e 1 ^ 2) * orient (v i) (v (idx r)) (v (idx s)) =
        x r * y s - y r * x s := by
      intro r s
      dsimp only [x, y, orient, e]
      simp only [PiLp.sub_apply]
      ring
    have hstep : ∀ r : ℕ, 2 ≤ r → r < 13 → x (r + 1) / y (r + 1) < x r / y r := by
      intro r hr1 hr2
      have hyr := hy_pos r hr1 (by omega)
      have hyr1 := hy_pos (r + 1) (by omega) (by omega)
      have hidx_eq : idx (r + 1) = idx r + 1 := by
        ext; dsimp only [idx]; simp [Fin.val_add]; omega
      have hne1 : i ≠ idx r := by
        intro heq
        have : (⟨r % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = 0 := by
          simpa [idx] using congrArg (· - i) heq.symm
        have : r % 14 = 0 := congrArg Fin.val this; omega
      have hne2 : i ≠ idx r + 1 := by
        rw [← hidx_eq]; intro heq
        have : (⟨(r + 1) % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = 0 := by
          simpa [idx] using congrArg (· - i) heq.symm
        have : (r + 1) % 14 = 0 := congrArg Fin.val this; omega
      have hor : 0 < orient (v i) (v (idx r)) (v (idx (r + 1))) := by
        rw [orient_cyclic, hidx_eq]
        exact hv (idx r) i hne1 hne2
      have hpos : 0 < x r * y (r + 1) - y r * x (r + 1) := by
        rw [← hdet r (r + 1)]; exact mul_pos he_sq hor
      rw [div_lt_div_iff₀ hyr1 hyr]
      linarith
    have hdec : ∀ a b : ℕ, 2 ≤ a → a < b → b ≤ 13 → x b / y b < x a / y a := by
      intro a b ha hab hb
      induction b with
      | zero => omega
      | succ m ih =>
        by_cases hEq : a = m
        · subst hEq; exact hstep a ha (by omega)
        · exact (hstep m (by omega) (by omega)).trans (ih (by omega) (by omega))
    have hq := hdec d1 d2 (by omega) hd12 (by omega)
    have hy1 := hy_pos d1 (by omega) (by omega)
    have hy2 := hy_pos d2 (by omega) (by omega)
    rw [div_lt_div_iff₀ hy2 hy1] at hq
    have hprod : 0 < (e 0 ^ 2 + e 1 ^ 2) * orient (v i) (v (idx d1)) (v (idx d2)) := by
      rw [hdet d1 d2]; linarith
    have hor_mod : 0 < orient (v i) (v (idx d1)) (v (idx d2)) :=
      pos_of_mul_pos_right hprod he_sq.le
    have hmod1 : idx d1 = j := by
      rw [hj_eq]; dsimp only [idx]; congr 1; ext; simp [Nat.mod_eq_of_lt (show d1 < 14 by omega)]
    have hmod2 : idx d2 = k := by
      rw [hk_eq]; dsimp only [idx]; congr 1; ext; simp [Nat.mod_eq_of_lt (show d2 < 14 by omega)]
    rwa [hmod1, hmod2] at hor_mod

/-- Closed convex condition (compact closure of `IsConvexPolygon`, ruling out winding number ≥ 2). -/
def ClosedConvex (v : Fin 14 → Pt) : Prop :=
  ∀ i j k : Fin 14, CyclicOrder i j k → 0 ≤ orient (v i) (v j) (v k)

/-- Closed admissible unit-diameter 14-gons. -/
def ClosedAdmissible (v : Fin 14 → Pt) : Prop :=
  ClosedConvex v ∧ HasUnitDiameter v

/-- The number of edges in `diameterGraph v`. -/
noncomputable def edgeCount (v : Fin 14 → Pt) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 < p.2 ∧ dist (v p.1) (v p.2) = 1)).card

lemma edgeCount_le_196 (v : Fin 14 → Pt) : edgeCount v ≤ 196 := by
  unfold edgeCount
  calc _ ≤ (Finset.univ : Finset (Fin 14 × Fin 14)).card := Finset.card_filter_le _ _
    _ = 196 := by simp [Fintype.card_prod]

lemma edgeCount_lt_of_subset {v w : Fin 14 → Pt}
    (hsub : ∀ a b : Fin 14, a < b → dist (v a) (v b) = 1 → dist (w a) (w b) = 1)
    {a0 b0 : Fin 14} (hab0 : a0 < b0) (hv0 : dist (v a0) (v b0) ≠ 1) (hw0 : dist (w a0) (w b0) = 1) :
    edgeCount v < edgeCount w := by
  classical
  unfold edgeCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(a0, b0), ?_, ?_⟩
    · simp [hab0, hw0]
    · simp [hv0]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hsub p.1 p.2 hp.1 hp.2⟩

lemma admissible_to_closed {v : Fin 14 → Pt} (hv : Admissible v) : ClosedAdmissible v :=
  ⟨fun _ _ _ h => (isConvex_to_cyclic hv.1 h).le, hv.2⟩

lemma area_continuous : Continuous area := by
  unfold area
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  have hcoord : ∀ (j : Fin 14) (c : Fin 2), Continuous (fun v : Fin 14 → Pt => (v j) c) :=
    fun j c => (EuclideanSpace.proj c).continuous.comp (continuous_apply j)
  exact ((hcoord i 0).mul (hcoord (i + 1) 1)).sub ((hcoord (i + 1) 0).mul (hcoord i 1))

lemma orient_triple_continuous (i j k : Fin 14) :
    Continuous (fun v : Fin 14 → Pt => orient (v i) (v j) (v k)) := by
  unfold orient
  have hcoord : ∀ (m : Fin 14) (c : Fin 2), Continuous (fun v : Fin 14 → Pt => (v m) c) :=
    fun m c => (EuclideanSpace.proj c).continuous.comp (continuous_apply m)
  exact (((hcoord j 0).sub (hcoord i 0)).mul ((hcoord k 1).sub (hcoord i 1))).sub
    (((hcoord j 1).sub (hcoord i 1)).mul ((hcoord k 0).sub (hcoord i 0)))

lemma exists_closed_maximizer :
    ∃ v : Fin 14 → Pt, ClosedAdmissible v ∧ (∀ w, ClosedAdmissible w → area w ≤ area v) ∧
      (∀ w, ClosedAdmissible w → area v ≤ area w → edgeCount w ≤ edgeCount v) := by
  let K : Set (Fin 14 → Pt) := { v | v 0 = 0 ∧ ClosedAdmissible v }
  have hK_ne : K.Nonempty := by
    refine ⟨fun i => witness i - witness 0, by simp, ?_, ?_⟩
    · intro i j k hcyc
      have heq : orient (witness i - witness 0) (witness j - witness 0)
          (witness k - witness 0) = orient (witness i) (witness j) (witness k) := by
        simpa [sub_eq_add_neg] using
          orient_translate (witness i) (witness j) (witness k) (-witness 0)
      rw [heq]
      exact (admissible_to_closed witness_admissible).1 i j k hcyc
    · constructor
      · intro i j; rw [dist_sub_right]; exact witness_hasUnitDiameter.1 i j
      · rcases witness_hasUnitDiameter.2 with ⟨i, j, hij⟩
        exact ⟨i, j, by rw [dist_sub_right]; exact hij⟩
  have hK_closed : IsClosed K := by
    have h0 : IsClosed { v : Fin 14 → Pt | v 0 = 0 } :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed { v : Fin 14 → Pt | ClosedConvex v } := by
      unfold ClosedConvex
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_iInter fun _ => isClosed_le continuous_const (orient_triple_continuous i j k)
    have h2 : IsClosed { v : Fin 14 → Pt | ∀ i j : Fin 14, dist (v i) (v j) ≤ 1 } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const
    have h3 : IsClosed { v : Fin 14 → Pt | ∃ i j : Fin 14, dist (v i) (v j) = 1 } := by
      simp_rw [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        isClosed_eq ((continuous_apply i).dist (continuous_apply j)) continuous_const
    exact h0.inter (h1.inter (h2.inter h3))
  have hK_sub : K ⊆ Set.pi Set.univ (fun _ : Fin 14 => Metric.closedBall (0 : Pt) 1) := by
    intro v hv i _
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [← dist_zero_right, ← hv.1]
    exact hv.2.2.1 i 0
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Pt) 1).of_isClosed_subset hK_closed hK_sub
  obtain ⟨v0, hv0_mem, hv0_max⟩ := hK_compact.exists_isMaxOn hK_ne area_continuous.continuousOn
  have hv0_glob : ∀ w, ClosedAdmissible w → area w ≤ area v0 := by
    intro w hw
    have hwt : (fun i => w i - w 0) ∈ K := by
      refine ⟨by simp, fun i j k hcyc => ?_, ?_⟩
      · have heq : orient (w i - w 0) (w j - w 0) (w k - w 0) =
            orient (w i) (w j) (w k) := by
          simpa [sub_eq_add_neg] using orient_translate (w i) (w j) (w k) (-w 0)
        rw [heq]; exact hw.1 i j k hcyc
      · constructor
        · intro i j; rw [dist_sub_right]; exact hw.2.1 i j
        · rcases hw.2.2 with ⟨i, j, hij⟩; exact ⟨i, j, by rw [dist_sub_right]; exact hij⟩
    have harea_eq : area (fun i => w i - w 0) = area w := by
      simpa [sub_eq_add_neg] using area_translate w (-w 0)
    have hle : area (fun i => w i - w 0) ≤ area v0 := hv0_max hwt
    linarith
  let S : Set ℕ := { m | ∃ v : Fin 14 → Pt, ClosedAdmissible v ∧ area v = area v0 ∧ edgeCount v = m }
  have hS_ne : S.Nonempty := ⟨edgeCount v0, v0, hv0_mem.2, rfl, rfl⟩
  have hS_bdd : ∀ m ∈ S, m ≤ 196 := by
    rintro m ⟨v, _, _, rfl⟩
    exact edgeCount_le_196 v
  classical
  let M : ℕ := Nat.findGreatest (· ∈ S) 196
  have hM_mem : M ∈ S := by
    obtain ⟨m0, hm0⟩ := hS_ne
    exact Nat.findGreatest_spec (m := m0) (hS_bdd m0 hm0) hm0
  obtain ⟨v, hv_ca, hv_area, hv_ec⟩ := hM_mem
  refine ⟨v, hv_ca, fun w hw => by linarith [hv0_glob w hw], fun w hw hle => ?_⟩
  have hweq : area w = area v0 := le_antisymm (hv0_glob w hw) (by linarith)
  have hw_mem : edgeCount w ∈ S := ⟨w, hw, hweq, rfl⟩
  rw [hv_ec]
  exact Nat.le_findGreatest (hS_bdd _ hw_mem) hw_mem

/-- If all vertices lie on a single line `p q` (`p ≠ q`), the shoelace area is `0`. -/
lemma area_zero_of_collinear {v : Fin 14 → Pt} {p q : Pt} (hpq : p ≠ q)
    (hcol : ∀ m : Fin 14, orient p q (v m) = 0) : area v = 0 := by
  have htr : area v = area (fun m => v m - p) := by
    simpa [sub_eq_add_neg] using (area_translate v (-p)).symm
  rw [htr]; unfold area
  have hd_ne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hpq; ext c; fin_cases c
    · change p 0 = q 0; linarith [h.1]
    · change p 1 = q 1; linarith [h.2]
  have hterm : ∀ i : Fin 14,
      (v i - p) 0 * (v (i + 1) - p) 1 - (v (i + 1) - p) 0 * (v i - p) 1 = 0 := by
    intro i
    have h1 := hcol i; have h2 := hcol (i + 1)
    simp only [orient] at h1 h2
    simp only [PiLp.sub_apply]
    rcases hd_ne with hx | hy
    · have hmul : (q 0 - p 0) * ((v i 0 - p 0) * (v (i + 1) 1 - p 1) -
          (v (i + 1) 0 - p 0) * (v i 1 - p 1)) = 0 := by
        linear_combination (v i 0 - p 0) * h2 - (v (i + 1) 0 - p 0) * h1
      exact (mul_eq_zero.mp hmul).resolve_left hx
    · have hmul : (q 1 - p 1) * ((v i 0 - p 0) * (v (i + 1) 1 - p 1) -
          (v (i + 1) 0 - p 0) * (v i 1 - p 1)) = 0 := by
        linear_combination (v i 1 - p 1) * h2 - (v (i + 1) 1 - p 1) * h1
      exact (mul_eq_zero.mp hmul).resolve_left hy
  simp_rw [hterm]
  simp

/-- If `orient p q x = 0` and `orient p q y = 0` with `p ≠ q`, then `orient x y z` is a scalar
multiple of `orient p q z` uniformly for all `z`. -/
lemma orient_collinear_scale {p q x y : Pt} (hpq : p ≠ q)
    (hx : orient p q x = 0) (hy : orient p q y = 0) :
    ∃ t : ℝ, (y - x = t • (q - p)) ∧ ∀ z : Pt, orient x y z = t * orient p q z := by
  have hd_ne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hpq; ext c; fin_cases c
    · change p 0 = q 0; linarith [h.1]
    · change p 1 = q 1; linarith [h.2]
  have hof_vec : ∀ t : ℝ, y - x = t • (q - p) → ∀ z : Pt, orient x y z = t * orient p q z := by
    intro t ht z
    have h0 : y 0 - x 0 = t * (q 0 - p 0) := by
      have := congrArg (fun u : Pt => u 0) ht; simpa using this
    have h1 : y 1 - x 1 = t * (q 1 - p 1) := by
      have := congrArg (fun u : Pt => u 1) ht; simpa using this
    simp only [orient] at hx ⊢
    rw [h0, h1]
    linear_combination -t * hx
  simp only [orient] at hx hy
  rcases hd_ne with h0 | h1
  · refine ⟨(y 0 - x 0) / (q 0 - p 0), ?_, ?_⟩
    · ext c; fin_cases c
      · change y 0 - x 0 = _; simp; field_simp [h0]
      · change y 1 - x 1 = _; simp; field_simp [h0]; linear_combination hy - hx
    · apply hof_vec
      ext c; fin_cases c
      · change y 0 - x 0 = _; simp; field_simp [h0]
      · change y 1 - x 1 = _; simp; field_simp [h0]; linear_combination hy - hx
  · refine ⟨(y 1 - x 1) / (q 1 - p 1), ?_, ?_⟩
    · ext c; fin_cases c
      · change y 0 - x 0 = _; simp; field_simp [h1]; linear_combination hx - hy
      · change y 1 - x 1 = _; simp; field_simp [h1]
    · apply hof_vec
      ext c; fin_cases c
      · change y 0 - x 0 = _; simp; field_simp [h1]; linear_combination hx - hy
      · change y 1 - x 1 = _; simp; field_simp [h1]

/-- In a closed convex polygon with positive area, if `v a = v b` (`a ≠ b`), then all vertices on
one of the two open arcs between `a` and `b` must equal `v a`. -/
lemma closed_no_split_equal {v : Fin 14 → Pt} (hcc : ClosedConvex v) (hpos : 0 < area v)
    {a b : Fin 14} (hab : a ≠ b) (heq : v a = v b) :
    (∀ x, CyclicOrder a x b → v x = v a) ∨ (∀ y, CyclicOrder b y a → v y = v a) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨x, hx_cyc, hx_ne⟩, ⟨y, hy_cyc, hy_ne⟩⟩
  have hxy_zero : ∀ x', CyclicOrder a x' b → orient (v a) (v x') (v y) = 0 := by
    intro x' hx'
    have h1 : 0 ≤ orient (v a) (v x') (v y) := by
      have hcy : CyclicOrder a x' y := cyclicOrder_trans hx' (cyclicOrder_rot (cyclicOrder_rot hy_cyc))
      exact hcc a x' y hcy
    have h2 : 0 ≤ orient (v b) (v y) (v x') := by
      have hcy : CyclicOrder b y x' := cyclicOrder_trans hy_cyc (cyclicOrder_rot (cyclicOrder_rot hx'))
      exact hcc b y x' hcy
    rw [← heq, orient_swap] at h2
    linarith
  have hyx_zero : ∀ y', CyclicOrder b y' a → orient (v a) (v x) (v y') = 0 := by
    intro y' hy'
    have h1 : 0 ≤ orient (v a) (v x) (v y') :=
      hcc a x y' (cyclicOrder_trans hx_cyc (cyclicOrder_rot (cyclicOrder_rot hy')))
    have h2 : 0 ≤ orient (v b) (v y') (v x) :=
      hcc b y' x (cyclicOrder_trans hy' (cyclicOrder_rot (cyclicOrder_rot hx_cyc)))
    rw [← heq, orient_swap] at h2
    linarith
  have hcol_all : ∀ m : Fin 14, orient (v a) (v y) (v m) = 0 := by
    intro m
    by_cases hma : m = a
    · subst hma; exact orient_self_outer _ _
    · by_cases hmb : m = b
      · subst hmb; rw [← heq]; exact orient_self_outer _ _
      · rcases cyclicOrder_dichotomy (Ne.symm hma) hmb hab.symm with h1 | h2
        · -- `CyclicOrder a m b`
          have := hxy_zero m h1
          rwa [orient_swap, neg_eq_zero] at this
        · -- `CyclicOrder a b m`, i.e. `CyclicOrder b m a`
          have hbm : CyclicOrder b m a := cyclicOrder_rot h2
          have hm0 := hyx_zero m hbm
          have hxy0 : orient (v a) (v x) (v y) = 0 := hxy_zero x hx_cyc
          obtain ⟨t, _, hsc⟩ := orient_collinear_scale hx_ne.symm (orient_self_outer _ _) hxy0
          rw [hsc (v m), hm0, mul_zero]
  linarith [area_zero_of_collinear hy_ne.symm hcol_all]

/-- In a closed convex polygon with positive area, the set of vertices on a supporting line `p q`
is a contiguous cyclic arc (and cannot contain all 14 vertices). -/
lemma closed_supporting_arc {v : Fin 14 → Pt} (hcc : ClosedConvex v) (hpos : 0 < area v)
    {p q : Pt} (hpq : p ≠ q) (hsup : ∀ m : Fin 14, 0 ≤ orient p q (v m))
    {i0 : Fin 14} (hi0 : orient p q (v i0) = 0) :
    ∃ (a : Fin 14) (s : ℕ) (hs : s < 13),
      (∀ (r : ℕ) (hr : r ≤ s), orient p q (v (a + ⟨r, by omega⟩)) = 0) ∧
      (∀ (r : ℕ) (_hsr : s < r) (hr14 : r < 14), 0 < orient p q (v (a + ⟨r, hr14⟩))) := by
  -- First, not all vertices lie on the line
  have hex_pos : ∃ m : Fin 14, 0 < orient p q (v m) := by
    by_contra hall; push Not at hall
    have h0 : ∀ m, orient p q (v m) = 0 := fun m => le_antisymm (hall m) (hsup m)
    linarith [area_zero_of_collinear hpq h0]
  -- Key contiguity property: if a, b are on the line and c, d are strictly off, cannot alternate a, c, b, d
  have hno_alt : ∀ a c b d : Fin 14,
      CyclicOrder a c b → CyclicOrder b d a →
      orient p q (v a) = 0 → orient p q (v b) = 0 →
      0 < orient p q (v c) → 0 < orient p q (v d) → False := by
    intro a c b d hacb hbda ha0 hb0 hcpos hdpos
    obtain ⟨t, htvec, htsc⟩ := orient_collinear_scale hpq ha0 hb0
    have hd_nn : 0 ≤ orient (v a) (v b) (v d) :=
      hcc a b d (cyclicOrder_rot (cyclicOrder_rot hbda))
    rw [htsc (v d)] at hd_nn
    have ht_nn : 0 ≤ t := nonneg_of_mul_nonneg_left hd_nn hdpos
    have hc_nn : 0 ≤ orient (v b) (v a) (v c) :=
      hcc b a c (cyclicOrder_rot (cyclicOrder_rot hacb))
    rw [orient_swap, orient_cyclic, orient_cyclic, htsc (v c)] at hc_nn
    have ht_np : t ≤ 0 := by nlinarith
    have ht0 : t = 0 := le_antisymm ht_np ht_nn
    have hvab : v a = v b := by
      have : v b - v a = 0 := by rw [htvec, ht0, zero_smul]
      exact (sub_eq_zero.mp this).symm
    rcases closed_no_split_equal hcc hpos hacb.2.2.1.symm hvab with h1 | h2
    · have : v c = v a := h1 c hacb
      rw [this, ha0] at hcpos; linarith
    · have : v d = v a := h2 d hbda
      rw [this, ha0] at hdpos; linarith
  -- Find a transition `a - 1 ∉ L, a ∈ L`
  have hex_start : ∃ a : Fin 14, orient p q (v a) = 0 ∧ 0 < orient p q (v (a - 1)) := by
    obtain ⟨m, hm⟩ := hex_pos
    -- Walk backwards from i0 at most 14 steps until hitting positive
    by_contra hno; push Not at hno
    have hall0 : ∀ r : ℕ, orient p q (v (i0 - ⟨r % 14, Nat.mod_lt _ (by omega)⟩)) = 0 := by
      intro r
      induction r with
      | zero => simpa using hi0
      | succ n ih =>
        have hstep : i0 - (⟨(n + 1) % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) =
            (i0 - (⟨n % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14)) - 1 := by
          ext; simp [fin14_sub_val]; omega
        rw [hstep]
        have hle := hno (i0 - ⟨n % 14, Nat.mod_lt _ (by omega)⟩) ih
        exact le_antisymm hle (hsup _)
    have hm0 := hall0 (i0 - m).val
    have hidx : i0 - (⟨(i0 - m).val % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = m := by
      ext; simp [fin14_sub_val]; have := i0.isLt; have := m.isLt; omega
    rw [hidx] at hm0; linarith
  obtain ⟨a, ha0, ham1⟩ := hex_start
  -- Let s be the largest r < 13 with orient p q (v (a + r)) = 0
  classical
  let s : ℕ := Nat.findGreatest (fun r => r < 14 ∧ orient p q (v (a + (⟨r % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14))) = 0) 13
  have hs_le : s ≤ 13 := Nat.findGreatest_le 13
  have hs_spec : s < 14 ∧ orient p q (v (a + (⟨s % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14))) = 0 :=
    Nat.findGreatest_spec
      (P := fun r => r < 14 ∧ orient p q (v (a + (⟨r % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14))) = 0)
      (m := 0) (by omega) ⟨by omega, by simpa using ha0⟩
  have hs_lt13 : s < 13 := by
    by_contra hge
    have hs13 : s = 13 := by omega
    have h13eq : a + (⟨13 % 14, by omega⟩ : Fin 14) = a - 1 := by
      ext; simp [Fin.val_add, fin14_sub_val]
    have h0 := hs_spec.2
    rw [hs13, h13eq] at h0; linarith
  refine ⟨a, s, hs_lt13, ?_, ?_⟩
  · intro r hrs
    by_contra hne
    have hrpos : 0 < orient p q (v (a + ⟨r, by omega⟩)) := lt_of_le_of_ne (hsup _) (Ne.symm hne)
    by_cases hr0 : r = 0
    · subst hr0; simp at hrpos; linarith
    · by_cases hrs_eq : r = s
      · subst hrs_eq
        have h0 := hs_spec.2
        have hm : (⟨s % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = ⟨s, by omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt (show s < 14 by omega)]
        rw [hm] at h0; linarith
      · -- Cyclic order: a, a + r, a + s, a - 1
        have hcy1 : CyclicOrder a (a + ⟨r, by omega⟩) (a + ⟨s, by omega⟩) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; have : (⟨r, by omega⟩ : Fin 14) = 0 := by simpa using congrArg (· - a) h.symm
            have : r = 0 := congrArg Fin.val this; omega
          · intro h; have : (⟨r, by omega⟩ : Fin 14) = ⟨s, by omega⟩ := by
              have := congrArg (· - a) h; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
            have : r = s := congrArg Fin.val this; omega
          · intro h; have : (⟨s, by omega⟩ : Fin 14) = 0 := by simpa using congrArg (· - a) h
            have : s = 0 := congrArg Fin.val this; omega
          · simp [add_sub_cancel_left]; omega
        have hcy2 : CyclicOrder (a + ⟨s, by omega⟩) (a - 1) a := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; have : (⟨s, by omega⟩ : Fin 14) = -1 := by
              have := congrArg (· - a) h; simpa [sub_eq_add_neg] using this
            have : s = 13 := congrArg Fin.val this; omega
          · intro h; have : (-1 : Fin 14) = 0 := by
              have := congrArg (· - a) h; simpa [sub_eq_add_neg] using this
            exact absurd this (by decide)
          · intro h; have : (⟨s, by omega⟩ : Fin 14) = 0 := by have := congrArg (· - a) h.symm; simp at this; exact Fin.ext this
            have : s = 0 := congrArg Fin.val this; omega
          · have h1 : (a - 1) - (a + ⟨s, by omega⟩) = ⟨13 - s, by omega⟩ := by
              rw [show (a - 1) - (a + ⟨s, by omega⟩) = (-1 : Fin 14) - ⟨s, by omega⟩ by abel]
              ext; rw [fin14_sub_val]; change (13 + 14 - s) % 14 = 13 - s; omega
            have h2 : a - (a + ⟨s, by omega⟩) = ⟨14 - s, by omega⟩ := by
              rw [show a - (a + ⟨s, by omega⟩) = (0 : Fin 14) - ⟨s, by omega⟩ by abel]
              ext; rw [fin14_sub_val]; change (0 + 14 - s) % 14 = 14 - s; omega
            rw [h1, h2]; simp; omega
        have hs0 : orient p q (v (a + ⟨s, by omega⟩)) = 0 := by
          have hm : (⟨s % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = ⟨s, by omega⟩ := by
            ext; simp [Nat.mod_eq_of_lt (show s < 14 by omega)]
          rw [← hm]; exact hs_spec.2
        exact hno_alt a (a + ⟨r, by omega⟩) (a + ⟨s, by omega⟩) (a - 1) hcy1 hcy2 ha0 hs0 hrpos ham1
  · intro r hsr hr14
    apply lt_of_le_of_ne (hsup _)
    intro heq
    have hmem : r < 14 ∧ orient p q (v (a + ⟨r % 14, Nat.mod_lt _ (by omega)⟩)) = 0 := by
      refine ⟨hr14, ?_⟩
      have hm : (⟨r % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = ⟨r, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt hr14]
      rw [hm]; exact heq.symm
    have hle : r ≤ s := Nat.le_findGreatest (by omega) hmem
    omega

/-- Segment parametrization and outer diameter pair for `parabola_bump`. -/
lemma parabola_seg_and_diam {v : Fin 14 → Pt} (hca : ClosedAdmissible v)
    (a : Fin 14) (s : ℕ) (hs2 : 2 ≤ s) (hs13 : s < 13)
    (hne : v a ≠ v (a + ⟨s, by omega⟩))
    (hzero : ∀ (r : ℕ) (hr : r ≤ s), orient (v a) (v (a + ⟨s, by omega⟩)) (v (a + ⟨r, by omega⟩)) = 0)
    (hstrict : ∀ (r : ℕ) (_hsr : s < r) (hr14 : r < 14),
      0 < orient (v a) (v (a + ⟨s, by omega⟩)) (v (a + ⟨r, hr14⟩))) :
    (∀ (r : ℕ) (hr : r ≤ s), ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      v (a + ⟨r, by omega⟩) = v a + t • (v (a + ⟨s, by omega⟩) - v a)) ∧
    (∃ x y : Fin 14,
      ((x - a).val = 0 ∨ s ≤ (x - a).val) ∧ ((y - a).val = 0 ∨ s ≤ (y - a).val) ∧
      dist (v x) (v y) = 1) := by
  let a_s : Fin 14 := a + ⟨s, by omega⟩
  let p0 : Pt := v a
  let ps : Pt := v a_s
  let d : Pt := ps - p0
  have hd_sq : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : d 0 = 0 := by nlinarith only [hle]
    have h1 : d 1 = 0 := by nlinarith only [hle]
    apply hne; ext c; fin_cases c
    · change p0 0 = ps 0; have : ps 0 - p0 0 = 0 := h0; linarith
    · change p0 1 = ps 1; have : ps 1 - p0 1 = 0 := h1; linarith
  have hseg_t : ∀ (r : ℕ) (hr : r ≤ s), ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ v (a + ⟨r, by omega⟩) = p0 + t • d := by
    intro r hr
    obtain ⟨t, htvec, htsc⟩ := orient_collinear_scale hne (orient_self_outer p0 ps) (hzero r hr)
    refine ⟨t, ?_, ?_, by rw [← htvec]; exact (add_sub_cancel _ _).symm⟩
    · by_cases hr0 : r = 0
      · subst hr0
        have : t • d = 0 := by rw [← htvec]; simp [p0]
        have : t = 0 := by
          rcases smul_eq_zero.mp this with h | h
          · exact h
          · exact absurd (sub_eq_zero.mp h).symm hne
        linarith
      · have h13_pos := hstrict 13 (by omega) (by omega)
        have hcy : CyclicOrder a (a + ⟨r, by omega⟩) (a + ⟨13, by omega⟩) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; have : (⟨r, by omega⟩ : Fin 14) = 0 := by simpa using congrArg (· - a) h.symm
            have : r = 0 := congrArg Fin.val this; omega
          · intro h; have : (⟨r, by omega⟩ : Fin 14) = ⟨13, by omega⟩ := by
              have := congrArg (· - a) h; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
            have : r = 13 := congrArg Fin.val this; omega
          · intro h; have : (⟨13, by omega⟩ : Fin 14) = 0 := by simpa using congrArg (· - a) h
            have : (13 : ℕ) = 0 := congrArg Fin.val this; omega
          · simp [add_sub_cancel_left]; omega
        have hnn := hca.1 _ _ _ hcy
        rw [htsc (v (a + ⟨13, by omega⟩))] at hnn
        exact nonneg_of_mul_nonneg_left hnn h13_pos
    · by_cases hrs : r = s
      · subst hrs
        have : t • d = d := by rw [← htvec]
        have : (t - 1) • d = 0 := by rw [sub_smul, one_smul, this, sub_self]
        have : t - 1 = 0 := (smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne.symm)
        linarith
      · have h13_pos := hstrict 13 (by omega) (by omega)
        have hcy : CyclicOrder (a + ⟨r, by omega⟩) (a + ⟨s, by omega⟩) (a + ⟨13, by omega⟩) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; have : (⟨r, by omega⟩ : Fin 14) = ⟨s, by omega⟩ := by
              have := congrArg (· - a) h; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
            have : r = s := congrArg Fin.val this; omega
          · intro h; have : (⟨s, by omega⟩ : Fin 14) = ⟨13, by omega⟩ := by
              have := congrArg (· - a) h; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
            have : s = 13 := congrArg Fin.val this; omega
          · intro h; have : (⟨13, by omega⟩ : Fin 14) = ⟨r, by omega⟩ := by
              have := congrArg (· - a) h; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
            have : 13 = r := congrArg Fin.val this; omega
          · have h1 : (a + ⟨s, by omega⟩) - (a + ⟨r, by omega⟩) = ⟨s - r, by omega⟩ := by
              rw [show (a + ⟨s, by omega⟩) - (a + ⟨r, by omega⟩) = (⟨s, by omega⟩ : Fin 14) - ⟨r, by omega⟩ by abel]
              ext; rw [fin14_sub_val]; change (s + 14 - r) % 14 = s - r; omega
            have h2 : (a + ⟨13, by omega⟩) - (a + ⟨r, by omega⟩) = ⟨13 - r, by omega⟩ := by
              rw [show (a + ⟨13, by omega⟩) - (a + ⟨r, by omega⟩) = (⟨13, by omega⟩ : Fin 14) - ⟨r, by omega⟩ by abel]
              ext; rw [fin14_sub_val]; change (13 + 14 - r) % 14 = 13 - r; omega
            rw [h1, h2]; simp; omega
        have hnn := hca.1 _ _ _ hcy
        have hor_eq : orient (v (a + ⟨r, by omega⟩)) ps (v (a + ⟨13, by omega⟩)) =
            (1 - t) * orient p0 ps (v (a + ⟨13, by omega⟩)) := by
          have hvr : v (a + ⟨r, by omega⟩) = p0 + t • d := by rw [← htvec]; exact (add_sub_cancel _ _).symm
          rw [hvr]; simp only [orient, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        rw [hor_eq] at hnn
        have : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left hnn h13_pos
        linarith
  refine ⟨hseg_t, ?_⟩
  have hpoint_rep : ∀ x : Fin 14, ∀ q : Pt, (∀ z, dist (v z) q ≤ 1) → dist (v x) q = 1 →
      ∃ x' : Fin 14, ((x' - a).val = 0 ∨ s ≤ (x' - a).val) ∧ dist (v x') q = 1 := by
    intro x q hq hxq
    by_cases hx_out : (x - a).val = 0 ∨ s ≤ (x - a).val
    · exact ⟨x, hx_out, hxq⟩
    · push Not at hx_out
      set r := (x - a).val
      have hx_eq : x = a + ⟨r, by omega⟩ := by
        ext; simp [r, Fin.val_add, fin14_sub_val]; have := a.isLt; have := x.isLt; omega
      obtain ⟨t, ht0, ht1, hvx⟩ := hseg_t r (by omega)
      rw [← hx_eq] at hvx
      have hpara : dist (v x) q ^ 2 =
          (1 - t) * dist p0 q ^ 2 + t * dist ps q ^ 2 - t * (1 - t) * (d 0 ^ 2 + d 1 ^ 2) := by
        rw [hvx, dist_sq_eq, dist_sq_eq, dist_sq_eq]
        simp only [d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      have hp0 : dist p0 q ≤ 1 := hq a
      have hps : dist ps q ≤ 1 := hq a_s
      have h0_le : dist p0 q ^ 2 ≤ 1 := by
        have hn : 0 ≤ dist p0 q := dist_nonneg
        calc dist p0 q ^ 2 = dist p0 q * dist p0 q := sq _
          _ ≤ 1 * 1 := mul_le_mul hp0 hp0 hn (by norm_num)
          _ = 1 := one_mul 1
      have hs_le : dist ps q ^ 2 ≤ 1 := by
        have hn : 0 ≤ dist ps q := dist_nonneg
        calc dist ps q ^ 2 = dist ps q * dist ps q := sq _
          _ ≤ 1 * 1 := mul_le_mul hps hps hn (by norm_num)
          _ = 1 := one_mul 1
      have hxq2 : dist (v x) q ^ 2 = 1 := by rw [hxq]; norm_num
      have hm1 : (1 - t) * dist p0 q ^ 2 ≤ (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left h0_le (by linarith)
      have hm2 : t * dist ps q ^ 2 ≤ t * 1 :=
        mul_le_mul_of_nonneg_left hs_le ht0
      have hle_t : t * (1 - t) * (d 0 ^ 2 + d 1 ^ 2) ≤ 0 := by linarith
      have hge_t : 0 ≤ t * (1 - t) * (d 0 ^ 2 + d 1 ^ 2) :=
        mul_nonneg (mul_nonneg ht0 (by linarith)) hd_sq.le
      have ht_prod : t * (1 - t) = 0 :=
        (mul_eq_zero.mp (le_antisymm hle_t hge_t)).resolve_right hd_sq.ne'
      rcases mul_eq_zero.mp ht_prod with ht_z | ht_o
      · refine ⟨a, Or.inl (by simp), ?_⟩
        have : v x = v a := by rw [hvx, ht_z, zero_smul, add_zero]
        rwa [← this]
      · refine ⟨a_s, Or.inr (by simp [a_s, add_sub_cancel_left]), ?_⟩
        have ht1' : t = 1 := by linarith
        have : v x = v a_s := by rw [hvx, ht1', one_smul]; exact add_sub_cancel p0 ps
        rwa [← this]
  rcases hca.2.2 with ⟨x0, y0, hxy0⟩
  obtain ⟨x1, hx1, hxy1⟩ := hpoint_rep x0 (v y0) (fun z => hca.2.1 z y0) hxy0
  obtain ⟨y1, hy1, hxy2⟩ := hpoint_rep y0 (v x1) (fun z => by rw [dist_comm]; exact hca.2.1 x1 z)
    (by rwa [dist_comm])
  exact ⟨x1, y1, hx1, hy1, by rwa [dist_comm]⟩

/-- Parabola bump: if a `ClosedAdmissible` polygon with `area v > 0` has a supporting arc
`a, a+1, ..., a+s` (`2 ≤ s < 13`) with `v a ≠ v (a+s)`, then we can strictly increase
`area` while preserving `ClosedAdmissible`. -/
lemma parabola_bump {v : Fin 14 → Pt} (hca : ClosedAdmissible v) (hpos : 0 < area v)
    (a : Fin 14) (s : ℕ) (hs2 : 2 ≤ s) (hs13 : s < 13)
    (hne : v a ≠ v (a + ⟨s, by omega⟩))
    (hzero : ∀ (r : ℕ) (hr : r ≤ s), orient (v a) (v (a + ⟨s, by omega⟩)) (v (a + ⟨r, by omega⟩)) = 0)
    (hstrict : ∀ (r : ℕ) (_hsr : s < r) (hr14 : r < 14),
      0 < orient (v a) (v (a + ⟨s, by omega⟩)) (v (a + ⟨r, hr14⟩))) :
    ∃ w : Fin 14 → Pt, ClosedAdmissible w ∧ area v < area w := by
  let a_s : Fin 14 := a + ⟨s, by omega⟩
  let p0 : Pt := v a
  let ps : Pt := v a_s
  let d : Pt := ps - p0
  let n : Pt := mkPt (d 1) (-d 0)
  have hd_sq : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : d 0 = 0 := by nlinarith only [hle]
    have h1 : d 1 = 0 := by nlinarith only [hle]
    apply hne; ext c; fin_cases c
    · change p0 0 = ps 0; have : ps 0 - p0 0 = 0 := h0; linarith
    · change p0 1 = ps 1; have : ps 1 - p0 1 = 0 := h1; linarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  obtain ⟨hseg_t, hex_outer_diam⟩ := parabola_seg_and_diam hca a s hs2 hs13 hne hzero hstrict
  -- Define the parabola family w ε
  let w : ℝ → Fin 14 → Pt := fun ε m =>
    let r := (m - a).val
    if 1 ≤ r ∧ r < s then
      p0 + ((r : ℝ) / s) • d + (ε * (r : ℝ) * ((s : ℝ) - r)) • n
    else v m
  have hw_cont : ∀ m : Fin 14, Continuous (fun ε : ℝ => w ε m) := fun m => by
    dsimp [w]; split_ifs <;> fun_prop
  have hw_at : ∀ ε (r : ℕ) (hr : r ≤ s),
      w ε (a + ⟨r, by omega⟩) =
        p0 + ((r : ℝ) / s) • d + (ε * (r : ℝ) * ((s : ℝ) - r)) • n := by
    intro ε r hr
    dsimp [w]
    have hval : ((a + ⟨r, by omega⟩) - a).val = r := by simp [add_sub_cancel_left]
    rw [hval]
    by_cases h1 : 1 ≤ r ∧ r < s
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases hr0 : r = 0
      · subst hr0; simp [p0]
      · have hrs : r = s := by omega
        subst hrs; rw [div_self hs_pos.ne', one_smul]; simp [ps, d, a_s]
  -- Step 1: Strictly interior points of w 0 have dist < 1 to every point of w 0
  have hdist0_lt : ∀ m1 m2 : Fin 14, (1 ≤ (m1 - a).val ∧ (m1 - a).val < s) →
      dist (w 0 m1) (w 0 m2) < 1 := by
    intro m1 m2 hm1
    have hpt_le : ∀ z : Pt, (dist p0 z ≤ 1 ∧ dist ps z ≤ 1) →
        dist (w 0 m1) z < 1 := by
      intro z ⟨hz0, hzs⟩
      set r := (m1 - a).val
      set t : ℝ := (r : ℝ) / s
      have ht0 : 0 < t := div_pos (Nat.cast_pos.mpr (by omega)) hs_pos
      have ht1 : t < 1 := by
        rw [div_lt_one hs_pos]; exact_mod_cast hm1.2
      have hwm1 : w 0 m1 = p0 + t • d := by simp [w, hm1, r, t]
      have hpara : dist (w 0 m1) z ^ 2 =
          (1 - t) * dist p0 z ^ 2 + t * dist ps z ^ 2 - t * (1 - t) * (d 0 ^ 2 + d 1 ^ 2) := by
        rw [hwm1, dist_sq_eq, dist_sq_eq, dist_sq_eq]
        simp only [d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      have hsq_lt : dist (w 0 m1) z ^ 2 < 1 := by
        have h0 : dist p0 z ^ 2 ≤ 1 := by nlinarith only [hz0, dist_nonneg (x := p0) (y := z)]
        have hs' : dist ps z ^ 2 ≤ 1 := by nlinarith only [hzs, dist_nonneg (x := ps) (y := z)]
        have hpos_t : 0 < t * (1 - t) * (d 0 ^ 2 + d 1 ^ 2) :=
          mul_pos (mul_pos ht0 (by linarith)) hd_sq
        have hm1' : (1 - t) * dist p0 z ^ 2 ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left h0 (by linarith)
        have hm2' : t * dist ps z ^ 2 ≤ t * 1 :=
          mul_le_mul_of_nonneg_left hs' ht0.le
        linarith
      nlinarith only [hsq_lt, dist_nonneg (x := w 0 m1) (y := z)]
    apply hpt_le (w 0 m2)
    by_cases hm2 : 1 ≤ (m2 - a).val ∧ (m2 - a).val < s
    · set r2 := (m2 - a).val
      set t2 : ℝ := (r2 : ℝ) / s
      have ht2_0 : 0 ≤ t2 := by positivity
      have ht2_1 : t2 ≤ 1 := by rw [div_le_one hs_pos]; exact_mod_cast hm2.2.le
      have hwm2 : w 0 m2 = p0 + t2 • d := by simp [w, hm2, r2, t2]
      have hd_le1 : d 0 ^ 2 + d 1 ^ 2 ≤ 1 := by
        have hdp : dist p0 ps ≤ 1 := hca.2.1 a a_s
        have h2 : dist p0 ps ^ 2 ≤ 1 := by nlinarith only [hdp, dist_nonneg (x := p0) (y := ps)]
        rw [dist_sq_eq] at h2; simp only [d, PiLp.sub_apply]; linarith
      constructor
      · have hsq2 : dist p0 (w 0 m2) ^ 2 = t2 ^ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
          rw [hwm2, dist_sq_eq]; simp only [d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        have hle1 : t2 ^ 2 * (d 0 ^ 2 + d 1 ^ 2) ≤ 1 := by nlinarith only [ht2_0, ht2_1, hd_sq, hd_le1]
        nlinarith only [hsq2, hle1, dist_nonneg (x := p0) (y := w 0 m2)]
      · have hsq2 : dist ps (w 0 m2) ^ 2 = (1 - t2) ^ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
          rw [hwm2, dist_sq_eq]; simp only [d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        have hle1 : (1 - t2) ^ 2 * (d 0 ^ 2 + d 1 ^ 2) ≤ 1 := by nlinarith only [ht2_0, ht2_1, hd_sq, hd_le1]
        nlinarith only [hsq2, hle1, dist_nonneg (x := ps) (y := w 0 m2)]
    · simp only [w, hm2, ↓reduceIte]
      exact ⟨hca.2.1 a m2, hca.2.1 a_s m2⟩
  -- Step 2: ClosedConvex (w ε) holds for all sufficiently small ε > 0!
  -- Specifically, classify all triples (i, j, k) with CyclicOrder i j k:
  --   (a) all 3 outside (a, a+s): constant ≥ 0
  --   (b) all 3 in [a, a+s]: strictly positive for ALL ε > 0 (strictly concave parabola!)
  --   (c) at least 1 in (a, a+s) and at least 1 outside [a, a+s]:
  --       either orient at ε = 0 is STRICTLY > 0 (so stays > 0 for small ε > 0),
  --       or two outer vertices coincide (so orient = 0 identically for all ε!).
  have hsub_a : ∀ x y : Fin 14, (y - x).val = ((y - a).val + 14 - (x - a).val) % 14 :=
    fun x y => by rw [show y - x = (y - a) - (x - a) by abel, fin14_sub_val]
  have hrew_a : ∀ m : Fin 14, m = a + ⟨(m - a).val, (m - a).isLt⟩ := fun m => by
    have : a + (m - a) = m := add_sub_cancel a m
    exact this.symm
  have hne_val : ∀ x y : Fin 14, x ≠ y → (x - a).val ≠ (y - a).val := fun x y hxy e => hxy (by
    have h1 : x - a = y - a := Fin.ext e
    have h2 := congrArg (· + a) h1
    rwa [sub_add_cancel, sub_add_cancel] at h2)
  have hcyc_ord : ∀ x y z : Fin 14, CyclicOrder x y z →
      ((x - a).val < (y - a).val ∧ (y - a).val < (z - a).val) ∨
      ((y - a).val < (z - a).val ∧ (z - a).val < (x - a).val) ∨
      ((z - a).val < (x - a).val ∧ (x - a).val < (y - a).val) := by
    intro x y z hcy
    have h1 := hcy.2.2.2
    rw [hsub_a x y, hsub_a x z,
      mod14_sub_lt_iff (y - a).isLt (z - a).isLt (x - a).isLt
        (hne_val y z hcy.2.1) (hne_val z x hcy.2.2.1) (hne_val x y hcy.1)] at h1
    exact h1
  have hcyc_mk : ∀ x y z : Fin 14, x ≠ y → y ≠ z → z ≠ x →
      (((x - a).val < (y - a).val ∧ (y - a).val < (z - a).val) ∨
       ((y - a).val < (z - a).val ∧ (z - a).val < (x - a).val) ∨
       ((z - a).val < (x - a).val ∧ (x - a).val < (y - a).val)) →
      CyclicOrder x y z := by
    intro x y z hxy hyz hzx ho
    refine ⟨hxy, hyz, hzx, ?_⟩
    rw [hsub_a x y, hsub_a x z]
    exact mod14_sub_lt (y - a).isLt (z - a).isLt (x - a).isLt ho
  have hor_ev : ∀ i j k : Fin 14, CyclicOrder i j k →
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ orient (w ε i) (w ε j) (w ε k) := by
    intro i j k hcyc
    let inArc : Fin 14 → Prop := fun m => (m - a).val ≤ s
    let inInt : Fin 14 → Prop := fun m => 1 ≤ (m - a).val ∧ (m - a).val < s
    have hne_as : (a_s - a).val = s := by
      change ((a + ⟨s, by omega⟩) - a).val = s
      rw [add_sub_cancel_left]
    by_cases hnone : ¬inInt i ∧ ¬inInt j ∧ ¬inInt k
    · filter_upwards with ε
      have hi : w ε i = v i := by simp [w, inInt, hnone.1]
      have hj : w ε j = v j := by simp [w, inInt, hnone.2.1]
      have hk : w ε k = v k := by simp [w, inInt, hnone.2.2]
      rw [hi, hj, hk]; exact hca.1 i j k hcyc
    · by_cases hall : inArc i ∧ inArc j ∧ inArc k
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hpara_det : ∀ (r1 r2 r3 : ℕ) (h12 : r1 < r2) (h23 : r2 < r3) (h3s : r3 ≤ s),
            0 < orient (w ε (a + ⟨r1, by omega⟩)) (w ε (a + ⟨r2, by omega⟩))
              (w ε (a + ⟨r3, by omega⟩)) := by
          intro r1 r2 r3 h12 h23 h3s
          have h1s : r1 ≤ s := Nat.le_of_lt (Nat.lt_trans h12 h23) |>.trans h3s
          have h2s : r2 ≤ s := (Nat.le_of_lt h23).trans h3s
          rw [hw_at ε r1 h1s, hw_at ε r2 h2s, hw_at ε r3 h3s]
          have hor_alg : orient
              (p0 + ((r1 : ℝ) / s) • d + (ε * (r1 : ℝ) * ((s : ℝ) - r1)) • n)
              (p0 + ((r2 : ℝ) / s) • d + (ε * (r2 : ℝ) * ((s : ℝ) - r2)) • n)
              (p0 + ((r3 : ℝ) / s) • d + (ε * (r3 : ℝ) * ((s : ℝ) - r3)) • n) =
              ε * (d 0 ^ 2 + d 1 ^ 2) * (s : ℝ)⁻¹ *
                ((r2 : ℝ) - r1) * ((r3 : ℝ) - r2) * ((r3 : ℝ) - r1) := by
            simp only [orient, n, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, div_eq_mul_inv]
            ring
          rw [hor_alg]
          have hr12 : (0 : ℝ) < (r2 : ℝ) - r1 := sub_pos.mpr (Nat.cast_lt.mpr h12)
          have hr23 : (0 : ℝ) < (r3 : ℝ) - r2 := sub_pos.mpr (Nat.cast_lt.mpr h23)
          have hr13 : (0 : ℝ) < (r3 : ℝ) - r1 := sub_pos.mpr (Nat.cast_lt.mpr (Nat.lt_trans h12 h23))
          have hsi : (0 : ℝ) < (s : ℝ)⁻¹ := inv_pos.mpr hs_pos
          exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hε hd_sq) hsi) hr12) hr23) hr13
        have hrot_det : ∀ x y z : Fin 14, CyclicOrder x y z → inArc x → inArc y → inArc z →
            0 < orient (w ε x) (w ε y) (w ε z) := by
          intro x y z hcy hx hy hz
          rcases hcyc_ord x y z hcy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hrew_a x, hrew_a y, hrew_a z]; exact hpara_det _ _ _ h1 h2 hz
          · rw [orient_cyclic, hrew_a y, hrew_a z, hrew_a x]; exact hpara_det _ _ _ h1 h2 hx
          · rw [orient_cyclic, orient_cyclic, hrew_a z, hrew_a x, hrew_a y]
            exact hpara_det _ _ _ h1 h2 hy
        exact (hrot_det i j k hcyc hall.1 hall.2.1 hall.2.2).le
      · have hcont : Continuous (fun ε : ℝ => orient (w ε i) (w ε j) (w ε k)) := by
          unfold orient
          have hc : ∀ (m : Fin 14) (c : Fin 2), Continuous (fun ε : ℝ => (w ε m) c) :=
            fun m c => (EuclideanSpace.proj c).continuous.comp (hw_cont m)
          exact (((hc j 0).sub (hc i 0)).mul ((hc k 1).sub (hc i 1))).sub
            (((hc j 1).sub (hc i 1)).mul ((hc k 0).sub (hc i 0)))
        by_cases hpos0 : 0 < orient (w 0 i) (w 0 j) (w 0 k)
        · exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds hpos0) |>.mono fun _ h => h.le)
        · have htwo_arc : ∀ x y z : Fin 14, CyclicOrder x y z → inArc x → inArc y → ¬inArc z →
              0 < orient (w 0 x) (w 0 y) (w 0 z) := by
            intro x y z hcy hx hy hz
            have hz_gt : s < (z - a).val := Nat.lt_of_not_ge hz
            have hlt_xy : (x - a).val < (y - a).val := by
              rcases hcyc_ord x y z hcy with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h1
              · exact absurd (Nat.lt_trans hz_gt h2) (Nat.not_lt_of_ge hx)
              · exact h2
            have hwx : w 0 x = p0 + (((x - a).val : ℝ) / s) • d := by
              rw [hrew_a x, hw_at 0 (x - a).val hx]; simp
            have hwy : w 0 y = p0 + (((y - a).val : ℝ) / s) • d := by
              rw [hrew_a y, hw_at 0 (y - a).val hy]; simp
            have hwz : w 0 z = v z := by
              have hni : ¬inInt z := fun h => hz (Nat.le_of_lt h.2)
              simp [w, inInt, hni]
            rw [hwx, hwy, hwz]
            have hor_sc : orient (p0 + (((x - a).val : ℝ) / s) • d)
                (p0 + (((y - a).val : ℝ) / s) • d) (v z) =
                ((((y - a).val : ℝ) - (x - a).val) * (s : ℝ)⁻¹) * orient p0 ps (v z) := by
              simp only [orient, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_mul_inv]
              ring
            rw [hor_sc]
            have hz_pos : 0 < orient p0 ps (v z) := by
              rw [hrew_a z]; exact hstrict (z - a).val hz_gt (z - a).isLt
            have hdiff : (0 : ℝ) < (y - a).val - (x - a).val := sub_pos.mpr (Nat.cast_lt.mpr hlt_xy)
            exact mul_pos (mul_pos hdiff (inv_pos.mpr hs_pos)) hz_pos
          have hone_int : ∀ x y z : Fin 14, CyclicOrder x y z → inInt z → ¬inInt x → ¬inInt y →
              (¬inArc x ∨ ¬inArc y) →
              (0 < orient (w 0 x) (w 0 y) (w 0 z) ∨ v x = v y) := by
            intro x y z hcy hz hnx hny hout
            have hwx : w 0 x = v x := by simp [w, inInt, hnx]
            have hwy : w 0 y = v y := by simp [w, inInt, hny]
            let r := (z - a).val
            let t : ℝ := (r : ℝ) / s
            have ht0 : 0 < t := div_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hz.1)) hs_pos
            have ht1 : t < 1 := by rw [div_lt_one hs_pos]; exact_mod_cast hz.2
            have hwz : w 0 z = p0 + t • d := by simp [w, inInt, hz, r, t]
            rw [hwx, hwy, hwz]
            have hlin : orient (v x) (v y) (p0 + t • d) =
                (1 - t) * orient (v x) (v y) p0 + t * orient (v x) (v y) ps := by
              simp only [orient, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
            rw [hlin]
            have hz1 : 1 ≤ (z - a).val := hz.1
            have hzs : (z - a).val < s := hz.2
            have hx_cases : (x - a).val = 0 ∨ s ≤ (x - a).val := by
              by_cases h0 : (x - a).val = 0
              · exact Or.inl h0
              · exact Or.inr (Nat.le_of_not_lt fun hlt => hnx ⟨Nat.pos_of_ne_zero h0, hlt⟩)
            have hy_cases : (y - a).val = 0 ∨ s ≤ (y - a).val := by
              by_cases h0 : (y - a).val = 0
              · exact Or.inl h0
              · exact Or.inr (Nat.le_of_not_lt fun hlt => hny ⟨Nat.pos_of_ne_zero h0, hlt⟩)
            have ha_nn : 0 ≤ orient (v x) (v y) p0 := by
              by_cases hxa : x = a
              · subst hxa; exact (orient_self_outer _ _).ge
              · by_cases hya : y = a
                · subst hya; exact (orient_self_right _ _).ge
                · apply hca.1 x y a
                  have hx_ge : s ≤ (x - a).val := hx_cases.resolve_left (fun h0 => hxa (by
                    have : x - a = 0 := Fin.ext h0; have := congrArg (· + a) this; rwa [sub_add_cancel, zero_add] at this))
                  have hy_ge : s ≤ (y - a).val := hy_cases.resolve_left (fun h0 => hya (by
                    have : y - a = 0 := Fin.ext h0; have := congrArg (· + a) this; rwa [sub_add_cancel, zero_add] at this))
                  refine hcyc_mk x y a hcy.1 hya (Ne.symm hxa) ?_
                  have ha0 : (a - a).val = 0 := by simp
                  rw [ha0]
                  rcases hcyc_ord x y z hcy with ⟨hxy, hyz⟩ | ⟨hyz, _⟩ | ⟨hzx, hxy⟩
                  · exact absurd (Nat.lt_trans hyz hzs) (Nat.not_lt_of_ge hy_ge)
                  · exact absurd (Nat.lt_trans hyz hzs) (Nat.not_lt_of_ge hy_ge)
                  · exact Or.inr (Or.inr ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hz1) (Nat.le_of_lt hzx), hxy⟩)
            have hs_nn : 0 ≤ orient (v x) (v y) ps := by
              by_cases hxas : x = a_s
              · subst hxas; exact (orient_self_outer _ _).ge
              · by_cases hyas : y = a_s
                · subst hyas; exact (orient_self_right _ _).ge
                · apply hca.1 x y a_s
                  have hxs : (x - a).val ≠ s := fun e => hxas (by
                    have : x - a = a_s - a := Fin.ext (e.trans hne_as.symm)
                    have := congrArg (· + a) this; rwa [sub_add_cancel, sub_add_cancel] at this)
                  have hys : (y - a).val ≠ s := fun e => hyas (by
                    have : y - a = a_s - a := Fin.ext (e.trans hne_as.symm)
                    have := congrArg (· + a) this; rwa [sub_add_cancel, sub_add_cancel] at this)
                  have hx_out : (x - a).val = 0 ∨ s < (x - a).val :=
                    hx_cases.imp id (fun h => Nat.lt_of_le_of_ne h hxs.symm)
                  have hy_out : (y - a).val = 0 ∨ s < (y - a).val :=
                    hy_cases.imp id (fun h => Nat.lt_of_le_of_ne h hys.symm)
                  refine hcyc_mk x y a_s hcy.1 hyas (Ne.symm hxas) ?_
                  rw [hne_as]
                  rcases hcyc_ord x y z hcy with ⟨hxy, hyz⟩ | ⟨hyz, hzx⟩ | ⟨hzx, hxy⟩
                  · have hx0 : (x - a).val = 0 := hx_out.resolve_right (fun h => Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_trans hyz hzs)) (Nat.lt_trans h hxy))
                    have hy0 : (y - a).val = 0 := hy_out.resolve_right (fun h => Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_trans hyz hzs)) h)
                    exact absurd (hx0.trans hy0.symm) (hne_val x y hcy.1)
                  · have hy0 : (y - a).val = 0 := hy_out.resolve_right (fun h => Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_trans hyz hzs)) h)
                    have hx_gt : s < (x - a).val := hx_out.resolve_left (fun h => hne_val x y hcy.1 (h.trans hy0.symm))
                    exact Or.inr (Or.inl ⟨by rw [hy0]; exact Nat.lt_of_lt_of_le Nat.zero_lt_two hs2, hx_gt⟩)
                  · have hx_gt : s < (x - a).val := hx_out.resolve_left (fun h => by rw [h] at hzx; exact absurd (Nat.lt_of_lt_of_le Nat.zero_lt_one hz1) (Nat.not_lt_of_ge (Nat.le_of_lt hzx)))
                    have hy_gt : s < (y - a).val := hy_out.resolve_left (fun h => by rw [h] at hxy; exact absurd hxy (Nat.not_lt_of_ge (Nat.zero_le _)))
                    exact Or.inr (Or.inr ⟨hx_gt, hxy⟩)
            by_cases hxy : v x = v y
            · exact Or.inr hxy
            · left
              by_contra hle; push Not at hle
              have ha0 : orient (v x) (v y) p0 = 0 := by nlinarith only [ha_nn, hs_nn, ht0, ht1, hle]
              have hs0 : orient (v x) (v y) ps = 0 := by nlinarith only [ha_nn, hs_nn, ht0, ht1, hle]
              have hne_c : v y 0 - v x 0 ≠ 0 ∨ v y 1 - v x 1 ≠ 0 := by
                by_contra h; push Not at h; apply hxy; ext c; fin_cases c
                · change v x 0 = v y 0; linarith [h.1]
                · change v x 1 = v y 1; linarith [h.2]
              have hcol_x : orient p0 ps (v x) = 0 := by
                have halg : (v y 0 - v x 0) * orient p0 ps (v x) =
                    (p0 0 - v x 0) * (orient (v x) (v y) ps - orient (v x) (v y) p0) - (ps 0 - p0 0) * orient (v x) (v y) p0 := by
                  simp only [orient]; ring
                have halg2 : (v y 1 - v x 1) * orient p0 ps (v x) =
                    (p0 1 - v x 1) * (orient (v x) (v y) ps - orient (v x) (v y) p0) - (ps 1 - p0 1) * orient (v x) (v y) p0 := by
                  simp only [orient]; ring
                rw [ha0, hs0] at halg halg2
                simp only [mul_zero, sub_zero] at halg halg2
                rcases hne_c with hc | hc
                · exact (mul_eq_zero.mp halg).resolve_left hc
                · exact (mul_eq_zero.mp halg2).resolve_left hc
              have hcol_y : orient p0 ps (v y) = 0 := by
                have halg : (v y 0 - v x 0) * orient p0 ps (v y) =
                    (p0 0 - v y 0) * (orient (v x) (v y) ps - orient (v x) (v y) p0) - (ps 0 - p0 0) * orient (v x) (v y) p0 := by
                  simp only [orient]; ring
                have halg2 : (v y 1 - v x 1) * orient p0 ps (v y) =
                    (p0 1 - v y 1) * (orient (v x) (v y) ps - orient (v x) (v y) p0) - (ps 1 - p0 1) * orient (v x) (v y) p0 := by
                  simp only [orient]; ring
                rw [ha0, hs0] at halg halg2
                simp only [mul_zero, sub_zero] at halg halg2
                rcases hne_c with hc | hc
                · exact (mul_eq_zero.mp halg).resolve_left hc
                · exact (mul_eq_zero.mp halg2).resolve_left hc
              dsimp only [p0, ps, a_s] at hcol_x hcol_y
              rcases hout with hox | hoy
              · have hpos_x := hstrict (x - a).val (Nat.lt_of_not_ge hox) (x - a).isLt
                rw [← hrew_a x] at hpos_x; linarith
              · have hpos_y := hstrict (y - a).val (Nat.lt_of_not_ge hoy) (y - a).isLt
                rw [← hrew_a y] at hpos_y; linarith
          by_cases hiA : inArc i <;> by_cases hjA : inArc j <;> by_cases hkA : inArc k
          · exact absurd ⟨hiA, hjA, hkA⟩ hall
          · exact absurd (htwo_arc i j k hcyc hiA hjA hkA) hpos0
          · exact absurd (by rw [orient_cyclic, orient_cyclic]; exact htwo_arc k i j (cyclicOrder_rot (cyclicOrder_rot hcyc)) hkA hiA hjA) hpos0
          · have hnj : ¬inInt j := fun h => hjA (Nat.le_of_lt h.2)
            have hnk : ¬inInt k := fun h => hkA (Nat.le_of_lt h.2)
            have hiI : inInt i := by
              by_contra hni; exact hnone ⟨hni, hnj, hnk⟩
            rcases hone_int j k i (cyclicOrder_rot hcyc) hiI hnj hnk (Or.inl hjA) with hp | heq
            · rw [← orient_cyclic] at hp; exact absurd hp hpos0
            · filter_upwards with ε
              have hwj : w ε j = v j := by simp [w, inInt, hnj]
              have hwk : w ε k = v k := by simp [w, inInt, hnk]
              rw [orient_cyclic, hwj, hwk, heq, orient_self_left]
          · exact absurd (by rw [orient_cyclic]; exact htwo_arc j k i (cyclicOrder_rot hcyc) hjA hkA hiA) hpos0
          · have hnk : ¬inInt k := fun h => hkA (Nat.le_of_lt h.2)
            have hni : ¬inInt i := fun h => hiA (Nat.le_of_lt h.2)
            have hjI : inInt j := by
              by_contra hnj; exact hnone ⟨hni, hnj, hnk⟩
            rcases hone_int k i j (cyclicOrder_rot (cyclicOrder_rot hcyc)) hjI hnk hni (Or.inl hkA) with hp | heq
            · rw [← orient_cyclic, ← orient_cyclic] at hp; exact absurd hp hpos0
            · filter_upwards with ε
              have hwk : w ε k = v k := by simp [w, inInt, hnk]
              have hwi : w ε i = v i := by simp [w, inInt, hni]
              rw [orient_cyclic, orient_cyclic, hwk, hwi, heq, orient_self_left]
          · have hni : ¬inInt i := fun h => hiA (Nat.le_of_lt h.2)
            have hnj : ¬inInt j := fun h => hjA (Nat.le_of_lt h.2)
            have hkI : inInt k := by
              by_contra hnk; exact hnone ⟨hni, hnj, hnk⟩
            rcases hone_int i j k hcyc hkI hni hnj (Or.inl hiA) with hp | heq
            · exact absurd hp hpos0
            · filter_upwards with ε
              have hwi : w ε i = v i := by simp [w, inInt, hni]
              have hwj : w ε j = v j := by simp [w, inInt, hnj]
              rw [hwi, hwj, heq, orient_self_left]
          · exfalso; exact hnone ⟨fun h => hiA (Nat.le_of_lt h.2), fun h => hjA (Nat.le_of_lt h.2), fun h => hkA (Nat.le_of_lt h.2)⟩
  have hcc_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ClosedConvex (w ε) := by
    unfold ClosedConvex
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    rw [Filter.eventually_all]; intro k; rw [Filter.eventually_all]; intro hcyc
    exact hor_ev i j k hcyc
  have hd_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ m1 m2 : Fin 14, dist (w ε m1) (w ε m2) ≤ 1 := by
    rw [Filter.eventually_all]; intro m1; rw [Filter.eventually_all]; intro m2
    by_cases h1 : 1 ≤ (m1 - a).val ∧ (m1 - a).val < s
    · exact nhdsWithin_le_nhds (((hw_cont m1).dist (hw_cont m2)).continuousAt.eventually
        (gt_mem_nhds (hdist0_lt m1 m2 h1)) |>.mono fun _ h => h.le)
    · by_cases h2 : 1 ≤ (m2 - a).val ∧ (m2 - a).val < s
      · exact nhdsWithin_le_nhds (((hw_cont m1).dist (hw_cont m2)).continuousAt.eventually
          (gt_mem_nhds (by dsimp only; rw [dist_comm]; exact hdist0_lt m2 m1 h2)) |>.mono fun _ h => h.le)
      · filter_upwards with ε
        have hm1 : w ε m1 = v m1 := by simp [w, h1]
        have hm2 : w ε m2 = v m2 := by simp [w, h2]
        rw [hm1, hm2]; exact hca.2.1 m1 m2
  have hmem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ ClosedConvex (w ε) ∧ ∀ m1 m2 : Fin 14, dist (w ε m1) (w ε m2) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, hcc_ev, hd_ev] with ε h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε_pos, hε_cc, hε_d⟩ := hmem.exists
  -- HasUnitDiameter (w ε)
  have hε_diam : HasUnitDiameter (w ε) := by
    refine ⟨hε_d, ?_⟩
    rcases hex_outer_diam with ⟨x, y, hx, hy, hxy⟩
    have hnx : ¬(1 ≤ (x - a).val ∧ (x - a).val < s) := by omega
    have hny : ¬(1 ≤ (y - a).val ∧ (y - a).val < s) := by omega
    exact ⟨x, y, by simp [w, hnx, hny, hxy]⟩
  -- Strictly increases area!
  have harea_gt : area v < area (w ε) := by
    -- Translate both v and w ε by -p0
    have hv_tr : area v = area (fun m => v m - p0) := by
      simpa [sub_eq_add_neg] using (area_translate v (-p0)).symm
    have hw_tr : area (w ε) = area (fun m => w ε m - p0) := by
      simpa [sub_eq_add_neg] using (area_translate (w ε) (-p0)).symm
    rw [hv_tr, hw_tr]; unfold area
    apply div_lt_div_of_pos_right _ (by norm_num)
    -- Reindex both sums by r ↦ a + r
    have hsum_v : ∑ m : Fin 14, ((v m - p0) 0 * (v (m + 1) - p0) 1 - (v (m + 1) - p0) 0 * (v m - p0) 1) =
        ∑ r : Fin 14, ((v (a + r) - p0) 0 * (v (a + (r + 1)) - p0) 1 -
          (v (a + (r + 1)) - p0) 0 * (v (a + r) - p0) 1) := by
      have := (Equiv.sum_comp (Equiv.addLeft a) (fun m =>
        (v m - p0) 0 * (v (m + 1) - p0) 1 - (v (m + 1) - p0) 0 * (v m - p0) 1)).symm
      rw [this]; exact Finset.sum_congr rfl fun r _ => by simp only [Equiv.coe_addLeft, add_assoc]
    have hsum_w : ∑ m : Fin 14, ((w ε m - p0) 0 * (w ε (m + 1) - p0) 1 - (w ε (m + 1) - p0) 0 * (w ε m - p0) 1) =
        ∑ r : Fin 14, ((w ε (a + r) - p0) 0 * (w ε (a + (r + 1)) - p0) 1 -
          (w ε (a + (r + 1)) - p0) 0 * (w ε (a + r) - p0) 1) := by
      have := (Equiv.sum_comp (Equiv.addLeft a) (fun m =>
        (w ε m - p0) 0 * (w ε (m + 1) - p0) 1 - (w ε (m + 1) - p0) 0 * (w ε m - p0) 1)).symm
      rw [this]; exact Finset.sum_congr rfl fun r _ => by simp only [Equiv.coe_addLeft, add_assoc]
    rw [hsum_v, hsum_w]
    apply Finset.sum_lt_sum
    · intro r _
      by_cases hrs : r.val < s
      · -- Both v(a+r) and v(a+r+1) are on line p0 ps, so v-term = 0!
        have hv0 : (v (a + r) - p0) 0 * (v (a + (r + 1)) - p0) 1 -
            (v (a + (r + 1)) - p0) 0 * (v (a + r) - p0) 1 = 0 := by
          obtain ⟨t1, _, _, h1⟩ := hseg_t r.val (by omega)
          obtain ⟨t2, _, _, h2⟩ := hseg_t (r.val + 1) (by omega)
          have hr1 : a + (r + 1) = a + ⟨r.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add]
          have hr0 : a + r = a + ⟨r.val, by omega⟩ := by rfl
          rw [hr0, hr1, h1, h2]
          simp only [p0, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul]; ring
        have hr1 : a + (r + 1) = a + ⟨r.val + 1, by omega⟩ := by
          ext; simp [Fin.val_add]
        have hr0 : a + r = a + ⟨r.val, by omega⟩ := by rfl
        rw [hv0, hr0, hr1, hw_at ε r.val (by omega), hw_at ε (r.val + 1) (by omega)]
        have hcalc : ((p0 + ((r.val : ℝ) / s) • d + (ε * (r.val : ℝ) * ((s : ℝ) - r.val)) • n - p0) 0 *
            (p0 + (((r.val + 1 : ℕ) : ℝ) / s) • d + (ε * ((r.val + 1 : ℕ) : ℝ) * ((s : ℝ) - (r.val + 1 : ℕ))) • n - p0) 1 -
            (p0 + (((r.val + 1 : ℕ) : ℝ) / s) • d + (ε * ((r.val + 1 : ℕ) : ℝ) * ((s : ℝ) - (r.val + 1 : ℕ))) • n - p0) 0 *
            (p0 + ((r.val : ℝ) / s) • d + (ε * (r.val : ℝ) * ((s : ℝ) - r.val)) • n - p0) 1) =
            ε * (d 0 ^ 2 + d 1 ^ 2) / s * (r.val : ℝ) * ((r.val : ℝ) + 1) := by
          simp only [n, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
          push_cast; field_simp [hs_pos.ne']; ring
        rw [hcalc]; positivity
      · -- Outside {0..s-1}: w ε agrees with v on both a+r and a+(r+1)!
        have h1 : ¬(1 ≤ ((a + r) - a).val ∧ ((a + r) - a).val < s) := by
          simp [add_sub_cancel_left]; omega
        have h2 : ¬(1 ≤ ((a + (r + 1)) - a).val ∧ ((a + (r + 1)) - a).val < s) := by
          simp only [add_sub_cancel_left]
          have hr14 := r.isLt
          have hval : (r + 1).val = (r.val + 1) % 14 := rfl
          omega
        have hw1 : w ε (a + r) = v (a + r) := by dsimp only [w]; rw [if_neg h1]
        have hw2 : w ε (a + (r + 1)) = v (a + (r + 1)) := by dsimp only [w]; rw [if_neg h2]
        rw [hw1, hw2]
    · -- Strict inequality at r = 1 (since 2 ≤ s)!
      refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hv0 : (v (a + ⟨1, by omega⟩) - p0) 0 * (v (a + (⟨1, by omega⟩ + 1)) - p0) 1 -
          (v (a + (⟨1, by omega⟩ + 1)) - p0) 0 * (v (a + ⟨1, by omega⟩) - p0) 1 = 0 := by
        obtain ⟨t1, _, _, h1⟩ := hseg_t 1 (by omega)
        obtain ⟨t2, _, _, h2⟩ := hseg_t 2 (by omega)
        have h2eq : (⟨1, by omega⟩ : Fin 14) + 1 = ⟨2, by omega⟩ := rfl
        rw [h2eq, h1, h2]
        simp only [p0, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul]; ring
      have h2eq : (⟨1, by omega⟩ : Fin 14) + 1 = ⟨2, by omega⟩ := rfl
      rw [hv0, h2eq, hw_at ε 1 (by omega), hw_at ε 2 (by omega)]
      have hcalc : ((p0 + ((1 : ℝ) / s) • d + (ε * (1 : ℝ) * ((s : ℝ) - 1)) • n - p0) 0 *
          (p0 + ((2 : ℝ) / s) • d + (ε * (2 : ℝ) * ((s : ℝ) - 2)) • n - p0) 1 -
          (p0 + ((2 : ℝ) / s) • d + (ε * (2 : ℝ) * ((s : ℝ) - 2)) • n - p0) 0 *
          (p0 + ((1 : ℝ) / s) • d + (ε * (1 : ℝ) * ((s : ℝ) - 1)) • n - p0) 1) =
          2 * ε * (d 0 ^ 2 + d 1 ^ 2) / s := by
        simp only [n, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
        field_simp [hs_pos.ne']; ring
      rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num]
      rw [hcalc]; positivity
  exact ⟨w ε, ⟨hε_cc, hε_diam⟩, harea_gt⟩

/-- Every area-maximizing closed-admissible 14-gon is strictly convex (`IsConvexPolygon v`). -/
lemma closed_maximizer_isConvex {v : Fin 14 → Pt} (hca : ClosedAdmissible v)
    (hmax : ∀ w, ClosedAdmissible w → area w ≤ area v) : IsConvexPolygon v := by
  have harea_pos : 0 < area v := by
    have hw := hmax witness (admissible_to_closed witness_admissible)
    rw [witness_area] at hw
    linarith [witnessArea_gt]
  -- There exists at least one non-degenerate edge v j ≠ v (j + 1)
  have hex_edge : ∃ j : Fin 14, v j ≠ v (j + 1) := by
    by_contra hall; push Not at hall
    have hconst : ∀ r : ℕ, v ⟨r % 14, Nat.mod_lt _ (by omega)⟩ = v 0 := by
      intro r; induction r with
      | zero => rfl
      | succ n ih =>
        have h1 : (⟨(n + 1) % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) =
            ⟨n % 14, Nat.mod_lt _ (by omega)⟩ + 1 := by ext; simp [Fin.val_add]
        rw [h1, ← hall, ih]
    have hall0 : ∀ m : Fin 14, v m = v 0 := fun m => by
      have hm := hconst m.val
      have hmeq : (⟨m.val % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = m :=
        Fin.ext (Nat.mod_eq_of_lt m.isLt)
      rwa [hmeq] at hm
    have hz : area v = 0 := by unfold area; simp [hall0]
    linarith
  by_contra hnot
  unfold IsConvexPolygon at hnot
  push Not at hnot
  rcases hnot with ⟨i0, k0, hk1, hk2, hle⟩
  have hcyc0 : CyclicOrder i0 (i0 + 1) k0 := by
    refine ⟨?_, hk2.symm, hk1, ?_⟩
    · intro h; have : (1 : Fin 14) = 0 := by simpa using congrArg (· - i0) h.symm
      exact absurd this (by decide)
    · have h1 : ((i0 + 1) - i0).val = 1 := by simp [add_sub_cancel_left]
      rw [h1]
      have hne0 : (k0 - i0).val ≠ 0 := fun e => hk1 (by
        have : k0 - i0 = 0 := Fin.ext e; simpa using congrArg (· + i0) this)
      have hne1 : (k0 - i0).val ≠ 1 := fun e => hk2 (by
        have : k0 - i0 = 1 := Fin.ext e; simpa [add_comm] using congrArg (· + i0) this)
      omega
  have hzero0 : orient (v i0) (v (i0 + 1)) (v k0) = 0 := le_antisymm hle (hca.1 _ _ _ hcyc0)
  -- Helper: given any v1 with same area and ClosedAdmissible, if some non-degenerate edge has a third collinear vertex, contradiction!
  have hkill_line : ∀ v1 : Fin 14 → Pt, ClosedAdmissible v1 → area v1 = area v →
      ∀ j k : Fin 14, k ≠ j → k ≠ j + 1 → v1 j ≠ v1 (j + 1) →
      orient (v1 j) (v1 (j + 1)) (v1 k) = 0 → False := by
    intro v1 hca1 harea1 j k hkj hkj1 hne1 hzk
    have hsup1 : ∀ m : Fin 14, 0 ≤ orient (v1 j) (v1 (j + 1)) (v1 m) := by
      intro m
      by_cases hm1 : m = j
      · subst hm1; exact (orient_self_outer _ _).ge
      · by_cases hm2 : m = j + 1
        · subst hm2; exact (orient_self_right _ _).ge
        · apply hca1.1 j (j + 1) m
          refine ⟨?_, Ne.symm hm2, hm1, ?_⟩
          · intro h; have : (1 : Fin 14) = 0 := by simpa using congrArg (· - j) h.symm
            exact absurd this (by decide)
          · have h1 : ((j + 1) - j).val = 1 := by simp [add_sub_cancel_left]
            rw [h1]
            have hne0 : (m - j).val ≠ 0 := fun e => hm1 (by
              have : m - j = 0 := Fin.ext e; simpa using congrArg (· + j) this)
            have hne1' : (m - j).val ≠ 1 := fun e => hm2 (by
              have : m - j = 1 := Fin.ext e; simpa [add_comm] using congrArg (· + j) this)
            omega
    obtain ⟨a, s, hs13, hza, hstra⟩ := closed_supporting_arc hca1.1 (by linarith) hne1 hsup1
      (orient_self_outer (v1 j) (v1 (j + 1)))
    -- The three distinct indices j, j+1, k all have orient = 0, so their offsets from a are ≤ s ⇒ s ≥ 2!
    have hle_s : ∀ m : Fin 14, orient (v1 j) (v1 (j + 1)) (v1 m) = 0 → (m - a).val ≤ s := by
      intro m hm0
      by_contra hgt; push Not at hgt
      have hrew : m = a + ⟨(m - a).val, (m - a).isLt⟩ := by
        ext; simp [Fin.val_add, fin14_sub_val]; have := a.isLt; have := m.isLt; omega
      have hpos_m := hstra (m - a).val hgt (m - a).isLt
      rw [← hrew] at hpos_m; linarith
    have hj_s := hle_s j (orient_self_outer _ _)
    have hj1_s := hle_s (j + 1) (orient_self_right _ _)
    have hk_s := hle_s k hzk
    have hs2 : 2 ≤ s := by
      have h1 : (j - a).val ≠ (j + 1 - a).val := fun e => by
        have : j - a = j + 1 - a := Fin.ext e
        have : (0 : Fin 14) = 1 := by
          have := congrArg (· - (j - a)) this; simpa [sub_eq_add_neg, add_assoc] using this
        exact absurd this (by decide)
      have h2 : (k - a).val ≠ (j - a).val := fun e => hkj (by
        have : k - a = j - a := Fin.ext e; simpa using congrArg (· + a) this)
      have h3 : (k - a).val ≠ (j + 1 - a).val := fun e => hkj1 (by
        have : k - a = j + 1 - a := Fin.ext e; simpa using congrArg (· + a) this)
      omega
    -- Also v1 a ≠ v1 (a + s) because v1 j ≠ v1 (j + 1) both lie on the segment [v1 a, v1 (a + s)]!
    have hne_ends : v1 a ≠ v1 (a + ⟨s, by omega⟩) := by
      intro heq
      have hneq_a : a ≠ a + ⟨s, by omega⟩ := by
        intro h; have : (⟨s, by omega⟩ : Fin 14) = 0 := by have := congrArg (· - a) h.symm; simp at this; exact Fin.ext this
        have : s = 0 := congrArg Fin.val this; omega
      rcases closed_no_split_equal hca1.1 (by linarith) hneq_a heq with h1 | h2
      · -- All vertices in (a, a+s) equal v1 a, so v1 j = v1 a = v1 (j+1)!
        have hall_eq : ∀ m : Fin 14, (m - a).val ≤ s → v1 m = v1 a := by
          intro m hm
          by_cases hm0 : (m - a).val = 0
          · have : m = a := by have : m - a = 0 := Fin.ext hm0; simpa using congrArg (· + a) this
            rw [this]
          · by_cases hms : (m - a).val = s
            · have : m = a + ⟨s, by omega⟩ := by
                have : m - a = ⟨s, by omega⟩ := Fin.ext hms
                simpa [add_comm] using congrArg (· + a) this
              rw [this, ← heq]
            · apply h1 m
              refine ⟨?_, ?_, hneq_a.symm, ?_⟩
              · intro h; subst h; simp at hm0
              · intro h; subst h; simp [add_sub_cancel_left] at hms
              · simp [add_sub_cancel_left]; omega
        exact hne1 ((hall_eq j hj_s).trans (hall_eq (j + 1) hj1_s).symm)
      · -- All vertices outside [a, a+s] equal v1 a, impossible since s < 13 ⇒ a + 13 has orient > 0!
        have h13_pos := hstra 13 (by omega) (by omega)
        have h13_eq : v1 (a + ⟨13, by omega⟩) = v1 a := by
          apply h2 (a + ⟨13, by omega⟩)
          refine ⟨?_, ?_, hneq_a, ?_⟩
          · intro h; have : (⟨s, by omega⟩ : Fin 14) = ⟨13, by omega⟩ := by
              have := congrArg (· - a) h; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
            have : s = 13 := congrArg Fin.val this; omega
          · intro h; have : (⟨13, by omega⟩ : Fin 14) = 0 := by simpa using congrArg (· - a) h
            have : (13 : ℕ) = 0 := congrArg Fin.val this; omega
          · have hsub1 : (a + ⟨13, by omega⟩) - (a + ⟨s, by omega⟩) = ⟨13 - s, by omega⟩ := by
              have : (a + ⟨13, by omega⟩) - (a + ⟨s, by omega⟩) = (⟨13, by omega⟩ : Fin 14) - ⟨s, by omega⟩ := by abel
              rw [this]; ext; rw [fin14_sub_val]; simp; omega
            have hsub2 : a - (a + ⟨s, by omega⟩) = ⟨14 - s, by omega⟩ := by
              have : a - (a + ⟨s, by omega⟩) = (0 : Fin 14) - ⟨s, by omega⟩ := by abel
              rw [this]; ext; rw [fin14_sub_val]; simp; omega
            rw [hsub1, hsub2]; simp; omega
        have hza0 : orient (v1 j) (v1 (j + 1)) (v1 a) = 0 := by
          have := hza 0 (by omega); simpa using this
        rw [h13_eq, hza0] at h13_pos; linarith
    -- Scale orient (v1 a) (v1 (a + s)) by positive t from orient (v1 j) (v1 (j + 1))!
    have hza0 : orient (v1 j) (v1 (j + 1)) (v1 a) = 0 := by
      have := hza 0 (by omega); simpa using this
    obtain ⟨t, htvec, htsc⟩ := orient_collinear_scale hne1 hza0 (hza s le_rfl)
    have ht_pos : 0 < t := by
      have h13_p := hstra 13 (by omega) (by omega)
      have hcy : CyclicOrder a (a + ⟨s, by omega⟩) (a + ⟨13, by omega⟩) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; have : (⟨s, by omega⟩ : Fin 14) = 0 := by have := congrArg (· - a) h.symm; simp at this; exact Fin.ext this
          have : s = 0 := congrArg Fin.val this; omega
        · intro h; have : (⟨s, by omega⟩ : Fin 14) = ⟨13, by omega⟩ := by
            have := congrArg (· - a) h; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
          have : s = 13 := congrArg Fin.val this; omega
        · intro h; have : (⟨13, by omega⟩ : Fin 14) = 0 := by simpa using congrArg (· - a) h
          have : (13 : ℕ) = 0 := congrArg Fin.val this; omega
        · simp [add_sub_cancel_left]; omega
      have hnn := hca1.1 _ _ _ hcy
      rw [htsc (v1 (a + ⟨13, by omega⟩))] at hnn
      have hne0 : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at htvec
        exact hne_ends (sub_eq_zero.mp htvec).symm
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnn h13_p) (Ne.symm hne0)
    have hza' : ∀ (r : ℕ) (hr : r ≤ s), orient (v1 a) (v1 (a + ⟨s, by omega⟩)) (v1 (a + ⟨r, by omega⟩)) = 0 :=
      fun r hr => by rw [htsc, hza r hr, mul_zero]
    have hstra' : ∀ (r : ℕ) (_hsr : s < r) (hr14 : r < 14),
        0 < orient (v1 a) (v1 (a + ⟨s, by omega⟩)) (v1 (a + ⟨r, hr14⟩)) :=
      fun r h1 h2 => by rw [htsc]; exact mul_pos ht_pos (hstra r h1 h2)
    obtain ⟨w, hw_ca, hw_gt⟩ := parabola_bump hca1 (by linarith) a s hs2 hs13 hne_ends hza' hstra'
    linarith [hmax w hw_ca]
  -- Now split: either v i0 ≠ v (i0 + 1) (direct!), or v i0 = v (i0 + 1) (shift duplicate to edge j!)
  by_cases hne0 : v i0 ≠ v (i0 + 1)
  · exact hkill_line v hca rfl i0 k0 hk1 hk2 hne0 hzero0
  · push Not at hne0
    obtain ⟨j, hjne⟩ := hex_edge
    have hij : i0 ≠ j := fun h => hjne (h ▸ hne0)
    set d : ℕ := (j - (i0 + 1)).val
    have hd12 : d ≤ 12 := by
      have hne13_fin : j - (i0 + 1) ≠ 13 := by
        intro h
        apply hij
        have h1 : j = 13 + (i0 + 1) := by simpa using congrArg (· + (i0 + 1)) h
        have h2 : (13 + 1 : Fin 14) = 0 := by decide
        have h3 : j = i0 := by
          calc j = 13 + (i0 + 1) := h1
            _ = i0 + (13 + 1) := by abel
            _ = i0 := by rw [h2, add_zero]
        exact h3.symm
      have hd_lt := (j - (i0 + 1)).isLt
      have hne13 : (j - (i0 + 1)).val ≠ 13 := fun e => hne13_fin (Fin.ext e)
      omega
    -- Shift map f: removes index i0 + 1 (since v i0 = v (i0 + 1)) and duplicates index j!
    let f : Fin 14 → Fin 14 := fun x => if (x - (i0 + 1)).val < d then x + 1 else x
    let v1 : Fin 14 → Pt := fun x => v (f x)
    have hf_mon : ∀ x : Fin 14, (f x - (i0 + 1)).val =
        if (x - (i0 + 1)).val < d then (x - (i0 + 1)).val + 1 else (x - (i0 + 1)).val := by
      intro x; dsimp [f]
      split_ifs with h
      · have : x + 1 - (i0 + 1) = (x - (i0 + 1)) + 1 := by abel
        rw [this]; change ((x - (i0 + 1)).val + 1) % 14 = _; exact Nat.mod_eq_of_lt (by omega)
      · rfl
    have hv1_cc : ClosedConvex v1 := by
      intro x y z hcy
      -- Monotone map in cyclic order starting at i0 + 1 preserves CyclicOrder weakly!
      by_cases hxy : f x = f y
      · simp [v1, hxy, orient_self_left]
      · by_cases hyz : f y = f z
        · simp [v1, hyz, orient_self_right]
        · by_cases hzx : f z = f x
          · simp [v1, hzx, orient_self_outer]
          · apply hca.1 (f x) (f y) (f z)
            refine ⟨hxy, hyz, hzx, ?_⟩
            have h1 := hcy.2.2.2
            have hs1 : (y - x).val = ((y - (i0 + 1)).val + 14 - (x - (i0 + 1)).val) % 14 := by
              rw [show y - x = (y - (i0 + 1)) - (x - (i0 + 1)) by abel, fin14_sub_val]
            have hs2 : (z - x).val = ((z - (i0 + 1)).val + 14 - (x - (i0 + 1)).val) % 14 := by
              rw [show z - x = (z - (i0 + 1)) - (x - (i0 + 1)) by abel, fin14_sub_val]
            have hfs1 : (f y - f x).val = ((f y - (i0 + 1)).val + 14 - (f x - (i0 + 1)).val) % 14 := by
              rw [show f y - f x = (f y - (i0 + 1)) - (f x - (i0 + 1)) by abel, fin14_sub_val]
            have hfs2 : (f z - f x).val = ((f z - (i0 + 1)).val + 14 - (f x - (i0 + 1)).val) % 14 := by
              rw [show f z - f x = (f z - (i0 + 1)) - (f x - (i0 + 1)) by abel, fin14_sub_val]
            rw [hs1, hs2] at h1; rw [hfs1, hfs2]
            set ax := (x - (i0 + 1)).val; set ay := (y - (i0 + 1)).val; set az := (z - (i0 + 1)).val
            set fx := (f x - (i0 + 1)).val; set fy := (f y - (i0 + 1)).val; set fz := (f z - (i0 + 1)).val
            have hx14 : ax < 14 := (x - (i0 + 1)).isLt
            have hy14 : ay < 14 := (y - (i0 + 1)).isLt
            have hz14 : az < 14 := (z - (i0 + 1)).isLt
            have hfx14 : fx < 14 := (f x - (i0 + 1)).isLt
            have hfy14 : fy < 14 := (f y - (i0 + 1)).isLt
            have hfz14 : fz < 14 := (f z - (i0 + 1)).isLt
            have hne_xy : fx ≠ fy := fun e => hxy (by
              have : f x - (i0 + 1) = f y - (i0 + 1) := Fin.ext e; simpa using congrArg (· + (i0 + 1)) this)
            have hne_yz : fy ≠ fz := fun e => hyz (by
              have : f y - (i0 + 1) = f z - (i0 + 1) := Fin.ext e; simpa using congrArg (· + (i0 + 1)) this)
            have hne_zx : fz ≠ fx := fun e => hzx (by
              have : f z - (i0 + 1) = f x - (i0 + 1) := Fin.ext e; simpa using congrArg (· + (i0 + 1)) this)
            have hmon : ∀ u w : Fin 14, (u - (i0 + 1)).val ≤ (w - (i0 + 1)).val →
                (f u - (i0 + 1)).val ≤ (f w - (i0 + 1)).val := by
              intro u w huw; rw [hf_mon u, hf_mon w]; split_ifs <;> omega
            have hlt_xy : ax < ay → fx < fy := fun h => lt_of_le_of_ne (hmon x y h.le) hne_xy
            have hlt_yx : ay < ax → fy < fx := fun h => lt_of_le_of_ne (hmon y x h.le) hne_xy.symm
            have hlt_yz : ay < az → fy < fz := fun h => lt_of_le_of_ne (hmon y z h.le) hne_yz
            have hlt_zy : az < ay → fz < fy := fun h => lt_of_le_of_ne (hmon z y h.le) hne_yz.symm
            have hlt_zx : az < ax → fz < fx := fun h => lt_of_le_of_ne (hmon z x h.le) hne_zx
            have hlt_xz : ax < az → fx < fz := fun h => lt_of_le_of_ne (hmon x z h.le) hne_zx.symm
            have hax_ne_ay : ax ≠ ay := fun e => hxy (by
              have : x = y := by have : x - (i0 + 1) = y - (i0 + 1) := Fin.ext e; simpa using congrArg (· + (i0 + 1)) this
              rw [this])
            have hay_ne_az : ay ≠ az := fun e => hyz (by
              have : y = z := by have : y - (i0 + 1) = z - (i0 + 1) := Fin.ext e; simpa using congrArg (· + (i0 + 1)) this
              rw [this])
            have haz_ne_ax : az ≠ ax := fun e => hzx (by
              have : z = x := by have : z - (i0 + 1) = x - (i0 + 1) := Fin.ext e; simpa using congrArg (· + (i0 + 1)) this
              rw [this])
            rcases lt_or_gt_of_ne hax_ne_ay with h12 | h21 <;>
            rcases lt_or_gt_of_ne hay_ne_az with h23 | h32 <;>
            rcases lt_or_gt_of_ne haz_ne_ax with h31 | h13 <;>
            first
            | omega
            | (have := hlt_xy h12; have := hlt_yz h23; have := hlt_xz (lt_trans h12 h23); omega)
            | (have := hlt_xy h12; have := hlt_zy h32; have := hlt_zx h31; omega)
            | (have := hlt_xy h12; have := hlt_zy h32; have := hlt_xz h13; omega)
            | (have := hlt_yx h21; have := hlt_yz h23; have := hlt_zx h31; omega)
            | (have := hlt_yx h21; have := hlt_yz h23; have := hlt_xz h13; omega)
            | (have := hlt_yx h21; have := hlt_zy h32; have := hlt_zx h31; omega)
    have hv1_hit : ∀ m : Fin 14, ∃ x : Fin 14, v1 x = v m := by
      intro m
      by_cases hm : m = i0 + 1
      · refine ⟨i0, ?_⟩
        have hi0_val : (i0 - (i0 + 1)).val = 13 := by
          have : i0 - (i0 + 1) = 13 := by
            have : i0 - (i0 + 1) = -1 := by abel
            rw [this]; decide
          simp [this]
        have hni : ¬((i0 - (i0 + 1)).val < d) := by omega
        have h13 : ¬(13 < d) := by omega
        simp [v1, f, hi0_val, h13, hm, hne0]
      · by_cases hmd : (m - (i0 + 1)).val ≤ d
        · refine ⟨m - 1, ?_⟩
          have hm0 : 0 < (m - (i0 + 1)).val := by
            by_contra h0; apply hm
            have : m - (i0 + 1) = 0 := Fin.ext (by omega)
            simpa using congrArg (· + (i0 + 1)) this
          have hsub : ((m - 1) - (i0 + 1)).val = (m - (i0 + 1)).val - 1 := by
            have : m - 1 - (i0 + 1) = (m - (i0 + 1)) - 1 := by abel
            rw [this, fin14_sub_val]; have := (m - (i0 + 1)).isLt; omega
          have hlt : ((m - 1) - (i0 + 1)).val < d := by omega
          simp [v1, f, hlt]
        · exact ⟨m, by simp [v1, f, show ¬((m - (i0 + 1)).val < d) by omega]⟩
    have hv1_diam : HasUnitDiameter v1 := by
      refine ⟨fun x y => hca.2.1 (f x) (f y), ?_⟩
      rcases hca.2.2 with ⟨a1, b1, hab1⟩
      obtain ⟨x1, hx1⟩ := hv1_hit a1
      obtain ⟨y1, hy1⟩ := hv1_hit b1
      exact ⟨x1, y1, by rw [hx1, hy1, hab1]⟩
    have hv1_area : area v1 = area v := by
      -- Compare shoelace sums reindexed by offset r from i0 + 1
      unfold area; congr 1
      let g : Fin 14 → ℝ := fun x => (v x) 0 * (v (x + 1)) 1 - (v (x + 1)) 0 * (v x) 1
      let g1 : Fin 14 → ℝ := fun x => (v1 x) 0 * (v1 (x + 1)) 1 - (v1 (x + 1)) 0 * (v1 x) 1
      have hre1 : ∑ x : Fin 14, g1 x = ∑ r : Fin 14, g1 ((i0 + 1) + r) :=
        (Equiv.sum_comp (Equiv.addLeft (i0 + 1)) g1).symm
      have hre0 : ∑ x : Fin 14, g x = ∑ r : Fin 14, g ((i0 + 1) + r) :=
        (Equiv.sum_comp (Equiv.addLeft (i0 + 1)) g).symm
      rw [hre1, hre0]
      -- For r < d - 1: g1(i0+1+r) = g(i0+1+(r+1))
      -- For r = d - 1 (when d ≥ 1): g1(i0+1+(d-1)) = 0, and g(i0+1+13) = g(i0) = 0!
      -- For r = 13: g1(i0) = v i0 × v (i0+2) (if d ≥ 1) = v (i0+1) × v (i0+2) = g(i0+1+0)!
      by_cases hd0 : d = 0
      · congr 1; ext r; simp [g1, g, v1, f, hd0]
      · -- Define bijection σ on Fin 14 matching nonzero terms:
        -- r < d - 1 ↦ r + 1; r = d - 1 ↦ 13; r = 13 ↦ 0; d ≤ r < 13 ↦ r
        let σ : Fin 14 ≃ Fin 14 :=
          { toFun := fun r =>
              if r.val + 1 < d then r + 1
              else if r.val + 1 = d then ⟨13, by omega⟩
              else if r.val = 13 then 0
              else r
            invFun := fun r =>
              if r.val = 0 then ⟨13, by omega⟩
              else if r.val < d then r - 1
              else if r.val = 13 then ⟨d - 1, by omega⟩
              else r
            left_inv := fun r => by
              have hr := r.isLt
              dsimp only
              by_cases h1 : r.val + 1 < d
              · have hne0 : (r + 1).val ≠ 0 := by change (r.val + 1) % 14 ≠ 0; omega
                have hlt : (r + 1).val < d := by change (r.val + 1) % 14 < d; omega
                rw [if_pos h1, if_neg hne0, if_pos hlt]; abel
              · by_cases h2 : r.val + 1 = d
                · rw [if_neg h1, if_pos h2,
                    if_neg (show ¬((⟨13, by omega⟩ : Fin 14).val = 0) by simp),
                    if_neg (show ¬((⟨13, by omega⟩ : Fin 14).val < d) by simp; omega),
                    if_pos (show (⟨13, by omega⟩ : Fin 14).val = 13 from rfl)]
                  ext; simp; omega
                · by_cases h3 : r.val = 13
                  · rw [if_neg h1, if_neg h2, if_pos h3,
                      if_pos (show (0 : Fin 14).val = 0 from rfl)]
                    ext; simp; omega
                  · rw [if_neg h1, if_neg h2, if_neg h3,
                      if_neg (show ¬(r.val = 0) by omega),
                      if_neg (show ¬(r.val < d) by omega), if_neg h3]
            right_inv := fun r => by
              have hr := r.isLt
              dsimp only
              by_cases h1 : r.val = 0
              · rw [if_pos h1,
                  if_neg (show ¬((⟨13, by omega⟩ : Fin 14).val + 1 < d) by simp; omega),
                  if_neg (show ¬((⟨13, by omega⟩ : Fin 14).val + 1 = d) by simp; omega),
                  if_pos (show (⟨13, by omega⟩ : Fin 14).val = 13 from rfl)]
                ext; simp; omega
              · by_cases h2 : r.val < d
                · have hval : (r - 1).val = r.val - 1 := by rw [fin14_sub_val]; omega
                  rw [if_neg h1, if_pos h2, if_pos (show (r - 1).val + 1 < d by omega)]; abel
                · by_cases h3 : r.val = 13
                  · rw [if_neg h1, if_neg h2, if_pos h3,
                      if_neg (show ¬((⟨d - 1, by omega⟩ : Fin 14).val + 1 < d) by simp; omega),
                      if_pos (show (⟨d - 1, by omega⟩ : Fin 14).val + 1 = d by simp; omega)]
                    ext; simp; omega
                  · rw [if_neg h1, if_neg h2, if_neg h3,
                      if_neg (show ¬(r.val + 1 < d) by omega),
                      if_neg (show ¬(r.val + 1 = d) by omega), if_neg h3] }
        rw [← Equiv.sum_comp σ (fun r => g ((i0 + 1) + r))]
        apply Finset.sum_congr rfl
        intro r _
        have hr := r.isLt
        have hval_r : (((i0 + 1) + r) - (i0 + 1)).val = r.val := by simp [add_sub_cancel_left]
        have hval_r1 : (((i0 + 1) + r + 1) - (i0 + 1)).val = (r.val + 1) % 14 := by
          have : (i0 + 1) + r + 1 - (i0 + 1) = r + 1 := by abel
          rw [this]; rfl
        dsimp only [σ, Equiv.coe_fn_mk]
        split_ifs with h1 h2 h3
        · -- r + 1 < d
          have hf1 : f ((i0 + 1) + r) = (i0 + 1) + (r + 1) := by
            simp only [f, hval_r, show r.val < d by omega, ↓reduceIte]; abel
          have hf2 : f ((i0 + 1) + r + 1) = (i0 + 1) + (r + 1) + 1 := by
            simp only [f, hval_r1, Nat.mod_eq_of_lt (show r.val + 1 < 14 by omega), h1, ↓reduceIte]; abel
          simp only [g1, g, v1, hf1, hf2]
        · -- r + 1 = d: both sides are 0!
          have hf1 : f ((i0 + 1) + r) = (i0 + 1) + r + 1 := by
            simp only [f, hval_r, show r.val < d by omega, ↓reduceIte]
          have hf2 : f ((i0 + 1) + r + 1) = (i0 + 1) + r + 1 := by
            simp only [f, hval_r1, Nat.mod_eq_of_lt (show r.val + 1 < 14 by omega),
              show ¬(r.val + 1 < d) by omega, ↓reduceIte]
          have hi0_eq : (i0 + 1) + ⟨13, by omega⟩ = i0 := by
            have : (1 + 13 : Fin 14) = 0 := by decide
            rw [add_assoc]; change i0 + (1 + 13) = i0; rw [this, add_zero]
          simp only [g1, g, v1, hf1, hf2, hi0_eq, hne0]; ring
        · -- r = 13: g1(i0) = g(i0+1)
          have hr13 : r = ⟨13, by omega⟩ := Fin.ext h3
          have hi0_eq : (i0 + 1) + r = i0 := by
            rw [hr13]; have : (1 + 13 : Fin 14) = 0 := by decide
            rw [add_assoc]; change i0 + (1 + 13) = i0; rw [this, add_zero]
          have hf1 : f ((i0 + 1) + r) = i0 := by
            dsimp only [f]; rw [hval_r, h3, if_neg (by omega), hi0_eq]
          have hf2 : f ((i0 + 1) + r + 1) = (i0 + 1) + 1 := by
            have h0 : ((i0 + 1) + r + 1 - (i0 + 1)).val = 0 := by rw [hval_r1, h3]
            dsimp only [f]; rw [h0, if_pos (by omega), hi0_eq]
          simp only [g1, g, v1, hf1, hf2, hne0, add_zero]
        · -- d ≤ r < 13: unchanged!
          have hf1 : f ((i0 + 1) + r) = (i0 + 1) + r := by
            simp only [f, hval_r, show ¬(r.val < d) by omega, ↓reduceIte]
          have hf2 : f ((i0 + 1) + r + 1) = (i0 + 1) + r + 1 := by
            simp only [f, hval_r1, Nat.mod_eq_of_lt (show r.val + 1 < 14 by omega),
              show ¬(r.val + 1 < d) by omega, ↓reduceIte]
          simp only [g1, g, v1, hf1, hf2]
    -- Now in v1, v1 (j - 1) = v1 j ≠ v1 (j + 1)!
    have hv1_j : v1 j = v j := by
      have hnd : ¬((j - (i0 + 1)).val < d) := by omega
      dsimp only [v1, f]; rw [if_neg hnd]
    have hv1_j1 : v1 (j + 1) = v (j + 1) := by
      have hval : ((j + 1) - (i0 + 1)).val = d + 1 := by
        have : j + 1 - (i0 + 1) = (j - (i0 + 1)) + 1 := by abel
        rw [this]; change (d + 1) % 14 = _; exact Nat.mod_eq_of_lt (by omega)
      have hnd : ¬(((j + 1) - (i0 + 1)).val < d) := by omega
      dsimp only [v1, f]; rw [if_neg hnd]
    have hv1_jm1 : v1 (j - 1) = v j := by
      by_cases hd0 : d = 0
      · have hj_eq : j = i0 + 1 := by
          have : j - (i0 + 1) = 0 := Fin.ext hd0; simpa using congrArg (· + (i0 + 1)) this
        have hjm : j - 1 = i0 := by rw [hj_eq]; abel
        dsimp only [v1, f]; rw [if_neg (by omega), hjm, hj_eq, hne0]
      · have hval : ((j - 1) - (i0 + 1)).val = d - 1 := by
          have : j - 1 - (i0 + 1) = (j - (i0 + 1)) - 1 := by abel
          rw [this, fin14_sub_val]; omega
        have hlt : ((j - 1) - (i0 + 1)).val < d := by omega
        dsimp only [v1, f]; rw [if_pos hlt]; simp
    have hjm1_ne_j : j - 1 ≠ j := by
      intro h; have : (-1 : Fin 14) = 0 := by simpa [sub_eq_add_neg] using congrArg (· - j) h
      exact absurd this (by decide)
    have hjm1_ne_j1 : j - 1 ≠ j + 1 := by
      intro h; have : (-1 : Fin 14) = 1 := by
        have := congrArg (· - j) h; rwa [sub_sub_cancel_left, add_sub_cancel_left] at this
      exact absurd this (by decide)
    exact hkill_line v1 ⟨hv1_cc, hv1_diam⟩ hv1_area j (j - 1) hjm1_ne_j hjm1_ne_j1
      (by rwa [hv1_j, hv1_j1]) (by rw [hv1_jm1, hv1_j, orient_self_outer])

/-!
## Helper Section 6 (Step 4): Diameter Graph Structure (Thrackle, Connectedness, Core Degree ≤ 2)
-/

/-- Strict triangle inequality from nonzero `orient`. -/
lemma strict_triangle_ineq {x y z : Pt} (h : orient x y z ≠ 0) :
    dist x z < dist x y + dist y z := by
  have hsq : dist x z ^ 2 < (dist x y + dist y z) ^ 2 := by
    set ax := x 0 - y 0; set ay := x 1 - y 1
    set bx := z 0 - y 0; set by_ := z 1 - y 1
    have hdx : dist x y ^ 2 = ax ^ 2 + ay ^ 2 := dist_sq_eq x y
    have hdz : dist y z ^ 2 = bx ^ 2 + by_ ^ 2 := by rw [dist_comm]; exact dist_sq_eq z y
    have hdxz : dist x z ^ 2 = (ax - bx) ^ 2 + (ay - by_) ^ 2 := by
      rw [dist_sq_eq]; ring
    have hor : orient x y z = -(ax * by_ - ay * bx) := by simp [orient, ax, ay, bx, by_]; ring
    have hlag : (ax * bx + ay * by_) ^ 2 + (ax * by_ - ay * bx) ^ 2 =
        (ax ^ 2 + ay ^ 2) * (bx ^ 2 + by_ ^ 2) := by ring
    have hprod_lt : -(ax * bx + ay * by_) < dist x y * dist y z := by
      have hsq_lt : (-(ax * bx + ay * by_)) ^ 2 < (dist x y * dist y z) ^ 2 := by
        have hne_det : ax * by_ - ay * bx ≠ 0 := by intro h0; apply h; rw [hor, h0, neg_zero]
        have hpos : 0 < (ax * by_ - ay * bx) ^ 2 := sq_pos_of_ne_zero hne_det
        rw [mul_pow, hdx, hdz]
        linarith
      nlinarith only [hsq_lt, mul_nonneg (dist_nonneg (x := x) (y := y)) (dist_nonneg (x := y) (y := z))]
    nlinarith only [hdx, hdz, hdxz, hprod_lt]
  nlinarith only [hsq, dist_nonneg (x := x) (y := z), dist_nonneg (x := x) (y := y),
    dist_nonneg (x := y) (y := z)]

/-- Strict convex quadrilateral inequality: for CCW convex quad `a, b, c, d`,
`dist a b + dist c d < dist a c + dist b d`. -/
lemma quad_diag_gt {a b c d : Pt}
    (habc : 0 < orient a b c) (hacd : 0 < orient a c d)
    (hbcd : 0 < orient b c d) (habd : 0 < orient a b d) :
    dist a b + dist c d < dist a c + dist b d := by
  have hden1 : 0 < orient a b d + orient b c d := by linarith
  let s : ℝ := orient a b d / (orient a b d + orient b c d)
  have hs0 : 0 < s := div_pos habd hden1
  have hs1 : s < 1 := by rw [div_lt_one hden1]; linarith
  let p : Pt := a + s • (c - a)
  have hdist_ac : dist a p + dist p c = dist a c := by
    have h1 : dist a p = s * dist a c := by
      have : dist a p ^ 2 = (s * dist a c) ^ 2 := by
        rw [dist_sq_eq, mul_pow, dist_sq_eq]; simp [p]; ring
      nlinarith only [this, dist_nonneg (x := a) (y := p), mul_nonneg hs0.le (dist_nonneg (x := a) (y := c))]
    have h2 : dist p c = (1 - s) * dist a c := by
      have : dist p c ^ 2 = ((1 - s) * dist a c) ^ 2 := by
        rw [dist_sq_eq, mul_pow, dist_sq_eq]; simp [p]; ring
      nlinarith only [this, dist_nonneg (x := p) (y := c), mul_nonneg (by linarith : 0 ≤ 1 - s) (dist_nonneg (x := a) (y := c))]
    linarith
  have hden2 : 0 < orient a b c + orient a c d := by linarith
  let t : ℝ := orient a b c / (orient a b c + orient a c d)
  have ht0 : 0 < t := div_pos habc hden2
  have ht1 : t < 1 := by rw [div_lt_one hden2]; linarith
  have hp_eq : p = b + t • (d - b) := by
    have harea_eq : orient a b d + orient b c d = orient a b c + orient a c d := by
      simp only [orient]; ring
    ext j
    simp only [p, s, t, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [← harea_eq]
    field_simp [hden1.ne']
    fin_cases j
    · dsimp only [Fin.isValue]; simp only [Fin.mk_zero, orient]; ring
    · dsimp only [Fin.isValue]; simp only [Fin.mk_one, orient]; ring
  have hdist_bd : dist b p + dist p d = dist b d := by
    rw [hp_eq]
    have h1 : dist b (b + t • (d - b)) = t * dist b d := by
      have : dist b (b + t • (d - b)) ^ 2 = (t * dist b d) ^ 2 := by
        rw [dist_sq_eq, mul_pow, dist_sq_eq]; simp; ring
      nlinarith only [this, dist_nonneg (x := b) (y := b + t • (d - b)), mul_nonneg ht0.le (dist_nonneg (x := b) (y := d))]
    have h2 : dist (b + t • (d - b)) d = (1 - t) * dist b d := by
      have : dist (b + t • (d - b)) d ^ 2 = ((1 - t) * dist b d) ^ 2 := by
        rw [dist_sq_eq, mul_pow, dist_sq_eq]; simp; ring
      nlinarith only [this, dist_nonneg (x := b + t • (d - b)) (y := d),
        mul_nonneg (by linarith : 0 ≤ 1 - t) (dist_nonneg (x := b) (y := d))]
    linarith
  have hor_apb : orient a p b ≠ 0 := by
    have : orient a p b = -s * orient a b c := by simp [orient, p]; ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hs0.ne') habc.ne'
  have hor_cpd : orient c p d ≠ 0 := by
    have : orient c p d = -(1 - s) * orient a c d := by simp [orient, p]; ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr (by linarith)) hacd.ne'
  have htri1 := strict_triangle_ineq hor_apb
  have htri2 := strict_triangle_ineq hor_cpd
  rw [dist_comm p b] at htri1
  rw [dist_comm c p] at htri2
  linarith

/-- Thrackle property: in a convex unit-diameter 14-gon, two disjoint unit-distance edges
`(a, b)` and `(c, d)` cannot appear in non-crossing cyclic order `a < b < c < d`. -/
lemma thrackle_no_noncross {v : Fin 14 → Pt} (hv : Admissible v)
    {a b c d : Fin 14} (habc : CyclicOrder a b c) (hacd : CyclicOrder a c d)
    (hab : dist (v a) (v b) = 1) (hcd : dist (v c) (v d) = 1) : False := by
  have hbcd : CyclicOrder b c d := by
    have h1 := habc.2.2.2; have h2 := hacd.2.2.2
    refine ⟨habc.2.1, hacd.2.1, ?_, ?_⟩
    · intro h; subst h; exact lt_irrefl _ (lt_trans h1 h2)
    · have hs1 : (c - b).val = ((c - a).val + 14 - (b - a).val) % 14 := by
        rw [show c - b = (c - a) - (b - a) by abel, fin14_sub_val]
      have hs2 : (d - b).val = ((d - a).val + 14 - (b - a).val) % 14 := by
        rw [show d - b = (d - a) - (b - a) by abel, fin14_sub_val]
      rw [hs1, hs2]; have := (b - a).isLt; have := (c - a).isLt; have := (d - a).isLt; omega
  have habd : CyclicOrder a b d := cyclicOrder_trans habc hacd
  have hlt := quad_diag_gt
    (isConvex_to_cyclic hv.1 habc) (isConvex_to_cyclic hv.1 hacd)
    (isConvex_to_cyclic hv.1 hbcd) (isConvex_to_cyclic hv.1 habd)
  linarith [hv.2.1 a c, hv.2.1 b d]

/-- Every vertex of a convex unit-diameter maximizer has at least one unit-distance neighbor. -/
lemma deg_ge_one {v : Fin 14 → Pt} (hconv : IsConvexPolygon v) (hdiam : HasUnitDiameter v)
    (hmax : ∀ w, ClosedAdmissible w → area w ≤ area v) (i : Fin 14) :
    ∃ j : Fin 14, j ≠ i ∧ dist (v i) (v j) = 1 := by
  by_contra hno
  push Not at hno
  have hlt : ∀ j : Fin 14, j ≠ i → dist (v i) (v j) < 1 := fun j hj =>
    lt_of_le_of_ne (hdiam.1 i j) (hno j hj)
  let g : Pt := areaGrad v i
  have hg_ne : g ≠ 0 := areaGrad_ne_zero hconv i
  have hg_sq : 0 < g 0 * g 0 + g 1 * g 1 := by
    by_contra hle; push Not at hle
    have h0 : g 0 = 0 := by nlinarith
    have h1 : g 1 = 0 := by nlinarith
    exact hg_ne (by ext c; fin_cases c <;> simp [h0, h1])
  let perturb : ℝ → Fin 14 → Pt := fun ε => Function.update v i (v i + ε • g)
  have hp_cont : ∀ j : Fin 14, Continuous (fun ε : ℝ => perturb ε j) := fun j => by
    by_cases hj : j = i
    · subst hj
      have : (fun ε : ℝ => perturb ε j) = fun ε => v j + ε • g := by ext ε; simp [perturb]
      rw [this]; fun_prop
    · have : (fun ε : ℝ => perturb ε j) = fun _ => v j := by ext ε; simp [perturb, hj]
      rw [this]; exact continuous_const
  have hcont_o : ∀ a b : Fin 14, Continuous (fun ε : ℝ =>
      orient (perturb ε a) (perturb ε (a + 1)) (perturb ε b)) := by
    intro a b
    have hc : ∀ (j : Fin 14) (c : Fin 2), Continuous (fun ε : ℝ => (perturb ε j) c) :=
      fun j c => (EuclideanSpace.proj c).continuous.comp (hp_cont j)
    unfold orient
    exact (((hc (a + 1) 0).sub (hc a 0)).mul ((hc b 1).sub (hc a 1))).sub
      (((hc (a + 1) 1).sub (hc a 1)).mul ((hc b 0).sub (hc a 0)))
  have hopen_d : IsOpen { ε : ℝ | ∀ j : Fin 14, j ≠ i → dist (perturb ε i) (perturb ε j) < 1 } := by
    simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((hp_cont i).dist (hp_cont j)) continuous_const
  have hopen_o : IsOpen { ε : ℝ | ∀ a b : Fin 14, b ≠ a → b ≠ a + 1 →
      0 < orient (perturb ε a) (perturb ε (a + 1)) (perturb ε b) } := by
    simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const (hcont_o a b)
  have h0eq : perturb 0 = v := by ext j c; by_cases hj : j = i <;> simp [perturb, hj]
  have hmem0_d : (0 : ℝ) ∈ { ε : ℝ | ∀ j : Fin 14, j ≠ i → dist (perturb ε i) (perturb ε j) < 1 } := by
    intro j hj; rw [h0eq]; exact hlt j hj
  have hmem0_o : (0 : ℝ) ∈ { ε : ℝ | ∀ a b : Fin 14, b ≠ a → b ≠ a + 1 →
      0 < orient (perturb ε a) (perturb ε (a + 1)) (perturb ε b) } := by
    intro a b h1 h2; rw [h0eq]; exact hconv a b h1 h2
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hopen_d.inter hopen_o) 0 ⟨hmem0_d, hmem0_o⟩
  set ε := δ / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_in := hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)
  have hadm : Admissible (perturb ε) := by
    refine ⟨hε_in.2, ?_, ?_⟩
    · intro a b
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = a
        · subst hb; simp
        · exact (hε_in.1 b hb).le
      · by_cases hb : b = i
        · subst hb; rw [dist_comm]; exact (hε_in.1 a ha).le
        · simpa [perturb, ha, hb] using hdiam.1 a b
    · rcases hdiam.2 with ⟨a, b, hab⟩
      have ha : a ≠ i := by
        intro h; subst h
        by_cases hb : b = a
        · subst hb; simp at hab
        · linarith [hlt b hb]
      have hb : b ≠ i := by
        intro h; subst h
        rw [dist_comm] at hab; linarith [hlt a ha]
      exact ⟨a, b, by simpa [perturb, ha, hb] using hab⟩
  have harea_gt : area v < area (perturb ε) := by
    have := area_update_single v i (ε • g)
    have hrew : perturb ε = Function.update v i (v i + ε • g) := rfl
    rw [hrew, this]
    simp only [PiLp.smul_apply, smul_eq_mul]
    nlinarith
  linarith [hmax (perturb ε) (admissible_to_closed hadm)]

/-- Leaf orthogonality: if vertex `i` has unique unit-distance neighbor `j`, then
`v i - v j` is orthogonal to `v (i + 1) - v (i - 1)`. -/
lemma leaf_orthogonality {v : Fin 14 → Pt} (hconv : IsConvexPolygon v) (hdiam : HasUnitDiameter v)
    (hmax : ∀ w, ClosedAdmissible w → area w ≤ area v) (i j : Fin 14) (hji : j ≠ i)
    (huniq : ∀ k : Fin 14, k ≠ i → dist (v i) (v k) = 1 → k = j) :
    (v i 0 - v j 0) * (v (i + 1) 0 - v (i - 1) 0) +
    (v i 1 - v j 1) * (v (i + 1) 1 - v (i - 1) 1) = 0 := by
  let τ : Pt := mkPt (-(v i 1 - v j 1)) (v i 0 - v j 0)
  have hdot_eq : (areaGrad v i) 0 * τ 0 + (areaGrad v i) 1 * τ 1 =
      -((v i 0 - v j 0) * (v (i + 1) 0 - v (i - 1) 0) +
        (v i 1 - v j 1) * (v (i + 1) 1 - v (i - 1) 1)) / 2 := by
    simp [areaGrad, τ]; ring
  have hnonpos : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * ((areaGrad v i) 0 * τ 0 + (areaGrad v i) 1 * τ 1) ≤ 0 := by
    intro s hs
    by_contra hpos; push Not at hpos
    have hlt_other : ∀ k : Fin 14, k ≠ i → k ≠ j → dist (v i) (v k) < 1 := fun k hk1 hk2 =>
      lt_of_le_of_ne (hdiam.1 i k) fun heq => hk2 (huniq k hk1 heq)
    let rot : ℝ → Pt := fun t =>
      v j + Real.cos (s * t) • (v i - v j) + Real.sin (s * t) • τ
    let perturb : ℝ → Fin 14 → Pt := fun t => Function.update v i (rot t)
    have hrot_dist : ∀ t : ℝ, dist (rot t) (v j) = 1 := by
      intro t
      have hij : dist (v i) (v j) = 1 := by
        by_contra hne
        have h1 : ∀ k, k ≠ i → dist (v i) (v k) < 1 := fun k hk => by
          by_cases hkj : k = j
          · subst hkj; exact lt_of_le_of_ne (hdiam.1 i k) hne
          · exact hlt_other k hk hkj
        obtain ⟨k, hk1, hk2⟩ := deg_ge_one hconv hdiam hmax i
        exact absurd hk2 (h1 k hk1).ne
      have hsq : dist (rot t) (v j) ^ 2 = dist (v i) (v j) ^ 2 := by
        rw [dist_sq_eq, dist_sq_eq]
        simp only [rot, τ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          mkPt_zero, mkPt_one]
        have hp := Real.sin_sq_add_cos_sq (s * t)
        linear_combination ((v i 0 - v j 0) ^ 2 + (v i 1 - v j 1) ^ 2) * hp
      rw [hij] at hsq
      nlinarith [dist_nonneg (x := rot t) (y := v j)]
    have hderiv : HasDerivAt (fun t : ℝ => area (perturb t))
        (s * ((areaGrad v i) 0 * τ 0 + (areaGrad v i) 1 * τ 1)) 0 := by
      have heq_f : (fun t : ℝ => area (perturb t)) = fun t =>
          area v + ((areaGrad v i) 0 * (rot t - v i) 0 + (areaGrad v i) 1 * (rot t - v i) 1) := by
        ext t
        have := area_update_single v i (rot t - v i)
        simpa [perturb, add_sub_cancel] using this
      rw [heq_f]
      have hd_cos : HasDerivAt (fun t : ℝ => Real.cos (s * t)) 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ => s * t) s 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
        simpa using h1.cos
      have hd_sin : HasDerivAt (fun t : ℝ => Real.sin (s * t)) s 0 := by
        have h1 : HasDerivAt (fun t : ℝ => s * t) s 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
        simpa using h1.sin
      have hcoord : ∀ c : Fin 2, HasDerivAt (fun t : ℝ => (rot t - v i) c) (s * τ c) 0 := by
        intro c
        simp only [rot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 := ((hasDerivAt_const 0 (v j c)).add (hd_cos.mul_const (v i c - v j c))).add
          (hd_sin.mul_const (τ c))
        exact (h1.sub (hasDerivAt_const 0 (v i c))).congr_deriv (by ring)
      have hd_tot := (hasDerivAt_const 0 (area v)).add
        (((hcoord 0).const_mul (areaGrad v i 0)).add ((hcoord 1).const_mul (areaGrad v i 1)))
      exact hd_tot.congr_deriv (by ring)
    have hgt_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), area v < area (perturb t) := by
      have h0 : area (perturb 0) = area v := by
        have : perturb 0 = v := by ext k c; by_cases hk : k = i <;> simp [perturb, rot, hk]
        rw [this]
      rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
      have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun x hx => ne_of_gt hx
      have := (hderiv.eventually (lt_mem_nhds hpos)).filter_mono (nhdsWithin_mono 0 hsub_ioi)
      filter_upwards [this, self_mem_nhdsWithin] with t ht htpos
      simp only [Set.mem_Ioi] at htpos
      simp only [smul_eq_mul, h0, zero_add] at ht
      have : 0 < area (perturb t) - area v := by
        have := mul_pos htpos ht
        field_simp [htpos.ne'] at this; linarith
      linarith
    have hadm_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), Admissible (perturb t) := by
      have hrot_cont : Continuous rot := by unfold rot; fun_prop
      have hcont_o : ∀ a b : Fin 14, Continuous (fun t : ℝ =>
          orient (perturb t a) (perturb t (a + 1)) (perturb t b)) := by
        intro a b
        have hp : ∀ k : Fin 14, Continuous (fun t : ℝ => perturb t k) := fun k => by
          by_cases hk : k = i
          · subst hk; simpa [perturb] using hrot_cont
          · have : (fun t : ℝ => perturb t k) = fun _ => v k := by ext t; simp [perturb, hk]
            rw [this]; exact continuous_const
        have hc : ∀ (k : Fin 14) (c : Fin 2), Continuous (fun t : ℝ => (perturb t k) c) :=
          fun k c => (EuclideanSpace.proj c).continuous.comp (hp k)
        unfold orient
        exact (((hc (a + 1) 0).sub (hc a 0)).mul ((hc b 1).sub (hc a 1))).sub
          (((hc (a + 1) 1).sub (hc a 1)).mul ((hc b 0).sub (hc a 0)))
      have h0eq : perturb 0 = v := by ext k c; by_cases hk : k = i <;> simp [perturb, rot, hk]
      have ho_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ a b : Fin 14, b ≠ a → b ≠ a + 1 →
          0 < orient (perturb t a) (perturb t (a + 1)) (perturb t b) := by
        rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
        rw [Filter.eventually_all]; intro h1; rw [Filter.eventually_all]; intro h2
        exact (hcont_o a b).continuousAt.eventually (by dsimp only; rw [h0eq]; exact lt_mem_nhds (hconv a b h1 h2))
      have hd_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin 14, k ≠ i → k ≠ j →
          dist (rot t) (v k) < 1 := by
        have hrot0 : rot 0 = v i := by simp [rot]
        rw [Filter.eventually_all]; intro k; rw [Filter.eventually_all]; intro h1; rw [Filter.eventually_all]; intro h2
        exact (hrot_cont.dist continuous_const).continuousAt.eventually
          (by dsimp only; rw [hrot0]; exact gt_mem_nhds (hlt_other k h1 h2))
      filter_upwards [nhdsWithin_le_nhds (ho_ev.and hd_ev)] with t ⟨ht_o, ht_d⟩
      refine ⟨ht_o, ?_, ⟨i, j, by simp [perturb, hji, hrot_dist t]⟩⟩
      intro a b
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = a
        · subst hb; simp
        · by_cases hbj : b = j
          · subst hbj; simp [perturb, hji, (hrot_dist t).le]
          · simpa [perturb, hb] using (ht_d b hb hbj).le
      · by_cases hb : b = i
        · subst hb; rw [dist_comm]
          by_cases haj : a = j
          · subst haj; simp [perturb, hji, (hrot_dist t).le]
          · simpa [perturb, ha] using (ht_d a ha haj).le
        · simpa [perturb, ha, hb] using hdiam.1 a b
    obtain ⟨t, ht_area, ht_adm⟩ := (hgt_ev.and hadm_ev).exists
    linarith [hmax (perturb t) (admissible_to_closed ht_adm)]
  have h1 := hnonpos 1 (Or.inl rfl)
  have h2 := hnonpos (-1) (Or.inr rfl)
  linarith

/-- Connectedness of `diameterGraph v` for an edge-maximal closed-admissible maximizer `v`. -/
lemma graph_connected {v : Fin 14 → Pt} (hconv : IsConvexPolygon v) (hdiam : HasUnitDiameter v)
    (hmax : ∀ w, ClosedAdmissible w → area w ≤ area v)
    (hedgemax : ∀ w, ClosedAdmissible w → area v ≤ area w → edgeCount w ≤ edgeCount v) :
    (diameterGraph v).Connected := by
  refine ⟨fun a b => ?_⟩
  suffices hreach : ∀ x : Fin 14, (diameterGraph v).Reachable 0 x from
    (hreach a).symm.trans (hreach b)
  letI := Classical.decPred (fun x : Fin 14 => (diameterGraph v).Reachable 0 x)
  let S : Finset (Fin 14) := Finset.univ.filter (fun x => (diameterGraph v).Reachable 0 x)
  have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
  by_contra hnot; push Not at hnot
  obtain ⟨u, hu⟩ := hnot
  obtain ⟨c0, hc0⟩ := area_translate_subset v S (mkPt 1 0)
  let w : Pt := if 0 ≤ c0 then mkPt 1 0 else mkPt (-1) 0
  let c : ℝ := if 0 ≤ c0 then c0 else -c0
  have hc_nn : 0 ≤ c := by dsimp [c]; split_ifs with h <;> linarith
  have harea_t : ∀ t : ℝ, area (fun i => if i ∈ S then v i + t • w else v i) = area v + c * t := by
    intro t
    by_cases h : 0 ≤ c0
    · simpa [w, c, h] using hc0 t
    · have : (fun i => if i ∈ S then v i + t • mkPt (-1) 0 else v i) =
          (fun i => if i ∈ S then v i + (-t) • mkPt 1 0 else v i) := by
        ext i j; by_cases hi : i ∈ S <;> fin_cases j <;> simp [hi]
      simp only [w, c, h, ↓reduceIte]
      rw [this, hc0 (-t)]; ring
  let vt : ℝ → Fin 14 → Pt := fun t i => if i ∈ S then v i + t • w else v i
  have hcross_lt : ∀ i ∈ S, ∀ j ∉ S, dist (v i) (v j) < 1 := by
    intro i hi j hj
    apply lt_of_le_of_ne (hdiam.1 i j)
    intro heq
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    have hadj : (diameterGraph v).Adj i j := by
      simp [diameterGraph, SimpleGraph.fromRel_adj, hne, heq]
    have hi_r : (diameterGraph v).Reachable 0 i := (Finset.mem_filter.mp hi).2
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi_r.trans hadj.reachable⟩)
  let T : Set ℝ := { t | 0 ≤ t ∧
    ((∃ i ∈ S, ∃ j ∉ S, dist (vt t i) (vt t j) = 1) ∨
     (∃ a b : Fin 14, b ≠ a ∧ b ≠ a + 1 ∧ orient (vt t a) (vt t (a + 1)) (vt t b) = 0)) }
  have hT_ne : T.Nonempty := by
    have h0S : (0 : Fin 14) ∈ S := by simp [S]
    have huS : u ∉ S := by simp [S, hu]
    let f : ℝ → ℝ := fun t => dist (vt t 0) (vt t u)
    have hf_cont : Continuous f := by
      dsimp [f, vt]; simp only [h0S, huS, ↓reduceIte]; fun_prop
    have hf0 : f 0 < 1 := by simpa [f, vt] using hcross_lt 0 h0S u huS
    have hf2 : 1 ≤ f 2 := by
      have htri := dist_triangle (v 0 + (2 : ℝ) • w) (v u) (v 0)
      have h1 : dist (v 0 + (2 : ℝ) • w) (v 0) = 2 := by
        rw [dist_eq_sqrt]; dsimp [w]; split_ifs <;> simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : dist (v u) (v 0) ≤ 1 := by rw [dist_comm]; exact hdiam.1 0 u
      have hf2eq : f 2 = dist (v 0 + (2 : ℝ) • w) (v u) := by simp [f, vt, h0S, huS]
      linarith
    obtain ⟨t0, ht0_mem, ht0_eq⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hf_cont.continuousOn ⟨hf0.le, hf2⟩
    exact ⟨t0, ht0_mem.1, Or.inl ⟨0, h0S, u, huS, ht0_eq⟩⟩
  have hvt_c : ∀ j : Fin 14, Continuous (fun t : ℝ => vt t j) := fun j => by
    dsimp [vt]; split_ifs <;> fun_prop
  have hT_closed : IsClosed T := by
    have hc1 : IsClosed { t : ℝ | ∃ i ∈ S, ∃ j ∉ S, dist (vt t i) (vt t j) = 1 } := by
      have : { t : ℝ | ∃ i ∈ S, ∃ j ∉ S, dist (vt t i) (vt t j) = 1 } =
          ⋃ i : Fin 14, ⋃ (_ : i ∈ S), ⋃ j : Fin 14, ⋃ (_ : j ∉ S),
            { t : ℝ | dist (vt t i) (vt t j) = 1 } := by ext; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
        isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
          isClosed_eq ((hvt_c i).dist (hvt_c j)) continuous_const
    have hc2 : IsClosed { t : ℝ | ∃ a b : Fin 14, b ≠ a ∧ b ≠ a + 1 ∧
        orient (vt t a) (vt t (a + 1)) (vt t b) = 0 } := by
      have : { t : ℝ | ∃ a b : Fin 14, b ≠ a ∧ b ≠ a + 1 ∧
          orient (vt t a) (vt t (a + 1)) (vt t b) = 0 } =
          ⋃ a : Fin 14, ⋃ b : Fin 14, ⋃ (_ : b ≠ a), ⋃ (_ : b ≠ a + 1),
            { t : ℝ | orient (vt t a) (vt t (a + 1)) (vt t b) = 0 } := by ext; simp; tauto
      rw [this]
      exact isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b =>
        isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
          isClosed_eq (by
            have hcc : ∀ (j : Fin 14) (k : Fin 2), Continuous (fun t : ℝ => (vt t j) k) :=
              fun j k => (EuclideanSpace.proj k).continuous.comp (hvt_c j)
            unfold orient
            exact (((hcc (a + 1) 0).sub (hcc a 0)).mul ((hcc b 1).sub (hcc a 1))).sub
              (((hcc (a + 1) 1).sub (hcc a 1)).mul ((hcc b 0).sub (hcc a 0)))) continuous_const
    exact (isClosed_Ici (a := (0 : ℝ))).inter (hc1.union hc2)
  let tstar : ℝ := sInf T
  have htstar_mem : tstar ∈ T := hT_closed.csInf_mem hT_ne ⟨0, fun _ h => h.1⟩
  have htstar_pos : 0 < tstar := by
    apply lt_of_le_of_ne htstar_mem.1
    intro h0
    rcases htstar_mem.2 with ⟨i, hi, j, hj, heq⟩ | ⟨a, b, h1, h2, heq⟩
    · have : dist (v i) (v j) = 1 := by simpa [vt, ← h0] using heq
      linarith [hcross_lt i hi j hj]
    · have : orient (v a) (v (a + 1)) (v b) = 0 := by simpa [vt, ← h0] using heq
      linarith [hconv a b h1 h2]
  have hlt_good : ∀ t : ℝ, 0 ≤ t → t < tstar →
      (∀ i ∈ S, ∀ j ∉ S, dist (vt t i) (vt t j) < 1) ∧
      IsConvexPolygon (vt t) := by
    intro t ht0 htt
    constructor
    · intro i hi j hj
      by_contra hge; push Not at hge
      have h0 : dist (vt 0 i) (vt 0 j) < 1 := by simpa [vt] using hcross_lt i hi j hj
      have hcont : Continuous (fun s : ℝ => dist (vt s i) (vt s j)) := by
        dsimp [vt]; simp only [hi, hj, ↓reduceIte]; fun_prop
      obtain ⟨s, hs_m, hs_eq⟩ := intermediate_value_Icc ht0 hcont.continuousOn ⟨h0.le, hge⟩
      have hs_T : s ∈ T := ⟨hs_m.1, Or.inl ⟨i, hi, j, hj, hs_eq⟩⟩
      linarith [csInf_le ⟨0, fun _ h => h.1⟩ hs_T, hs_m.2]
    · intro a b h1 h2
      by_contra hle; push Not at hle
      have h0 : 0 < orient (vt 0 a) (vt 0 (a + 1)) (vt 0 b) := by simpa [vt] using hconv a b h1 h2
      have hcont : Continuous (fun s : ℝ => orient (vt s a) (vt s (a + 1)) (vt s b)) := by
        have hcc : ∀ (j : Fin 14) (k : Fin 2), Continuous (fun s : ℝ => (vt s j) k) :=
          fun j k => (EuclideanSpace.proj k).continuous.comp (hvt_c j)
        unfold orient
        exact (((hcc (a + 1) 0).sub (hcc a 0)).mul ((hcc b 1).sub (hcc a 1))).sub
          (((hcc (a + 1) 1).sub (hcc a 1)).mul ((hcc b 0).sub (hcc a 0)))
      obtain ⟨s, hs_m, hs_eq⟩ := intermediate_value_Icc' ht0 hcont.continuousOn ⟨hle, h0.le⟩
      have hs_T : s ∈ T := ⟨hs_m.1, Or.inr ⟨a, b, h1, h2, hs_eq⟩⟩
      linarith [csInf_le ⟨0, fun _ h => h.1⟩ hs_T, hs_m.2]
  have hinternal : ∀ i j : Fin 14, (i ∈ S ↔ j ∈ S) → dist (vt tstar i) (vt tstar j) = dist (v i) (v j) := by
    intro i j hij
    dsimp [vt]
    by_cases hi : i ∈ S
    · have hj : j ∈ S := hij.mp hi; simp [hi, hj]
    · have hj : j ∉ S := fun h => hi (hij.mpr h); simp [hi, hj]
  have htend : Filter.Tendsto (fun n : ℕ => tstar - tstar / ((n : ℝ) + 2)) Filter.atTop (nhds tstar) := by
    have : Filter.Tendsto (fun n : ℕ => tstar / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub this
  have hca_star : ClosedAdmissible (vt tstar) := by
    refine ⟨fun a b c hcyc => ?_, ?_, ?_⟩
    · have hcont : Continuous (fun s : ℝ => orient (vt s a) (vt s b) (vt s c)) := by
        have hcc : ∀ (j : Fin 14) (k : Fin 2), Continuous (fun s : ℝ => (vt s j) k) :=
          fun j k => (EuclideanSpace.proj k).continuous.comp (hvt_c j)
        unfold orient
        exact (((hcc b 0).sub (hcc a 0)).mul ((hcc c 1).sub (hcc a 1))).sub
          (((hcc b 1).sub (hcc a 1)).mul ((hcc c 0).sub (hcc a 0)))
      apply ge_of_tendsto (hcont.continuousAt.tendsto.comp htend)
      filter_upwards with n
      have hpos_d : 0 < tstar / ((n : ℝ) + 2) := by positivity
      have hle_d : tstar / ((n : ℝ) + 2) ≤ tstar := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      exact (isConvex_to_cyclic (hlt_good _ (by linarith) (by linarith)).2 hcyc).le
    · intro i j
      by_cases hij : i ∈ S ↔ j ∈ S
      · rw [hinternal i j hij]; exact hdiam.1 i j
      · have hcont : Continuous (fun s : ℝ => dist (vt s i) (vt s j)) := (hvt_c i).dist (hvt_c j)
        apply le_of_tendsto (hcont.continuousAt.tendsto.comp htend)
        filter_upwards with n
        dsimp only [Function.comp_apply]
        have hpos_d : 0 < tstar / ((n : ℝ) + 2) := by positivity
        have hle_d : tstar / ((n : ℝ) + 2) ≤ tstar := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        by_cases hi : i ∈ S
        · have hj : j ∉ S := fun h => hij ⟨fun _ => h, fun _ => hi⟩
          exact ((hlt_good _ (by linarith) (by linarith)).1 i hi j hj).le
        · have hj : j ∈ S := by by_contra h; exact hij ⟨fun hh => absurd hh hi, fun hh => absurd hh h⟩
          rw [dist_comm]
          exact ((hlt_good _ (by linarith) (by linarith)).1 j hj i hi).le
    · obtain ⟨j, hjne, hjdist⟩ := deg_ge_one hconv hdiam hmax 0
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        SimpleGraph.Adj.reachable (by simp [diameterGraph, SimpleGraph.fromRel_adj, hjne.symm, hjdist])⟩
      exact ⟨0, j, by rw [hinternal 0 j ⟨fun _ => hjS, fun _ => by simp [S]⟩, hjdist]⟩
  have harea_ge : area v ≤ area (vt tstar) := by
    have := harea_t tstar; dsimp [vt]; nlinarith
  have hmax_star : ∀ z, ClosedAdmissible z → area z ≤ area (vt tstar) := fun z hz =>
    (hmax z hz).trans harea_ge
  have hconv_star : IsConvexPolygon (vt tstar) := closed_maximizer_isConvex hca_star hmax_star
  -- Thus Or.inr in htstar_mem.2 is impossible, so there is a new cross edge (i, j)!
  rcases htstar_mem.2 with ⟨i, hi, j, hj, hij_eq⟩ | ⟨a, b, h1, h2, hor0⟩
  · -- edgeCount (vt tstar) > edgeCount v, contradicting hedgemax!
    have hsub : ∀ p1 p2 : Fin 14, p1 < p2 → dist (v p1) (v p2) = 1 → dist (vt tstar p1) (vt tstar p2) = 1 := by
      intro p1 p2 _ hp
      have hsame : p1 ∈ S ↔ p2 ∈ S := by
        constructor
        · intro h1; by_contra h2; linarith [hcross_lt p1 h1 p2 h2]
        · intro h2; by_contra h1; rw [dist_comm] at hp; linarith [hcross_lt p2 h2 p1 h1]
      rw [hinternal p1 p2 hsame, hp]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    have hlt_ec : edgeCount v < edgeCount (vt tstar) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact edgeCount_lt_of_subset hsub hlt (hcross_lt i hi j hj).ne hij_eq
      · exact edgeCount_lt_of_subset hsub hgt (by rw [dist_comm]; exact (hcross_lt i hi j hj).ne)
          (by rw [dist_comm]; exact hij_eq)
    linarith [hedgemax (vt tstar) hca_star harea_ge]
  · linarith [hconv_star a b h1 h2]


/-- Star elimination: `K_{1, 13}` cannot be the diameter graph of a convex maximizer. -/
lemma star_elim {v : Fin 14 → Pt} (hconv : IsConvexPolygon v) (hdiam : HasUnitDiameter v)
    (hmax : ∀ w, ClosedAdmissible w → area w ≤ area v) (u : Fin 14)
    (hstar : ∀ a b : Fin 14, a ≠ b → dist (v a) (v b) = 1 → a = u ∨ b = u) : False := by
  have hne1 : u + 1 ≠ u := by
    intro h; have : (1 : Fin 14) = 0 := by simpa using congrArg (· - u) h
    exact absurd this (by decide)
  have hne2 : u + 2 ≠ u := by
    intro h; have : (2 : Fin 14) = 0 := by
      have := congrArg (· - u) h; rw [show u + 2 - u = (2 : Fin 14) by abel] at this; simpa using this
    exact absurd this (by decide)
  have hd1 : dist (v (u + 1)) (v u) = 1 := by
    obtain ⟨k, hk1, hk2⟩ := deg_ge_one hconv hdiam hmax (u + 1)
    rcases hstar (u + 1) k hk1.symm hk2 with h | h
    · exact absurd h hne1
    · rw [h] at hk2; exact hk2
  have hd2 : dist (v (u + 2)) (v u) = 1 := by
    obtain ⟨k, hk1, hk2⟩ := deg_ge_one hconv hdiam hmax (u + 2)
    rcases hstar (u + 2) k hk1.symm hk2 with h | h
    · exact absurd h hne2
    · rw [h] at hk2; exact hk2
  have horth := leaf_orthogonality hconv hdiam hmax (u + 1) u hne1.symm (fun k hk1 hk2 => by
    rcases hstar (u + 1) k hk1.symm hk2 with h | h
    · exact absurd h hne1
    · exact h)
  have hsub1 : (u + 1) + 1 = u + 2 := by abel
  have hsub2 : (u + 1) - 1 = u := by abel
  rw [hsub1, hsub2] at horth
  have hsq : dist (v (u + 1)) (v (u + 2)) ^ 2 = 2 := by
    have h1 : dist (v (u + 1)) (v u) ^ 2 = 1 := by rw [hd1]; norm_num
    have h2 : dist (v (u + 2)) (v u) ^ 2 = 1 := by rw [hd2]; norm_num
    rw [dist_sq_eq] at h1 h2 ⊢
    linear_combination h1 + h2 - 2 * horth
  have hle : dist (v (u + 1)) (v (u + 2)) ^ 2 ≤ 1 := by
    have := hdiam.1 (u + 1) (u + 2)
    nlinarith [dist_nonneg (x := v (u + 1)) (y := v (u + 2))]
  linarith


/-!
## Helper Section 7: Step 4 Graph Trichotomy + C_13 Iso + Step 5 Reuleaux k-gon Elimination
(To be merged into `proof_wip.lean` after Milestone 1 compiles clean.)
-/

/-- Adjacency predicate for `diameterGraph v`. -/
def isAdj (v : Fin 14 → Pt) (a b : Fin 14) : Prop :=
  a ≠ b ∧ dist (v a) (v b) = 1

lemma isAdj_symm {v : Fin 14 → Pt} {a b : Fin 14} (h : isAdj v a b) : isAdj v b a :=
  ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩

lemma diameterGraph_adj_iff (v : Fin 14 → Pt) (a b : Fin 14) :
    (diameterGraph v).Adj a b ↔ isAdj v a b := by
  simp only [diameterGraph, SimpleGraph.fromRel_adj, isAdj, ne_eq]
  rw [dist_comm (v b) (v a), or_self]

/-- Core vertex: vertex of degree at least `2` in `diameterGraph v`. -/
def isCore (v : Fin 14 → Pt) (u : Fin 14) : Prop :=
  ∃ a b : Fin 14, a ≠ b ∧ isAdj v u a ∧ isAdj v u b

/-- Unified contiguous-neighborhood & middle-leaf lemma:
if `a, b` are neighbors of `u` with `u < a < c < b` in cyclic order, then EVERY neighbor of `c`
must equal `u` (hence `c` is a degree-1 leaf of `u`, and in particular `c` IS a neighbor of `u`!). -/
lemma between_neighbors_is_leaf {v : Fin 14 → Pt} (hv : Admissible v)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y)
    {u a c b : Fin 14} (hac : CyclicOrder u a c) (hcb : CyclicOrder u c b)
    (hua : isAdj v u a) (hub : isAdj v u b) :
    isAdj v u c ∧ ∀ d : Fin 14, isAdj v c d → d = u := by
  have huniq : ∀ d : Fin 14, isAdj v c d → d = u := by
    intro d hcd
    by_contra hdu
    have hab : CyclicOrder u a b := cyclicOrder_trans hac hcb
    have ha_lt_c : (a - u).val < (c - u).val := hac.2.2.2
    have hc_lt_b : (c - u).val < (b - u).val := hcb.2.2.2
    -- d ≠ a (else (a, c) and (u, b) are disjoint non-crossing edges)
    have hda : d ≠ a := by
      intro h; subst d
      have h1 : CyclicOrder a c b := cyclicOrder_of_sub_lt ha_lt_c hc_lt_b
      exact thrackle_no_noncross hv h1 (cyclicOrder_rot hab) (by rw [dist_comm]; exact hcd.2)
        (by rw [dist_comm]; exact hub.2)
    -- d ≠ b (else (c, b) and (u, a) are disjoint non-crossing edges)
    have hdb : d ≠ b := by
      intro h; subst h
      exact thrackle_no_noncross hv (cyclicOrder_rot hcb) (cyclicOrder_rot (cyclicOrder_rot hac))
        hcd.2 hua.2
    have hdu_pos : 0 < (d - u).val := by
      by_contra h0; apply hdu
      have : d - u = 0 := Fin.ext (by omega); simpa using congrArg (· + u) this
    have hda_ne : (d - u).val ≠ (a - u).val := fun e => hda (by
      have : d - u = a - u := Fin.ext e; simpa using congrArg (· + u) this)
    have hdc_ne : (d - u).val ≠ (c - u).val := fun e => hcd.1 (by
      have : d - u = c - u := Fin.ext e; simpa using (congrArg (· + u) this).symm)
    have hdb_ne : (d - u).val ≠ (b - u).val := fun e => hdb (by
      have : d - u = b - u := Fin.ext e; simpa using congrArg (· + u) this)
    -- (d, c) crosses (u, a) ⇒ (d - u).val < (a - u).val
    have hlt_a : (d - u).val < (a - u).val := by
      by_contra hge
      rcases lt_or_gt_of_ne hdc_ne with hdc_lt | hcd_lt
      · exact thrackle_no_noncross hv ⟨hac.1, fun e => hda e.symm, hdu, by omega⟩
          ⟨Ne.symm hdu, hcd.1.symm, hac.2.2.1, hdc_lt⟩ hua.2 (by rw [dist_comm]; exact hcd.2)
      · exact thrackle_no_noncross hv hac ⟨hac.2.2.1.symm, hcd.1, hdu, hcd_lt⟩ hua.2 hcd.2
    -- (d, c) crosses (u, b) ⇒ contradiction with d < c < b < u
    have h1 : CyclicOrder d c b := cyclicOrder_of_sub_lt (hlt_a.trans ha_lt_c) hc_lt_b
    have h2 : CyclicOrder d b u := cyclicOrder_of_sub_lt_origin hdu_pos ((hlt_a.trans ha_lt_c).trans hc_lt_b)
    exact thrackle_no_noncross hv h1 h2 (by rw [dist_comm]; exact hcd.2) (by rw [dist_comm]; exact hub.2)
  obtain ⟨d0, hd0⟩ := hdeg c
  have hd0u : d0 = u := huniq d0 hd0
  exact ⟨isAdj_symm (hd0u ▸ hd0), huniq⟩

/-- No vertex can have 3 distinct core neighbors. -/
lemma core_deg_le_two {v : Fin 14 → Pt} (hv : Admissible v)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y)
    {u a b c : Fin 14} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hua : isAdj v u a) (hub : isAdj v u b) (huc : isAdj v u c)
    (ha : isCore v a) (hb : isCore v b) (hc : isCore v c) : False := by
  have hmid : ∀ x m y : Fin 14, CyclicOrder u x m → CyclicOrder u m y →
      isAdj v u x → isAdj v u y → isCore v m → False := by
    intro x m y hxm hmy hux huy hm
    have huniq := (between_neighbors_is_leaf hv hdeg hxm hmy hux huy).2
    rcases hm with ⟨p, q, hpq, hmp, hmq⟩
    exact hpq ((huniq p hmp).trans (huniq q hmq).symm)
  have h1 : (a - u).val ≠ (b - u).val := fun e => hab (by
    have : a - u = b - u := Fin.ext e; simpa using congrArg (· + u) this)
  have h2 : (b - u).val ≠ (c - u).val := fun e => hbc (by
    have : b - u = c - u := Fin.ext e; simpa using congrArg (· + u) this)
  have h3 : (c - u).val ≠ (a - u).val := fun e => hca (by
    have : c - u = a - u := Fin.ext e; simpa using congrArg (· + u) this)
  rcases lt_or_gt_of_ne h1 with h12 | h21
  · rcases lt_or_gt_of_ne h2 with h23 | h32
    · exact hmid a b c ⟨hua.1, hab, hub.1.symm, h12⟩ ⟨hub.1, hbc, huc.1.symm, h23⟩ hua huc hb
    · rcases lt_or_gt_of_ne h3 with h31 | h13
      · exact hmid c a b ⟨huc.1, hca, hua.1.symm, h31⟩ ⟨hua.1, hab, hub.1.symm, h12⟩ huc hub ha
      · exact hmid a c b ⟨hua.1, hca.symm, huc.1.symm, h13⟩ ⟨huc.1, hbc.symm, hub.1.symm, h32⟩ hua hub hc
  · rcases lt_or_gt_of_ne h2 with h23 | h32
    · rcases lt_or_gt_of_ne h3 with h31 | h13
      · exact hmid b c a ⟨hub.1, hbc, huc.1.symm, h23⟩ ⟨huc.1, hca, hua.1.symm, h31⟩ hub hua hc
      · exact hmid b a c ⟨hub.1, hab.symm, hua.1.symm, h21⟩ ⟨hua.1, hca.symm, huc.1.symm, h13⟩ hub huc ha
    · exact hmid c b a ⟨huc.1, hbc.symm, hub.1.symm, h32⟩ ⟨hub.1, hab.symm, hua.1.symm, h21⟩ huc hua hb

/-- Every simple thrackle cycle `w : Fin k → Fin 14` (`3 ≤ k ≤ 14`) has `k` ODD, and when sorted
in CCW cyclic order as `p : Fin k → Fin 14`, every `p i` is adjacent to `p (i + q)` and `p (i + q + 1)`
where `q = (k - 1) / 2`. -/
lemma thrackle_cycle_odd_star {v : Fin 14 → Pt} (hv : Admissible v)
    {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hk14 : k ≤ 14) (w : Fin k → Fin 14)
    (hinj : Function.Injective w)
    (hadj : ∀ i : Fin k, isAdj v (w i) (w ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    (k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13) ∧
    ∃ p : Fin k → Fin 14,
      (∀ x : Fin 14, (∃ i : Fin k, p i = x) ↔ (∃ j : Fin k, w j = x)) ∧
      StrictMono (fun i : Fin k => (p i - p 0).val) ∧
      (∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k - 1) / 2) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k + 1) / 2) % k, Nat.mod_lt _ (by omega)⟩)) := by
  -- For any edge (a, b) of the cycle, the remaining k - 2 vertices along the cycle path
  -- strictly alternate sides of (a, b)!
  have hside_alt : ∀ (m : ℕ) (hm : m < k),
      let a := w ⟨m, hm⟩
      let b := w ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩
      ∀ r : ℕ, 2 ≤ r → r < k - 1 →
        (CyclicOrder a (w ⟨(m + r) % k, Nat.mod_lt _ (by omega)⟩) b ↔
         ¬CyclicOrder a (w ⟨(m + r + 1) % k, Nat.mod_lt _ (by omega)⟩) b) := by
    intro m hm a b r hr2 hrk
    set c := w ⟨(m + r) % k, Nat.mod_lt _ (by omega)⟩
    set d := w ⟨(m + r + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hab : isAdj v a b := hadj ⟨m, hm⟩
    have hcd : isAdj v c d := by
      have := hadj ⟨(m + r) % k, Nat.mod_lt _ (by omega)⟩
      have heq : ((m + r) % k + 1) % k = (m + r + 1) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simpa [c, d, heq] using this
    have hmod_add_k : ∀ x y : ℕ, x < k → y < k → (x + y) % k =
        if x + y < k then x + y else x + y - k := by
      intro x y hx hy
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hxy : (x + y) % k = ((x + y - k) + k) % k := congrArg (· % k) (by omega)
        rw [hxy, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hca : c ≠ a := fun h => by
      have hv := congrArg Fin.val (hinj h); dsimp at hv
      rw [hmod_add_k m r hm (by omega)] at hv; split_ifs at hv <;> omega
    have hcb : c ≠ b := fun h => by
      have hv := congrArg Fin.val (hinj h); dsimp at hv
      rw [hmod_add_k m r hm (by omega), hmod_add_k m 1 hm (by omega)] at hv; split_ifs at hv <;> omega
    have hda : d ≠ a := fun h => by
      have hv := congrArg Fin.val (hinj h); dsimp at hv
      rw [add_assoc, hmod_add_k m (r + 1) hm (by omega)] at hv; split_ifs at hv <;> omega
    have hdb : d ≠ b := fun h => by
      have hv := congrArg Fin.val (hinj h); dsimp at hv
      rw [add_assoc, hmod_add_k m (r + 1) hm (by omega), hmod_add_k m 1 hm (by omega)] at hv; split_ifs at hv <;> omega
    have hcd_ne : c ≠ d := hcd.1
    have hba : b ≠ a := hab.1.symm
    -- Disjoint edges (a, b) and (c, d) MUST cross: cannot both be in (a, b) or both in (b, a)!
    constructor
    · intro hc hd
      rcases lt_or_gt_of_ne (show (c - a).val ≠ (d - a).val from fun e => hcd_ne (by
        have : c - a = d - a := Fin.ext e; simpa using congrArg (· + a) this)) with hlt | hgt
      · -- a < c < d < b ⇒ c < d < b < a
        have h1 : CyclicOrder c d b := cyclicOrder_of_sub_lt hlt hd.2.2.2
        have hc_pos : 0 < (c - a).val := by
          by_contra h0; apply hca; have : c - a = 0 := Fin.ext (by omega); simpa using congrArg (· + a) this
        have h2 : CyclicOrder c b a := cyclicOrder_of_sub_lt_origin hc_pos hc.2.2.2
        exact thrackle_no_noncross hv h1 h2 hcd.2 (by rw [dist_comm]; exact hab.2)
      · -- a < d < c < b ⇒ d < c < b < a
        have h1 : CyclicOrder d c b := cyclicOrder_of_sub_lt hgt hc.2.2.2
        have hd_pos : 0 < (d - a).val := by
          by_contra h0; apply hda; have : d - a = 0 := Fin.ext (by omega); simpa using congrArg (· + a) this
        have h2 : CyclicOrder d b a := cyclicOrder_of_sub_lt_origin hd_pos hd.2.2.2
        exact thrackle_no_noncross hv h1 h2 (by rw [dist_comm]; exact hcd.2)
          (by rw [dist_comm]; exact hab.2)
    · intro hnd
      by_contra hnc
      have hc' : CyclicOrder a b c := (cyclicOrder_dichotomy hab.1 hcb.symm hca).resolve_right hnc
      have hd' : CyclicOrder a b d := (cyclicOrder_dichotomy hab.1 hdb.symm hda).resolve_right hnd
      rcases lt_or_gt_of_ne (show (c - a).val ≠ (d - a).val from fun e => hcd_ne (by
        have : c - a = d - a := Fin.ext e; simpa using congrArg (· + a) this)) with hlt | hgt
      · exact thrackle_no_noncross hv hc' ⟨hca.symm, hcd_ne, hda, hlt⟩ hab.2 hcd.2
      · exact thrackle_no_noncross hv hd' ⟨hda.symm, hcd_ne.symm, hca, hgt⟩ hab.2 (by rw [dist_comm]; exact hcd.2)
  -- First deduce k is ODD!
  have hk_odd : k % 2 = 1 := by
    by_cases hk3' : k = 3
    · omega
    · -- For k ≥ 4: edges (w 1, w 2) and (w (k - 1), w 0) are disjoint so MUST cross!
      -- Thus w 2 and w (k - 1) must lie on the SAME side of (w 0, w 1)!
      set a := w ⟨0, by omega⟩
      set b := w ⟨1, by omega⟩
      set c := w ⟨2, by omega⟩
      set d := w ⟨k - 1, by omega⟩
      have hsame_side : CyclicOrder a c b ↔ CyclicOrder a d b := by
        have h12 : isAdj v b c := by
          simpa [b, c, Nat.mod_eq_of_lt (show 2 < k by omega)] using hadj ⟨1, by omega⟩
        have h0k : isAdj v d a := by
          have := hadj ⟨k - 1, by omega⟩
          have hmod : (k - 1 + 1) % k = 0 := by
            have heq : k - 1 + 1 = k := by omega
            rw [heq, Nat.mod_self]
          simpa [a, d, hmod] using this
        have hca : c ≠ a := fun h => by have := congrArg Fin.val (hinj h); dsimp at this; omega
        have hcb : c ≠ b := h12.1.symm
        have hda : d ≠ a := h0k.1
        have hdb : d ≠ b := fun h => by have := congrArg Fin.val (hinj h); dsimp at this; omega
        have hcd : c ≠ d := fun h => by have := congrArg Fin.val (hinj h); dsimp at this; omega
        have hab : a ≠ b := by
          simpa [a, b, Nat.mod_eq_of_lt (show 1 < k by omega)] using (hadj ⟨0, by omega⟩).1
        constructor
        · intro hc
          by_contra hnd
          have hd' : CyclicOrder a b d := (cyclicOrder_dichotomy hab hdb.symm hda).resolve_right hnd
          -- Order a < c < b < d ⇒ (c, b) and (d, a) do NOT cross!
          have h1 : CyclicOrder c b d := cyclicOrder_of_sub_lt hc.2.2.2 hd'.2.2.2
          have hc_pos : 0 < (c - a).val := by
            by_contra h0; apply hca; have : c - a = 0 := Fin.ext (by omega); simpa using congrArg (· + a) this
          have h2 : CyclicOrder c d a := cyclicOrder_of_sub_lt_origin hc_pos (hc.2.2.2.trans hd'.2.2.2)
          exact thrackle_no_noncross hv h1 h2 (by rw [dist_comm]; exact h12.2) h0k.2
        · intro hd
          by_contra hnc
          have hc' : CyclicOrder a b c := (cyclicOrder_dichotomy hab hcb.symm hca).resolve_right hnc
          -- Order a < d < b < c ⇒ (a, d) and (b, c) do NOT cross!
          exact thrackle_no_noncross hv hd hc' (by rw [dist_comm]; exact h0k.2) h12.2
      -- By alternating induction along r = 2 .. k - 1, CyclicOrder a (w r) b ↔ ((r - 2) % 2 = 0 ↔ CyclicOrder a c b)
      have halt_ind : ∀ r : ℕ, 2 ≤ r → ∀ (hrk : r ≤ k - 1),
          (CyclicOrder a (w ⟨r, by omega⟩) b ↔ (if r % 2 = 0 then CyclicOrder a c b else ¬CyclicOrder a c b)) := by
        intro r hr2 hrk
        induction r with
        | zero => omega
        | succ n ih =>
          by_cases hn : n = 1
          · subst hn; simp [c]
          · have hprev := ih (by omega) (by omega)
            have hnlt : n < k := by omega
            have hn1lt : n + 1 < k := by omega
            have hstep := hside_alt 0 (by omega) n (by omega) (by omega)
            have hmod1 : (0 + n) % k = n := by rw [zero_add]; exact Nat.mod_eq_of_lt hnlt
            have hmod2 : (0 + n + 1) % k = n + 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt hn1lt
            have hmodb : (0 + 1) % k = 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
            have hst : CyclicOrder a (w ⟨n, hnlt⟩) b ↔ ¬CyclicOrder a (w ⟨n + 1, hn1lt⟩) b := by
              simpa only [a, b, hmod1, hmod2, hmodb] using hstep
            change (CyclicOrder a (w ⟨n + 1, hn1lt⟩) b) ↔ _
            by_cases hpar : n % 2 = 0
            · have hp1 : (n + 1) % 2 ≠ 0 := by omega
              simp only [hpar, ↓reduceIte] at hprev
              simp only [hp1, ↓reduceIte]
              exact ⟨fun hq hc => hst.mp (hprev.mpr hc) hq,
                     fun hnc => Classical.byContradiction fun hnq => hnc (hprev.mp (hst.mpr hnq))⟩
            · have hp1 : (n + 1) % 2 = 0 := by omega
              simp only [hpar, ↓reduceIte] at hprev
              simp only [hp1, ↓reduceIte]
              exact ⟨fun hq => Classical.byContradiction fun hnc => hst.mp (hprev.mpr hnc) hq,
                     fun hc => Classical.byContradiction fun hnq => hprev.mp (hst.mpr hnq) hc⟩
      have hlast := halt_ind (k - 1) (by omega) le_rfl
      by_cases hpar : (k - 1) % 2 = 0
      · omega
      · simp only [hpar, ↓reduceIte] at hlast
        exfalso; tauto
  have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 := by omega
  refine ⟨hk_cases, ?_⟩
  classical
  -- Sort the k vertices of range w in CCW cyclic order starting from w 0!
  let S : Finset (Fin 14) := Finset.univ.image w
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  -- Order S by offset from w 0: x ↦ (x - w 0).val
  let S_nat : Finset ℕ := S.image (fun x => (x - w 0).val)
  have hnat_inj : Set.InjOn (fun x : Fin 14 => (x - w 0).val) (S : Set (Fin 14)) := by
    intro x _ y _ heq
    have : x - w 0 = y - w 0 := Fin.ext heq
    simpa using congrArg (· + w 0) this
  have hSnat_card : S_nat.card = k := by
    rw [Finset.card_image_of_injOn hnat_inj, hS_card]
  let e_ord : Fin k ≃o S_nat := S_nat.orderIsoOfFin hSnat_card
  let p : Fin k → Fin 14 := fun i => w 0 + ⟨(e_ord i).val, by
    have hmem := (e_ord i).property
    simp only [S_nat, Finset.mem_image] at hmem
    rcases hmem with ⟨x, _, hxeq⟩
    rw [← hxeq]; exact (x - w 0).isLt⟩
  have hp_mem : ∀ i : Fin k, p i ∈ S := by
    intro i
    have hmem := (e_ord i).property
    simp only [S_nat, Finset.mem_image] at hmem
    rcases hmem with ⟨x, hxS, hxeq⟩
    have hpeq : p i = x := by
      have hf : (⟨(e_ord i).val, by
        have hmem' := (e_ord i).property
        simp only [S_nat, Finset.mem_image] at hmem'
        rcases hmem' with ⟨y, _, hyeq⟩
        rw [← hyeq]; exact (y - w 0).isLt⟩ : Fin 14) = x - w 0 := Fin.ext hxeq.symm
      dsimp only [p]; rw [hf]; abel
    rwa [hpeq]
  have hp0 : p 0 = w 0 := by
    have h0mem : (0 : ℕ) ∈ S_nat := by
      simp only [S_nat, Finset.mem_image]
      exact ⟨w 0, Finset.mem_image_of_mem w (Finset.mem_univ 0), by simp⟩
    have hle0 : (e_ord 0).val ≤ 0 := by
      have h := e_ord.monotone (Fin.zero_le (e_ord.symm ⟨0, h0mem⟩))
      rw [e_ord.apply_symm_apply] at h
      exact h
    have h0eq : (e_ord 0).val = 0 := Nat.eq_zero_of_le_zero hle0
    dsimp [p]; simp [h0eq]
  have hp_sub : ∀ i : Fin k, (p i - p 0).val = (e_ord i).val := by
    intro i; rw [hp0]; dsimp [p]; simp [add_sub_cancel_left]
  have hp_mono : StrictMono (fun i : Fin k => (p i - p 0).val) := by
    intro i j hij; dsimp only; rw [hp_sub, hp_sub]; exact e_ord.strictMono hij
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (congrArg (fun x => (x - p 0).val) hij) (hp_mono h).ne
    · exact absurd (congrArg (fun x => (x - p 0).val) hij) (hp_mono h).ne'
  have hp_range : ∀ x : Fin 14, (∃ i : Fin k, p i = x) ↔ (∃ j : Fin k, w j = x) := by
    intro x; constructor
    · rintro ⟨i, rfl⟩
      have := hp_mem i; simpa [S] using this
    · rintro ⟨j, rfl⟩
      have hmem : (w j - w 0).val ∈ S_nat :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem w (Finset.mem_univ j))
      refine ⟨e_ord.symm ⟨(w j - w 0).val, hmem⟩, ?_⟩
      dsimp [p]; simp only [OrderIso.apply_symm_apply]
      have : w 0 + (w j - w 0) = w j := by abel
      exact this
  -- Key count: for EVERY edge (w m, w (m+1)) = (p i, p j), the alternating property implies
  -- the number of vertices of S strictly in (p i, p j) is either (k - 3)/2 or (k - 1)/2!
  have hedge_step : ∀ m : Fin k, ∀ i j : Fin k,
      p i = w m → p j = w ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩ →
      (j.val + k - i.val) % k = (k - 1) / 2 ∨ (j.val + k - i.val) % k = (k + 1) / 2 := by
    intro m i j hi hj
    set a := p i; set b := p j
    -- Count how many r ∈ {2..k-1} satisfy CyclicOrder a (w (m + r)) b!
    -- Since adjacent r's strictly alternate truth values (by hside_alt), among the k - 2 indices r ∈ {2..k-1},
    -- the number of true's is EITHER (k - 3)/2 OR (k - 1)/2!
    let T_r := Finset.univ.filter (fun r : Fin (k - 2) =>
      CyclicOrder a (w ⟨(m.val + r.val + 2) % k, Nat.mod_lt _ (by omega)⟩) b)
    have hT_card : T_r.card = (k - 3) / 2 ∨ T_r.card = (k - 1) / 2 := by
      have hf_alt : ∀ r : ℕ, r + 1 < k - 2 →
          (CyclicOrder a (w ⟨(m.val + r + 2) % k, Nat.mod_lt _ (by omega)⟩) b ↔
           ¬CyclicOrder a (w ⟨(m.val + (r + 1) + 2) % k, Nat.mod_lt _ (by omega)⟩) b) := by
        intro r hr
        have h := hside_alt m.val m.isLt (r + 2) (by omega) (by omega)
        have hi1 : (⟨(m.val + (r + 2)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(m.val + r + 2) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (congrArg (· % k) (by omega))
        have hi2 : (⟨(m.val + (r + 2) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(m.val + (r + 1) + 2) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (congrArg (· % k) (by omega))
        rw [hi1, hi2] at h
        simpa only [a, b, hi, hj] using h
      -- Compute parity of f r relative to f 0!
      have hf_par : ∀ r : Fin (k - 2),
          (CyclicOrder a (w ⟨(m.val + r.val + 2) % k, Nat.mod_lt _ (by omega)⟩) b ↔
           if r.val % 2 = 0 then CyclicOrder a (w ⟨(m.val + 2) % k, Nat.mod_lt _ (by omega)⟩) b
           else ¬CyclicOrder a (w ⟨(m.val + 2) % k, Nat.mod_lt _ (by omega)⟩) b) := by
        intro ⟨r, hr⟩
        induction r with
        | zero => simp
        | succ n ih =>
          have hprev := ih (by omega)
          have hst := hf_alt n hr
          by_cases hp : n % 2 = 0
          · have hp1 : (n + 1) % 2 ≠ 0 := by omega
            simp only [hp, ↓reduceIte] at hprev; simp only [hp1, ↓reduceIte]
            exact ⟨fun hq h0 => hst.mp (hprev.mpr h0) hq,
                   fun hn0 => Classical.byContradiction fun hnq => hn0 (hprev.mp (hst.mpr hnq))⟩
          · have hp1 : (n + 1) % 2 = 0 := by omega
            simp only [hp, ↓reduceIte] at hprev; simp only [hp1, ↓reduceIte]
            exact ⟨fun hq => Classical.byContradiction fun hn0 => hst.mp (hprev.mpr hn0) hq,
                   fun h0 => Classical.byContradiction fun hnq => hprev.mp (hst.mpr hnq) h0⟩
      by_cases h0 : CyclicOrder a (w ⟨(m.val + 2) % k, Nat.mod_lt _ (by omega)⟩) b
      · right
        have hfilt : T_r.card = (Finset.univ.filter (fun r : Fin (k - 2) => r.val % 2 = 0)).card := by
          apply congrArg Finset.card; ext r
          simp only [T_r, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hf_par r]; split_ifs with hp
          · exact ⟨fun _ => hp, fun _ => h0⟩
          · exact ⟨fun h => absurd h0 h, fun h => absurd h hp⟩
        rw [hfilt]
        have hcount : ∀ n : ℕ, (Finset.univ.filter (fun r : Fin n => r.val % 2 = 0)).card = (n + 1) / 2 := by
          intro n; induction n with
          | zero => simp
          | succ d ih =>
            rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
            simp only [Fin.val_castSucc, Fin.val_last, ih]; split_ifs <;> omega
        rw [hcount (k - 2)]; omega
      · left
        have hfilt : T_r.card = (Finset.univ.filter (fun r : Fin (k - 2) => r.val % 2 = 1)).card := by
          apply congrArg Finset.card; ext r
          simp only [T_r, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hf_par r]; split_ifs with hp
          · exact ⟨fun h => absurd h h0, fun h => by omega⟩
          · exact ⟨fun _ => by omega, fun _ => h0⟩
        rw [hfilt]
        have hcount : ∀ n : ℕ, (Finset.univ.filter (fun r : Fin n => r.val % 2 = 1)).card = n / 2 := by
          intro n; induction n with
          | zero => simp
          | succ d ih =>
            rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
            simp only [Fin.val_castSucc, Fin.val_last, ih]; split_ifs <;> omega
        rw [hcount (k - 2)]; omega
    -- On the other hand, T_r has the EXACT SAME cardinality as { s : Fin k | CyclicOrder (p i) (p s) (p j) },
    -- which equals (j.val + k - i.val) % k - 1!
    let T_p := Finset.univ.filter (fun s : Fin k => CyclicOrder a (p s) b)
    have hcard_eq : T_r.card = T_p.card := by
      have hmod_diff : ∀ x y : Fin k, (x.val + k - y.val) % k =
          if y.val ≤ x.val then x.val - y.val else x.val + k - y.val := by
        intro x y; have hx := x.isLt; have hy := y.isLt
        split_ifs with hle
        · have heq : (x.val + k - y.val) % k = ((x.val - y.val) + k) % k := congrArg (· % k) (by omega)
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hmod_add : ∀ x y : ℕ, x < k → y < k → (x + y) % k =
          if x + y < k then x + y else x + y - k := by
        intro x y hx hy
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq : (x + y) % k = ((x + y - k) + k) % k := congrArg (· % k) (by omega)
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h1 : T_r.card = (S.filter (fun x => CyclicOrder a x b)).card := by
        apply Finset.card_bij (fun r _ => w ⟨(m.val + r.val + 2) % k, Nat.mod_lt _ (by omega)⟩)
        · intro r hr
          simp only [T_r, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ _), hr⟩
        · intro r1 _ r2 _ heq
          have hval := congrArg Fin.val (hinj heq); dsimp at hval
          have hm := m.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
          have h1' : (m.val + r1.val + 2) % k = if m.val + (r1.val + 2) < k then m.val + (r1.val + 2) else m.val + (r1.val + 2) - k := by
            rw [add_assoc]; exact hmod_add m.val (r1.val + 2) hm (by omega)
          have h2' : (m.val + r2.val + 2) % k = if m.val + (r2.val + 2) < k then m.val + (r2.val + 2) else m.val + (r2.val + 2) - k := by
            rw [add_assoc]; exact hmod_add m.val (r2.val + 2) hm (by omega)
          rw [h1', h2'] at hval
          ext; split_ifs at hval <;> omega
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨⟨j0, rfl⟩, hcy⟩
          have hj0_ne1 : j0.val ≠ m.val := fun e => hcy.1 (by rw [hi]; congr 1; exact Fin.ext e.symm)
          have hj0_ne2 : j0.val ≠ (m.val + 1) % k := fun e => hcy.2.1 (by rw [hj]; congr 1; exact Fin.ext e)
          have hm1_eval : (m.val + 1) % k = if m.val + 1 < k then m.val + 1 else 0 := by
            have hm := m.isLt
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [show m.val + 1 = k by omega, Nat.mod_self]
          rw [hm1_eval] at hj0_ne2
          set off := (j0.val + k - m.val) % k
          have hoff_eq : off = if m.val ≤ j0.val then j0.val - m.val else j0.val + k - m.val := hmod_diff j0 m
          have hoff : 2 ≤ off ∧ off < k := by
            have := j0.isLt; have := m.isLt
            split_ifs at hoff_eq hj0_ne2 <;> omega
          have heq : (m.val + (off - 2) + 2) % k = j0.val := by
            have hm := m.isLt; have hj0 := j0.isLt
            rw [show m.val + (off - 2) + 2 = m.val + off by omega, hmod_add m.val off hm hoff.2]
            split_ifs at hoff_eq ⊢ <;> omega
          refine ⟨⟨off - 2, by omega⟩, ?_, ?_⟩
          · simp only [T_r, Finset.mem_filter, Finset.mem_univ, true_and]
            have hfin : (⟨(m.val + (off - 2) + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j0 := Fin.ext heq
            rw [hfin]; exact hcy
          · congr 1; exact Fin.ext heq
      have h2 : T_p.card = (S.filter (fun x => CyclicOrder a x b)).card := by
        apply Finset.card_bij (fun s _ => p s)
        · intro s hs
          simp only [T_p, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Finset.mem_filter.mpr ⟨hp_mem s, hs⟩
        · intro s1 _ s2 _ heq; exact hp_inj heq
        · intro x hx
          simp only [Finset.mem_filter] at hx
          obtain ⟨j0, hj0⟩ := (hp_range x).mpr (by simpa [S] using hx.1)
          exact ⟨j0, by simp [T_p, hj0, hx.2], hj0⟩
      rw [h1, h2]
    -- Compute T_p.card = (j.val + k - i.val) % k - 1 from StrictMono hp_mono!
    have hTp_card : T_p.card + 1 = (j.val + k - i.val) % k := by
      have hmod_diff : ∀ x y : Fin k, (x.val + k - y.val) % k =
          if y.val ≤ x.val then x.val - y.val else x.val + k - y.val := by
        intro x y; have hx := x.isLt; have hy := y.isLt
        split_ifs with hle
        · have heq : (x.val + k - y.val) % k = ((x.val - y.val) + k) % k := congrArg (· % k) (by omega)
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hmod_add : ∀ x y : ℕ, x < k → y < k → (x + y) % k =
          if x + y < k then x + y else x + y - k := by
        intro x y hx hy
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq : (x + y) % k = ((x + y - k) + k) % k := congrArg (· % k) (by omega)
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hij_ne : i ≠ j := fun h => (hadj m).1 (by
        rw [← hi, ← hj]; exact congrArg p h)
      have hcyc_iff : ∀ s : Fin k, CyclicOrder (p i) (p s) (p j) ↔
          0 < (s.val + k - i.val) % k ∧ (s.val + k - i.val) % k < (j.val + k - i.val) % k := by
        intro s
        set oi := (p i - p 0).val
        set oj := (p j - p 0).val
        set os := (p s - p 0).val
        have hsub1 : (p s - p i).val = (os + 14 - oi) % 14 := by
          rw [show p s - p i = (p s - p 0) - (p i - p 0) by abel, fin14_sub_val]
        have hsub2 : (p j - p i).val = (oj + 14 - oi) % 14 := by
          rw [show p j - p i = (p j - p 0) - (p i - p 0) by abel, fin14_sub_val]
        have hi14 : oi < 14 := (p i - p 0).isLt
        have hj14 : oj < 14 := (p j - p 0).isLt
        have hs14 : os < 14 := (p s - p 0).isLt
        have hi_k := i.isLt; have hj_k := j.isLt; have hs_k := s.isLt
        have h1 : oi < os ↔ i.val < s.val := hp_mono.lt_iff_lt (a := i) (b := s)
        have h2 : os < oi ↔ s.val < i.val := hp_mono.lt_iff_lt (a := s) (b := i)
        have h3 : oi < oj ↔ i.val < j.val := hp_mono.lt_iff_lt (a := i) (b := j)
        have h4 : oj < oi ↔ j.val < i.val := hp_mono.lt_iff_lt (a := j) (b := i)
        have h5 : os < oj ↔ s.val < j.val := hp_mono.lt_iff_lt (a := s) (b := j)
        have h6 : oj < os ↔ j.val < s.val := hp_mono.lt_iff_lt (a := j) (b := s)
        have hij' : i.val ≠ j.val := fun e => hij_ne (Fin.ext e)
        rw [hmod_diff s i, hmod_diff j i]
        constructor
        · intro hcy
          have hsi : s ≠ i := fun h => hcy.1 (by rw [h])
          have hsj : s ≠ j := fun h => hcy.2.1 (by rw [h])
          have hlt := hcy.2.2.2
          have hsi' : s.val ≠ i.val := fun e => hsi (Fin.ext e)
          have hsj' : s.val ≠ j.val := fun e => hsj (Fin.ext e)
          have hne_sj : os ≠ oj := fun e => by
            rcases lt_or_gt_of_ne hsj' with h | h
            · exact (h5.mpr h).ne e
            · exact (h6.mpr h).ne' e
          have hne_ji : oj ≠ oi := fun e => by
            rcases lt_or_gt_of_ne hij' with h | h
            · exact (h3.mpr h).ne' e
            · exact (h4.mpr h).ne e
          have hne_is : oi ≠ os := fun e => by
            rcases lt_or_gt_of_ne hsi' with h | h
            · exact (h2.mpr h).ne' e
            · exact (h1.mpr h).ne e
          rw [hsub1, hsub2, mod14_sub_lt_iff hs14 hj14 hi14 hne_sj hne_ji hne_is] at hlt
          rw [h1, h5, h4] at hlt
          split_ifs <;> rcases hlt with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rintro ⟨hpos, hlt⟩
          have hsi' : s.val ≠ i.val := by intro e; split_ifs at hpos <;> omega
          have hsj' : s.val ≠ j.val := by intro e; split_ifs at hlt <;> omega
          have hsi : s ≠ i := fun h => hsi' (congrArg Fin.val h)
          have hsj : s ≠ j := fun h => hsj' (congrArg Fin.val h)
          refine ⟨fun e => hsi (hp_inj e).symm, fun e => hsj (hp_inj e),
            fun e => hij_ne (hp_inj e).symm, ?_⟩
          rw [hsub1, hsub2]
          apply mod14_sub_lt hs14 hj14 hi14
          rw [h1, h5, h4]
          split_ifs at hpos hlt <;> omega
      set d := (j.val + k - i.val) % k
      have hd_eq : d = if i.val ≤ j.val then j.val - i.val else j.val + k - i.val := hmod_diff j i
      have hd_pos : 0 < d := by
        have := i.isLt; have := j.isLt; have : i.val ≠ j.val := fun e => hij_ne (Fin.ext e)
        split_ifs at hd_eq <;> omega
      have hd_lt : d < k := Nat.mod_lt _ (by omega)
      have hbij : T_p.card = d - 1 := by
        rw [← Finset.card_fin (d - 1)]
        apply Finset.card_bij (fun s hs => ⟨(s.val + k - i.val) % k - 1, by
          have := (hcyc_iff s).mp (Finset.mem_filter.mp hs).2; omega⟩)
        · intro s _; exact Finset.mem_univ _
        · intro s1 hs1 s2 hs2 heq
          have h1 := (hcyc_iff s1).mp (Finset.mem_filter.mp hs1).2
          have h2 := (hcyc_iff s2).mp (Finset.mem_filter.mp hs2).2
          have hv := congrArg Fin.val heq; dsimp at hv
          rw [hmod_diff s1 i] at hv h1
          rw [hmod_diff s2 i] at hv h2
          have := s1.isLt; have := s2.isLt; have := i.isLt
          ext; split_ifs at hv h1 h2 <;> omega
        · intro ⟨r, hr⟩ _
          have hrk : r + 1 < k := by omega
          have heq : ((i.val + (r + 1)) % k + k - i.val) % k = r + 1 := by
            have hi := i.isLt
            have hadd := hmod_add i.val (r + 1) hi hrk
            have hlt_mod : (i.val + (r + 1)) % k < k := Nat.mod_lt _ (by omega)
            have hsub := hmod_diff ⟨(i.val + (r + 1)) % k, hlt_mod⟩ i
            dsimp only at hsub
            rw [hsub]; simp only [hadd]; split_ifs <;> omega
          refine ⟨⟨(i.val + (r + 1)) % k, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · simp only [T_p, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hcyc_iff]; dsimp; rw [heq]; omega
          · ext; dsimp; rw [heq]; omega
      omega
    omega
  -- Now every vertex p i has 2 distinct cycle neighbors (w (m - 1) and w (m + 1)), and each has
  -- offset ∈ {(k - 1)/2, (k + 1)/2}, so they MUST be p (i + (k - 1)/2) and p (i + (k + 1)/2)!
  have htwo_adj : ∀ i : Fin k,
      isAdj v (p i) (p ⟨(i.val + (k - 1) / 2) % k, Nat.mod_lt _ (by omega)⟩) ∧
      isAdj v (p i) (p ⟨(i.val + (k + 1) / 2) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    obtain ⟨m, hm⟩ := (hp_range (p i)).mp ⟨i, rfl⟩
    set m_next : Fin k := ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    set m_prev : Fin k := ⟨(m.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    obtain ⟨j1, hj1⟩ := (hp_range (w m_next)).mpr ⟨m_next, rfl⟩
    obtain ⟨j2, hj2⟩ := (hp_range (w m_prev)).mpr ⟨m_prev, rfl⟩
    have hm_prev_succ : (m_prev.val + 1) % k = m.val := by
      dsimp [m_prev]; have hm := m.isLt
      by_cases h0 : m.val = 0
      · have hk1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h0, zero_add, hk1, show k - 1 + 1 = k by omega, Nat.mod_self]
      · have hsub : (m.val + k - 1) % k = m.val - 1 := by
          rw [show (m.val + k - 1) % k = ((m.val - 1) + k) % k from congrArg (· % k) (by omega),
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt hm]
    have ha1 : isAdj v (p i) (p j1) := by rw [← hm, hj1]; exact hadj m
    have ha2 : isAdj v (p i) (p j2) := by
      rw [← hm, hj2]; apply isAdj_symm
      have := hadj m_prev
      simpa [hm_prev_succ] using this
    have hj12 : j1 ≠ j2 := by
      intro h; apply (show m_next ≠ m_prev from fun e => by
        have hv := congrArg Fin.val e; dsimp [m_next, m_prev] at hv; have hm := m.isLt
        have h1 : (m.val + 1) % k = if m.val + 1 = k then 0 else m.val + 1 := by
          split_ifs with hlt
          · rw [hlt, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        have h2 : (m.val + k - 1) % k = if m.val = 0 then k - 1 else m.val - 1 := by
          split_ifs with h0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          · rw [show (m.val + k - 1) % k = ((m.val - 1) + k) % k from congrArg (· % k) (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hv; split_ifs at hv <;> omega)
      exact hinj (hj1.symm.trans ((congrArg p h).trans hj2))
    have hs1 := hedge_step m i j1 hm.symm hj1
    have hs2_raw := hedge_step m_prev j2 i hj2 (by simpa [hm_prev_succ] using hm.symm)
    have hdiff_eval : ∀ a b : Fin k, (a.val + k - b.val) % k = if b.val ≤ a.val then a.val - b.val else a.val + k - b.val := by
      intro a b; have ha := a.isLt; have hb := b.isLt
      split_ifs with hle
      · rw [show (a.val + k - b.val) % k = ((a.val - b.val) + k) % k from congrArg (· % k) (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hs2 : (j2.val + k - i.val) % k = (k - 1) / 2 ∨ (j2.val + k - i.val) % k = (k + 1) / 2 := by
      rw [hdiff_eval i j2] at hs2_raw; rw [hdiff_eval j2 i]
      have hi := i.isLt; have hj := j2.isLt
      split_ifs at hs2_raw ⊢ <;> omega
    have hq_eq : ∀ (j : Fin k) (d : ℕ), d < k → (j.val + k - i.val) % k = d →
        j = ⟨(i.val + d) % k, Nat.mod_lt _ (by omega)⟩ := fun j d hd hj => by
      ext; dsimp
      rw [hdiff_eval j i] at hj
      have hi := i.isLt; have hjlt := j.isLt
      by_cases hle : i.val ≤ j.val
      · simp only [hle, ↓reduceIte] at hj
        rw [show i.val + d = j.val by omega, Nat.mod_eq_of_lt hjlt]
      · simp only [hle, ↓reduceIte] at hj
        rw [show (i.val + d) % k = (j.val + k) % k from congrArg (· % k) (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
    have hq1_eq : ∀ j : Fin k, (j.val + k - i.val) % k = (k - 1) / 2 →
        j = ⟨(i.val + (k - 1) / 2) % k, Nat.mod_lt _ (by omega)⟩ := fun j hj => hq_eq j ((k - 1) / 2) (by omega) hj
    have hq2_eq : ∀ j : Fin k, (j.val + k - i.val) % k = (k + 1) / 2 →
        j = ⟨(i.val + (k + 1) / 2) % k, Nat.mod_lt _ (by omega)⟩ := fun j hj => hq_eq j ((k + 1) / 2) (by omega) hj
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
    · exact absurd ((hq1_eq j1 h1).trans (hq1_eq j2 h2).symm) hj12
    · exact ⟨hq1_eq j1 h1 ▸ ha1, hq2_eq j2 h2 ▸ ha2⟩
    · exact ⟨hq1_eq j2 h2 ▸ ha2, hq2_eq j1 h1 ▸ ha1⟩
    · exact absurd ((hq2_eq j1 h1).trans (hq2_eq j2 h2).symm) hj12
  exact ⟨p, hp_range, hp_mono, fun i => (htwo_adj i).1, fun i => (htwo_adj i).2⟩

/-- If `diameterGraph v` is connected and not a star, then `Core` has at least `2` vertices. -/
lemma core_card_ge_two {v : Fin 14 → Pt} (hconn : (diameterGraph v).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y)
    (hnostar : ¬ ∃ u : Fin 14, ∀ a b : Fin 14, isAdj v a b → a = u ∨ b = u) :
    ∃ u1 u2 : Fin 14, u1 ≠ u2 ∧ isCore v u1 ∧ isCore v u2 := by
  -- Helper: if neither a nor b is in Core and isAdj v a b, then every vertex reachable from a is in {a, b}
  have hno_isolated_edge : ∀ a b : Fin 14, isAdj v a b → ¬isCore v a → ¬isCore v b → False := by
    intro a b hab hna hnb
    -- Clean walk induction: if every edge from {a, b} stays in {a, b}, reachability stays in {a, b}
    have hclosed : ∀ x y : Fin 14, (x = a ∨ x = b) → (diameterGraph v).Adj x y → y = a ∨ y = b := by
      intro x y hx hxy
      rw [diameterGraph_adj_iff] at hxy
      rcases hx with rfl | rfl
      · right; by_contra hne; exact hna ⟨b, y, Ne.symm hne, hab, hxy⟩
      · left; by_contra hne; exact hnb ⟨a, y, Ne.symm hne, isAdj_symm hab, hxy⟩
    have hwalk : ∀ {x y : Fin 14}, (diameterGraph v).Walk x y → (x = a ∨ x = b) → y = a ∨ y = b := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h _ ih => intro hx; exact ih (hclosed _ _ hx h)
    -- Pick a third vertex c ∉ {a, b} (exists since Fin 14 has 14 elements!)
    have hex3 : ∃ c : Fin 14, c ≠ a ∧ c ≠ b := by
      by_contra hno; push Not at hno
      have hsub : (Finset.univ : Finset (Fin 14)) ⊆ {a, b} := by
        intro c _; by_cases hca : c = a
        · simp [hca]
        · simp [hno c hca]
      have hcard := Finset.card_le_card hsub
      have h2 : ({a, b} : Finset (Fin 14)).card ≤ 2 := Finset.card_le_two
      simp at hcard; omega
    obtain ⟨c, hca, hcb⟩ := hex3
    obtain ⟨p⟩ := hconn a c
    rcases hwalk p (Or.inl rfl) with rfl | rfl
    · exact hca rfl
    · exact hcb rfl
  by_contra hle1; push Not at hle1
  by_cases hex : ∃ u : Fin 14, isCore v u
  · obtain ⟨u, hu⟩ := hex
    apply hnostar; refine ⟨u, fun a b hab => ?_⟩
    by_contra hnot; push Not at hnot
    have hna : ¬isCore v a := fun ha => hle1 a u hnot.1 ha hu
    have hnb : ¬isCore v b := fun hb => hle1 b u hnot.2 hb hu
    exact hno_isolated_edge a b hab hna hnb
  · push Not at hex
    obtain ⟨b, hb⟩ := hdeg 0
    exact hno_isolated_edge 0 b hb (hex 0) (hex b)

/-- Every non-core vertex has its unique neighbor in `Core` (when `diameterGraph v` is connected). -/
lemma noncore_neighbor_in_core {v : Fin 14 → Pt} (hconn : (diameterGraph v).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y)
    {x y : Fin 14} (hxy : isAdj v x y) (hnx : ¬isCore v x) : isCore v y := by
  by_contra hny
  have hclosed : ∀ a b : Fin 14, (a = x ∨ a = y) → (diameterGraph v).Adj a b → b = x ∨ b = y := by
    intro a b ha hab
    rw [diameterGraph_adj_iff] at hab
    rcases ha with rfl | rfl
    · right; by_contra hne; exact hnx ⟨y, b, Ne.symm hne, hxy, hab⟩
    · left; by_contra hne; exact hny ⟨x, b, Ne.symm hne, isAdj_symm hxy, hab⟩
  have hwalk : ∀ {a b : Fin 14}, (diameterGraph v).Walk a b → (a = x ∨ a = y) → b = x ∨ b = y := by
    intro a b p; induction p with
    | nil => exact id
    | cons h _ ih => intro ha; exact ih (hclosed _ _ ha h)
  have hex3 : ∃ c : Fin 14, c ≠ x ∧ c ≠ y := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin 14)) ⊆ {x, y} := by
      intro c _; by_cases hcx : c = x
      · simp [hcx]
      · simp [hno c hcx]
    have hcard := Finset.card_le_card hsub
    have h2 : ({x, y} : Finset (Fin 14)).card ≤ 2 := Finset.card_le_two
    simp at hcard; omega
  obtain ⟨c, hcx, hcy⟩ := hex3
  obtain ⟨p⟩ := hconn x c
  rcases hwalk p (Or.inl rfl) with rfl | rfl <;> [exact hcx rfl; exact hcy rfl]

/-- Induced connectedness on `Core`: any two core vertices are connected by a walk staying in `Core`. -/
lemma core_reachable {v : Fin 14 → Pt} (hconn : (diameterGraph v).Connected)
    {x y : Fin 14} (hx : isCore v x) (hy : isCore v y) :
    ∃ (l : List (Fin 14)), l.head? = some x ∧ l.getLast? = some y ∧
      (∀ z ∈ l, isCore v z) ∧ l.IsChain (isAdj v) := by
  have hwalk : ∀ {a b : Fin 14} (q : (diameterGraph v).Walk a b),
      q.support.Nodup →
      (isCore v a ∨ ∃ prev : Fin 14, isAdj v prev a ∧ prev ∉ q.support) →
      isCore v b →
      q.support.head? = some a ∧ q.support.getLast? = some b ∧
      (∀ z ∈ q.support, isCore v z) ∧ q.support.IsChain (isAdj v) := by
    intro a b q
    induction q with
    | @nil u =>
      intro _ _ hb
      exact ⟨rfl, rfl, fun z hz => by simp at hz; exact hz ▸ hb, by simp⟩
    | @cons u c b huc q' ih =>
      intro hnd ha hb
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hac : isAdj v u c := (diameterGraph_adj_iff v u c).mp huc
      have ha_core : isCore v u := by
        rcases ha with h | ⟨prev, hpu, hnot⟩
        · exact h
        · have hne : prev ≠ c := fun e => hnot (by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact Or.inr (e ▸ q'.start_mem_support))
          exact ⟨prev, c, hne, isAdj_symm hpu, hac⟩
      have hnot_q' : u ∉ q'.support := hnd.1
      obtain ⟨hhd, hlast, hmem, hch⟩ := ih hnd.2 (Or.inr ⟨u, hac, hnot_q'⟩) hb
      refine ⟨rfl, ?_, ?_, ?_⟩
      · cases hq : q'.support with
        | nil => rw [hq] at hhd; simp at hhd
        | cons t tl =>
          simp only [SimpleGraph.Walk.support_cons, hq, List.getLast?_cons_cons] at hlast ⊢
          exact hlast
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ha_core
        · exact hmem z hz'
      · cases hq : q'.support with
        | nil => rw [hq] at hhd; simp at hhd
        | cons t tl =>
          rw [hq] at hhd hch
          have htc : t = c := Option.some.inj (by simpa using hhd)
          subst htc
          simp only [SimpleGraph.Walk.support_cons, hq]
          exact List.isChain_cons_cons.mpr ⟨hac, hch⟩
  obtain ⟨w⟩ := hconn x y
  let p := w.toPath
  exact ⟨p.1.support, hwalk p.1 p.2.support_nodup (Or.inl hx) hy⟩

/-- If a `13`-cycle `p : Fin 13 → Fin 14` covers all core vertices in an admissible maximizer,
then `diameterGraph v ≃g cyclePlusPendant`. -/
lemma cycle13_iso {v : Fin 14 → Pt} (hv : Admissible v) (hconn : (diameterGraph v).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y)
    (p : Fin 13 → Fin 14) (hp_inj : Function.Injective p)
    (hp_core : ∀ x : Fin 14, isCore v x ↔ ∃ i : Fin 13, p i = x)
    (hp_adj6 : ∀ i : Fin 13, isAdj v (p i) (p ⟨(i.val + 6) % 13, Nat.mod_lt _ (by omega)⟩))
    (hp_adj7 : ∀ i : Fin 13, isAdj v (p i) (p ⟨(i.val + 7) % 13, Nat.mod_lt _ (by omega)⟩)) :
    Nonempty (diameterGraph v ≃g cyclePlusPendant) := by
  -- Find the unique vertex z ∉ range p
  have hex_z : ∃ z : Fin 14, ∀ i : Fin 13, p i ≠ z := by
    by_contra hall; push Not at hall
    have hsurj : Function.Surjective p := hall
    have hle := Fintype.card_le_of_surjective p hsurj
    simp at hle
  obtain ⟨z, hz_not⟩ := hex_z
  have hz_not_core : ¬isCore v z := fun h => by
    obtain ⟨i, hi⟩ := (hp_core z).mp h; exact hz_not i hi
  obtain ⟨u0, hzu0⟩ := hdeg z
  have hu0_core : isCore v u0 := noncore_neighbor_in_core hconn hdeg hzu0 hz_not_core
  obtain ⟨i0, hi0⟩ := (hp_core u0).mp hu0_core
  -- Every neighbor of z equals p i0!
  have hz_uniq : ∀ x : Fin 14, isAdj v z x → x = p i0 := by
    intro x hzx
    by_contra hne
    exact hz_not_core ⟨p i0, x, Ne.symm hne, hi0 ▸ hzu0, hzx⟩
  -- No extra chords on range p (by core_deg_le_two)!
  have hp_adj_iff : ∀ a b : Fin 13, isAdj v (p a) (p b) ↔
      b.val = (a.val + 6) % 13 ∨ b.val = (a.val + 7) % 13 := by
    intro a b
    constructor
    · intro hab
      by_contra hne; push Not at hne
      set b1 : Fin 13 := ⟨(a.val + 6) % 13, Nat.mod_lt _ (by omega)⟩
      set b2 : Fin 13 := ⟨(a.val + 7) % 13, Nat.mod_lt _ (by omega)⟩
      have h12 : p b1 ≠ p b2 := fun h => by
        have := congrArg Fin.val (hp_inj h); dsimp [b1, b2] at this; have := a.isLt; omega
      have h2b : p b2 ≠ p b := fun h => hne.2 (congrArg Fin.val (hp_inj h)).symm
      have hb1 : p b ≠ p b1 := fun h => hne.1 (congrArg Fin.val (hp_inj h))
      exact core_deg_le_two hv hdeg h12 h2b hb1 (hp_adj6 a) (hp_adj7 a) hab
        ((hp_core _).mpr ⟨b1, rfl⟩) ((hp_core _).mpr ⟨b2, rfl⟩) ((hp_core _).mpr ⟨b, rfl⟩)
    · rintro (h6 | h7)
      · have : b = ⟨(a.val + 6) % 13, Nat.mod_lt _ (by omega)⟩ := Fin.ext h6
        rw [this]; exact hp_adj6 a
      · have : b = ⟨(a.val + 7) % 13, Nat.mod_lt _ (by omega)⟩ := Fin.ext h7
        rw [this]; exact hp_adj7 a
  -- Fast algebraic cancellation mod 13 (avoids nested-mod omega blowup)
  have hmod13_cancel : ∀ x y : ℕ, x < 13 → y < 13 →
      (i0.val + 6 * x) % 13 = (i0.val + 6 * y) % 13 → x = y := by
    intro x y hx hy h
    have hmul : (11 * (i0.val + 6 * x)) % 13 = (11 * (i0.val + 6 * y)) % 13 := by
      rw [Nat.mul_mod, h, ← Nat.mul_mod]
    have hsx : (11 * (i0.val + 6 * x)) % 13 = ((11 * i0.val) % 13 + x) % 13 := by
      rw [show 11 * (i0.val + 6 * x) = (11 * i0.val + x) + 13 * (5 * x) by ring,
        Nat.add_mul_mod_self_left, Nat.add_mod (11 * i0.val) x,
        show x % 13 = x from Nat.mod_eq_of_lt hx]
    have hsy : (11 * (i0.val + 6 * y)) % 13 = ((11 * i0.val) % 13 + y) % 13 := by
      rw [show 11 * (i0.val + 6 * y) = (11 * i0.val + y) + 13 * (5 * y) by ring,
        Nat.add_mul_mod_self_left, Nat.add_mod (11 * i0.val) y,
        show y % 13 = y from Nat.mod_eq_of_lt hy]
    rw [hsx, hsy] at hmul
    set c := (11 * i0.val) % 13
    have hc : c < 13 := Nat.mod_lt _ (by omega)
    omega
  -- Explicit bijection e : Fin 14 ≃ Fin 14 mapping cyclePlusPendant → diameterGraph v:
  -- m < 13 ↦ p ⟨(i0.val + 6 * m) % 13, _⟩, 13 ↦ z!
  let toF : Fin 14 → Fin 14 := fun a =>
    if a.val = 13 then z else p ⟨(i0.val + 6 * a.val) % 13, Nat.mod_lt _ (by omega)⟩
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    dsimp only [toF] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (ha.trans hb.symm)
    · exact absurd hab.symm (hz_not _)
    · exact absurd hab (hz_not _)
    · have hval := congrArg Fin.val (hp_inj hab); dsimp at hval
      exact Fin.ext (hmod13_cancel a.val b.val (by have := a.isLt; omega) (by have := b.isLt; omega) hval)
  let e : Fin 14 ≃ Fin 14 := Equiv.ofBijective toF ((Finite.injective_iff_bijective).mp htoF_inj)
  refine ⟨{ toEquiv := e.symm, map_rel_iff' := ?_ }⟩
  -- Equivalently check via e: cyclePlusPendant.Adj a b ↔ (diameterGraph v).Adj (e a) (e b)
  intro x y
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  simp only [Equiv.symm_apply_apply]
  rw [diameterGraph_adj_iff]
  simp only [cyclePlusPendant, SimpleGraph.fromRel_adj, ne_eq]
  change (a ≠ b ∧ _) ↔ isAdj v (toF a) (toF b)
  by_cases ha13 : a.val = 13 <;> by_cases hb13 : b.val = 13
  · have hab : a = b := Fin.ext (ha13.trans hb13.symm)
    subst hab; simp [isAdj]
  · have hne : a ≠ b := fun h => hb13 (h ▸ ha13)
    have hfa : toF a = z := by simp [toF, ha13]
    have hfb : toF b = p ⟨(i0.val + 6 * b.val) % 13, Nat.mod_lt _ (by omega)⟩ := by simp [toF, hb13]
    rw [hfa, hfb]
    have hb_lt : b.val < 13 := by have := b.isLt; omega
    constructor
    · rintro ⟨_, hrel⟩
      have hb0 : b.val = 0 := by omega
      have hidx : (⟨(i0.val + 6 * b.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = i0 := by
        ext; simp [hb0, Nat.mod_eq_of_lt i0.isLt]
      rw [hidx, hi0]; exact hzu0
    · intro hadj
      have hpeq := hz_uniq _ hadj
      have hval := congrArg Fin.val (hp_inj hpeq); dsimp at hval
      have hb0 : b.val = 0 := hmod13_cancel b.val 0 hb_lt (by omega)
        (by rw [hval]; simp [Nat.mod_eq_of_lt i0.isLt])
      exact ⟨hne, Or.inl (Or.inr ⟨ha13, hb0⟩)⟩
  · have hne : a ≠ b := fun h => ha13 (h ▸ hb13)
    have hfa : toF a = p ⟨(i0.val + 6 * a.val) % 13, Nat.mod_lt _ (by omega)⟩ := by simp [toF, ha13]
    have hfb : toF b = z := by simp [toF, hb13]
    rw [hfa, hfb]
    have ha_lt : a.val < 13 := by have := a.isLt; omega
    constructor
    · rintro ⟨_, hrel⟩
      have ha0 : a.val = 0 := by omega
      have hidx : (⟨(i0.val + 6 * a.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = i0 := by
        ext; simp [ha0, Nat.mod_eq_of_lt i0.isLt]
      rw [hidx, hi0]; exact isAdj_symm hzu0
    · intro hadj
      have hpeq := hz_uniq _ (isAdj_symm hadj)
      have hval := congrArg Fin.val (hp_inj hpeq); dsimp at hval
      have ha0 : a.val = 0 := hmod13_cancel a.val 0 ha_lt (by omega)
        (by rw [hval]; simp [Nat.mod_eq_of_lt i0.isLt])
      exact ⟨hne, Or.inr (Or.inr ⟨hb13, ha0⟩)⟩
  · have ha_lt : a.val < 13 := by have := a.isLt; omega
    have hb_lt : b.val < 13 := by have := b.isLt; omega
    have hfa : toF a = p ⟨(i0.val + 6 * a.val) % 13, Nat.mod_lt _ (by omega)⟩ := by simp [toF, ha13]
    have hfb : toF b = p ⟨(i0.val + 6 * b.val) % 13, Nat.mod_lt _ (by omega)⟩ := by simp [toF, hb13]
    rw [hfa, hfb, hp_adj_iff]
    dsimp only
    have hstep6 : ∀ x : ℕ, ((i0.val + 6 * x) % 13 + 6) % 13 = (i0.val + 6 * ((x + 1) % 13)) % 13 := by
      intro x
      rw [Nat.add_mod ((i0.val + 6 * x) % 13), Nat.mod_mod, ← Nat.add_mod]
      rw [show i0.val + 6 * x + 6 = i0.val + 6 * (x + 1) by ring]
      rw [Nat.add_mod i0.val (6 * ((x + 1) % 13)), Nat.mul_mod 6 ((x + 1) % 13), Nat.mod_mod,
        ← Nat.mul_mod 6 (x + 1), ← Nat.add_mod]
    have hstep7 : ∀ x : ℕ, ((i0.val + 6 * x) % 13 + 7) % 13 = (i0.val + 6 * ((x + 12) % 13)) % 13 := by
      intro x
      rw [Nat.add_mod ((i0.val + 6 * x) % 13), Nat.mod_mod, ← Nat.add_mod]
      have h1 : (i0.val + 6 * x + 7) % 13 = (i0.val + 6 * (x + 12)) % 13 := by
        rw [show i0.val + 6 * (x + 12) = (i0.val + 6 * x + 7) + 13 * 5 by ring, Nat.add_mul_mod_self_left]
      rw [h1, Nat.add_mod i0.val (6 * ((x + 12) % 13)), Nat.mul_mod 6 ((x + 12) % 13), Nat.mod_mod,
        ← Nat.mul_mod 6 (x + 12), ← Nat.add_mod]
    constructor
    · rintro ⟨hne, (⟨_, _, h1⟩ | ⟨h13, _⟩) | (⟨_, _, h2⟩ | ⟨h13, _⟩)⟩
      · left; rw [hstep6, h1]
      · omega
      · right; rw [hstep7]
        have hba : (a.val + 12) % 13 = b.val := by omega
        rw [hba]
      · omega
    · rintro (h6 | h7)
      · rw [hstep6] at h6
        have hb_eq : b.val = (a.val + 1) % 13 := hmod13_cancel b.val ((a.val + 1) % 13) hb_lt (Nat.mod_lt _ (by omega)) h6
        have hne : a ≠ b := fun h => by subst h; omega
        exact ⟨hne, Or.inl (Or.inl ⟨ha_lt, hb_lt, hb_eq⟩)⟩
      · rw [hstep7] at h7
        have hb_eq : b.val = (a.val + 12) % 13 := hmod13_cancel b.val ((a.val + 12) % 13) hb_lt (Nat.mod_lt _ (by omega)) h7
        have ha_eq : (b.val + 1) % 13 = a.val := by omega
        have hne : a ≠ b := fun h => by subst h; omega
        exact ⟨hne, Or.inr (Or.inl ⟨hb_lt, ha_lt, ha_eq.symm⟩)⟩

/-- Case 1 of graph trichotomy: every core vertex has core-degree 2, yielding an odd star-cycle
covering all of `Core`. -/
lemma graph_trichotomy_cycle {v : Fin 14 → Pt} (hv : Admissible v) (hconn : (diameterGraph v).Connected)
    {coreNbrs : Fin 14 → Finset (Fin 14)}
    (hmem_cn : ∀ u x, x ∈ coreNbrs u ↔ isAdj v u x ∧ isCore v x)
    {c1 : Fin 14} (hcore1 : isCore v c1)
    (hcore_ge1 : ∀ u : Fin 14, isCore v u → 1 ≤ (coreNbrs u).card)
    (hnext_core : ∀ cur prev : Fin 14, (coreNbrs cur).card = 2 → prev ∈ coreNbrs cur →
      ∃ nxt : Fin 14, nxt ∈ coreNbrs cur ∧ nxt ≠ prev ∧ ∀ z ∈ coreNbrs cur, z = prev ∨ z = nxt)
    (hall2 : ∀ u : Fin 14, isCore v u → (coreNbrs u).card = 2) :
    ∃ (k : ℕ) (_ : NeZero k) (p : Fin k → Fin 14),
      (k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13) ∧
      Function.Injective p ∧
      StrictMono (fun i : Fin k => (p i - p 0).val) ∧
      (∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k - 1) / 2) % k, Nat.mod_lt _ (NeZero.pos k)⟩)) ∧
      (∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k + 1) / 2) % k, Nat.mod_lt _ (NeZero.pos k)⟩)) ∧
      (k = 13 → ∀ x : Fin 14, isCore v x ↔ ∃ i : Fin k, p i = x) := by
  classical
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hcore_ge1 c1 hcore1))
  let step : ℕ → Fin 14 × Fin 14 := fun n =>
    Nat.rec (c1, u1) (fun _ p =>
      if h : (coreNbrs p.2).card = 2 ∧ p.1 ∈ coreNbrs p.2 then
        (p.2, (hnext_core p.2 p.1 h.1 h.2).choose)
      else p) n
  let f : ℕ → Fin 14 := fun n => (step n).1
  have hstep_inv : ∀ n : ℕ, isCore v (step n).1 ∧ isCore v (step n).2 ∧
      isAdj v (step n).1 (step n).2 ∧ (step n).1 ∈ coreNbrs (step n).2 := by
    intro n; induction n with
    | zero =>
      simp only [step]
      rw [hmem_cn] at hu1 ⊢
      exact ⟨hcore1, hu1.2, hu1.1, isAdj_symm hu1.1, hcore1⟩
    | succ m ih =>
      have h2 : (coreNbrs (step m).2).card = 2 := hall2 _ ih.2.1
      have hcond : (coreNbrs (step m).2).card = 2 ∧ (step m).1 ∈ coreNbrs (step m).2 := ⟨h2, ih.2.2.2⟩
      have hstep_eq : step (m + 1) = ((step m).2, (hnext_core (step m).2 (step m).1 h2 ih.2.2.2).choose) := by
        change (if h : _ then _ else _) = _; rw [dif_pos hcond]
      rw [hstep_eq]
      have hspec := (hnext_core (step m).2 (step m).1 h2 ih.2.2.2).choose_spec
      have hmem := (hmem_cn _ _).mp hspec.1
      exact ⟨ih.2.1, hmem.2, hmem.1, (hmem_cn _ _).mpr ⟨isAdj_symm hmem.1, ih.2.1⟩⟩
  have hf_succ : ∀ n : ℕ, f (n + 1) = (step n).2 := by
    intro n
    have ih := hstep_inv n
    have h2 := hall2 _ ih.2.1
    have hcond : (coreNbrs (step n).2).card = 2 ∧ (step n).1 ∈ coreNbrs (step n).2 := ⟨h2, ih.2.2.2⟩
    dsimp only [f]; change ((if h : _ then _ else _) : Fin 14 × Fin 14).1 = _; rw [dif_pos hcond]
  have hf_adj : ∀ n : ℕ, isAdj v (f n) (f (n + 1)) := fun n => by
    rw [hf_succ]; exact (hstep_inv n).2.2.1
  have hf_core : ∀ n : ℕ, isCore v (f n) := fun n => (hstep_inv n).1
  have hf_ne2 : ∀ n : ℕ, f (n + 2) ≠ f n := by
    intro n
    have ih := hstep_inv n
    have h2 := hall2 _ ih.2.1
    have hcond : (coreNbrs (step n).2).card = 2 ∧ (step n).1 ∈ coreNbrs (step n).2 := ⟨h2, ih.2.2.2⟩
    have heq2 : f (n + 2) = (hnext_core (step n).2 (step n).1 h2 ih.2.2.2).choose := by
      rw [hf_succ (n + 1)]; change ((if h : _ then _ else _) : Fin 14 × Fin 14).2 = _; rw [dif_pos hcond]
    rw [heq2]
    exact (hnext_core (step n).2 (step n).1 h2 ih.2.2.2).choose_spec.2.1
  have hex_rep : ∃ j : ℕ, 0 < j ∧ j ≤ 14 ∧ ∃ i < j, f i = f j := by
    have hnotinj : ¬Function.Injective (fun m : Fin 15 => f m.val) := by
      intro hinj; have hle := Fintype.card_le_of_injective _ hinj; simp at hle
    unfold Function.Injective at hnotinj; push Not at hnotinj
    rcases hnotinj with ⟨a, b, hab, hne⟩
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => hne (Fin.ext e)) with h | h
    · exact ⟨b.val, by omega, by have := b.isLt; omega, a.val, h, hab⟩
    · exact ⟨a.val, by omega, by have := a.isLt; omega, b.val, h, hab.symm⟩
  let k : ℕ := Nat.find hex_rep
  have hk_spec : 0 < k ∧ k ≤ 14 ∧ ∃ i < k, f i = f k := Nat.find_spec hex_rep
  have hk_min : ∀ j < k, ∀ i < j, f i ≠ f j := by
    intro j hjk i hij heq
    have h0 : 0 < j := by omega
    exact Nat.find_min hex_rep hjk ⟨h0, by omega, i, hij, heq⟩
  obtain ⟨i0, hi0_lt, hi0_eq⟩ := hk_spec.2.2
  have hi0_zero : i0 = 0 := by
    by_contra hpos
    have hprev_mem : f (i0 - 1) ∈ coreNbrs (f i0) := by
      rw [hmem_cn]; have := hf_adj (i0 - 1); rw [show i0 - 1 + 1 = i0 by omega] at this
      exact ⟨isAdj_symm this, hf_core _⟩
    have hnext_mem : f (i0 + 1) ∈ coreNbrs (f i0) := (hmem_cn _ _).mpr ⟨hf_adj i0, hf_core (i0 + 1)⟩
    have hk1_mem : f (k - 1) ∈ coreNbrs (f i0) := by
      rw [hmem_cn]; have := hf_adj (k - 1); rw [show k - 1 + 1 = k by omega, ← hi0_eq] at this
      exact ⟨isAdj_symm this, hf_core _⟩
    have hpos_i0 : 0 < i0 := Nat.pos_of_ne_zero hpos
    have hne_pn : f (i0 - 1) ≠ f (i0 + 1) := by
      have := hf_ne2 (i0 - 1); rw [show i0 - 1 + 2 = i0 + 1 by omega] at this; exact this.symm
    have h2 := hall2 (f i0) (hf_core i0)
    obtain ⟨nxt, _, _, hnxt_all⟩ := hnext_core (f i0) (f (i0 - 1)) h2 hprev_mem
    have hnxt_eq : nxt = f (i0 + 1) := by
      rcases hnxt_all (f (i0 + 1)) hnext_mem with h | h
      · exact absurd h.symm hne_pn
      · exact h.symm
    rcases hnxt_all (f (k - 1)) hk1_mem with h1 | h2'
    · exact hk_min (k - 1) (by omega) (i0 - 1) (by omega) h1.symm
    · rw [hnxt_eq] at h2'
      have hi0_ne_last : i0 ≠ k - 1 := fun e => (hf_adj (k - 1)).1 (by
        rw [show k - 1 + 1 = k by omega, ← hi0_eq, e])
      by_cases heq : i0 + 1 = k - 1
      · have := hf_ne2 i0; rw [show i0 + 2 = k by omega] at this; exact this hi0_eq.symm
      · exact hk_min (k - 1) (by omega) (i0 + 1) (by omega) h2'.symm
  subst hi0_zero
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with h1 | h2
    · exact (hf_adj 0).1 (by simpa [h1] using hi0_eq)
    · exact hf_ne2 0 (by simpa [h2] using hi0_eq.symm)
  let w : Fin k → Fin 14 := fun m => f m.val
  have hw_inj : Function.Injective w := by
    intro a b hab; by_contra hne
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => hne (Fin.ext e)) with h | h
    · exact hk_min b.val b.isLt a.val h hab
    · exact hk_min a.val a.isLt b.val h hab.symm
  have hw_adj : ∀ m : Fin k, isAdj v (w m) (w ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro m
    by_cases hlast : m.val + 1 = k
    · have hmod : (m.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
      have hfm : f (m.val + 1) = f 0 := by rw [hlast, ← hi0_eq]
      dsimp only [w]; rw [hmod, ← hfm]; exact hf_adj m.val
    · have hmod : (m.val + 1) % k = m.val + 1 := Nat.mod_eq_of_lt (by have := m.isLt; omega)
      dsimp only [w]; rw [hmod]; exact hf_adj m.val
  have hw_core_all : ∀ x : Fin 14, isCore v x ↔ ∃ m : Fin k, w m = x := by
    intro x; constructor
    · intro hx
      obtain ⟨l, hhd, hlast, hmem, hch⟩ := core_reachable hconn (hf_core 0) hx
      have hclosed : ∀ a b : Fin 14, (∃ m : Fin k, w m = a) → isAdj v a b → isCore v b →
          ∃ m' : Fin k, w m' = b := by
        rintro a b ⟨m, rfl⟩ hab hb
        set mp : Fin k := ⟨(m.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        set mn : Fin k := ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hmp : w mp ∈ coreNbrs (w m) := by
          rw [hmem_cn]
          have h1 := hw_adj mp
          have hmod : (mp.val + 1) % k = m.val := by
            dsimp [mp]; have hm := m.isLt
            by_cases h0 : m.val = 0
            · have hk1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
              rw [h0, zero_add, hk1, show k - 1 + 1 = k by omega, Nat.mod_self]
            · have hsub : (m.val + k - 1) % k = m.val - 1 := by
                rw [show (m.val + k - 1) % k = ((m.val - 1) + k) % k from congrArg (· % k) (by omega),
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub, show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt hm]
          exact ⟨isAdj_symm (by simpa [hmod] using h1), hf_core _⟩
        have hmn : w mn ∈ coreNbrs (w m) := (hmem_cn _ _).mpr ⟨hw_adj m, hf_core _⟩
        have hne_pn : w mp ≠ w mn := fun e => by
          have hval := congrArg Fin.val (hw_inj e); dsimp [mp, mn] at hval; have hm := m.isLt
          have hmp_v : (m.val + k - 1) % k = if m.val = 0 then k - 1 else m.val - 1 := by
            split_ifs with h0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            · rw [show (m.val + k - 1) % k = ((m.val - 1) + k) % k from congrArg (· % k) (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hmn_v : (m.val + 1) % k = if m.val + 1 = k then 0 else m.val + 1 := by
            split_ifs with h1
            · rw [h1, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [hmp_v, hmn_v] at hval; split_ifs at hval <;> omega
        obtain ⟨nxt, _, _, hall⟩ := hnext_core (w m) (w mp) (hall2 _ (hf_core _)) hmp
        have hnxt_eq : nxt = w mn := (hall (w mn) hmn).resolve_left hne_pn.symm |>.symm
        have hb_mem : b ∈ coreNbrs (w m) := (hmem_cn _ _).mpr ⟨hab, hb⟩
        rcases hall b hb_mem with h1 | h2
        · exact ⟨mp, h1.symm⟩
        · exact ⟨mn, (h2.trans hnxt_eq).symm⟩
      have hl_ind : ∀ (l : List (Fin 14)) (a : Fin 14), l.head? = some a →
          (∃ m : Fin k, w m = a) → (∀ z ∈ l, isCore v z) → l.IsChain (isAdj v) →
          ∀ z ∈ l, ∃ m : Fin k, w m = z := by
        intro l; induction l with
        | nil => intro _ h; simp at h
        | cons hd tl ih =>
          intro a hhd ha hmem hch z hz
          have hha : hd = a := Option.some.inj (by simpa using hhd); subst hha
          rcases List.mem_cons.mp hz with rfl | hztl
          · exact ha
          · cases tl with
            | nil => simp at hztl
            | cons hd2 tl2 =>
              have hadj1 : isAdj v hd hd2 := (List.isChain_cons_cons.mp hch).1
              have hch2 : (hd2 :: tl2).IsChain (isAdj v) := (List.isChain_cons_cons.mp hch).2
              exact ih hd2 rfl (hclosed hd hd2 ha hadj1 (hmem hd2 (by simp)))
                (fun u hu => hmem u (by simp [hu])) hch2 z hztl
      exact hl_ind l (f 0) hhd ⟨⟨0, by omega⟩, rfl⟩ hmem hch x (List.mem_of_getLast? hlast)
    · rintro ⟨m, rfl⟩; exact hf_core m.val
  haveI : NeZero k := ⟨by omega⟩
  obtain ⟨hk_odd, p, hp_rng, hp_mono, hp_adj1, hp_adj2⟩ :=
    thrackle_cycle_odd_star hv hk3 hk_spec.2.1 w hw_inj hw_adj
  have hp_inj : Function.Injective p := by
    intro a b hab; by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (congrArg (fun x => (x - p 0).val) hab) (hp_mono h).ne
    · exact absurd (congrArg (fun x => (x - p 0).val) hab) (hp_mono h).ne'
  exact ⟨k, inferInstance, p, hk_odd, hp_inj, hp_mono, hp_adj1, hp_adj2, fun _ x =>
    (hw_core_all x).trans (hp_rng x).symm⟩

/-- Case 2a of graph trichotomy: when a core vertex has core-degree 1, extracts the induced
spine path `u 0 - u 1 - ... - u r` (`r ≥ 1`) covering all of `Core` with no chords. -/
lemma graph_trichotomy_path_extract {v : Fin 14 → Pt} (hconn : (diameterGraph v).Connected)
    {coreNbrs : Fin 14 → Finset (Fin 14)}
    (hmem_cn : ∀ u x, x ∈ coreNbrs u ↔ isAdj v u x ∧ isCore v x)
    (hcore_le2 : ∀ u : Fin 14, (coreNbrs u).card ≤ 2)
    (hcore_ge1 : ∀ u : Fin 14, isCore v u → 1 ≤ (coreNbrs u).card)
    (hnext_core : ∀ cur prev : Fin 14, (coreNbrs cur).card = 2 → prev ∈ coreNbrs cur →
      ∃ nxt : Fin 14, nxt ∈ coreNbrs cur ∧ nxt ≠ prev ∧ ∀ z ∈ coreNbrs cur, z = prev ∨ z = nxt)
    {u0 : Fin 14} (hu0_core : isCore v u0) (hu0_ne2 : (coreNbrs u0).card ≠ 2) :
    ∃ (r : ℕ) (u : ℕ → Fin 14), 1 ≤ r ∧
      (∀ t < r, isAdj v (u t) (u (t + 1))) ∧
      (∀ t ≤ r, isCore v (u t)) ∧
      (∀ a b : ℕ, a ≤ r → b ≤ r → u a = u b → a = b) ∧
      (∀ x : Fin 14, isCore v x ↔ ∃ t ≤ r, u t = x) ∧
      (∀ a b : ℕ, a ≤ r → b ≤ r → isAdj v (u a) (u b) → b = a + 1 ∨ a = b + 1) := by
  classical
  have hu0_deg1 : (coreNbrs u0).card = 1 := by
    have h1 := hcore_ge1 u0 hu0_core; have h2 := hcore_le2 u0; omega
  obtain ⟨u1, hu1_eq⟩ := Finset.card_eq_one.mp hu0_deg1
  have hu1_mem : u1 ∈ coreNbrs u0 := by rw [hu1_eq]; simp
  let step : ℕ → Fin 14 × Fin 14 := fun n =>
    Nat.rec (u0, u1) (fun _ p =>
      if h : (coreNbrs p.2).card = 2 ∧ p.1 ∈ coreNbrs p.2 then
        (p.2, (hnext_core p.2 p.1 h.1 h.2).choose)
      else p) n
  let f : ℕ → Fin 14 := fun n => (step n).1
  have hstep_stop_or : ∀ n : ℕ, isCore v (step n).1 ∧ isCore v (step n).2 ∧
      isAdj v (step n).1 (step n).2 ∧ (step n).1 ∈ coreNbrs (step n).2 := by
    intro n; induction n with
    | zero =>
      simp only [step]
      have hu1' := (hmem_cn _ _).mp hu1_mem
      exact ⟨hu0_core, hu1'.2, hu1'.1, (hmem_cn _ _).mpr ⟨isAdj_symm hu1'.1, hu0_core⟩⟩
    | succ m ih =>
      by_cases h2 : (coreNbrs (step m).2).card = 2
      · have hcond : (coreNbrs (step m).2).card = 2 ∧ (step m).1 ∈ coreNbrs (step m).2 := ⟨h2, ih.2.2.2⟩
        have hstep_eq : step (m + 1) = ((step m).2, (hnext_core (step m).2 (step m).1 h2 ih.2.2.2).choose) := by
          change (if h : _ then _ else _) = _; rw [dif_pos hcond]
        rw [hstep_eq]
        have hmem := (hmem_cn _ _).mp (hnext_core (step m).2 (step m).1 h2 ih.2.2.2).choose_spec.1
        exact ⟨ih.2.1, hmem.2, hmem.1, (hmem_cn _ _).mpr ⟨isAdj_symm hmem.1, ih.2.1⟩⟩
      · have hcond : ¬((coreNbrs (step m).2).card = 2 ∧ (step m).1 ∈ coreNbrs (step m).2) := fun h => h2 h.1
        have hstep_eq : step (m + 1) = step m := by
          change (if h : _ then _ else _) = _; rw [dif_neg hcond]
        rw [hstep_eq]; exact ih
  have hex_end : ∃ n : ℕ, n ≤ 12 ∧ (coreNbrs (step n).2).card = 1 := by
    by_contra hno; push Not at hno
    have hall2_path : ∀ n ≤ 12, (coreNbrs (step n).2).card = 2 := fun n hn => by
      have h1 := hcore_ge1 _ (hstep_stop_or n).2.1
      have h2 := hcore_le2 (step n).2
      have hne1 := hno n hn; omega
    have hf_succ : ∀ n ≤ 12, f (n + 1) = (step n).2 := fun n hn => by
      have ih := hstep_stop_or n
      have h2 := hall2_path n hn
      dsimp only [f]; change ((if h : _ then _ else _) : Fin 14 × Fin 14).1 = _; rw [dif_pos ⟨h2, ih.2.2.2⟩]
    have hf_adj : ∀ n ≤ 12, isAdj v (f n) (f (n + 1)) := fun n hn => by
      rw [hf_succ n hn]; exact (hstep_stop_or n).2.2.1
    have hf_ne2 : ∀ n ≤ 11, f (n + 2) ≠ f n := fun n hn => by
      have ih := hstep_stop_or n
      have h2 := hall2_path n (by omega)
      have heq2 : f (n + 2) = (hnext_core (step n).2 (step n).1 h2 ih.2.2.2).choose := by
        rw [hf_succ (n + 1) (by omega)]
        change ((if h : _ then _ else _) : Fin 14 × Fin 14).2 = _; rw [dif_pos ⟨h2, ih.2.2.2⟩]
      rw [heq2]; exact (hnext_core (step n).2 (step n).1 h2 ih.2.2.2).choose_spec.2.1
    have h2_12 := hall2_path 12 le_rfl
    have hf13 : f 13 = (step 12).2 := hf_succ 12 le_rfl
    let g : Fin 15 → Fin 14 := fun m => if m.val ≤ 13 then f m.val else (step 13).2
    have hni : ¬Function.Injective g := fun hi => by have := Fintype.card_le_of_injective _ hi; simp at this
    unfold Function.Injective at hni; push Not at hni
    rcases hni with ⟨a, b, hab, hne⟩
    have hstep13 : step 13 = (f 13, (hnext_core (step 12).2 (step 12).1 h2_12 (hstep_stop_or 12).2.2.2).choose) := by
      have hs : step 13 = if h : (coreNbrs (step 12).2).card = 2 ∧ (step 12).1 ∈ coreNbrs (step 12).2 then
          ((step 12).2, (hnext_core (step 12).2 (step 12).1 h.1 h.2).choose) else step 12 := rfl
      rw [hs, dif_pos ⟨h2_12, (hstep_stop_or 12).2.2.2⟩, hf13]
    have hg_adj : ∀ (m : ℕ) (hm : m < 14), isAdj v (g ⟨m, by omega⟩) (g ⟨m + 1, by omega⟩) := by
      intro m hm
      by_cases hm13 : m < 13
      · simp only [g, show m ≤ 13 by omega, show m + 1 ≤ 13 by omega, ↓reduceIte]; exact hf_adj m (by omega)
      · have hm' : m = 13 := by omega
        subst hm'; simp only [g, show 13 ≤ 13 by omega, show ¬(14 ≤ 13) by omega, ↓reduceIte]
        have := (hstep_stop_or 13).2.2.1; rwa [show (step 13).1 = f 13 from rfl] at this
    have hg_ne2 : ∀ (m : ℕ) (hm : m < 13), g ⟨m + 2, by omega⟩ ≠ g ⟨m, by omega⟩ := by
      intro m hm
      by_cases hm12 : m < 12
      · simp only [g, show m + 2 ≤ 13 by omega, show m ≤ 13 by omega, ↓reduceIte]; exact hf_ne2 m (by omega)
      · have hm' : m = 12 := by omega
        subst hm'; simp only [g, show ¬(14 ≤ 13) by omega, show 12 ≤ 13 by omega, ↓reduceIte]
        rw [hstep13]; dsimp only
        exact (hnext_core (step 12).2 (step 12).1 h2_12 (hstep_stop_or 12).2.2.2).choose_spec.2.1
    have hg_core : ∀ m : Fin 15, isCore v (g m) := fun m => by
      dsimp only [g]; split_ifs; exact (hstep_stop_or m.val).1; exact (hstep_stop_or 13).2.1
    have hg_deg2 : ∀ (m : ℕ), 1 ≤ m → ∀ (hm13 : m ≤ 13), (coreNbrs (g ⟨m, by omega⟩)).card = 2 := by
      intro m hm1 hm13
      simp only [g, hm13, ↓reduceIte]
      rw [show f m = (step (m - 1)).2 from by have := hf_succ (m - 1) (by omega); rwa [show m - 1 + 1 = m by omega] at this]
      exact hall2_path (m - 1) (by omega)
    have hex_g : ∃ (j : ℕ), 0 < j ∧ j ≤ 14 ∧ ∃ (i : ℕ) (_ : i < j), ∃ (hi15 : i < 15) (hj15 : j < 15),
        g ⟨i, hi15⟩ = g ⟨j, hj15⟩ := by
      rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => hne (Fin.ext e)) with h | h
      · exact ⟨b.val, by omega, by have := b.isLt; omega, a.val, h, a.isLt, b.isLt, hab⟩
      · exact ⟨a.val, by omega, by have := a.isLt; omega, b.val, h, b.isLt, a.isLt, hab.symm⟩
    let j0 := Nat.find hex_g
    have hj0_spec := Nat.find_spec hex_g
    have hj0_pos : 0 < j0 := hj0_spec.1
    have hj0_le : j0 ≤ 14 := hj0_spec.2.1
    obtain ⟨i0, hi0_lt, hi0_15, hj0_15, hi0_eq⟩ := hj0_spec.2.2
    have hj0_min : ∀ (j : ℕ), j < j0 → ∀ (i : ℕ), i < j →
        ∀ (hi15 : i < 15) (hj15 : j < 15),
        g ⟨i, hi15⟩ ≠ g ⟨j, hj15⟩ := fun j hj i hi hi15 hj15 heq =>
      Nat.find_min hex_g hj ⟨by omega, by omega, i, hi, hi15, hj15, heq⟩
    by_cases hi0 : i0 = 0
    · subst hi0
      have hmem1 : g ⟨j0 - 1, by omega⟩ ∈ coreNbrs u0 := by
        rw [hmem_cn]; have := hg_adj (j0 - 1) (by omega)
        have hfin : (⟨j0 - 1 + 1, by omega⟩ : Fin 15) = ⟨j0, hj0_15⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, ← hi0_eq] at this
        exact ⟨isAdj_symm this, hg_core _⟩
      rw [hu1_eq, Finset.mem_singleton] at hmem1
      have hg1 : g ⟨1, by omega⟩ = u1 := by
        simp only [g, show 1 ≤ 13 by omega, ↓reduceIte]; exact hf_succ 0 (by omega)
      have hmem1' : g ⟨j0 - 1, by omega⟩ = g ⟨1, by omega⟩ := hmem1.trans hg1.symm
      by_cases hj2 : j0 = 2
      · have hfin : (⟨2, by omega⟩ : Fin 15) = ⟨j0, hj0_15⟩ := Fin.ext (by dsimp only; exact hj2.symm)
        have heq2 : g ⟨2, by omega⟩ = g ⟨0, by omega⟩ := by
          rw [hfin]; exact hi0_eq.symm
        exact hg_ne2 0 (by omega) heq2
      · by_cases hj1 : j0 = 1
        · have hfin : (⟨1, by omega⟩ : Fin 15) = ⟨j0, hj0_15⟩ := Fin.ext (by dsimp only; exact hj1.symm)
          exact (hg_adj 0 (by omega)).1 (by
            change g 0 = g ⟨1, by omega⟩
            rw [hfin]; exact hi0_eq)
        · exact hj0_min (j0 - 1) (by omega) 1 (by omega) (by omega) (by omega) hmem1'.symm
    · have hi0_pos : 0 < i0 := Nat.pos_of_ne_zero hi0
      have h2i := hg_deg2 i0 (by omega) (by omega)
      have hp : g ⟨i0 - 1, by omega⟩ ∈ coreNbrs (g ⟨i0, by omega⟩) := by
        rw [hmem_cn]; have := hg_adj (i0 - 1) (by omega)
        have hfin : (⟨i0 - 1 + 1, by omega⟩ : Fin 15) = ⟨i0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin] at this
        exact ⟨isAdj_symm this, hg_core _⟩
      have hn : g ⟨i0 + 1, by omega⟩ ∈ coreNbrs (g ⟨i0, by omega⟩) := (hmem_cn _ _).mpr ⟨hg_adj i0 (by omega), hg_core _⟩
      have hj : g ⟨j0 - 1, by omega⟩ ∈ coreNbrs (g ⟨i0, by omega⟩) := by
        rw [hmem_cn]; have := hg_adj (j0 - 1) (by omega)
        have hfin : (⟨j0 - 1 + 1, by omega⟩ : Fin 15) = ⟨j0, hj0_15⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, ← hi0_eq] at this
        exact ⟨isAdj_symm this, hg_core _⟩
      have hne_pn : g ⟨i0 - 1, by omega⟩ ≠ g ⟨i0 + 1, by omega⟩ := by
        have := hg_ne2 (i0 - 1) (by omega)
        have hfin : (⟨i0 - 1 + 2, by omega⟩ : Fin 15) = ⟨i0 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin] at this; exact this.symm
      obtain ⟨nxt, _, _, hall⟩ := hnext_core _ _ h2i hp
      have hnxt_eq : nxt = g ⟨i0 + 1, by omega⟩ := (hall _ hn).resolve_left hne_pn.symm |>.symm
      rcases hall _ hj with h1 | h2
      · exact hj0_min (j0 - 1) (by omega) (i0 - 1) (by omega) (by omega) (by omega) h1.symm
      · rw [hnxt_eq] at h2
        have hi0_ne_last : i0 ≠ j0 - 1 := fun e => (hg_adj (j0 - 1) (by omega)).1 (by
          have hfin : (⟨j0 - 1 + 1, by omega⟩ : Fin 15) = ⟨j0, hj0_15⟩ := Fin.ext (by dsimp only; omega)
          have hf2 : (⟨j0 - 1, by omega⟩ : Fin 15) = ⟨i0, hi0_15⟩ := Fin.ext (by dsimp only; exact e.symm)
          rw [hfin, hf2]; exact hi0_eq)
        by_cases heq : i0 + 1 = j0 - 1
        · have := hg_ne2 i0 (by omega)
          have hfin : (⟨i0 + 2, by omega⟩ : Fin 15) = ⟨j0, hj0_15⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin] at this; exact this hi0_eq.symm
        · exact hj0_min (j0 - 1) (by omega) (i0 + 1) (by omega) (by omega) (by omega) h2.symm
  let m0 := Nat.find hex_end
  have hm0_spec := Nat.find_spec hex_end
  set r : ℕ := m0 + 1
  let u : ℕ → Fin 14 := fun t => if t ≤ m0 then (step t).1 else (step m0).2
  have hu_deg2 : ∀ t : ℕ, 1 ≤ t → t < r → (coreNbrs (u t)).card = 2 := by
    intro t ht1 htr
    have hlt : t - 1 < m0 := by omega
    have hne1 : (coreNbrs (step (t - 1)).2).card ≠ 1 := fun h1 =>
      Nat.find_min hex_end hlt ⟨by omega, h1⟩
    have hge1 := hcore_ge1 _ (hstep_stop_or (t - 1)).2.1
    have hle2 := hcore_le2 (step (t - 1)).2
    have h2 : (coreNbrs (step (t - 1)).2).card = 2 := by omega
    have hut : u t = (step (t - 1)).2 := by
      simp only [u, show t ≤ m0 by omega, ↓reduceIte]
      have hstep_eq : step t = ((step (t - 1)).2, (hnext_core (step (t - 1)).2 (step (t - 1)).1 h2 (hstep_stop_or (t - 1)).2.2.2).choose) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        change (if h : _ then _ else _) = _; rw [dif_pos ⟨h2, (hstep_stop_or (t - 1)).2.2.2⟩]
      exact congrArg Prod.fst hstep_eq
    rwa [hut]
  have hu_adj : ∀ t < r, isAdj v (u t) (u (t + 1)) := by
    intro t htr
    by_cases ht : t < m0
    · have hne1 : (coreNbrs (step t).2).card ≠ 1 := fun h1 =>
        Nat.find_min hex_end ht ⟨by omega, h1⟩
      have h2 : (coreNbrs (step t).2).card = 2 := by
        have := hcore_ge1 _ (hstep_stop_or t).2.1; have := hcore_le2 (step t).2; omega
      have hu1' : u (t + 1) = (step t).2 := by
        simp only [u, show t + 1 ≤ m0 by omega, ↓reduceIte]
        change ((if h : _ then _ else _) : Fin 14 × Fin 14).1 = _; rw [dif_pos ⟨h2, (hstep_stop_or t).2.2.2⟩]
      simp only [u, show t ≤ m0 by omega, ↓reduceIte, hu1']; exact (hstep_stop_or t).2.2.1
    · have htm : t = m0 := by omega
      subst htm
      simp only [u, le_refl, ↓reduceIte, show ¬(m0 + 1 ≤ m0) by omega]
      exact (hstep_stop_or m0).2.2.1
  have hu_core : ∀ t ≤ r, isCore v (u t) := fun t ht => by
    dsimp only [u]; split_ifs; exact (hstep_stop_or t).1; exact (hstep_stop_or m0).2.1
  have hu_ne2 : ∀ t : ℕ, t + 2 ≤ r → u (t + 2) ≠ u t := by
    intro t ht
    have hne1 : (coreNbrs (step t).2).card ≠ 1 := fun h1 =>
      Nat.find_min hex_end (show t < m0 by omega) ⟨by omega, h1⟩
    have h2 : (coreNbrs (step t).2).card = 2 := by
      have := hcore_ge1 _ (hstep_stop_or t).2.1; have := hcore_le2 (step t).2; omega
    have hu2 : u (t + 2) = (hnext_core (step t).2 (step t).1 h2 (hstep_stop_or t).2.2.2).choose := by
      by_cases hlt : t + 2 ≤ m0
      · have hne1' : (coreNbrs (step (t + 1)).2).card ≠ 1 := fun h1 =>
          Nat.find_min hex_end (show t + 1 < m0 by omega) ⟨by omega, h1⟩
        have h2' : (coreNbrs (step (t + 1)).2).card = 2 := by
          have := hcore_ge1 _ (hstep_stop_or (t + 1)).2.1; have := hcore_le2 (step (t + 1)).2; omega
        simp only [u, hlt, ↓reduceIte]
        have hs1 : step (t + 2) = ((step (t + 1)).2, (hnext_core (step (t + 1)).2 (step (t + 1)).1 h2' (hstep_stop_or (t + 1)).2.2.2).choose) := by
          change (if h : _ then _ else _) = _; rw [dif_pos ⟨h2', (hstep_stop_or (t + 1)).2.2.2⟩]
        have hs0 : step (t + 1) = ((step t).2, (hnext_core (step t).2 (step t).1 h2 (hstep_stop_or t).2.2.2).choose) := by
          change (if h : _ then _ else _) = _; rw [dif_pos ⟨h2, (hstep_stop_or t).2.2.2⟩]
        rw [hs1]; dsimp only; rw [hs0]
      · have heq : t + 1 = m0 := by omega
        have hneg : ¬(t + 2 ≤ m0) := by omega
        dsimp only [u]; rw [if_neg hneg, ← heq]
        have hs0 : step (t + 1) = ((step t).2, (hnext_core (step t).2 (step t).1 h2 (hstep_stop_or t).2.2.2).choose) := by
          change (if h : _ then _ else _) = _; rw [dif_pos ⟨h2, (hstep_stop_or t).2.2.2⟩]
        exact congrArg Prod.snd hs0
    have hu0' : u t = (step t).1 := by simp [u, show t ≤ m0 by omega]
    rw [hu2, hu0']
    exact (hnext_core (step t).2 (step t).1 h2 (hstep_stop_or t).2.2.2).choose_spec.2.1
  have hu1_val : u 1 = u1 := by
    by_cases hm0 : m0 = 0
    · simp [u, hm0, step]
    · have h2 : (coreNbrs (step 0).2).card = 2 := by
        have hne1 : (coreNbrs (step 0).2).card ≠ 1 := fun h =>
          Nat.find_min hex_end (show 0 < m0 by omega) ⟨by omega, h⟩
        have := hcore_ge1 _ (hstep_stop_or 0).2.1; have := hcore_le2 (step 0).2; omega
      simp only [u, show 1 ≤ m0 by omega, ↓reduceIte]
      change ((if h : _ then _ else _) : Fin 14 × Fin 14).1 = _; rw [dif_pos ⟨h2, (hstep_stop_or 0).2.2.2⟩]
  have hu_inj : ∀ a b : ℕ, a ≤ r → b ≤ r → u a = u b → a = b := by
    by_contra hnot; push Not at hnot
    have hex_p : ∃ j : ℕ, 0 < j ∧ j ≤ r ∧ ∃ i < j, u i = u j := by
      rcases hnot with ⟨a, b, ha, hb, hab, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨b, by omega, hb, a, h, hab⟩
      · exact ⟨a, by omega, ha, b, h, hab.symm⟩
    let j0 := Nat.find hex_p
    have hj0 := Nat.find_spec hex_p
    have hj0_min : ∀ j < j0, ∀ i < j, u i ≠ u j := fun j hj i hi heq =>
      Nat.find_min hex_p hj ⟨by omega, by omega, i, hi, heq⟩
    obtain ⟨i0, hi0_lt, hi0_eq⟩ := hj0.2.2
    by_cases hi0 : i0 = 0
    · subst hi0
      have hmem1 : u (j0 - 1) ∈ coreNbrs u0 := by
        rw [hmem_cn]; have := hu_adj (j0 - 1) (by omega)
        rw [show j0 - 1 + 1 = j0 by omega, ← hi0_eq] at this
        have hu0eq : u 0 = u0 := by simp [u, step]
        rw [hu0eq] at this; exact ⟨isAdj_symm this, hu_core _ (by omega)⟩
      rw [hu1_eq, Finset.mem_singleton, ← hu1_val] at hmem1
      by_cases hj1 : j0 = 1
      · exact (hu_adj 0 (by omega)).1 (by simpa only [zero_add, ← hj1] using hi0_eq)
      · by_cases hj2 : j0 = 2
        · exact hu_ne2 0 (by omega) (by
            have h2 : u j0 = u 2 := congrArg u hj2
            rw [zero_add, ← h2]; exact hi0_eq.symm)
        · exact hj0_min (j0 - 1) (by omega) 1 (by omega) hmem1.symm
    · have h2i := hu_deg2 i0 (by omega) (by omega)
      have hp : u (i0 - 1) ∈ coreNbrs (u i0) := by
        rw [hmem_cn]; have := hu_adj (i0 - 1) (by omega); rw [show i0 - 1 + 1 = i0 by omega] at this
        exact ⟨isAdj_symm this, hu_core _ (by omega)⟩
      have hn : u (i0 + 1) ∈ coreNbrs (u i0) := (hmem_cn _ _).mpr ⟨hu_adj i0 (by omega), hu_core _ (by omega)⟩
      have hi0_pos : 0 < i0 := Nat.pos_of_ne_zero hi0
      have hj : u (j0 - 1) ∈ coreNbrs (u i0) := by
        rw [hmem_cn]; have := hu_adj (j0 - 1) (by omega); rw [show j0 - 1 + 1 = j0 by omega, ← hi0_eq] at this
        exact ⟨isAdj_symm this, hu_core _ (by omega)⟩
      have hne_pn : u (i0 - 1) ≠ u (i0 + 1) := by
        have := hu_ne2 (i0 - 1) (by omega); rw [show i0 - 1 + 2 = i0 + 1 by omega] at this; exact this.symm
      obtain ⟨nxt, _, _, hall⟩ := hnext_core _ _ h2i hp
      have hnxt_eq : nxt = u (i0 + 1) := (hall _ hn).resolve_left hne_pn.symm |>.symm
      rcases hall _ hj with h1 | h2
      · exact hj0_min (j0 - 1) (by omega) (i0 - 1) (by omega) h1.symm
      · rw [hnxt_eq] at h2
        have hi0_ne_last : i0 ≠ j0 - 1 := fun e => (hu_adj (j0 - 1) (by omega)).1 (by
          rw [show j0 - 1 + 1 = j0 by omega, ← hi0_eq, e])
        by_cases heq : i0 + 1 = j0 - 1
        · have := hu_ne2 i0 (by omega); rw [show i0 + 2 = j0 by omega] at this; exact this hi0_eq.symm
        · exact hj0_min (j0 - 1) (by omega) (i0 + 1) (by omega) h2.symm
  have hu_core_all : ∀ x : Fin 14, isCore v x ↔ ∃ t ≤ r, u t = x := by
    intro x; constructor
    · intro hx
      have hclosed : ∀ a b : Fin 14, (∃ t ≤ r, u t = a) → isAdj v a b → isCore v b →
          ∃ t' ≤ r, u t' = b := by
        rintro a b ⟨t, htr, rfl⟩ hab hb
        have hb_mem : b ∈ coreNbrs (u t) := (hmem_cn _ _).mpr ⟨hab, hb⟩
        by_cases ht0 : t = 0
        · subst ht0
          have hu0eq : u 0 = u0 := by simp [u, step]
          rw [hu0eq, hu1_eq, Finset.mem_singleton] at hb_mem
          exact ⟨1, by omega, hu1_val.trans hb_mem.symm⟩
        · by_cases htr_eq : t = r
          · subst htr_eq
            have hdeg1 : (coreNbrs (u r)).card = 1 := by
              have hrew : u r = (step m0).2 := by simp [u, r]
              rw [hrew]; exact hm0_spec.2
            have hprev : u (r - 1) ∈ coreNbrs (u r) := by
              rw [hmem_cn]; have := hu_adj (r - 1) (by omega); rw [show r - 1 + 1 = r by omega] at this
              exact ⟨isAdj_symm this, hu_core _ (by omega)⟩
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdeg1
            rw [hz, Finset.mem_singleton] at hb_mem hprev
            exact ⟨r - 1, by omega, hprev.trans hb_mem.symm⟩
          · have h2 := hu_deg2 t (by omega) (by omega)
            have hp : u (t - 1) ∈ coreNbrs (u t) := by
              rw [hmem_cn]; have := hu_adj (t - 1) (by omega); rw [show t - 1 + 1 = t by omega] at this
              exact ⟨isAdj_symm this, hu_core _ (by omega)⟩
            have hn : u (t + 1) ∈ coreNbrs (u t) := (hmem_cn _ _).mpr ⟨hu_adj t (by omega), hu_core _ (by omega)⟩
            have hne_pn : u (t - 1) ≠ u (t + 1) := by
              have := hu_ne2 (t - 1) (by omega); rw [show t - 1 + 2 = t + 1 by omega] at this; exact this.symm
            obtain ⟨nxt, _, _, hall⟩ := hnext_core _ _ h2 hp
            have hnxt_eq : nxt = u (t + 1) := (hall _ hn).resolve_left hne_pn.symm |>.symm
            rcases hall b hb_mem with h1 | h2'
            · exact ⟨t - 1, by omega, h1.symm⟩
            · exact ⟨t + 1, by omega, (h2'.trans hnxt_eq).symm⟩
      obtain ⟨l, hhd, hlast, hmem, hch⟩ := core_reachable hconn (hu_core 0 (by omega)) hx
      have hl_ind : ∀ (l : List (Fin 14)) (a : Fin 14), l.head? = some a →
          (∃ t ≤ r, u t = a) → (∀ z ∈ l, isCore v z) → l.IsChain (isAdj v) →
          ∀ z ∈ l, ∃ t ≤ r, u t = z := by
        intro l; induction l with
        | nil => intro _ h; simp at h
        | cons hd tl ih =>
          intro a hhd ha hmem hch z hz
          have hha : hd = a := Option.some.inj (by simpa using hhd); subst hha
          rcases List.mem_cons.mp hz with rfl | hztl
          · exact ha
          · cases tl with
            | nil => simp at hztl
            | cons hd2 tl2 =>
              have hadj1 : isAdj v hd hd2 := (List.isChain_cons_cons.mp hch).1
              have hch2 : (hd2 :: tl2).IsChain (isAdj v) := (List.isChain_cons_cons.mp hch).2
              exact ih hd2 rfl (hclosed hd hd2 ha hadj1 (hmem hd2 (by simp)))
                (fun z' hz' => hmem z' (by simp [hz'])) hch2 z hztl
      exact hl_ind l (u 0) hhd ⟨0, by omega, rfl⟩ hmem hch x (List.mem_of_getLast? hlast)
    · rintro ⟨t, htr, rfl⟩; exact hu_core t htr
  have hu_adj_iff : ∀ a b : ℕ, a ≤ r → b ≤ r → isAdj v (u a) (u b) → b = a + 1 ∨ a = b + 1 := by
    intro a b ha hb hab
    have hmem : u b ∈ coreNbrs (u a) := (hmem_cn _ _).mpr ⟨hab, hu_core b hb⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hu0eq : u 0 = u0 := by simp [u, step]
      rw [hu0eq, hu1_eq, Finset.mem_singleton] at hmem
      left; exact hu_inj b 1 hb (by omega) (hmem.trans hu1_val.symm)
    · by_cases har : a = r
      · subst har
        have hdeg1 : (coreNbrs (u r)).card = 1 := by
          have hrew : u r = (step m0).2 := by simp [u, r]
          rw [hrew]; exact hm0_spec.2
        have hprev : u (r - 1) ∈ coreNbrs (u r) := by
          rw [hmem_cn]; have := hu_adj (r - 1) (by omega); rw [show r - 1 + 1 = r by omega] at this
          exact ⟨isAdj_symm this, hu_core _ (by omega)⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdeg1
        rw [hz, Finset.mem_singleton] at hmem hprev
        right; have := hu_inj b (r - 1) hb (by omega) (hmem.trans hprev.symm); omega
      · have h2 := hu_deg2 a (by omega) (by omega)
        have hp : u (a - 1) ∈ coreNbrs (u a) := by
          rw [hmem_cn]; have := hu_adj (a - 1) (by omega); rw [show a - 1 + 1 = a by omega] at this
          exact ⟨isAdj_symm this, hu_core _ (by omega)⟩
        have hn : u (a + 1) ∈ coreNbrs (u a) := (hmem_cn _ _).mpr ⟨hu_adj a (by omega), hu_core _ (by omega)⟩
        have hne_pn : u (a - 1) ≠ u (a + 1) := by
          have := hu_ne2 (a - 1) (by omega); rw [show a - 1 + 2 = a + 1 by omega] at this; exact this.symm
        obtain ⟨nxt, _, _, hall⟩ := hnext_core _ _ h2 hp
        have hnxt_eq : nxt = u (a + 1) := (hall _ hn).resolve_left hne_pn.symm |>.symm
        rcases hall _ hmem with h1 | h2'
        · right; have := hu_inj b (a - 1) hb (by omega) h1; omega
        · left; exact hu_inj b (a + 1) hb (by omega) (h2'.trans hnxt_eq)
  exact ⟨r, u, by omega, hu_adj, hu_core, hu_inj, hu_core_all, hu_adj_iff⟩

/-- Case 2b of graph trichotomy: turns the chordless core path `u 0 - ... - u r` into a
shifted monotone bipartite staircase partition `{0..p-1}` vs `{p..13}` (`2 ≤ p ≤ 12`). -/
lemma graph_trichotomy_path_staircase {v : Fin 14 → Pt} (hv : Admissible v)
    (hconn : (diameterGraph v).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y)
    {r : ℕ} (hr1 : 1 ≤ r) (u : ℕ → Fin 14)
    (hu_adj : ∀ t < r, isAdj v (u t) (u (t + 1)))
    (hu_core : ∀ t ≤ r, isCore v (u t))
    (hu_inj : ∀ a b : ℕ, a ≤ r → b ≤ r → u a = u b → a = b)
    (hu_core_all : ∀ x : Fin 14, isCore v x ↔ ∃ t ≤ r, u t = x)
    (hu_adj_iff : ∀ a b : ℕ, a ≤ r → b ≤ r → isAdj v (u a) (u b) → b = a + 1 ∨ a = b + 1) :
    ∃ (shift : Fin 14) (p : ℕ), 2 ≤ p ∧ p ≤ 12 ∧
      (∀ a b : Fin 14, isAdj v (shift + a) (shift + b) →
        (a.val < p ∧ p ≤ b.val) ∨ (b.val < p ∧ p ≤ a.val)) ∧
      (∀ i1 i2 j1 j2 : Fin 14, i1.val < p → i2.val < p → p ≤ j1.val → p ≤ j2.val →
        isAdj v (shift + i1) (shift + j1) → isAdj v (shift + i2) (shift + j2) →
        i1.val < i2.val → j1.val ≤ j2.val) := by
  classical
  let inV1 : Fin 14 → Prop := fun x => ∃ t ≤ r, t % 2 = 0 ∧ isAdj v (u t) x
  let inV0 : Fin 14 → Prop := fun x => ∃ t ≤ r, t % 2 = 1 ∧ isAdj v (u t) x
  have hcover : ∀ x : Fin 14, inV0 x ∨ inV1 x := by
    intro x
    by_cases hx : isCore v x
    · obtain ⟨t, htr, rfl⟩ := (hu_core_all x).mp hx
      by_cases ht0 : t = 0
      · subst ht0; left; exact ⟨1, by omega, by omega, isAdj_symm (hu_adj 0 (by omega))⟩
      · by_cases hp : (t - 1) % 2 = 0
        · right; refine ⟨t - 1, by omega, hp, ?_⟩
          have := hu_adj (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at this
        · left; refine ⟨t - 1, by omega, by omega, ?_⟩
          have := hu_adj (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at this
    · obtain ⟨y, hxy⟩ := hdeg x
      have hy : isCore v y := noncore_neighbor_in_core hconn hdeg hxy hx
      obtain ⟨t, htr, rfl⟩ := (hu_core_all y).mp hy
      by_cases hp : t % 2 = 0
      · right; exact ⟨t, htr, hp, isAdj_symm hxy⟩
      · left; exact ⟨t, htr, by omega, isAdj_symm hxy⟩
  have hdisj : ∀ x : Fin 14, ¬(inV0 x ∧ inV1 x) := by
    rintro x ⟨⟨t0, ht0, hp0, ha0⟩, ⟨t1, ht1, hp1, ha1⟩⟩
    have htne : u t0 ≠ u t1 := fun h => by have := hu_inj t0 t1 ht0 ht1 h; omega
    have hx_core : isCore v x := ⟨u t0, u t1, htne, isAdj_symm ha0, isAdj_symm ha1⟩
    obtain ⟨tx, htx, rfl⟩ := (hu_core_all x).mp hx_core
    have h0 := hu_adj_iff t0 tx ht0 htx ha0
    have h1 := hu_adj_iff t1 tx ht1 htx ha1
    omega
  have hedge_bipart : ∀ a b : Fin 14, isAdj v a b → (inV0 a ∧ inV1 b) ∨ (inV1 a ∧ inV0 b) := by
    intro a b hab
    have hor_c : isCore v a ∨ isCore v b := by
      by_cases ha : isCore v a
      · exact Or.inl ha
      · exact Or.inr (noncore_neighbor_in_core hconn hdeg hab ha)
    have h_core_flip : ∀ x y : Fin 14, isCore v x → isAdj v x y →
        (inV0 x ∧ inV1 y) ∨ (inV1 x ∧ inV0 y) := by
      intro x y hx hxy
      obtain ⟨t, htr, rfl⟩ := (hu_core_all x).mp hx
      by_cases hp : t % 2 = 0
      · left
        refine ⟨?_, t, htr, hp, hxy⟩
        rcases hcover (u t) with h0 | h1
        · exact h0
        · exfalso
          rcases h1 with ⟨t', ht', hp', hadj'⟩
          have := hu_adj_iff t' t ht' htr hadj'; omega
      · right
        refine ⟨?_, t, htr, by omega, hxy⟩
        rcases hcover (u t) with h0 | h1
        · exfalso
          rcases h0 with ⟨t', ht', hp', hadj'⟩
          have := hu_adj_iff t' t ht' htr hadj'; omega
        · exact h1
    rcases hor_c with ha | hb
    · exact h_core_flip a b ha hab
    · rcases h_core_flip b a hb (isAdj_symm hab) with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact Or.inr ⟨h1, h0⟩
      · exact Or.inl ⟨h0, h1⟩
  have hu0_inV0 : inV0 (u 0) := ⟨1, by omega, by omega, isAdj_symm (hu_adj 0 (by omega))⟩
  have hu0_notV1 : ¬inV1 (u 0) := fun h => hdisj (u 0) ⟨hu0_inV0, h⟩
  have hNt_interval : ∀ t ≤ r, t % 2 = 0 →
      ∀ a b c : Fin 14, isAdj v (u t) a → isAdj v (u t) b →
        (a - u 0).val < (c - u 0).val → (c - u 0).val < (b - u 0).val →
        isAdj v (u t) c := by
    intro t htr htp a b c ha hb hac hcb
    set oa := (a - u 0).val
    set ob := (b - u 0).val
    set oc := (c - u 0).val
    set ot := (u t - u 0).val
    have hoa14 : oa < 14 := (a - u 0).isLt
    have hob14 : ob < 14 := (b - u 0).isLt
    have hoc14 : oc < 14 := (c - u 0).isLt
    have hot14 : ot < 14 := (u t - u 0).isLt
    have hut_not_between : ¬(oa < ot ∧ ot < ob) := by
      rintro ⟨h1, h2⟩
      have hu1_adj : isAdj v (u 0) (u 1) := hu_adj 0 (by omega)
      have ha0 : a ≠ u 0 := fun e => hu0_notV1 ⟨t, htr, htp, e ▸ ha⟩
      have hb0 : b ≠ u 0 := fun e => hu0_notV1 ⟨t, htr, htp, e ▸ hb⟩
      have hut0 : u t ≠ u 0 := fun e => by
        have : ot = 0 := by dsimp [ot]; rw [e]; simp
        omega
      have hpos_a : 0 < oa := by
        by_contra h0; apply ha0; have : a - u 0 = 0 := Fin.ext (by omega); simpa using congrArg (· + u 0) this
      have hab_ne : a ≠ b := fun e => by
        have : oa = ob := by dsimp [oa, ob]; rw [e]
        omega
      have hu1_ne_ut : u 1 ≠ u t := fun e => by have := hu_inj 1 t (by omega) htr e; omega
      by_cases h1a : u 1 = a
      · exact thrackle_no_noncross hv ⟨ha0.symm, ha.1.symm, hut0, h1⟩
          ⟨hut0.symm, hb.1, hb0, h2⟩ (h1a ▸ hu1_adj.2) hb.2
      · by_cases h1b : u 1 = b
        · have hcy1 : CyclicOrder a (u t) b := cyclicOrder_of_sub_lt h1 h2
          have hcy2 : CyclicOrder a b (u 0) := cyclicOrder_of_sub_lt_origin hpos_a (h1.trans h2)
          exact thrackle_no_noncross hv hcy1 hcy2 (by rw [dist_comm]; exact ha.2)
            (by rw [dist_comm, ← h1b]; exact hu1_adj.2)
        · set o1 := (u 1 - u 0).val
          have ho1_14 : o1 < 14 := (u 1 - u 0).isLt
          have hu1_pos : 0 < o1 := by
            by_contra h0; apply hu1_adj.1; have : u 1 - u 0 = 0 := Fin.ext (by omega)
            simpa using congrArg (· + u 0) this.symm
          have h1_lt : o1 < ot := by
            by_contra hge
            have hgt : ot < o1 := lt_of_le_of_ne (by omega) (fun e => hu1_ne_ut (by
              have : u t - u 0 = u 1 - u 0 := Fin.ext e; simpa using congrArg (· + u 0) this.symm))
            have hcy1 : CyclicOrder a (u t) (u 1) := cyclicOrder_of_sub_lt h1 hgt
            have hcy2 : CyclicOrder a (u 1) (u 0) := cyclicOrder_of_sub_lt_origin hpos_a (h1.trans hgt)
            exact thrackle_no_noncross hv hcy1 hcy2 (by rw [dist_comm]; exact ha.2)
              (by rw [dist_comm]; exact hu1_adj.2)
          exact thrackle_no_noncross hv ⟨hu1_adj.1, hu1_ne_ut, hut0, h1_lt⟩
            ⟨hut0.symm, hb.1, hb0, h2⟩ hu1_adj.2 hb.2
    have hca : c ≠ a := fun e => by have : oc = oa := by dsimp [oc, oa]; rw [e]
                                    omega
    have hcb_ne : c ≠ b := fun e => by have : oc = ob := by dsimp [oc, ob]; rw [e]
                                       omega
    have hut_c : u t ≠ c := fun e => by
      have : ot = oc := by dsimp [ot, oc]; rw [e]
      exact hut_not_between ⟨by omega, by omega⟩
    have hne_a : ot ≠ oa := fun e => ha.1 (by
      have : u t - u 0 = a - u 0 := Fin.ext e; simpa using congrArg (· + u 0) this)
    have hne_b : ot ≠ ob := fun e => hb.1 (by
      have : u t - u 0 = b - u 0 := Fin.ext e; simpa using congrArg (· + u 0) this)
    have htot_cases : ot < oa ∨ ob < ot := by
      by_contra hc; push Not at hc
      exact hut_not_between ⟨lt_of_le_of_ne hc.1 hne_a.symm, lt_of_le_of_ne hc.2 hne_b⟩
    have h1 : CyclicOrder (u t) a c := by
      rcases htot_cases with hlt | hgt
      · exact cyclicOrder_of_sub_lt hlt hac
      · exact cyclicOrder_rot (cyclicOrder_rot (cyclicOrder_of_sub_lt hac (hcb.trans hgt)))
    have h2 : CyclicOrder (u t) c b := by
      rcases htot_cases with hlt | hgt
      · exact cyclicOrder_of_sub_lt (hlt.trans hac) hcb
      · exact cyclicOrder_rot (cyclicOrder_rot (cyclicOrder_of_sub_lt hcb hgt))
    exact (between_neighbors_is_leaf hv hdeg h1 h2 ha hb).1
  have hV1_interval : ∀ a b c : Fin 14, inV1 a → inV1 b →
      (a - u 0).val < (c - u 0).val → (c - u 0).val < (b - u 0).val → inV1 c := by
    have hind : ∀ m : ℕ, 2 * m ≤ r →
        ∀ a b c : Fin 14, (∃ t ≤ 2 * m, t % 2 = 0 ∧ isAdj v (u t) a) →
          (∃ t ≤ 2 * m, t % 2 = 0 ∧ isAdj v (u t) b) →
          (a - u 0).val < (c - u 0).val → (c - u 0).val < (b - u 0).val →
          ∃ t ≤ 2 * m, t % 2 = 0 ∧ isAdj v (u t) c := by
      intro m; induction m with
      | zero =>
        rintro _ a b c ⟨t1, h1, _, ha⟩ ⟨t2, h2, _, hb⟩ hac hcb
        have ht1 : t1 = 0 := by omega
        have ht2 : t2 = 0 := by omega
        subst ht1; subst ht2
        exact ⟨0, le_rfl, rfl, hNt_interval 0 (by omega) rfl a b c ha hb hac hcb⟩
      | succ d ih =>
        intro h2d a b c ha hb hac hcb
        set w := u (2 * d + 1)
        have hw_prev : ∃ t ≤ 2 * d, t % 2 = 0 ∧ isAdj v (u t) w :=
          ⟨2 * d, le_rfl, by omega, hu_adj (2 * d) (by omega)⟩
        have hw_cur : isAdj v (u (2 * (d + 1))) w := by
          have := hu_adj (2 * d + 1) (by omega)
          simpa [w, show 2 * d + 1 + 1 = 2 * (d + 1) by omega] using isAdj_symm this
        have ha_split : (∃ t ≤ 2 * d, t % 2 = 0 ∧ isAdj v (u t) a) ∨ isAdj v (u (2 * (d + 1))) a := by
          rcases ha with ⟨t, ht, hp, hta⟩
          by_cases hlt : t ≤ 2 * d
          · exact Or.inl ⟨t, hlt, hp, hta⟩
          · have heq : t = 2 * (d + 1) := by omega
            exact Or.inr (heq ▸ hta)
        have hb_split : (∃ t ≤ 2 * d, t % 2 = 0 ∧ isAdj v (u t) b) ∨ isAdj v (u (2 * (d + 1))) b := by
          rcases hb with ⟨t, ht, hp, htb⟩
          by_cases hlt : t ≤ 2 * d
          · exact Or.inl ⟨t, hlt, hp, htb⟩
          · have heq : t = 2 * (d + 1) := by omega
            exact Or.inr (heq ▸ htb)
        rcases ha_split with ha1 | ha2 <;> rcases hb_split with hb1 | hb2
        · obtain ⟨t, ht, hp, htc⟩ := ih (by omega) a b c ha1 hb1 hac hcb
          exact ⟨t, by omega, hp, htc⟩
        · by_cases hcw : (c - u 0).val = (w - u 0).val
          · have hceq : c = w := by have : c - u 0 = w - u 0 := Fin.ext hcw; simpa using congrArg (· + u 0) this
            exact ⟨2 * (d + 1), le_rfl, by omega, hceq ▸ hw_cur⟩
          · rcases lt_or_gt_of_ne hcw with hlt | hgt
            · obtain ⟨t, ht, hp, htc⟩ := ih (by omega) a w c ha1 hw_prev hac hlt
              exact ⟨t, by omega, hp, htc⟩
            · exact ⟨2 * (d + 1), le_rfl, by omega,
                hNt_interval (2 * (d + 1)) h2d (by omega) w b c hw_cur hb2 hgt hcb⟩
        · by_cases hcw : (c - u 0).val = (w - u 0).val
          · have hceq : c = w := by have : c - u 0 = w - u 0 := Fin.ext hcw; simpa using congrArg (· + u 0) this
            exact ⟨2 * (d + 1), le_rfl, by omega, hceq ▸ hw_cur⟩
          · rcases lt_or_gt_of_ne hcw with hlt | hgt
            · exact ⟨2 * (d + 1), le_rfl, by omega,
                hNt_interval (2 * (d + 1)) h2d (by omega) a w c ha2 hw_cur hac hlt⟩
            · obtain ⟨t, ht, hp, htc⟩ := ih (by omega) w b c hw_prev hb1 hgt hcb
              exact ⟨t, by omega, hp, htc⟩
        · exact ⟨2 * (d + 1), le_rfl, by omega,
            hNt_interval (2 * (d + 1)) h2d (by omega) a b c ha2 hb2 hac hcb⟩
    intro a b c ha hb hac hcb
    have hm_le : 2 * (r / 2) ≤ r := by omega
    have hconv_in : ∀ x, inV1 x → ∃ t ≤ 2 * (r / 2), t % 2 = 0 ∧ isAdj v (u t) x := by
      rintro x ⟨t, ht, hp, htx⟩; exact ⟨t, by omega, hp, htx⟩
    obtain ⟨t, ht, hp, htc⟩ := hind (r / 2) hm_le a b c (hconv_in a ha) (hconv_in b hb) hac hcb
    exact ⟨t, by omega, hp, htc⟩
  let V1_off : Finset ℕ := (Finset.univ.filter inV1).image (fun x => (x - u 0).val)
  have hV1_ne : V1_off.Nonempty := by
    refine ⟨(u 1 - u 0).val, Finset.mem_image_of_mem _ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, by omega, rfl, hu_adj 0 (by omega)⟩
  let lo := V1_off.min' hV1_ne
  let hi := V1_off.max' hV1_ne
  have hlo_mem : lo ∈ V1_off := Finset.min'_mem V1_off hV1_ne
  have hhi_mem : hi ∈ V1_off := Finset.max'_mem V1_off hV1_ne
  obtain ⟨alo, halo_f, halo_eq⟩ := Finset.mem_image.mp hlo_mem
  obtain ⟨ahi, hahi_f, hahi_eq⟩ := Finset.mem_image.mp hhi_mem
  have halo : inV1 alo := (Finset.mem_filter.mp halo_f).2
  have hahi : inV1 ahi := (Finset.mem_filter.mp hahi_f).2
  have hlo_pos : 1 ≤ lo := by
    by_contra h0
    have : alo = u 0 := by have : alo - u 0 = 0 := Fin.ext (by omega); simpa using congrArg (· + u 0) this
    exact hu0_notV1 (this ▸ halo)
  have hhi_lt : hi < 14 := by rw [← hahi_eq]; exact (ahi - u 0).isLt
  have hlo_le_hi : lo ≤ hi := Finset.min'_le V1_off hi hhi_mem
  have hV1_iff : ∀ x : Fin 14, inV1 x ↔ lo ≤ (x - u 0).val ∧ (x - u 0).val ≤ hi := by
    intro x; constructor
    · intro hx
      have hmem : (x - u 0).val ∈ V1_off := Finset.mem_image_of_mem _ (by simp [hx])
      exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩
    · rintro ⟨h1, h2⟩
      by_cases heq1 : (x - u 0).val = lo
      · have : x = alo := by have : x - u 0 = alo - u 0 := Fin.ext (heq1.trans halo_eq.symm); simpa using congrArg (· + u 0) this
        rwa [this]
      · by_cases heq2 : (x - u 0).val = hi
        · have : x = ahi := by have : x - u 0 = ahi - u 0 := Fin.ext (heq2.trans hahi_eq.symm); simpa using congrArg (· + u 0) this
          rwa [this]
        · exact hV1_interval alo ahi x halo hahi (by omega) (by omega)
  let shift : Fin 14 := u 0 + ⟨(hi + 1) % 14, Nat.mod_lt _ (by omega)⟩
  let p : ℕ := 14 - (hi - lo + 1)
  have hV1_shift : ∀ a : Fin 14, inV1 (shift + a) ↔ p ≤ a.val := by
    intro a
    rw [hV1_iff]
    have hsub : (shift + a - u 0).val = (hi + 1 + a.val) % 14 := by
      have : shift + a - u 0 = ⟨(hi + 1) % 14, Nat.mod_lt _ (by omega)⟩ + a := by dsimp [shift]; abel
      rw [this]; change ((hi + 1) % 14 + a.val) % 14 = (hi + 1 + a.val) % 14
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hsub]; have := a.isLt; dsimp only [p]; omega
  have hV0_shift : ∀ a : Fin 14, inV0 (shift + a) ↔ a.val < p := by
    intro a; constructor
    · intro h0; by_contra hge; exact hdisj (shift + a) ⟨h0, (hV1_shift a).mpr (by omega)⟩
    · intro hlt; rcases hcover (shift + a) with h0 | h1
      · exact h0
      · exfalso; have := (hV1_shift a).mp h1; omega
  have hp_le12 : p ≤ 12 := by
    obtain ⟨x1, x2, hx12, ha1, ha2⟩ := hu_core 0 (by omega)
    have hx1 : p ≤ (x1 - shift).val := (hV1_shift (x1 - shift)).mp (by simpa using (⟨0, by omega, rfl, ha1⟩ : inV1 x1))
    have hx2 : p ≤ (x2 - shift).val := (hV1_shift (x2 - shift)).mp (by simpa using (⟨0, by omega, rfl, ha2⟩ : inV1 x2))
    have hne : (x1 - shift).val ≠ (x2 - shift).val := fun e => hx12 (by
      have : x1 - shift = x2 - shift := Fin.ext e; simpa using congrArg (· + shift) this)
    have := (x1 - shift).isLt; have := (x2 - shift).isLt; omega
  have hp_ge2 : 2 ≤ p := by
    obtain ⟨x1, x2, hx12, ha1, ha2⟩ := hu_core 1 (by omega)
    have hx1 : (x1 - shift).val < p := (hV0_shift (x1 - shift)).mp (by simpa using (⟨1, by omega, rfl, ha1⟩ : inV0 x1))
    have hx2 : (x2 - shift).val < p := (hV0_shift (x2 - shift)).mp (by simpa using (⟨1, by omega, rfl, ha2⟩ : inV0 x2))
    have hne : (x1 - shift).val ≠ (x2 - shift).val := fun e => hx12 (by
      have : x1 - shift = x2 - shift := Fin.ext e; simpa using congrArg (· + shift) this)
    omega
  refine ⟨shift, p, hp_ge2, hp_le12, ?_, ?_⟩
  · intro a b hab
    rcases hedge_bipart _ _ hab with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact Or.inl ⟨(hV0_shift a).mp h0, (hV1_shift b).mp h1⟩
    · exact Or.inr ⟨(hV0_shift b).mp h0, (hV1_shift a).mp h1⟩
  · intro i1 i2 j1 j2 hi1 hi2 hj1 hj2 hadj1 hadj2 h12
    by_contra hgt; push Not at hgt
    have hcy1 : CyclicOrder (shift + i2) (shift + j2) (shift + j1) := by
      refine ⟨hadj2.1, fun e => by
        have : j2 = j1 := by simpa using congrArg (· - shift) e
        rw [this] at hgt; exact lt_irrefl _ hgt,
        fun e => by have : j1 = i2 := by simpa using congrArg (· - shift) e
                    rw [this] at hj1; omega, ?_⟩
      have hs1 : (shift + j2 - (shift + i2)).val = j2.val - i2.val := by
        rw [show shift + j2 - (shift + i2) = j2 - i2 by abel, fin14_sub_val]; have := j2.isLt; omega
      have hs2 : (shift + j1 - (shift + i2)).val = j1.val - i2.val := by
        rw [show shift + j1 - (shift + i2) = j1 - i2 by abel, fin14_sub_val]; have := j1.isLt; omega
      rw [hs1, hs2]; omega
    have hcy2 : CyclicOrder (shift + i2) (shift + j1) (shift + i1) := by
      refine ⟨fun e => by have : i2 = j1 := by simpa using congrArg (· - shift) e
                          rw [this] at hi2; omega,
        hadj1.1.symm, fun e => by have : i1 = i2 := by simpa using congrArg (· - shift) e
                                  rw [this] at h12; exact lt_irrefl _ h12, ?_⟩
      have hs1 : (shift + j1 - (shift + i2)).val = j1.val - i2.val := by
        rw [show shift + j1 - (shift + i2) = j1 - i2 by abel, fin14_sub_val]; have := j1.isLt; omega
      have hs2 : (shift + i1 - (shift + i2)).val = i1.val + 14 - i2.val := by
        rw [show shift + i1 - (shift + i2) = i1 - i2 by abel, fin14_sub_val]; have := i2.isLt; omega
      rw [hs1, hs2]; have := j1.isLt; omega
    exact thrackle_no_noncross hv hcy1 hcy2 hadj2.2 (by rw [dist_comm]; exact hadj1.2)

/-- Graph trichotomy for a connected non-star unit-diameter graph of a convex maximizer:
either it contains an odd star-cycle `C_k` (`k ∈ {3, 5, 7, 9, 11, 13}`, covering all of `Core` when
`k = 13`), OR it is a monotone bipartite staircase between two contiguous arcs `{0..p-1}` and `{p..13}`
after a cyclic shift (`2 ≤ p ≤ 12`). -/
lemma graph_trichotomy {v : Fin 14 → Pt} (hv : Admissible v) (hconn : (diameterGraph v).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y)
    (hnostar : ¬ ∃ u : Fin 14, ∀ a b : Fin 14, isAdj v a b → a = u ∨ b = u) :
    (∃ (k : ℕ) (_ : NeZero k) (p : Fin k → Fin 14),
      (k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13) ∧
      Function.Injective p ∧
      StrictMono (fun i : Fin k => (p i - p 0).val) ∧
      (∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k - 1) / 2) % k, Nat.mod_lt _ (NeZero.pos k)⟩)) ∧
      (∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k + 1) / 2) % k, Nat.mod_lt _ (NeZero.pos k)⟩)) ∧
      (k = 13 → ∀ x : Fin 14, isCore v x ↔ ∃ i : Fin k, p i = x)) ∨
    (∃ (shift : Fin 14) (p : ℕ), 2 ≤ p ∧ p ≤ 12 ∧
      (∀ a b : Fin 14, isAdj v (shift + a) (shift + b) →
        (a.val < p ∧ p ≤ b.val) ∨ (b.val < p ∧ p ≤ a.val)) ∧
      (∀ i1 i2 j1 j2 : Fin 14, i1.val < p → i2.val < p → p ≤ j1.val → p ≤ j2.val →
        isAdj v (shift + i1) (shift + j1) → isAdj v (shift + i2) (shift + j2) →
        i1.val < i2.val → j1.val ≤ j2.val)) := by
  classical
  let coreNbrs : Fin 14 → Finset (Fin 14) := fun u =>
    Finset.univ.filter (fun x => isAdj v u x ∧ isCore v x)
  have hcore_le2 : ∀ u : Fin 14, (coreNbrs u).card ≤ 2 := by
    intro u
    by_contra hgt; push Not at hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
    simp only [coreNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    exact core_deg_le_two hv hdeg hab hbc hac.symm ha.1 hb.1 hc.1 ha.2 hb.2 hc.2
  obtain ⟨c1, c2, hc12, hcore1, hcore2⟩ := core_card_ge_two hconn hdeg hnostar
  have hcore_ge1 : ∀ u : Fin 14, isCore v u → 1 ≤ (coreNbrs u).card := by
    intro u hu
    have hex_other : ∃ w : Fin 14, w ≠ u ∧ isCore v w := by
      by_cases h : c1 = u
      · exact ⟨c2, fun e => hc12 (h.trans e.symm), hcore2⟩
      · exact ⟨c1, h, hcore1⟩
    obtain ⟨w, hwu, hcw⟩ := hex_other
    obtain ⟨l, hhd, hlast, hmem, hch⟩ := core_reachable hconn hu hcw
    cases l with
    | nil => simp at hhd
    | cons a rest =>
      have hau : a = u := Option.some.inj (by simpa using hhd)
      cases rest with
      | nil =>
        have haw : a = w := Option.some.inj (by simpa using hlast)
        exact absurd (haw.symm.trans hau) hwu
      | cons b rest2 =>
        have hab : isAdj v a b := (List.isChain_cons_cons.mp hch).1
        have hb : isCore v b := hmem b (by simp)
        have hmem_b : b ∈ coreNbrs u := by
          simp only [coreNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hau ▸ hab, hb⟩
        exact Finset.one_le_card.mpr ⟨b, hmem_b⟩
  have hnext_core : ∀ cur prev : Fin 14, (coreNbrs cur).card = 2 → prev ∈ coreNbrs cur →
      ∃ nxt : Fin 14, nxt ∈ coreNbrs cur ∧ nxt ≠ prev ∧
        ∀ z ∈ coreNbrs cur, z = prev ∨ z = nxt := by
    intro cur prev hcard hprev
    have hcard1 : ((coreNbrs cur).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hprev, hcard]
    obtain ⟨nxt, hnxt_eq⟩ := Finset.card_eq_one.mp hcard1
    have hnxt_mem : nxt ∈ (coreNbrs cur).erase prev := by rw [hnxt_eq]; simp
    refine ⟨nxt, Finset.mem_of_mem_erase hnxt_mem, Finset.ne_of_mem_erase hnxt_mem, fun z hz => ?_⟩
    by_cases hzp : z = prev
    · exact Or.inl hzp
    · right
      have : z ∈ (coreNbrs cur).erase prev := Finset.mem_erase.mpr ⟨hzp, hz⟩
      rw [hnxt_eq, Finset.mem_singleton] at this
      exact this
  have hmem_cn : ∀ u x, x ∈ coreNbrs u ↔ isAdj v u x ∧ isCore v x := fun u x => by
    simp [coreNbrs]
  by_cases hall2 : ∀ u : Fin 14, isCore v u → (coreNbrs u).card = 2
  · exact Or.inl (graph_trichotomy_cycle hv hconn hmem_cn hcore1 hcore_ge1 hnext_core hall2)
  · push Not at hall2
    obtain ⟨u0, hu0_core, hu0_ne2⟩ := hall2
    obtain ⟨r, u, hr1, hu_adj, hu_core, hu_inj, hu_core_all, hu_adj_iff⟩ :=
      graph_trichotomy_path_extract hconn hmem_cn hcore_le2 hcore_ge1 hnext_core hu0_core hu0_ne2
    exact Or.inr (graph_trichotomy_path_staircase hv hconn hdeg hr1 u hu_adj hu_core hu_inj hu_core_all hu_adj_iff)


/-!
## Helper Section 8 (Step 5): Exact Algebraic Firey Reuleaux k-gon Bound & Radial Cap Bound
Eliminates all odd cycles `C_k` for `k ∈ {3, 5, 7, 9, 11}`.
-/

/-- Plane rotation by unit vector `(c, s)` (`c^2 + s^2 = 1`): `(x, y) ↦ (c*x + s*y, -s*x + c*y)`. -/
noncomputable def rotPt (c s : ℝ) (p : Pt) : Pt :=
  mkPt (c * p 0 + s * p 1) (-s * p 0 + c * p 1)

lemma dist_rotPt {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (a b : Pt) :
    dist (rotPt c s a) (rotPt c s b) = dist a b := by
  have hsq : dist (rotPt c s a) (rotPt c s b) ^ 2 = dist a b ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]; simp only [rotPt, mkPt_zero, mkPt_one]
    linear_combination ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) * hcs
  nlinarith [dist_nonneg (x := rotPt c s a) (y := rotPt c s b), dist_nonneg (x := a) (y := b)]

lemma orient_rotPt {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (a b p : Pt) :
    orient (rotPt c s a) (rotPt c s b) (rotPt c s p) = orient a b p := by
  simp only [orient, rotPt, mkPt_zero, mkPt_one]
  linear_combination ((b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)) * hcs

lemma area_rotPt {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v : Fin 14 → Pt) :
    area (fun i => rotPt c s (v i)) = area v := by
  unfold area; congr 1
  apply Finset.sum_congr rfl; intro i _
  simp only [rotPt, mkPt_zero, mkPt_one]
  linear_combination (v i 0 * v (i + 1) 1 - v (i + 1) 0 * v i 1) * hcs

/-- Single-term algebraic identity for the Firey Reuleaux `k`-gon area formula. -/
lemma firey_single_term {cx cy t1 t2 s : ℝ} (hpos : 0 < t2 - t1) (hlt : t2 - t1 < Real.pi)
    (hs : s ^ 2 = 1) :
    let e1x := Real.cos t1; let e1y := Real.sin t1
    let e2x := Real.cos t2; let e2y := Real.sin t2
    let a := cx * e1x + cy * e1y
    let b := cx * e2x + cy * e2y
    let T := a * (cx * e1y - cy * e1x)
    let S := b * (cx * e2y - cy * e2x)
    fireyQ (a - s / 2) (b - s / 2) (t2 - t1) - (1 / 2) * Real.tan ((t2 - t1) / 2) =
      s * (cx * (e1y - e2y) - cy * (e1x - e2x)) + (S - T) := by
  set m := (t1 + t2) / 2
  set h := (t2 - t1) / 2
  have ht1 : t1 = m - h := by ring
  have ht2 : t2 = m + h := by ring
  have hh0 : 0 < h := by linarith
  have hhpi : h < Real.pi / 2 := by linarith
  have hsin : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh0 (by linarith)
  have hcos : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhpi⟩
  set u := cx * Real.cos m + cy * Real.sin m
  set w := -cx * Real.sin m + cy * Real.cos m
  have ha : cx * Real.cos t1 + cy * Real.sin t1 = u * Real.cos h - w * Real.sin h := by
    rw [ht1, Real.cos_sub, Real.sin_sub]; simp only [u, w]; ring
  have hb : cx * Real.cos t2 + cy * Real.sin t2 = u * Real.cos h + w * Real.sin h := by
    rw [ht2, Real.cos_add, Real.sin_add]; simp only [u, w]; ring
  have hcr1 : cx * Real.sin t1 - cy * Real.cos t1 = -u * Real.sin h - w * Real.cos h := by
    rw [ht1, Real.cos_sub, Real.sin_sub]; simp only [u, w]; ring
  have hcr2 : cx * Real.sin t2 - cy * Real.cos t2 = u * Real.sin h - w * Real.cos h := by
    rw [ht2, Real.cos_add, Real.sin_add]; simp only [u, w]; ring
  have hdiff_cr : cx * (Real.sin t1 - Real.sin t2) - cy * (Real.cos t1 - Real.cos t2) =
      -2 * u * Real.sin h := by
    linear_combination hcr1 - hcr2
  dsimp only
  rw [ha, hb, hcr1, hcr2, hdiff_cr]
  unfold fireyQ
  rw [show (t2 - t1) / 2 = h from rfl, Real.tan_eq_sin_div_cos h, inv_div]
  field_simp [hsin.ne', hcos.ne']
  linear_combination (4 * Real.sin h ^ 2) * hs

/-- Unit vector cross-product monotonicity: if `a, b, c` are unit vectors with `a × b > 0`,
`b × c > 0`, `a × c > 0`, and `a · c ≥ 0`, then `a × b < a × c`. -/
lemma unit_cross_lt_of_dot_nonneg {ax ay bx by_ cx cy : ℝ}
    (ha : ax ^ 2 + ay ^ 2 = 1) (hb : bx ^ 2 + by_ ^ 2 = 1) (hc : cx ^ 2 + cy ^ 2 = 1)
    (hab : 0 < ax * by_ - ay * bx) (hbc : 0 < bx * cy - by_ * cx) (hac : 0 < ax * cy - ay * cx)
    (hdot : 0 ≤ ax * cx + ay * cy) :
    ax * by_ - ay * bx < ax * cy - ay * cx := by
  set α := (bx * cy - by_ * cx) / (ax * cy - ay * cx)
  set β := (ax * by_ - ay * bx) / (ax * cy - ay * cx)
  have hα : 0 < α := div_pos hbc hac
  have hβ : 0 < β := div_pos hab hac
  have hbx : bx = α * ax + β * cx := by
    dsimp only [α, β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hac.ne']; ring
  have hby : by_ = α * ay + β * cy := by
    dsimp only [α, β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hac.ne']; ring
  have hnorm : α ^ 2 + β ^ 2 + 2 * α * β * (ax * cx + ay * cy) = 1 := by
    have : (α * ax + β * cx) ^ 2 + (α * ay + β * cy) ^ 2 = 1 := by rw [← hbx, ← hby]; exact hb
    linear_combination this - α ^ 2 * ha - β ^ 2 * hc
  have h2ab : 0 ≤ 2 * α * β * (ax * cx + ay * cy) := mul_nonneg (by positivity) hdot
  have hβ2 : β ^ 2 < 1 := by nlinarith [sq_pos_of_pos hα, h2ab]
  have hβ1 : β < 1 := by nlinarith
  have : β * (ax * cy - ay * cx) < 1 * (ax * cy - ay * cx) := mul_lt_mul_of_pos_right hβ1 hac
  dsimp only [β] at this
  rwa [div_mul_cancel₀ _ hac.ne', one_mul] at this

/-- Polar angle additivity on `(0, π)`: if unit vectors `u0, u1, u2` satisfy
`u0 × u1 ≥ 0`, `u0 × u2 ≥ 0`, `u1 × u2 > 0`, and `u0 · u1 > -1`, `u0 · u2 > -1`,
then `arccos (u0 · u1) < arccos (u0 · u2)` and `sin (arccos (u0 · u2) - arccos (u0 · u1)) = u1 × u2`. -/
lemma arccos_sub_sin {u0x u0y u1x u1y u2x u2y : ℝ}
    (h0 : u0x ^ 2 + u0y ^ 2 = 1) (h1 : u1x ^ 2 + u1y ^ 2 = 1) (h2 : u2x ^ 2 + u2y ^ 2 = 1)
    (h01 : 0 ≤ u0x * u1y - u0y * u1x) (h02 : 0 ≤ u0x * u2y - u0y * u2x)
    (h12 : 0 < u1x * u2y - u1y * u2x) :
    Real.arccos (u0x * u1x + u0y * u1y) < Real.arccos (u0x * u2x + u0y * u2y) ∧
    Real.sin (Real.arccos (u0x * u2x + u0y * u2y) - Real.arccos (u0x * u1x + u0y * u1y)) =
      u1x * u2y - u1y * u2x := by
  set c1 := u0x * u1x + u0y * u1y
  set s1 := u0x * u1y - u0y * u1x
  set c2 := u0x * u2x + u0y * u2y
  set s2 := u0x * u2y - u0y * u2x
  have hpy1 : c1 ^ 2 + s1 ^ 2 = 1 := by
    have : c1 ^ 2 + s1 ^ 2 = (u0x ^ 2 + u0y ^ 2) * (u1x ^ 2 + u1y ^ 2) := by simp only [c1, s1]; ring
    rw [this, h0, h1, mul_one]
  have hpy2 : c2 ^ 2 + s2 ^ 2 = 1 := by
    have : c2 ^ 2 + s2 ^ 2 = (u0x ^ 2 + u0y ^ 2) * (u2x ^ 2 + u2y ^ 2) := by simp only [c2, s2]; ring
    rw [this, h0, h2, mul_one]
  have hc1_le : c1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hc2_le : c2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hcos1 : Real.cos (Real.arccos c1) = c1 := Real.cos_arccos hc1_le.1 hc1_le.2
  have hcos2 : Real.cos (Real.arccos c2) = c2 := Real.cos_arccos hc2_le.1 hc2_le.2
  have hsin1 : Real.sin (Real.arccos c1) = s1 := by
    rw [Real.sin_arccos, show 1 - c1 ^ 2 = s1 ^ 2 by linarith, Real.sqrt_sq h01]
  have hsin2 : Real.sin (Real.arccos c2) = s2 := by
    rw [Real.sin_arccos, show 1 - c2 ^ 2 = s2 ^ 2 by linarith, Real.sqrt_sq h02]
  have hcross_eq : s2 * c1 - c2 * s1 = u1x * u2y - u1y * u2x := by
    have : s2 * c1 - c2 * s1 = (u0x ^ 2 + u0y ^ 2) * (u1x * u2y - u1y * u2x) := by
      simp only [c1, s1, c2, s2]; ring
    rw [this, h0, one_mul]
  have hsin_sub : Real.sin (Real.arccos c2 - Real.arccos c1) = u1x * u2y - u1y * u2x := by
    rw [Real.sin_sub, hsin2, hcos1, hcos2, hsin1, hcross_eq]
  refine ⟨?_, hsin_sub⟩
  by_contra hge; push Not at hge
  have h1_mem := Real.arccos_nonneg c1
  have h2_mem := Real.arccos_nonneg c2
  have h1_pi := Real.arccos_le_pi c1
  have h2_pi := Real.arccos_le_pi c2
  -- arccos c2 - arccos c1 ∈ [-π, 0], so its sin is ≤ 0, contradicting h12!
  have hle0 : Real.sin (Real.arccos c2 - Real.arccos c1) ≤ 0 := by
    have hneg : Real.sin (Real.arccos c1 - Real.arccos c2) ≥ 0 :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hrew : Real.arccos c2 - Real.arccos c1 = -(Real.arccos c1 - Real.arccos c2) := by ring
    rw [hrew, Real.sin_neg]; linarith
  linarith

/-- Part 1a of Step 5: builds the rotated/translated polygon `v'` and the strictly increasing
switch angles `0 = t 0 < t 1 < ... < t k = π` along with Firey's `fireyQ` and `tan` bounds. -/
lemma odd_cycle_reuleaux_frame {v : Fin 14 → Pt} (hv : Admissible v)
    {k : ℕ} [NeZero k] (hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11)
    (p : Fin k → Fin 14) (hp_inj : Function.Injective p)
    (hp_mono : StrictMono (fun i : Fin k => (p i - p 0).val))
    (hp_adj1 : ∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k - 1) / 2) % k, Nat.mod_lt _ (by omega)⟩))
    (hp_adj2 : ∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k + 1) / 2) % k, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (v' : Fin 14 → Pt) (t : ℕ → ℝ),
      let q : ℕ := (k - 1) / 2
      let X : ℕ → Pt := fun m => v' (p ⟨(m * (q + 1)) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩)
      let e : ℕ → Pt := fun m => ((-1 : ℝ) ^ m) • (X (m + 1) - X m)
      let g : ℕ → ℝ := fun m =>
        if m < k then ((X m 0 + X (m + 1) 0) / 2) * e m 0 + ((X m 1 + X (m + 1) 1) / 2) * e m 1 else 0
      Admissible v' ∧ area v' = area v ∧
      (∀ a b, dist (v' a) (v' b) = dist (v a) (v b)) ∧
      (X 0 + X 1 = 0) ∧ (X 1 - X 0 = mkPt 1 0) ∧
      (∀ m, e m 0 ^ 2 + e m 1 ^ 2 = 1) ∧
      (t 0 = 0) ∧ (t k = Real.pi) ∧
      (∀ m ≤ k, Real.cos (t m) = if m < k then e m 0 else -1) ∧
      (∀ m ≤ k, Real.sin (t m) = if m < k then e m 1 else 0) ∧
      (∀ m < k, t m < t (m + 1)) ∧
      (∀ m < k, 0 ≤ t m ∧ t (m + 1) ≤ Real.pi ∧ t (m + 1) - t m < Real.pi) ∧
      (∑ i ∈ Finset.range k, fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) ≤ 0) ∧
      ((k : ℝ) * Real.tan (Real.pi / (2 * k)) ≤
        ∑ i ∈ Finset.range k, Real.tan ((t (i + 1) - t i) / 2)) := by
  have hk3 : 3 ≤ k := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hk_odd : k % 2 = 1 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  set q : ℕ := (k - 1) / 2
  have hkq : k = 2 * q + 1 := by omega
  have hq1 : (k + 1) / 2 = q + 1 := by omega
  -- Helper: CyclicOrder on p a, p b, p c from Fin k cyclic order!
  have hp_cyc : ∀ a b c : Fin k, a ≠ b → b ≠ c → c ≠ a →
      (b.val + k - a.val) % k < (c.val + k - a.val) % k →
      CyclicOrder (p a) (p b) (p c) := by
    intro a b c hab hbc hca hlt
    refine ⟨fun e => hab (hp_inj e), fun e => hbc (hp_inj e), fun e => hca (hp_inj e), ?_⟩
    have hs1 : (p b - p a).val = ((p b - p 0).val + 14 - (p a - p 0).val) % 14 := by
      rw [show p b - p a = (p b - p 0) - (p a - p 0) by abel, fin14_sub_val]
    have hs2 : (p c - p a).val = ((p c - p 0).val + 14 - (p a - p 0).val) % 14 := by
      rw [show p c - p a = (p c - p 0) - (p a - p 0) by abel, fin14_sub_val]
    rw [hs1, hs2]
    have ha14 := (p a - p 0).isLt; have hb14 := (p b - p 0).isLt; have hc14 := (p c - p 0).isLt
    have ha_k := a.isLt; have hb_k := b.isLt; have hc_k := c.isLt
    have h1 := hp_mono.lt_iff_lt (a := a) (b := b)
    have h2 := hp_mono.lt_iff_lt (a := b) (b := a)
    have h3 := hp_mono.lt_iff_lt (a := a) (b := c)
    have h4 := hp_mono.lt_iff_lt (a := c) (b := a)
    have h5 := hp_mono.lt_iff_lt (a := b) (b := c)
    have h6 := hp_mono.lt_iff_lt (a := c) (b := b)
    have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
    have hbc' : b.val ≠ c.val := fun e => hbc (Fin.ext e)
    have hca' : c.val ≠ a.val := fun e => hca (Fin.ext e)
    have hba_mod : (b.val + k - a.val) % k = if a.val < b.val then b.val - a.val else b.val + k - a.val := by
      split_ifs with h
      · rw [show b.val + k - a.val = (b.val - a.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hca_mod : (c.val + k - a.val) % k = if a.val < c.val then c.val - a.val else c.val + k - a.val := by
      split_ifs with h
      · rw [show c.val + k - a.val = (c.val - a.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hba_mod, hca_mod] at hlt
    split_ifs at hlt <;> omega
  -- Rotate & translate v so that:
  --   e0 = v'(p (q + 1)) - v'(p 0) = (1, 0), AND midpoint (v'(p 0) + v'(p (q + 1))) / 2 = (0, 0)!
  let p0_idx : Fin k := ⟨0, by omega⟩
  let pq1_idx : Fin k := ⟨q + 1, by omega⟩
  have hd0 : dist (v (p p0_idx)) (v (p pq1_idx)) = 1 := by
    have := hp_adj2 p0_idx
    simpa [p0_idx, pq1_idx, hq1, Nat.mod_eq_of_lt (show q + 1 < k by omega)] using this.2
  let d0 : Pt := v (p pq1_idx) - v (p p0_idx)
  have hd0_sq : d0 0 ^ 2 + d0 1 ^ 2 = 1 := by
    have : dist (v (p pq1_idx)) (v (p p0_idx)) ^ 2 = 1 := by rw [dist_comm, hd0]; norm_num
    rw [dist_sq_eq] at this; simpa [d0] using this
  let mid0 : Pt := (1 / 2 : ℝ) • (v (p p0_idx) + v (p pq1_idx))
  let v' : Fin 14 → Pt := fun x => rotPt (d0 0) (d0 1) (v x - mid0)
  have hv'_dist : ∀ a b : Fin 14, dist (v' a) (v' b) = dist (v a) (v b) := fun a b => by
    dsimp only [v']; rw [dist_rotPt hd0_sq, dist_sub_right]
  have hv'_orient : ∀ a b c : Fin 14, orient (v' a) (v' b) (v' c) = orient (v a) (v b) (v c) := fun a b c => by
    dsimp only [v']; rw [orient_rotPt hd0_sq]
    simpa [sub_eq_add_neg] using orient_translate (v a) (v b) (v c) (-mid0)
  have hv'_area : area v' = area v := by
    dsimp only [v']; rw [area_rotPt hd0_sq]
    simpa [sub_eq_add_neg] using area_translate v (-mid0)
  have hv'_adm : Admissible v' := by
    refine ⟨fun i j h1 h2 => ?_, fun a b => ?_, ?_⟩
    · rw [hv'_orient]; exact hv.1 i j h1 h2
    · rw [hv'_dist]; exact hv.2.1 a b
    · rcases hv.2.2 with ⟨a, b, hab⟩; exact ⟨a, b, by rw [hv'_dist]; exact hab⟩
  -- Star ordering X : ℕ → Pt: X m = v' (p ((m * (q + 1)) % k))!
  let starIdx : ℕ → Fin k := fun m => ⟨(m * (q + 1)) % k, Nat.mod_lt _ (by omega)⟩
  let X : ℕ → Pt := fun m => v' (p (starIdx m))
  have hX_per : ∀ m : ℕ, X (m + k) = X m := fun m => by
    dsimp only [X, starIdx]; congr 2; ext; dsimp
    rw [add_mul, Nat.add_mul_mod_self_left]
  have hX_step2 : ∀ m : ℕ, starIdx (m + 2) = ⟨((starIdx m).val + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun m => by
    ext; dsimp [starIdx]
    have h1 : (m + 2) * (q + 1) = m * (q + 1) + k + 1 := by rw [hkq]; ring
    rw [h1, show m * (q + 1) + k + 1 = (m * (q + 1) + 1) + k by omega, Nat.add_mod_right]
    simp only [Nat.add_mod, Nat.mod_mod]
  have hX_dist : ∀ m : ℕ, dist (X m) (X (m + 1)) = 1 := fun m => by
    dsimp only [X]; rw [hv'_dist]
    have h1 := hp_adj2 (starIdx m)
    have hidx : (⟨((starIdx m).val + (k + 1) / 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = starIdx (m + 1) := by
      ext; dsimp [starIdx]; rw [hq1, add_mul, one_mul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [hidx] using h1.2
  have hX0_mid : X 0 + X 1 = 0 := by
    have h0 : starIdx 0 = p0_idx := by ext; simp [starIdx, p0_idx]
    have h1 : starIdx 1 = pq1_idx := by ext; simp [starIdx, pq1_idx, Nat.mod_eq_of_lt (show q + 1 < k by omega)]
    dsimp only [X]; rw [h0, h1]
    ext c; fin_cases c
    · change (rotPt (d0 0) (d0 1) (v (p p0_idx) - mid0)) 0 + (rotPt (d0 0) (d0 1) (v (p pq1_idx) - mid0)) 0 = 0
      simp only [rotPt, mid0, mkPt_zero, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    · change (rotPt (d0 0) (d0 1) (v (p p0_idx) - mid0)) 1 + (rotPt (d0 0) (d0 1) (v (p pq1_idx) - mid0)) 1 = 0
      simp only [rotPt, mid0, mkPt_one, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have he0_eq : X 1 - X 0 = mkPt 1 0 := by
    have h0 : starIdx 0 = p0_idx := by ext; simp [starIdx, p0_idx]
    have h1 : starIdx 1 = pq1_idx := by ext; simp [starIdx, pq1_idx, Nat.mod_eq_of_lt (show q + 1 < k by omega)]
    dsimp only [X]; rw [h0, h1]
    ext c; fin_cases c
    · change (rotPt (d0 0) (d0 1) (v (p pq1_idx) - mid0)) 0 - (rotPt (d0 0) (d0 1) (v (p p0_idx) - mid0)) 0 = 1
      simp only [rotPt, mkPt_zero, PiLp.sub_apply]; simp only [d0, PiLp.sub_apply] at hd0_sq ⊢; linear_combination hd0_sq
    · change (rotPt (d0 0) (d0 1) (v (p pq1_idx) - mid0)) 1 - (rotPt (d0 0) (d0 1) (v (p p0_idx) - mid0)) 1 = 0
      simp only [rotPt, mkPt_one, PiLp.sub_apply]; simp only [d0, PiLp.sub_apply]; ring
  -- Chord vectors e m = (-1)^m • (X (m + 1) - X m)
  let sgn : ℕ → ℝ := fun m => (-1 : ℝ) ^ m
  let e : ℕ → Pt := fun m => sgn m • (X (m + 1) - X m)
  have he_norm : ∀ m : ℕ, e m 0 ^ 2 + e m 1 ^ 2 = 1 := fun m => by
    have hd := hX_dist m
    have hsq : (X (m + 1) 0 - X m 0) ^ 2 + (X (m + 1) 1 - X m 1) ^ 2 = 1 := by
      have : dist (X (m + 1)) (X m) ^ 2 = 1 := by rw [dist_comm, hd]; norm_num
      rwa [dist_sq_eq] at this
    have hs2 : sgn m ^ 2 = 1 := by simp [sgn, ← pow_mul]
    simp only [e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination sgn m ^ 2 * hsq + hs2
  -- Key positivity: for any 0 ≤ a < b < k, e a × e b > 0!
  have he_cross_pos : ∀ a b : ℕ, a < b → b < k → 0 < e a 0 * e b 1 - e a 1 * e b 0 := by
    intro a b hab hbk
    -- Note: starIdx (2r) = r (mod k) and starIdx (2r + 1) = r + q + 1 (mod k)!
    -- So e (2r) = X (2r + 1) - X (2r) = v'(p (r + q + 1)) - v'(p r),
    -- and e (2r + 1) = X (2r + 1) - X (2r + 2) = v'(p (r + q + 1)) - v'(p (r + 1))!
    -- In EVERY case a < b < k, writing e a = v'(p j1) - v'(p i1) and e b = v'(p j2) - v'(p i2)
    -- with i1 ≤ i2 < j1 ≤ j2 < k (and not both equalities!):
    --   i1 = (a + 1) / 2, j1 = a / 2 + q + 1 (wait: check! a=0: i1=0, j1=q+1; a=1: i1=1, j1=q+1; a=2: i1=1, j1=q+2!)
    --   CHECK! For EVERY m < k:
    --     If m = 2r: e m = v'(p (r + q + 1)) - v'(p r), so i = r = (m + 1)/2, j = r + q + 1 = m/2 + q + 1!
    --     If m = 2r + 1: e m = v'(p (r + q + 1)) - v'(p (r + 1)), so i = r + 1 = (m + 1)/2, j = r + q + 1 = m/2 + q + 1!
    --   WHOA! FOR ALL m < k: e m = v'(p (m/2 + q + 1)) - v'(p ((m + 1)/2))!
    have hmod_lt : ∀ x y z : Fin k, x.val < y.val → y.val < z.val →
        (y.val + k - x.val) % k < (z.val + k - x.val) % k := by
      intro x y z hxy hyz
      have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
      rw [show y.val + k - x.val = (y.val - x.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show z.val + k - x.val = (z.val - x.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hmod_lt_zero : ∀ x y : Fin k, 0 < x.val → x.val < y.val →
        (y.val + k - x.val) % k < (0 + k - x.val) % k := by
      intro x y hx0 hxy
      have hy := y.isLt
      rw [show y.val + k - x.val = (y.val - x.val) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show 0 + k - x.val = k - x.val by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    have he_formula : ∀ (m : ℕ) (hm : m + 1 < k), e m = v' (p ⟨m / 2 + q + 1, by omega⟩) - v' (p ⟨(m + 1) / 2, by omega⟩) := by
      intro m hm
      by_cases hp : m % 2 = 0
      · have hs : sgn m = 1 := (Nat.even_iff.mpr hp).neg_one_pow
        have hm2 : m = 2 * (m / 2) := by omega
        have hdiv : (m + 1) / 2 = m / 2 := by omega
        have h1 : starIdx m = ⟨(m + 1) / 2, by omega⟩ := by
          ext; dsimp [starIdx]
          have heq : m * (q + 1) = (m / 2) * k + (m + 1) / 2 := by
            rw [hdiv, hkq]; conv_lhs => rw [hm2]
            ring
          rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : starIdx (m + 1) = ⟨m / 2 + q + 1, by omega⟩ := by
          ext; dsimp [starIdx]
          have heq : (m + 1) * (q + 1) = (m / 2) * k + (m / 2 + q + 1) := by
            rw [hkq]; conv_lhs => rw [hm2]
            ring
          rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [e, X]; rw [hs, one_smul, h1, h2]
      · have hs : sgn m = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
        have hm2 : m = 2 * (m / 2) + 1 := by omega
        have h1 : starIdx m = ⟨m / 2 + q + 1, by omega⟩ := by
          ext; dsimp [starIdx]
          have heq : m * (q + 1) = (m / 2) * k + (m / 2 + q + 1) := by
            rw [hkq]; conv_lhs => rw [hm2]
            ring
          rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : starIdx (m + 1) = ⟨(m + 1) / 2, by omega⟩ := by
          ext; dsimp [starIdx]
          have hdiv : m + 1 = 2 * ((m + 1) / 2) := by omega
          have heq : (m + 1) * (q + 1) = ((m + 1) / 2) * k + (m + 1) / 2 := by
            rw [hkq]; conv_lhs => rw [hdiv]
            ring
          rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [e, X]; rw [hs, neg_one_smul, neg_sub, h1, h2]
    have he_last : e (k - 1) = v' (p ⟨0, by omega⟩) - v' (p ⟨q, by omega⟩) := by
      have hs : sgn (k - 1) = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
      have h1 : starIdx (k - 1) = ⟨q, by omega⟩ := by
        ext; dsimp [starIdx]
        have heq : (k - 1) * (q + 1) = q * k + q := by
          have hk1 : k - 1 = 2 * q := by omega
          rw [hk1, hkq]; ring
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : starIdx (k - 1 + 1) = ⟨0, by omega⟩ := by
        ext; dsimp [starIdx]
        rw [show k - 1 + 1 = k by omega, Nat.mul_mod_right]
      dsimp only [e, X]; rw [hs, one_smul, h1, h2]
    rw [he_formula a (by omega)]
    set ia : Fin k := ⟨(a + 1) / 2, by omega⟩
    set ja : Fin k := ⟨a / 2 + q + 1, by omega⟩
    by_cases hblast : b + 1 = k
    · -- Special case b = k - 1: e (k - 1) = v' (p 0) - v' (p q)!
      rw [show b = k - 1 by omega, he_last]
      set z0 : Fin k := ⟨0, by omega⟩
      set zq : Fin k := ⟨q, by omega⟩
      by_cases ha0 : a = 0
      · have hia0 : ia = z0 := Fin.ext (by dsimp [ia, z0]; omega)
        have hcy : CyclicOrder (p z0) (p zq) (p ja) :=
          hp_cyc z0 zq ja (by intro h; have := congrArg Fin.val h; dsimp [z0, zq] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [zq, ja] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [z0, ja] at this; omega)
            (hmod_lt z0 zq ja (by dsimp [z0, zq]; omega) (by dsimp [zq, ja]; omega))
        have hor := isConvex_to_cyclic hv'_adm.1 hcy
        rw [hia0]; simp only [orient, PiLp.sub_apply] at hor ⊢; linarith
      · by_cases haq : ia.val = q
        · have hiaq : ia = zq := Fin.ext haq
          have hcy : CyclicOrder (p zq) (p ja) (p z0) :=
            hp_cyc zq ja z0 (by intro h; have := congrArg Fin.val h; dsimp [zq, ja] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [ja, z0] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [z0, zq] at this; omega)
              (hmod_lt_zero zq ja (by dsimp [zq]; omega) (by dsimp [zq, ja]; omega))
          have hor := isConvex_to_cyclic hv'_adm.1 hcy
          rw [hiaq]; simpa [orient] using hor
        · have hia_pos : 0 < ia.val := by dsimp [ia]; omega
          have hia_lt_q : ia.val < q := by dsimp [ia] at haq ⊢; omega
          have hcy1 : CyclicOrder (p ia) (p zq) (p ja) :=
            hp_cyc ia zq ja (by intro h; have := congrArg Fin.val h; dsimp [zq] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [zq, ja] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [ia, ja] at this; omega)
              (hmod_lt ia zq ja hia_lt_q (by dsimp [zq, ja]; omega))
          have hcy2 : CyclicOrder (p ia) (p ja) (p z0) :=
            hp_cyc ia ja z0 (by intro h; have := congrArg Fin.val h; dsimp [ia, ja] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [ja, z0] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [z0] at this; omega)
              (hmod_lt_zero ia ja hia_pos (by dsimp [ia, ja]; omega))
          have hor1 := isConvex_to_cyclic hv'_adm.1 hcy1
          have hor2 := isConvex_to_cyclic hv'_adm.1 hcy2
          have hident : (v' (p ja) - v' (p ia)) 0 * (v' (p z0) - v' (p zq)) 1 -
              (v' (p ja) - v' (p ia)) 1 * (v' (p z0) - v' (p zq)) 0 =
              orient (v' (p ia)) (v' (p zq)) (v' (p ja)) + orient (v' (p ia)) (v' (p ja)) (v' (p z0)) := by
            simp only [orient, PiLp.sub_apply]; ring
          rw [hident]; linarith
    · rw [he_formula b (by omega)]
      set ib : Fin k := ⟨(b + 1) / 2, by omega⟩
      set jb : Fin k := ⟨b / 2 + q + 1, by omega⟩
      by_cases hia : ia = ib
      · have hjlt : ja.val < jb.val := by dsimp [ia, ib, ja, jb] at hia ⊢; have := congrArg Fin.val hia; dsimp at this; omega
        have hcy : CyclicOrder (p ia) (p ja) (p jb) :=
          hp_cyc ia ja jb (by intro h; have := congrArg Fin.val h; dsimp [ia, ja] at this; omega)
            (by intro h; have := congrArg Fin.val h; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [ia, jb] at this; omega)
            (hmod_lt ia ja jb (by dsimp [ia, ja]; omega) hjlt)
        have hor := isConvex_to_cyclic hv'_adm.1 hcy
        rw [← hia]; simpa [orient] using hor
      · by_cases hjb : ja = jb
        · have hilt : ia.val < ib.val := by dsimp [ia, ib, ja, jb] at hia hjb ⊢; have := congrArg Fin.val hjb; dsimp at this; omega
          have hcy : CyclicOrder (p ia) (p ib) (p ja) :=
            hp_cyc ia ib ja hia (by intro h; have := congrArg Fin.val h; dsimp [ib, ja] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [ia, ja] at this; omega)
              (hmod_lt ia ib ja hilt (by dsimp [ib, ja]; omega))
          have hor := isConvex_to_cyclic hv'_adm.1 hcy
          rw [← hjb]; simp only [orient, PiLp.sub_apply] at hor ⊢; linarith
        · have hilt : ia.val < ib.val := by
            have hne : ia.val ≠ ib.val := fun e => hia (Fin.ext e)
            dsimp [ia, ib] at hne ⊢; omega
          have hjlt : ja.val < jb.val := by
            have hne : ja.val ≠ jb.val := fun e => hjb (Fin.ext e)
            dsimp [ja, jb] at hne ⊢; omega
          have hcy1 : CyclicOrder (p ia) (p ib) (p ja) :=
            hp_cyc ia ib ja hia (by intro h; have := congrArg Fin.val h; dsimp [ib, ja] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [ia, ja] at this; omega)
              (hmod_lt ia ib ja hilt (by dsimp [ib, ja]; omega))
          have hcy2 : CyclicOrder (p ia) (p ja) (p jb) :=
            hp_cyc ia ja jb (by intro h; have := congrArg Fin.val h; dsimp [ia, ja] at this; omega)
              hjb (by intro h; have := congrArg Fin.val h; dsimp [ia, jb] at this; omega)
              (hmod_lt ia ja jb (by dsimp [ia, ja]; omega) hjlt)
          have hor1 := isConvex_to_cyclic hv'_adm.1 hcy1
          have hor2 := isConvex_to_cyclic hv'_adm.1 hcy2
          have hident : (v' (p ja) - v' (p ia)) 0 * (v' (p jb) - v' (p ib)) 1 -
              (v' (p ja) - v' (p ia)) 1 * (v' (p jb) - v' (p ib)) 0 =
              orient (v' (p ia)) (v' (p ib)) (v' (p ja)) + orient (v' (p ia)) (v' (p ja)) (v' (p jb)) := by
            simp only [orient, PiLp.sub_apply]; ring
          rw [hident]; linarith
  -- Switch angles 0 = t 0 < t 1 < ... < t (k - 1) < t k = π!
  let t : ℕ → ℝ := fun m => if m = 0 then 0 else if m < k then Real.arccos (e m 0) else Real.pi
  have he0_val : e 0 = mkPt 1 0 := by simp [e, sgn, he0_eq]
  have ht_cos : ∀ m ≤ k, Real.cos (t m) = if m < k then e m 0 else -1 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp [t, he0_val, show 0 < k by omega]
    · by_cases hmk : m < k
      · simp only [t, hm0, hmk, ↓reduceIte]
        have hnorm := he_norm m
        exact Real.cos_arccos (by nlinarith) (by nlinarith)
      · simp [t, hm0, hmk]
  have ht_sin : ∀ m ≤ k, Real.sin (t m) = if m < k then e m 1 else 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp [t, he0_val, show 0 < k by omega]
    · by_cases hmk : m < k
      · simp only [t, hm0, hmk, ↓reduceIte]
        have hnorm := he_norm m
        have hpos : 0 < e m 1 := by
          have := he_cross_pos 0 m (by omega) hmk
          simpa [he0_val] using this
        rw [Real.sin_arccos, show 1 - e m 0 ^ 2 = e m 1 ^ 2 by linarith, Real.sqrt_sq hpos.le]
      · simp [t, hm0, hmk]
  have ht_mono : ∀ m < k, t m < t (m + 1) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have h1k : 1 < k := by omega
      simp only [t, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, h1k]
      have hpos : 0 < e 1 1 := by simpa [he0_val] using he_cross_pos 0 1 (by omega) h1k
      have hlt1 : e 1 0 < 1 := by have := he_norm 1; nlinarith
      exact Real.arccos_pos.mpr hlt1
    · by_cases hlast : m + 1 = k
      · simp only [t, hm0, hm, show ¬(m + 1 = 0) by omega, show ¬(m + 1 < k) by omega, ↓reduceIte]
        have hpos : 0 < e m 1 := by simpa [he0_val] using he_cross_pos 0 m (by omega) hm
        have hgt : -1 < e m 0 := by have := he_norm m; nlinarith
        exact Real.arccos_lt_pi.mpr hgt
      · have hmk1 : m + 1 < k := by omega
        simp only [t, hm0, hm, show ¬(m + 1 = 0) by omega, hmk1, ↓reduceIte]
        have hpos1 : 0 < e m 1 := by simpa [he0_val] using he_cross_pos 0 m (by omega) hm
        have hpos2 : 0 < e (m + 1) 1 := by simpa [he0_val] using he_cross_pos 0 (m + 1) (by omega) hmk1
        have hcr := he_cross_pos m (m + 1) (by omega) hmk1
        have h := arccos_sub_sin (u0x := 1) (u0y := 0) (u1x := e m 0) (u1y := e m 1)
          (u2x := e (m + 1) 0) (u2y := e (m + 1) 1) (by norm_num) (he_norm m) (he_norm (m + 1))
          (by simpa using hpos1.le) (by simpa using hpos2.le) hcr
        simpa using h.1
  -- Firey midpoint values g m with g 0 = g k = 0!
  let g : ℕ → ℝ := fun m =>
    if m < k then ((X m 0 + X (m + 1) 0) / 2) * e m 0 + ((X m 1 + X (m + 1) 1) / 2) * e m 1
    else 0
  have hg0 : g 0 = 0 := by
    simp only [g, show 0 < k by omega, ↓reduceIte]
    have h0 : X 0 0 + X 1 0 = 0 := by have := congrArg (fun u : Pt => u 0) hX0_mid; simpa using this
    have h1 : X 0 1 + X 1 1 = 0 := by have := congrArg (fun u : Pt => u 1) hX0_mid; simpa using this
    rw [h0, h1]; ring
  have hgk : g k = 0 := by simp [g]
  -- Apply firey_single_term to each i < k with C_i = X (i + 1) and s_i = sgn i!
  have hfirey_sum := fireyQ_sum_nonpos hk3 t g (by simp [t]) (by simp [t, show k ≠ 0 by omega]) ht_mono hg0 hgk
  have ht_bounds : ∀ m < k, 0 ≤ t m ∧ t (m + 1) ≤ Real.pi ∧ t (m + 1) - t m < Real.pi := by
    intro m hm
    have hlt_i := ht_mono m hm
    have ht_ge0 : 0 ≤ t m := by
      dsimp only [t]; split_ifs <;> first | exact le_rfl | exact Real.arccos_nonneg _
    have ht_lepi : t (m + 1) ≤ Real.pi := by
      dsimp only [t]; split_ifs <;> first | exact Real.pi_pos.le | exact Real.arccos_le_pi _ | exact le_rfl
    have hlt_pi : t (m + 1) - t m < Real.pi := by
      by_cases h0 : m = 0
      · rw [h0]; have : t 0 = 0 := by simp [t]
        have : t 1 < Real.pi := by
          have := ht_mono 1 (by omega)
          have : t 2 ≤ Real.pi := by
            dsimp only [t]; split_ifs <;> first | exact Real.pi_pos.le | exact Real.arccos_le_pi _ | exact le_rfl
          linarith
        linarith
      · have : 0 < t m := by
          have h01 := ht_mono 0 (by omega)
          have ht0 : t 0 = 0 := by simp [t]
          have hind : ∀ n, 1 ≤ n → n < k → 0 < t n := by
            intro n hn1 hnk; induction n with
            | zero => omega
            | succ d ih =>
              by_cases hd : d = 0
              · subst hd; linarith
              · exact (ih (by omega) (by omega)).trans (ht_mono d (by omega))
          exact hind m (by omega) hm
        linarith
    exact ⟨ht_ge0, ht_lepi, hlt_pi⟩
  -- Sum of tan((t(i+1) - t i)/2) lower bound via sum_tan_half_ge!
  have htan_sum : (k : ℝ) * Real.tan (Real.pi / (2 * k)) ≤
      ∑ i ∈ Finset.range k, Real.tan ((t (i + 1) - t i) / 2) := by
    have hrew : ∑ i ∈ Finset.range k, Real.tan ((t (i + 1) - t i) / 2) =
        ∑ i : Fin k, Real.tan ((t (i.val + 1) - t i.val) / 2) := (Fin.sum_univ_eq_sum_range _ k).symm
    rw [hrew]
    apply sum_tan_half_ge (by omega) (fun i : Fin k => t (i.val + 1) - t i.val)
    · intro i
      exact ⟨by linarith [ht_mono i.val i.isLt], (ht_bounds i.val i.isLt).2.2⟩
    · rw [Fin.sum_univ_eq_sum_range (fun i => t (i + 1) - t i) k]
      rw [Finset.sum_range_sub t k]
      simp [t, show k ≠ 0 by omega]
  exact ⟨v', t, hv'_adm, hv'_area, hv'_dist, hX0_mid, he0_eq, he_norm,
    by simp [t], by simp [t, show k ≠ 0 by omega], ht_cos, ht_sin, ht_mono, ht_bounds,
    hfirey_sum, htan_sum⟩

/-- Part 1b of Step 5 (Reuleaux `k`-gon Firey area bound): proves the telescoping Firey area
bound and arc trigonometric formulas from `odd_cycle_reuleaux_frame`. -/
lemma odd_cycle_reuleaux_part {v : Fin 14 → Pt} (hv : Admissible v)
    {k : ℕ} [NeZero k] (hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11)
    (p : Fin k → Fin 14) (hp_inj : Function.Injective p)
    (hp_mono : StrictMono (fun i : Fin k => (p i - p 0).val))
    (hp_adj1 : ∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k - 1) / 2) % k, Nat.mod_lt _ (by omega)⟩))
    (hp_adj2 : ∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k + 1) / 2) % k, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (v' : Fin 14 → Pt) (θ_arc : Fin k → ℝ),
      Admissible v' ∧ area v' = area v ∧
      (∀ a b, dist (v' a) (v' b) = dist (v a) (v b)) ∧
      ((∑ m : Fin k, (v' (p m) 0 * v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 1 -
          v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m) 1)) / 2 +
        ∑ m : Fin k, (θ_arc m - Real.sin (θ_arc m)) / 2 ≤
          (k : ℝ) / 2 * (Real.pi / k - Real.tan (Real.pi / (2 * k)))) ∧
      (∑ m : Fin k, θ_arc m = Real.pi) ∧
      (∀ m : Fin k,
        let cm := v' (p ⟨(m.val + (k - 1) / 2 + 1) % k, Nat.mod_lt _ (by omega)⟩)
        let am := v' (p m)
        let bm := v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
        (am 0 - cm 0) * (bm 0 - cm 0) + (am 1 - cm 1) * (bm 1 - cm 1) = Real.cos (θ_arc m) ∧
        orient cm am bm = Real.sin (θ_arc m) ∧
        0 < θ_arc m ∧ θ_arc m < Real.pi) := by
  have hk3 : 3 ≤ k := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hk_odd : k % 2 = 1 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  let q : ℕ := (k - 1) / 2
  have hkq : k = 2 * q + 1 := by omega
  obtain ⟨v', t, hv'_adm, hv'_area, hv'_dist, hX0_mid, he0_eq, he_norm, ht0, htk,
          ht_cos, ht_sin, ht_mono, ht_bounds, hfirey_sum, htan_sum⟩ :=
    odd_cycle_reuleaux_frame hv hk p hp_inj hp_mono hp_adj1 hp_adj2
  let starIdx : ℕ → Fin k := fun m => ⟨(m * (q + 1)) % k, Nat.mod_lt _ (by omega)⟩
  let X : ℕ → Pt := fun m => v' (p (starIdx m))
  let sgn : ℕ → ℝ := fun m => (-1 : ℝ) ^ m
  let e : ℕ → Pt := fun m => sgn m • (X (m + 1) - X m)
  let g : ℕ → ℝ := fun m =>
    if m < k then ((X m 0 + X (m + 1) 0) / 2) * e m 0 + ((X m 1 + X (m + 1) 1) / 2) * e m 1 else 0
  change X 0 + X 1 = 0 at hX0_mid
  change X 1 - X 0 = mkPt 1 0 at he0_eq
  change ∀ m, e m 0 ^ 2 + e m 1 ^ 2 = 1 at he_norm
  change ∀ m ≤ k, Real.cos (t m) = if m < k then e m 0 else -1 at ht_cos
  change ∀ m ≤ k, Real.sin (t m) = if m < k then e m 1 else 0 at ht_sin
  change ∑ i ∈ Finset.range k, fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) ≤ 0 at hfirey_sum
  have hX_per : ∀ m, X (m + k) = X m := fun m => by
    dsimp only [X, starIdx]; congr 2; ext; dsimp
    rw [add_mul, Nat.add_mul_mod_self_left]
  have hX_step2 : ∀ m, starIdx (m + 2) = ⟨((starIdx m).val + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun m => by
    ext; dsimp [starIdx]
    have h1 : (m + 2) * (q + 1) = (m * (q + 1) + 1) + k := by
      have hk1 : k = 2 * q + 1 := hkq; rw [hk1]; ring
    rw [h1, Nat.add_mod_right, ← Nat.mod_add_mod]
  have he0_val : e 0 = mkPt 1 0 := by simp [e, sgn, he0_eq]
  have hgk : g k = 0 := by simp [g]
  -- Telescoping Firey identity: polyArea_k + ∑ (θ_i - sin θ_i) / 2 ≤ (k / 2) * (π / k - tan(π / (2k)))!
  let polyArea_k : ℝ := (∑ i ∈ Finset.range k, (X i 0 * X (i + 2) 1 - X (i + 2) 0 * X i 1)) / 2
  have hreuleaux_eq :
      polyArea_k + ∑ i ∈ Finset.range k, ((t (i + 1) - t i) - Real.sin (t (i + 1) - t i)) / 2 =
        Real.pi / 2 - (1 / 2) * (∑ i ∈ Finset.range k, Real.tan ((t (i + 1) - t i) / 2)) +
        ∑ i ∈ Finset.range k, fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) := by
    -- Express each fireyQ (g i) (g (i + 1)) - (1/2) tan using firey_single_term with C_i = X (i + 1)!
    let ex : ℕ → ℝ := fun m => if m < k then e m 0 else -1
    let ey : ℕ → ℝ := fun m => if m < k then e m 1 else 0
    have hstep_vec : ∀ i < k, X i = X (i + 1) - sgn i • mkPt (ex i) (ey i) := by
      intro i hi
      have hs2 : sgn i ^ 2 = 1 := by simp [sgn, ← pow_mul]
      ext c; fin_cases c
      · change X i 0 = X (i + 1) 0 - sgn i * ex i
        simp only [ex, hi, ↓reduceIte, e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (X (i + 1) 0 - X i 0) * hs2
      · change X i 1 = X (i + 1) 1 - sgn i * ey i
        simp only [ey, hi, ↓reduceIte, e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (X (i + 1) 1 - X i 1) * hs2
    have hstep_next : ∀ i < k, X (i + 2) = X (i + 1) - sgn i • mkPt (ex (i + 1)) (ey (i + 1)) := by
      intro i hi
      have hs2 : sgn i ^ 2 = 1 := by simp [sgn, ← pow_mul]
      by_cases hlast : i + 1 = k
      · have heq2 : X (i + 2) = X 1 := by rw [show i + 2 = 1 + k by omega, hX_per]
        have heq1 : X (i + 1) = X 0 := by rw [hlast, show k = 0 + k by omega, hX_per]
        have hsi : sgn i = 1 := by
          have : i % 2 = 0 := by omega
          simp [sgn, Nat.even_iff.mpr this]
        rw [heq2, heq1, hsi, one_smul]
        ext c; fin_cases c
        · change X 1 0 = X 0 0 - ex (i + 1)
          simp only [ex, show ¬(i + 1 < k) by omega, ↓reduceIte]
          have := congrArg (fun u : Pt => u 0) he0_eq; simp at this; linarith
        · change X 1 1 = X 0 1 - ey (i + 1)
          simp only [ey, show ¬(i + 1 < k) by omega, ↓reduceIte]
          have := congrArg (fun u : Pt => u 1) he0_eq; simp at this; linarith
      · have hi1 : i + 1 < k := by omega
        have hsn : sgn (i + 1) = -sgn i := by simp [sgn, pow_succ]
        ext c; fin_cases c
        · change X (i + 2) 0 = X (i + 1) 0 - sgn i * ex (i + 1)
          simp only [ex, hi1, ↓reduceIte, e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsn]
          linear_combination -(X (i + 2) 0 - X (i + 1) 0) * hs2
        · change X (i + 2) 1 = X (i + 1) 1 - sgn i * ey (i + 1)
          simp only [ey, hi1, ↓reduceIte, e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsn]
          linear_combination -(X (i + 2) 1 - X (i + 1) 1) * hs2
    -- Check g i and g (i + 1) in terms of C_i = X (i + 1)!
    have hg_at : ∀ i < k,
        g i = (X (i + 1) 0 * ex i + X (i + 1) 1 * ey i) - sgn i / 2 ∧
        g (i + 1) = (X (i + 1) 0 * ex (i + 1) + X (i + 1) 1 * ey (i + 1)) - sgn i / 2 := by
      intro i hi
      have hv1 := hstep_vec i hi
      have hv2 := hstep_next i hi
      have hx0 : X i 0 = X (i + 1) 0 - sgn i * ex i := by have := congrArg (fun u : Pt => u 0) hv1; simpa using this
      have hx1 : X i 1 = X (i + 1) 1 - sgn i * ey i := by have := congrArg (fun u : Pt => u 1) hv1; simpa using this
      have hx20 : X (i + 2) 0 = X (i + 1) 0 - sgn i * ex (i + 1) := by have := congrArg (fun u : Pt => u 0) hv2; simpa using this
      have hx21 : X (i + 2) 1 = X (i + 1) 1 - sgn i * ey (i + 1) := by have := congrArg (fun u : Pt => u 1) hv2; simpa using this
      have hen1 : ex i ^ 2 + ey i ^ 2 = 1 := by simp only [ex, ey, hi, ↓reduceIte]; exact he_norm i
      have hen2 : ex (i + 1) ^ 2 + ey (i + 1) ^ 2 = 1 := by
        by_cases h1 : i + 1 < k
        · simp only [ex, ey, h1, ↓reduceIte]; exact he_norm (i + 1)
        · simp [ex, ey, h1]
      constructor
      · simp only [ex, ey, hi, ↓reduceIte] at hx0 hx1 hen1
        simp only [g, hi, ↓reduceIte, ex, ey]; rw [hx0, hx1]; linear_combination -(sgn i / 2) * hen1
      · by_cases hlast : i + 1 = k
        · have hg_k : g (i + 1) = 0 := by rw [hlast]; exact hgk
          have hX1 : X (i + 1) = X 0 := by rw [hlast, show k = 0 + k by omega, hX_per]
          have hsi : sgn i = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
          have hX0_x : X 0 0 = -1 / 2 := by
            have h1 := congrArg (fun u : Pt => u 0) hX0_mid
            have h2 := congrArg (fun u : Pt => u 0) he0_eq
            simp at h1 h2; linarith
          rw [hg_k, hX1, hsi]; simp only [ex, ey, show ¬(i + 1 < k) by omega, ↓reduceIte]; linarith
        · have hi1 : i + 1 < k := by omega
          simp only [ex, ey, hi1, ↓reduceIte] at hx20 hx21 hen2
          simp only [g, hi1, ↓reduceIte, ex, ey]; rw [hx20, hx21]; linear_combination -(sgn i / 2) * hen2
    -- Apply firey_single_term to every i < k!
    let T_fn : ℕ → ℝ := fun m =>
      (X (m + 1) 0 * ex m + X (m + 1) 1 * ey m) * (X (m + 1) 0 * ey m - X (m + 1) 1 * ex m)
    let S_fn : ℕ → ℝ := fun m =>
      (X (m + 1) 0 * ex (m + 1) + X (m + 1) 1 * ey (m + 1)) *
      (X (m + 1) 0 * ey (m + 1) - X (m + 1) 1 * ex (m + 1))
    have hterm_eq : ∀ i < k,
        fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) - (1 / 2) * Real.tan ((t (i + 1) - t i) / 2) =
        sgn i * (X (i + 1) 0 * (ey i - ey (i + 1)) - X (i + 1) 1 * (ex i - ex (i + 1))) + (S_fn i - T_fn i) := by
      intro i hi
      have hlt_i := ht_mono i hi
      have hlt_pi : t (i + 1) - t i < Real.pi := (ht_bounds i hi).2.2
      have hs2 : sgn i ^ 2 = 1 := by simp [sgn, ← pow_mul]
      have hfst := firey_single_term (cx := X (i + 1) 0) (cy := X (i + 1) 1)
        (t1 := t i) (t2 := t (i + 1)) (s := sgn i) (by linarith) hlt_pi hs2
      have hc1 : Real.cos (t i) = ex i := ht_cos i (by omega)
      have hs1 : Real.sin (t i) = ey i := ht_sin i (by omega)
      have hc2 : Real.cos (t (i + 1)) = ex (i + 1) := ht_cos (i + 1) (by omega)
      have hs2' : Real.sin (t (i + 1)) = ey (i + 1) := ht_sin (i + 1) (by omega)
      dsimp only at hfst
      rw [hc1, hs1, hc2, hs2'] at hfst
      rw [(hg_at i hi).1, (hg_at i hi).2]
      exact hfst
    -- Also S_fn i - T_fn (i + 1) = sgn i * (X (i + 1) × e (i + 1))!
    have hST_diff : ∀ i < k,
        S_fn i - T_fn ((i + 1) % k) = sgn i * (X (i + 1) 0 * ey (i + 1) - X (i + 1) 1 * ex (i + 1)) := by
      intro i hi
      have hnext := hstep_next i hi
      have hx20 : X (i + 2) 0 = X (i + 1) 0 - sgn i * ex (i + 1) := by
        have := congrArg (fun u : Pt => u 0) hnext; simpa using this
      have hx21 : X (i + 2) 1 = X (i + 1) 1 - sgn i * ey (i + 1) := by
        have := congrArg (fun u : Pt => u 1) hnext; simpa using this
      have hen2 : ex (i + 1) ^ 2 + ey (i + 1) ^ 2 = 1 := by
        by_cases h1 : i + 1 < k
        · simp only [ex, ey, h1, ↓reduceIte]; exact he_norm (i + 1)
        · simp [ex, ey, h1]
      by_cases hlast : i + 1 = k
      · have hmod : (i + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod]
        have hX1 : X 1 = X (i + 2) := by rw [show i + 2 = 1 + k by omega, hX_per]
        have hex_k : ex (i + 1) = -ex 0 := by
          simp only [ex, show ¬(i + 1 < k) by omega, show 0 < k by omega, ↓reduceIte, he0_val]; simp
        have hey_k : ey (i + 1) = -ey 0 := by
          simp only [ey, show ¬(i + 1 < k) by omega, show 0 < k by omega, ↓reduceIte, he0_val]; simp
        dsimp only [S_fn, T_fn]
        rw [hX1, hx20, hx21, hex_k, hey_k]
        simp only [ex, ey, show 0 < k by omega, ↓reduceIte, he0_val, mkPt_zero, mkPt_one]
        ring
      · have hi1 : i + 1 < k := by omega
        rw [Nat.mod_eq_of_lt hi1]
        dsimp only [S_fn, T_fn]
        rw [hx20, hx21]
        linear_combination sgn i * (X (i + 1) 0 * ey (i + 1) - X (i + 1) 1 * ex (i + 1)) * hen2
    -- And for every i < k, X i × X (i + 2) - sin (t (i + 1) - t i) = sgn i * (X (i + 1) × (e i - e (i + 1)))!
    have hpoly_term : ∀ i < k,
        (X i 0 * X (i + 2) 1 - X (i + 2) 0 * X i 1) - Real.sin (t (i + 1) - t i) =
        sgn i * (X (i + 1) 0 * (ey i - ey (i + 1)) - X (i + 1) 1 * (ex i - ex (i + 1))) := by
      intro i hi
      have h1 := hstep_vec i hi; have h2 := hstep_next i hi
      have hx0 : X i 0 = X (i + 1) 0 - sgn i * ex i := by have := congrArg (fun u : Pt => u 0) h1; simpa using this
      have hx1 : X i 1 = X (i + 1) 1 - sgn i * ey i := by have := congrArg (fun u : Pt => u 1) h1; simpa using this
      have hx20 : X (i + 2) 0 = X (i + 1) 0 - sgn i * ex (i + 1) := by have := congrArg (fun u : Pt => u 0) h2; simpa using this
      have hx21 : X (i + 2) 1 = X (i + 1) 1 - sgn i * ey (i + 1) := by have := congrArg (fun u : Pt => u 1) h2; simpa using this
      have hsin_diff : Real.sin (t (i + 1) - t i) = ex i * ey (i + 1) - ey i * ex (i + 1) := by
        rw [Real.sin_sub, ht_sin (i + 1) (by omega), ht_cos i (by omega),
          ht_cos (i + 1) (by omega), ht_sin i (by omega)]
        dsimp only [ex, ey]; ring
      have hs2 : sgn i ^ 2 = 1 := by simp [sgn, ← pow_mul]
      rw [hx0, hx1, hx20, hx21, hsin_diff]
      linear_combination (ex i * ey (i + 1) - ey i * ex (i + 1)) * hs2
    -- Also sgn ((i+1)%k) * (X ((i+1)%k + 1) × e ((i+1)%k)) = -sgn i * (X (i+1) × e (i+1))!
    have hrot_cross : ∀ i < k,
        sgn ((i + 1) % k) * (X ((i + 1) % k + 1) 0 * ey ((i + 1) % k) - X ((i + 1) % k + 1) 1 * ex ((i + 1) % k)) =
        -(sgn i * (X (i + 1) 0 * ey (i + 1) - X (i + 1) 1 * ex (i + 1))) := by
      intro i hi
      have hnext := hstep_next i hi
      have hx20 : X (i + 2) 0 = X (i + 1) 0 - sgn i * ex (i + 1) := by
        have := congrArg (fun u : Pt => u 0) hnext; simpa using this
      have hx21 : X (i + 2) 1 = X (i + 1) 1 - sgn i * ey (i + 1) := by
        have := congrArg (fun u : Pt => u 1) hnext; simpa using this
      by_cases hlast : i + 1 = k
      · have hmod : (i + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod]
        have hX1 : X 1 = X (i + 2) := by rw [show i + 2 = 1 + k by omega, hX_per]
        have hsi : sgn i = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
        have hex_k : ex (i + 1) = -ex 0 := by
          simp only [ex, show ¬(i + 1 < k) by omega, show 0 < k by omega, ↓reduceIte, he0_val]; simp
        have hey_k : ey (i + 1) = -ey 0 := by
          simp only [ey, show ¬(i + 1 < k) by omega, show 0 < k by omega, ↓reduceIte, he0_val]; simp
        rw [hX1, hx20, hx21, hsi, hex_k, hey_k]; simp [sgn]; ring
      · have hi1 : i + 1 < k := by omega
        rw [Nat.mod_eq_of_lt hi1, show i + 1 + 1 = i + 2 by omega, hx20, hx21]
        have hsn : sgn (i + 1) = -sgn i := by simp [sgn, pow_succ]
        rw [hsn]; ring
    -- Sum everything!
    let e_rot : Fin k ≃ Fin k :=
      { toFun := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext; dsimp; have hi := i.isLt
          by_cases h1 : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1, show i.val + 1 + k - 1 = i.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have hi' : i.val + 1 = k := by omega
            rw [hi', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i => by
          ext; dsimp; have hi := i.isLt
          by_cases h0 : i.val = 0
          · have hinner : (0 + k - 1) % k = k - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [h0, hinner, show k - 1 + 1 = k by omega, Nat.mod_self]
          · have hinner : (i.val + k - 1) % k = i.val - 1 := by
              rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hinner, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi] }
    have hsum_T_rot : ∑ i ∈ Finset.range k, T_fn ((i + 1) % k) = ∑ i ∈ Finset.range k, T_fn i := by
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      exact Equiv.sum_comp e_rot (fun i : Fin k => T_fn i.val)
    have hsum_C_rot :
        ∑ i ∈ Finset.range k, sgn ((i + 1) % k) *
          (X ((i + 1) % k + 1) 0 * ey ((i + 1) % k) - X ((i + 1) % k + 1) 1 * ex ((i + 1) % k)) =
        ∑ i ∈ Finset.range k, sgn i * (X (i + 1) 0 * ey i - X (i + 1) 1 * ex i) := by
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      exact Equiv.sum_comp e_rot (fun i : Fin k => sgn i.val * (X (i.val + 1) 0 * ey i.val - X (i.val + 1) 1 * ex i.val))
    have hsum_1 : ∑ i ∈ Finset.range k,
        (fireyQ (g i) (g (i + 1)) (t (i + 1) - t i) - (1 / 2) * Real.tan ((t (i + 1) - t i) / 2)) =
        ∑ i ∈ Finset.range k, (sgn i * (X (i + 1) 0 * ey i - X (i + 1) 1 * ex i)) := by
      have h1 := Finset.sum_congr rfl (fun i hi => hterm_eq i (Finset.mem_range.mp hi))
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hsum_T_rot, ← Finset.sum_sub_distrib]
      have h2 := Finset.sum_congr rfl (fun i hi => hST_diff i (Finset.mem_range.mp hi))
      rw [h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum_2 : ∑ i ∈ Finset.range k,
        ((X i 0 * X (i + 2) 1 - X (i + 2) 0 * X i 1) - Real.sin (t (i + 1) - t i)) =
        2 * ∑ i ∈ Finset.range k, (sgn i * (X (i + 1) 0 * ey i - X (i + 1) 1 * ex i)) := by
      have h1 := Finset.sum_congr rfl (fun i hi => hpoly_term i (Finset.mem_range.mp hi))
      rw [h1]
      have hsplit : ∑ i ∈ Finset.range k,
          sgn i * (X (i + 1) 0 * (ey i - ey (i + 1)) - X (i + 1) 1 * (ex i - ex (i + 1))) =
          (∑ i ∈ Finset.range k, sgn i * (X (i + 1) 0 * ey i - X (i + 1) 1 * ex i)) +
          (∑ i ∈ Finset.range k, -(sgn i * (X (i + 1) 0 * ey (i + 1) - X (i + 1) 1 * ex (i + 1)))) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit]
      have h2 := Finset.sum_congr rfl (fun i hi => (hrot_cross i (Finset.mem_range.mp hi)).symm)
      rw [h2, hsum_C_rot]; ring
    have hsum_t : ∑ i ∈ Finset.range k, (t (i + 1) - t i) = Real.pi := by
      rw [Finset.sum_range_sub t k, ht0, htk, sub_zero]
    have hsum_cap : ∑ i ∈ Finset.range k, ((t (i + 1) - t i) - Real.sin (t (i + 1) - t i)) / 2 =
        Real.pi / 2 - (∑ i ∈ Finset.range k, Real.sin (t (i + 1) - t i)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum_t]; ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_1
    rw [Finset.sum_sub_distrib] at hsum_2
    dsimp only [polyArea_k]; rw [hsum_cap]; linarith
  have hreuleaux_le :
      polyArea_k + ∑ i ∈ Finset.range k, ((t (i + 1) - t i) - Real.sin (t (i + 1) - t i)) / 2 ≤
        (k : ℝ) / 2 * (Real.pi / k - Real.tan (Real.pi / (2 * k))) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (k : ℝ) / 2 * (Real.pi / k - Real.tan (Real.pi / (2 * k))) =
        Real.pi / 2 - (1 / 2) * ((k : ℝ) * Real.tan (Real.pi / (2 * k))) := by
      field_simp [hk_ne]
    rw [hrew, hreuleaux_eq]; linarith
  have h2_mul : ∀ a : ℕ, 2 * (a * (q + 1)) = a * k + a := fun a => by
    conv_rhs => rw [hkq]
    ring
  -- Now prove the Radial Cap-Removal Bound:
  --   area v' ≤ polyArea_k + ∑_{i < k} (θ_i - sin θ_i) / 2 - 7 * (π / 14 - sin (π / 14))!
  -- First rewrite polyArea_k in terms of the CCW k-gon p 0, p 1, ..., p (k - 1)!
  have hpoly_p : polyArea_k =
      (∑ m : Fin k, (v' (p m) 0 * v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 1 -
        v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m) 1)) / 2 := by
    dsimp only [polyArea_k]; congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    let e_star : Fin k ≃ Fin k :=
      { toFun := fun i => starIdx i.val
        invFun := fun m => ⟨(2 * m.val) % k, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext; dsimp [starIdx]
          have h1 : (2 * ((i.val * (q + 1)) % k)) % k = (2 * (i.val * (q + 1))) % k := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [h1, h2_mul i.val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun m => by
          ext; dsimp [starIdx]
          have h1 : ((2 * m.val) % k * (q + 1)) % k = (2 * (m.val * (q + 1))) % k := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
          rw [h1, h2_mul m.val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt m.isLt] }
    rw [← Equiv.sum_comp e_star (fun m : Fin k =>
      v' (p m) 0 * v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 1 -
      v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m) 1)]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [X, e_star, Equiv.coe_fn_mk]
    rw [hX_step2 i.val]
  -- Rewrite ∑_{i < k} (θ_i - sin θ_i) / 2 in terms of m : Fin k (arc from p m to p (m + 1), center p (m + q + 1))!
  let θ_arc : Fin k → ℝ := fun m => t ((2 * m.val) % k + 1) - t ((2 * m.val) % k)
  let e_inv : Fin k ≃ Fin k :=
    { toFun := fun m => ⟨(2 * m.val) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => starIdx i.val
      left_inv := fun m => by
        ext; dsimp [starIdx]
        have h1 : ((2 * m.val) % k * (q + 1)) % k = (2 * (m.val * (q + 1))) % k := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
        rw [h1, h2_mul m.val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt m.isLt]
      right_inv := fun i => by
        ext; dsimp [starIdx]
        have h1 : (2 * ((i.val * (q + 1)) % k)) % k = (2 * (i.val * (q + 1))) % k := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [h1, h2_mul i.val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt] }
  have hθ_sum_eq : ∑ i ∈ Finset.range k, ((t (i + 1) - t i) - Real.sin (t (i + 1) - t i)) / 2 =
      ∑ m : Fin k, (θ_arc m - Real.sin (θ_arc m)) / 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Equiv.sum_comp e_inv (fun i : Fin k => ((t (i.val + 1) - t i.val) - Real.sin (t (i.val + 1) - t i.val)) / 2)).symm
  have hθ_sum_pi : ∑ m : Fin k, θ_arc m = Real.pi := by
    have h1 : ∑ m : Fin k, θ_arc m = ∑ i ∈ Finset.range k, (t (i + 1) - t i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Equiv.sum_comp e_inv (fun i : Fin k => t (i.val + 1) - t i.val)
    rw [h1, Finset.sum_range_sub t k, ht0, htk, sub_zero]
  -- For each arc m : Fin k, center c_m = v' (p (m + q + 1)), start a_m = v' (p m), end b_m = v' (p (m + 1)):
  have harc_trig : ∀ m : Fin k,
      let cm := v' (p ⟨(m.val + q + 1) % k, Nat.mod_lt _ (by omega)⟩)
      let am := v' (p m)
      let bm := v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (am 0 - cm 0) * (bm 0 - cm 0) + (am 1 - cm 1) * (bm 1 - cm 1) = Real.cos (θ_arc m) ∧
      orient cm am bm = Real.sin (θ_arc m) ∧
      0 < θ_arc m ∧ θ_arc m < Real.pi := by
    intro m
    set idx := (2 * m.val) % k
    have hidx_lt : idx < k := Nat.mod_lt _ (by omega)
    have hstar0 : starIdx idx = m := by
      ext; dsimp [starIdx, idx]
      have h1 : ((2 * m.val) % k * (q + 1)) % k = (2 * (m.val * (q + 1))) % k := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
      rw [h1, h2_mul m.val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt m.isLt]
    have hstar1 : starIdx (idx + 1) = ⟨(m.val + q + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      ext; dsimp [starIdx]
      rw [add_mul, one_mul, Nat.add_mod, show (idx * (q + 1)) % k = m.val from congrArg Fin.val hstar0,
        Nat.mod_eq_of_lt (by omega : q + 1 < k), add_assoc]
    have hstar2 : starIdx (idx + 2) = ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      rw [hX_step2 idx, hstar0]
    have hlt_i := ht_mono idx hidx_lt
    have hlt_pi : t (idx + 1) - t idx < Real.pi := (ht_bounds idx hidx_lt).2.2
    have hvec1 : X idx - X (idx + 1) = (-sgn idx) • mkPt (Real.cos (t idx)) (Real.sin (t idx)) := by
      rw [ht_cos idx (by omega), ht_sin idx (by omega)]
      simp only [hidx_lt, ↓reduceIte]
      have hs2 : sgn idx ^ 2 = 1 := by simp [sgn, ← pow_mul]
      ext c; fin_cases c
      · change X idx 0 - X (idx + 1) 0 = -sgn idx * e idx 0
        simp only [e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (X (idx + 1) 0 - X idx 0) * hs2
      · change X idx 1 - X (idx + 1) 1 = -sgn idx * e idx 1
        simp only [e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (X (idx + 1) 1 - X idx 1) * hs2
    have hvec2 : X (idx + 2) - X (idx + 1) = (-sgn idx) • mkPt (Real.cos (t (idx + 1))) (Real.sin (t (idx + 1))) := by
      rw [ht_cos (idx + 1) (by omega), ht_sin (idx + 1) (by omega)]
      have hs2 : sgn idx ^ 2 = 1 := by simp [sgn, ← pow_mul]
      by_cases hlast : idx + 1 = k
      · simp only [show ¬(idx + 1 < k) by omega, ↓reduceIte]
        have heq2 : X (idx + 2) = X 1 := by rw [show idx + 2 = 1 + k by omega, hX_per]
        have heq1 : X (idx + 1) = X 0 := by rw [hlast, show k = 0 + k by omega, hX_per]
        have hsi : sgn idx = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
        rw [heq2, heq1, hsi, he0_eq]; ext c; fin_cases c <;> simp
      · have hi1 : idx + 1 < k := by omega
        simp only [hi1, ↓reduceIte]
        have hsn : sgn (idx + 1) = -sgn idx := by simp [sgn, pow_succ]
        ext c; fin_cases c
        · change X (idx + 2) 0 - X (idx + 1) 0 = -sgn idx * e (idx + 1) 0
          simp only [e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsn]
          linear_combination -(X (idx + 2) 0 - X (idx + 1) 0) * hs2
        · change X (idx + 2) 1 - X (idx + 1) 1 = -sgn idx * e (idx + 1) 1
          simp only [e, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsn]
          linear_combination -(X (idx + 2) 1 - X (idx + 1) 1) * hs2
    have ham : v' (p m) = X idx := by dsimp [X]; rw [hstar0]
    have hcm : v' (p ⟨(m.val + q + 1) % k, Nat.mod_lt _ (by omega)⟩) = X (idx + 1) := by dsimp [X]; rw [hstar1]
    have hbm : v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = X (idx + 2) := by dsimp [X]; rw [hstar2]
    dsimp only; rw [ham, hcm, hbm]
    have h1x : X idx 0 - X (idx + 1) 0 = -sgn idx * Real.cos (t idx) := by
      have := congrArg (fun u : Pt => u 0) hvec1; simpa using this
    have h1y : X idx 1 - X (idx + 1) 1 = -sgn idx * Real.sin (t idx) := by
      have := congrArg (fun u : Pt => u 1) hvec1; simpa using this
    have h2x : X (idx + 2) 0 - X (idx + 1) 0 = -sgn idx * Real.cos (t (idx + 1)) := by
      have := congrArg (fun u : Pt => u 0) hvec2; simpa using this
    have h2y : X (idx + 2) 1 - X (idx + 1) 1 = -sgn idx * Real.sin (t (idx + 1)) := by
      have := congrArg (fun u : Pt => u 1) hvec2; simpa using this
    have hs2 : sgn idx ^ 2 = 1 := by simp [sgn, ← pow_mul]
    refine ⟨?_, ?_, by dsimp [θ_arc]; linarith, by dsimp [θ_arc]; exact hlt_pi⟩
    · rw [h1x, h1y, h2x, h2y, show θ_arc m = t (idx + 1) - t idx from rfl, Real.cos_sub]
      linear_combination (Real.cos (t idx) * Real.cos (t (idx + 1)) + Real.sin (t idx) * Real.sin (t (idx + 1))) * hs2
    · simp only [orient]; rw [h1x, h1y, h2x, h2y, show θ_arc m = t (idx + 1) - t idx from rfl, Real.sin_sub]
      linear_combination (Real.sin (t (idx + 1)) * Real.cos (t idx) - Real.cos (t (idx + 1)) * Real.sin (t idx)) * hs2
  refine ⟨v', θ_arc, hv'_adm, hv'_area, hv'_dist, ?_, hθ_sum_pi, harc_trig⟩
  rw [← hpoly_p, ← hθ_sum_eq]; exact hreuleaux_le

/-- Helper for Step 5: single boundary edge radial angle and orientation bound from the
opposite Reuleaux arc center `c_m = v'(p (m + q + 1))`. -/
lemma odd_cycle_arc_step {v' : Fin 14 → Pt} (hv'_adm : Admissible v')
    {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (hkq : k = 2 * ((k - 1) / 2) + 1)
    (p : Fin k → Fin 14) (hp_inj : Function.Injective p)
    (hp_mono : StrictMono (fun i : Fin k => (p i - p 0).val))
    (hp_adj2 : ∀ i : Fin k, dist (v' (p i)) (v' (p ⟨(i.val + (k - 1) / 2 + 1) % k, Nat.mod_lt _ (by omega)⟩)) = 1)
    (x : Fin 14) (m : Fin k)
    (hsp1 : (p m - p 0).val ≤ (x - p 0).val)
    (hsp2 : ∀ hm1 : m.val + 1 < k, (x - p 0).val < (p ⟨m.val + 1, hm1⟩ - p 0).val) :
    let q : ℕ := (k - 1) / 2
    let cm := v' (p ⟨(m.val + q + 1) % k, Nat.mod_lt _ (by omega)⟩)
    let u0 := v' (p m) - cm
    let u1 := (dist (v' x) cm)⁻¹ • (v' x - cm)
    let u2 := (dist (v' (x + 1)) cm)⁻¹ • (v' (x + 1) - cm)
    let αx := Real.arccos (u0 0 * u2 0 + u0 1 * u2 1) - Real.arccos (u0 0 * u1 0 + u0 1 * u1 1)
    0 < αx ∧ αx ≤ Real.pi ∧ orient cm (v' x) (v' (x + 1)) ≤ Real.sin αx := by
  let q : ℕ := (k - 1) / 2
  have hq1 : 1 ≤ q := by omega
  let c_idx : Fin k := ⟨(m.val + q + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩
  let cm : Pt := v' (p c_idx)
  have hc_val : (m.val + q + 1 < k ∧ c_idx.val = m.val + q + 1) ∨
      (k ≤ m.val + q + 1 ∧ c_idx.val = m.val + q + 1 - k) := by
    have hm := m.isLt
    by_cases h : m.val + q + 1 < k
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · refine Or.inr ⟨Nat.le_of_not_lt h, ?_⟩
      change (m.val + q + 1) % k = m.val + q + 1 - k
      have heq : m.val + q + 1 = (m.val + q + 1 - k) + k := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hc_out_all : c_idx.val < m.val ∨ m.val + 1 < c_idx.val := by
    have hm := m.isLt; rcases hc_val with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
  let ox : ℕ := (x - p 0).val
  let om : ℕ := (p m - p 0).val
  let oc : ℕ := (p c_idx - p 0).val
  have hox14 : ox < 14 := (x - p 0).isLt
  have hom14 : om < 14 := (p m - p 0).isLt
  have hoc14 : oc < 14 := (p c_idx - p 0).isLt
  have hsp1' : om ≤ ox := hsp1
  have hoc_out : oc < om ∨ (∃ hm1 : m.val + 1 < k, (p ⟨m.val + 1, hm1⟩ - p 0).val < oc) := by
    by_cases hm1 : m.val + 1 < k
    · rcases hc_out_all with hlt | hgt
      · exact Or.inl (hp_mono hlt)
      · exact Or.inr ⟨hm1, hp_mono (show (⟨m.val + 1, hm1⟩ : Fin k) < c_idx from hgt)⟩
    · have hm_last : m.val = k - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt m.isLt) (Nat.sub_le_iff_le_add.mpr (Nat.le_of_not_lt (by assumption)))
      have hc_lt : c_idx.val < m.val := by rcases hc_val with ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega
      exact Or.inl (hp_mono hc_lt)
  have hoc_not_in : oc < om ∨ ox < oc := by
    rcases hoc_out with h | ⟨hm1, h⟩
    · exact Or.inl h
    · exact Or.inr (lt_trans (hsp2 hm1) h)
  have hx_ne_c : x ≠ p c_idx := by
    intro h
    have heq : ox = oc := congrArg (fun z : Fin 14 => (z - p 0).val) h
    rcases hoc_not_in with h1 | h1
    · exact Nat.not_lt_of_ge hsp1' (heq ▸ h1)
    · exact lt_irrefl ox (heq ▸ h1)
  have hox1_cases : (ox + 1 < 14 ∧ (ox + 1) % 14 = ox + 1) ∨ (ox = 13 ∧ (ox + 1) % 14 = 0) := by
    by_cases h : ox + 1 < 14
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · have hx13 : ox = 13 := by omega
      exact Or.inr ⟨hx13, by rw [hx13]⟩
  have hsub_x1 : (x + 1 - p 0).val = (ox + 1) % 14 := by
    have : x + 1 - p 0 = (x - p 0) + 1 := by abel
    rw [this]; rfl
  have hx1_ne_c : x + 1 ≠ p c_idx := by
    intro h
    have heq : oc = (ox + 1) % 14 := by
      have : (p c_idx - p 0).val = (x + 1 - p 0).val := congrArg (fun z : Fin 14 => (z - p 0).val) h.symm
      exact this.trans hsub_x1
    rcases hox1_cases with ⟨_, h14⟩ | ⟨_, h14⟩
    · rw [h14] at heq
      rcases hoc_out with hlt | ⟨hm1, hgt⟩
      · omega
      · have := hsp2 hm1; omega
    · rw [h14] at heq
      by_cases hm1 : m.val + 1 < k
      · have h2 : ox < (p ⟨m.val + 1, hm1⟩ - p 0).val := hsp2 hm1
        have hlt14 : (p ⟨m.val + 1, hm1⟩ - p 0).val < 14 := (p ⟨m.val + 1, hm1⟩ - p 0).isLt
        omega
      · have hm_last : m.val = k - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt m.isLt) (Nat.sub_le_iff_le_add.mpr (Nat.le_of_not_lt (by assumption)))
        have hc_pos : 0 < c_idx.val := by
          have hsum : m.val + q + 1 = k + q := by omega
          rcases hc_val with ⟨hlt, _⟩ | ⟨_, hc⟩
          · exact absurd hlt (by omega)
          · rw [hc, hsum, Nat.add_sub_cancel_left]; exact hq1
        have hoc_pos : 0 < oc := by
          have := hp_mono (show (0 : Fin k) < c_idx from hc_pos)
          have h0 : (p 0 - p 0).val = 0 := by simp
          dsimp only at this; rw [h0] at this; exact this
        omega
  have hdx_pos : 0 < dist (v' x) cm := by
    by_contra hle; push Not at hle
    have h0 : dist (v' x) cm = 0 := le_antisymm hle dist_nonneg
    have heq : v' x = cm := dist_eq_zero.mp h0
    have hor := hv'_adm.1 x (p c_idx) hx_ne_c.symm hx1_ne_c.symm
    rw [heq, orient_self_outer] at hor; exact lt_irrefl 0 hor
  have hdx1_pos : 0 < dist (v' (x + 1)) cm := by
    by_contra hle; push Not at hle
    have h0 : dist (v' (x + 1)) cm = 0 := le_antisymm hle dist_nonneg
    have heq : v' (x + 1) = cm := dist_eq_zero.mp h0
    have hor := hv'_adm.1 x (p c_idx) hx_ne_c.symm hx1_ne_c.symm
    rw [heq, orient_self_right] at hor; exact lt_irrefl 0 hor
  have hdx_le : dist (v' x) cm ≤ 1 := hv'_adm.2.1 x (p c_idx)
  have hdx1_le : dist (v' (x + 1)) cm ≤ 1 := hv'_adm.2.1 (x + 1) (p c_idx)
  have hor_pos : 0 < orient cm (v' x) (v' (x + 1)) := by
    rw [orient_cyclic]; exact hv'_adm.1 x (p c_idx) hx_ne_c.symm hx1_ne_c.symm
  let u0 := v' (p m) - cm
  let u1 := (dist (v' x) cm)⁻¹ • (v' x - cm)
  let u2 := (dist (v' (x + 1)) cm)⁻¹ • (v' (x + 1) - cm)
  have hu0_norm : u0 0 ^ 2 + u0 1 ^ 2 = 1 := by
    have hsq : dist (v' (p m)) cm ^ 2 = 1 := by rw [hp_adj2 m]; norm_num
    rwa [dist_sq_eq] at hsq
  have hu1_norm : u1 0 ^ 2 + u1 1 ^ 2 = 1 := by
    have hsq : (v' x 0 - cm 0) ^ 2 + (v' x 1 - cm 1) ^ 2 = dist (v' x) cm ^ 2 := (dist_sq_eq _ _).symm
    have hd : dist (v' x) cm ≠ 0 := hdx_pos.ne'
    simp only [u1, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [show ((dist (v' x) cm)⁻¹ * (v' x 0 - cm 0)) ^ 2 + ((dist (v' x) cm)⁻¹ * (v' x 1 - cm 1)) ^ 2 =
        ((v' x 0 - cm 0) ^ 2 + (v' x 1 - cm 1) ^ 2) * ((dist (v' x) cm) ^ 2)⁻¹ by ring, hsq]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hd)
  have hu2_norm : u2 0 ^ 2 + u2 1 ^ 2 = 1 := by
    have hsq : (v' (x + 1) 0 - cm 0) ^ 2 + (v' (x + 1) 1 - cm 1) ^ 2 = dist (v' (x + 1)) cm ^ 2 := (dist_sq_eq _ _).symm
    have hd : dist (v' (x + 1)) cm ≠ 0 := hdx1_pos.ne'
    simp only [u2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [show ((dist (v' (x + 1)) cm)⁻¹ * (v' (x + 1) 0 - cm 0)) ^ 2 +
        ((dist (v' (x + 1)) cm)⁻¹ * (v' (x + 1) 1 - cm 1)) ^ 2 =
        ((v' (x + 1) 0 - cm 0) ^ 2 + (v' (x + 1) 1 - cm 1) ^ 2) * ((dist (v' (x + 1)) cm) ^ 2)⁻¹ by ring, hsq]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hd)
  have hcr12 : u1 0 * u2 1 - u1 1 * u2 0 = orient cm (v' x) (v' (x + 1)) / (dist (v' x) cm * dist (v' (x + 1)) cm) := by
    simp only [u1, u2, orient, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  have hcr12_pos : 0 < u1 0 * u2 1 - u1 1 * u2 0 := by rw [hcr12]; exact div_pos hor_pos (mul_pos hdx_pos hdx1_pos)
  have hne_cm : p c_idx ≠ p m := fun e => by
    have hv : c_idx.val = m.val := congrArg Fin.val (hp_inj e)
    rcases hc_out_all with h | h
    · exact Nat.ne_of_lt h hv
    · exact Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self m.val) h) hv
  have hsub_shift : ∀ a b : Fin 14, (a - b).val = ((a - p 0).val + 14 - (b - p 0).val) % 14 := fun a b => by
    rw [show a - b = (a - p 0) - (b - p 0) by abel, fin14_sub_val]
  have hcr01 : 0 ≤ u0 0 * u1 1 - u0 1 * u1 0 := by
    by_cases hxm : x = p m
    · simp only [u0, u1, hxm, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have : (v' (p m) 0 - cm 0) * ((dist (v' (p m)) cm)⁻¹ * (v' (p m) 1 - cm 1)) -
          (v' (p m) 1 - cm 1) * ((dist (v' (p m)) cm)⁻¹ * (v' (p m) 0 - cm 0)) = 0 := by ring
      rw [this]
    · have hcy : CyclicOrder (p c_idx) (p m) x := by
        refine ⟨hne_cm, fun e => hxm e.symm, hx_ne_c, ?_⟩
        rw [hsub_shift (p m) (p c_idx), hsub_shift x (p c_idx)]
        have hxm_lt : om < ox := lt_of_le_of_ne hsp1' (fun e => hxm (by
          have h1 : p m - p 0 = x - p 0 := Fin.ext e
          have h2 : p m = x := by
            have := congrArg (· + p 0) h1; rwa [sub_add_cancel, sub_add_cancel] at this
          exact h2.symm))
        exact mod14_sub_lt hom14 hox14 hoc14 (by
          rcases hoc_not_in with h | h
          · exact Or.inl ⟨h, hxm_lt⟩
          · exact Or.inr (Or.inl ⟨hxm_lt, h⟩))
      have hor01 := isConvex_to_cyclic hv'_adm.1 hcy
      have heq : u0 0 * u1 1 - u0 1 * u1 0 = orient cm (v' (p m)) (v' x) / dist (v' x) cm := by
        simp only [u0, u1, orient, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_mul_inv]
        ring
      rw [heq]; exact (div_pos hor01 hdx_pos).le
  have hcr02 : 0 ≤ u0 0 * u2 1 - u0 1 * u2 0 := by
    have hcy : CyclicOrder (p c_idx) (p m) (x + 1) := by
      have hne_mp : p m ≠ x + 1 := by
        intro heq
        have hom_eq : om = (ox + 1) % 14 :=
          (congrArg (fun z : Fin 14 => (z - p 0).val) heq).trans hsub_x1
        rcases hox1_cases with ⟨_, h14⟩ | ⟨h13, h14⟩
        · rw [h14] at hom_eq
          exact Nat.not_lt_of_ge hsp1' (by rw [hom_eq]; exact Nat.lt_succ_self ox)
        · rw [h14] at hom_eq
          by_cases hm0 : m.val = 0
          · have h1k : m.val + 1 < k := by rw [hm0]; exact Nat.lt_of_lt_of_le (by decide) hk3
            have h2 : ox < (p ⟨m.val + 1, h1k⟩ - p 0).val := hsp2 h1k
            have hlt14 : (p ⟨m.val + 1, h1k⟩ - p 0).val < 14 := (p ⟨m.val + 1, h1k⟩ - p 0).isLt
            rw [h13] at h2
            exact Nat.not_lt_of_ge (Nat.le_of_lt_succ hlt14) h2
          · have h0m : (0 : Fin k) < m := Nat.pos_of_ne_zero hm0
            have hmpos : 0 < om := by
              have := hp_mono h0m
              have h0 : (p 0 - p 0).val = 0 := by simp
              dsimp only at this; rw [h0] at this; exact this
            rw [hom_eq] at hmpos; exact lt_irrefl 0 hmpos
      refine ⟨hne_cm, hne_mp, hx1_ne_c, ?_⟩
      rw [hsub_shift (p m) (p c_idx), hsub_shift (x + 1) (p c_idx), hsub_x1]
      by_cases hm1' : m.val + 1 < k
      · have h2 : ox < (p ⟨m.val + 1, hm1'⟩ - p 0).val := hsp2 hm1'
        have h14' : (p ⟨m.val + 1, hm1'⟩ - p 0).val < 14 := (p ⟨m.val + 1, hm1'⟩ - p 0).isLt
        have hox1_lt : ox + 1 < 14 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h2) h14'
        rw [Nat.mod_eq_of_lt hox1_lt]
        rcases hoc_out with hlt | ⟨hm1'', hgt⟩
        · exact mod14_sub_lt hom14 hox1_lt hoc14 (Or.inl ⟨hlt, Nat.lt_succ_of_le hsp1'⟩)
        · have hgt' : (p ⟨m.val + 1, hm1'⟩ - p 0).val < oc := hgt
          exact mod14_sub_lt hom14 hox1_lt hoc14
            (Or.inr (Or.inl ⟨Nat.lt_succ_of_le hsp1', Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h2) hgt'⟩))
      · have hm_last : m.val = k - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt m.isLt) (Nat.sub_le_iff_le_add.mpr (Nat.le_of_not_lt (by assumption)))
        have hc_pos : 0 < c_idx.val := by
          have hsum : m.val + q + 1 = k + q := by omega
          rcases hc_val with ⟨hlt, _⟩ | ⟨_, hc⟩
          · exact absurd hlt (by omega)
          · rw [hc, hsum, Nat.add_sub_cancel_left]; exact hq1
        have hoc_pos : 0 < oc := by
          have := hp_mono (show (0 : Fin k) < c_idx from hc_pos)
          have h0 : (p 0 - p 0).val = 0 := by simp
          dsimp only at this; rw [h0] at this; exact this
        have hlt : oc < om := by
          rcases hoc_out with h | ⟨hm1'', _⟩
          · exact h
          · exact absurd hm1'' hm1'
        rcases hox1_cases with ⟨hox1_lt, h14⟩ | ⟨_, h14⟩
        · rw [h14]; exact mod14_sub_lt hom14 hox1_lt hoc14 (Or.inl ⟨hlt, Nat.lt_succ_of_le hsp1'⟩)
        · rw [h14]; exact mod14_sub_lt hom14 (by decide) hoc14 (Or.inr (Or.inr ⟨hoc_pos, hlt⟩))
    have hor02 := isConvex_to_cyclic hv'_adm.1 hcy
    have heq : u0 0 * u2 1 - u0 1 * u2 0 = orient cm (v' (p m)) (v' (x + 1)) / dist (v' (x + 1)) cm := by
      simp only [u0, u2, orient, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [heq]; exact (div_pos hor02 hdx1_pos).le
  have htrig := arccos_sub_sin hu0_norm hu1_norm hu2_norm hcr01 hcr02 hcr12_pos
  refine ⟨sub_pos.mpr htrig.1, ?_, ?_⟩
  · have h1 := Real.arccos_nonneg (u0 0 * u1 0 + u0 1 * u1 1)
    have h2 := Real.arccos_le_pi (u0 0 * u2 0 + u0 1 * u2 1)
    linarith
  · rw [htrig.2, hcr12]
    have hprod_le : dist (v' x) cm * dist (v' (x + 1)) cm ≤ 1 := by
      nlinarith only [hdx_pos, hdx1_pos, hdx_le, hdx1_le]
    have hprod_pos : 0 < dist (v' x) cm * dist (v' (x + 1)) cm := mul_pos hdx_pos hdx1_pos
    rw [le_div_iff₀ hprod_pos]; nlinarith only [hor_pos, hprod_le]

/-- Step 5 main theorem: eliminates all odd cycles `C_k` for `k ∈ {3, 5, 7, 9, 11}` by combining
the Reuleaux `k`-gon area upper bound with the radial cap-removal bound. -/
lemma odd_cycle_elim {v : Fin 14 → Pt} (hv : Admissible v)
    {k : ℕ} [NeZero k] (hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11)
    (p : Fin k → Fin 14) (hp_inj : Function.Injective p)
    (hp_mono : StrictMono (fun i : Fin k => (p i - p 0).val))
    (hp_adj1 : ∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k - 1) / 2) % k, Nat.mod_lt _ (by omega)⟩))
    (hp_adj2 : ∀ i : Fin k, isAdj v (p i) (p ⟨(i.val + (k + 1) / 2) % k, Nat.mod_lt _ (by omega)⟩)) :
    area v < witnessArea := by
  have hk3 : 3 ≤ k := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  set q : ℕ := (k - 1) / 2
  have hkq : k = 2 * q + 1 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hq1 : (k + 1) / 2 = q + 1 := by omega
  obtain ⟨v', θ_arc, hv'_adm, hv'_area, hv'_dist, hreuleaux_le, hθ_sum_pi, harc_trig⟩ :=
    odd_cycle_reuleaux_part hv hk p hp_inj hp_mono hp_adj1 hp_adj2
  let polyArea_k : ℝ :=
    (∑ m : Fin k, (v' (p m) 0 * v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 1 -
      v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m) 1)) / 2
  have hpoly_p : polyArea_k =
      (∑ m : Fin k, (v' (p m) 0 * v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 1 -
        v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m) 1)) / 2 := rfl
  let arcOf : Fin 14 → Fin k := fun x =>
    let off := (x - p 0).val
    ⟨Nat.findGreatest (fun m => m < k ∧ (p ⟨m % k, Nat.mod_lt _ (by omega)⟩ - p 0).val ≤ off) (k - 1),
      by have := Nat.findGreatest_le (P := fun m => m < k ∧ (p ⟨m % k, Nat.mod_lt _ (by omega)⟩ - p 0).val ≤ off) (k - 1); omega⟩
  have harc_spec : ∀ x : Fin 14,
      let m := arcOf x
      (p m - p 0).val ≤ (x - p 0).val ∧
      (∀ hm1 : m.val + 1 < k, (x - p 0).val < (p ⟨m.val + 1, hm1⟩ - p 0).val) := by
    intro x
    set off := (x - p 0).val
    have h0 : 0 < k ∧ (p ⟨0 % k, Nat.mod_lt _ (by omega)⟩ - p 0).val ≤ off := by
      refine ⟨by omega, ?_⟩
      have : (⟨0 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = 0 := by ext; simp
      rw [this]; simp
    have hsp := Nat.findGreatest_spec (P := fun m => m < k ∧ (p ⟨m % k, Nat.mod_lt _ (by omega)⟩ - p 0).val ≤ off) (m := 0) (n := k - 1) (by omega) h0
    set m := arcOf x
    have hmeq : (⟨m.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = m := Fin.ext (Nat.mod_eq_of_lt m.isLt)
    have hsp_le : (p m - p 0).val ≤ off := by
      have h2 := hsp.2
      change (p ⟨m.val % k, Nat.mod_lt _ (by omega)⟩ - p 0).val ≤ off at h2
      rwa [hmeq] at h2
    refine ⟨hsp_le, fun hm1 => ?_⟩
    by_contra hge; push Not at hge
    have hmem : m.val + 1 < k ∧ (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩ - p 0).val ≤ off := by
      refine ⟨hm1, ?_⟩
      have heq : (⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨m.val + 1, hm1⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hm1)
      rwa [heq]
    have hle : m.val + 1 ≤ m.val :=
      Nat.le_findGreatest (P := fun m => m < k ∧ (p ⟨m % k, Nat.mod_lt _ (by omega)⟩ - p 0).val ≤ off) (by omega) hmem
    omega
  let centerOf : Fin k → Pt := fun m => v' (p ⟨(m.val + q + 1) % k, Nat.mod_lt _ (by omega)⟩)
  let unitVec : Pt → Pt → Pt := fun c x => (dist x c)⁻¹ • (x - c)
  let α : Fin 14 → ℝ := fun x =>
    let m := arcOf x
    let cm := centerOf m
    let u0 := v' (p m) - cm
    let u1 := unitVec cm (v' x)
    let u2 := unitVec cm (v' (x + 1))
    Real.arccos (u0 0 * u2 0 + u0 1 * u2 1) - Real.arccos (u0 0 * u1 0 + u0 1 * u1 1)
  have hx_props : ∀ x : Fin 14,
      let m := arcOf x
      let cm := centerOf m
      0 < α x ∧ α x ≤ Real.pi ∧
      orient cm (v' x) (v' (x + 1)) ≤ Real.sin (α x) := fun x =>
    odd_cycle_arc_step hv'_adm hk3 hkq p hp_inj hp_mono
      (fun i => by rw [hv'_dist]; simpa [hq1, add_assoc] using (hp_adj2 i).2)
      x (arcOf x) (harc_spec x).1 (harc_spec x).2
  -- Sum of α over Fin 14 equals ∑_{m : Fin k} θ_arc m = π, AND shoelace area telescopes!
  have hsum_α_arc : ∀ m : Fin k,
      ∑ x ∈ Finset.univ.filter (fun x : Fin 14 => arcOf x = m), α x = θ_arc m ∧
      ∑ x ∈ Finset.univ.filter (fun x : Fin 14 => arcOf x = m), orient (centerOf m) (v' x) (v' (x + 1)) -
        orient (centerOf m) (v' (p m)) (v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 14 => arcOf x = m), (v' x 0 * v' (x + 1) 1 - v' (x + 1) 0 * v' x 1) -
        (v' (p m) 0 * v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 1 -
         v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m) 1) := by
    intro m
    set m1 : Fin k := ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    set d : ℕ := (p m1 - p m).val
    have hd_pos : 0 < d := by
      by_contra h0
      have : p m1 = p m := by have : p m1 - p m = 0 := Fin.ext (by omega); simpa using congrArg (· + p m) this
      have hm1e := congrArg Fin.val (hp_inj this); dsimp [m1] at hm1e; have hm := m.isLt
      by_cases hlt : m.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hm1e; omega
      · rw [show m.val + 1 = k by omega, Nat.mod_self] at hm1e; omega
    -- The filter {x | arcOf x = m} is EXACTLY the image of Finset.range d under r ↦ p m + r!
    have hfilt_eq : Finset.univ.filter (fun x : Fin 14 => arcOf x = m) =
        (Finset.range d).image (fun r => p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      set om := (p m - p 0).val
      have hom14 : om < 14 := (p m - p 0).isLt
      have hm1_val : d = if h : m.val + 1 < k then (p ⟨m.val + 1, h⟩ - p 0).val - om
          else 14 - om := by
        dsimp only [d]
        have hs : (p m1 - p m).val = ((p m1 - p 0).val + 14 - om) % 14 := by
          rw [show p m1 - p m = (p m1 - p 0) - (p m - p 0) by abel, fin14_sub_val]
        rw [hs]
        by_cases hlt : m.val + 1 < k
        · have hm1_eq : m1 = ⟨m.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
          rw [hm1_eq, dif_pos hlt]
          set om1 := (p ⟨m.val + 1, hlt⟩ - p 0).val
          have hom_lt : om < om1 := hp_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m.val))
          have hom1_14 : om1 < 14 := (p ⟨m.val + 1, hlt⟩ - p 0).isLt
          rw [show om1 + 14 - om = (om1 - om) + 14 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hm1_eq : m1 = 0 := Fin.ext (by dsimp [m1]; have := m.isLt; rw [show m.val + 1 = k by omega, Nat.mod_self])
          rw [hm1_eq, dif_neg hlt]; simp only [sub_self, Fin.val_zero]
          have hmpos : 0 < om := by
            have h0m : (0 : Fin k) < m := Fin.mk_lt_mk.mpr
              (Nat.pos_of_ne_zero fun e => hlt (by rw [e]; exact Nat.lt_of_lt_of_le (by decide) hk3))
            have hlt_om := hp_mono h0m
            dsimp only at hlt_om; simp only [sub_self, Fin.val_zero] at hlt_om; exact hlt_om
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      constructor
      · intro hax
        have hsp := harc_spec x; rw [hax] at hsp
        set ox := (x - p 0).val
        have hox14 : ox < 14 := (x - p 0).isLt
        have hsp1 : om ≤ ox := hsp.1
        refine ⟨(x - p m).val, ?_, ?_⟩
        · have hs : (x - p m).val = (ox + 14 - om) % 14 := by
            rw [show x - p m = (x - p 0) - (p m - p 0) by abel, fin14_sub_val]
          rw [hs, hm1_val]; split_ifs with hlt
          · set om1 := (p ⟨m.val + 1, hlt⟩ - p 0).val
            have h2 : ox < om1 := hsp.2 hlt
            have hom1_14 : om1 < 14 := (p ⟨m.val + 1, hlt⟩ - p 0).isLt
            omega
          · omega
        · ext; simp [Fin.val_add, fin14_sub_val]; have := x.isLt; have := (p m).isLt; omega
      · rintro ⟨r, hr, rfl⟩
        have hd14 : d < 14 := (p m1 - p m).isLt
        have hsub : (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ - p 0).val = om + r := by
          have : p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ - p 0 = (p m - p 0) + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ := by abel
          rw [this]; change (om + r % 14) % 14 = om + r
          have hr14 : r % 14 = r := Nat.mod_eq_of_lt (by omega)
          rw [hr14]
          rw [hm1_val] at hr; split_ifs at hr with hlt
          · have h14' := (p ⟨m.val + 1, hlt⟩ - p 0).isLt
            exact Nat.mod_eq_of_lt (by omega)
          · exact Nat.mod_eq_of_lt (by omega)
        set y := p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩
        have hsp_y := harc_spec y
        rw [hsub] at hsp_y
        by_contra hne
        rcases lt_or_gt_of_ne (show (arcOf y).val ≠ m.val from fun e => hne (Fin.ext e)) with hlt | hgt
        · have hlt1 : (arcOf y).val + 1 < k := by have := m.isLt; omega
          have h2 := hsp_y.2 hlt1
          have hle : (⟨(arcOf y).val + 1, hlt1⟩ : Fin k) ≤ m := by show (arcOf y).val + 1 ≤ m.val; omega
          have hmon : (p ⟨(arcOf y).val + 1, hlt1⟩ - p 0).val ≤ om := hp_mono.monotone hle
          linarith
        · have hm1_lt : m.val + 1 < k := by have := (arcOf y).isLt; omega
          have hle : (⟨m.val + 1, hm1_lt⟩ : Fin k) ≤ arcOf y := by show m.val + 1 ≤ (arcOf y).val; omega
          have hmon : (p ⟨m.val + 1, hm1_lt⟩ - p 0).val ≤ (p (arcOf y) - p 0).val := hp_mono.monotone hle
          rw [hm1_val, dif_pos hm1_lt] at hr
          have h1 := hsp_y.1
          omega
    have hinj_r : Set.InjOn (fun r : ℕ => p m + (⟨r % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14)) (Finset.range d) := by
      intro r1 hr1 r2 hr2 heq
      have hd14 : d < 14 := (p m1 - p m).isLt
      simp only [Finset.coe_range, Set.mem_Iio] at hr1 hr2
      have hsub : (⟨r1 % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = ⟨r2 % 14, Nat.mod_lt _ (by omega)⟩ := by
        have := congrArg (· - p m) heq; rwa [add_sub_cancel_left, add_sub_cancel_left] at this
      have hv := congrArg Fin.val hsub; dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact hv
    have hidx_succ : ∀ r : ℕ, p m + (⟨r % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) + 1 =
        p m + ⟨(r + 1) % 14, Nat.mod_lt _ (by omega)⟩ := fun r => by
      ext; simp [Fin.val_add]; omega
    have hidx_d : p m + (⟨d % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = p m1 := by
      ext; simp [d, Fin.val_add, fin14_sub_val]; have := (p m).isLt; have := (p m1).isLt; omega
    rw [hfilt_eq, Finset.sum_image hinj_r, Finset.sum_image hinj_r, Finset.sum_image hinj_r]
    constructor
    · -- Telescope α along r = 0..d-1!
      set cm := centerOf m
      set u0 := v' (p m) - cm
      let φ : ℕ → ℝ := fun r =>
        let u := unitVec cm (v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩))
        Real.arccos (u0 0 * u 0 + u0 1 * u 1)
      have hterm : ∀ r ∈ Finset.range d, α (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) = φ (r + 1) - φ r := by
        intro r hr
        have hmem : p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ ∈ Finset.univ.filter (fun x : Fin 14 => arcOf x = m) := by
          rw [hfilt_eq]; exact Finset.mem_image_of_mem _ hr
        have harc : arcOf (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) = m := (Finset.mem_filter.mp hmem).2
        dsimp only [α, φ]; rw [harc, hidx_succ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub φ d]
      have hφ0 : φ 0 = 0 := by
        dsimp only [φ]
        have h0eq : p m + (⟨0 % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = p m := by ext; simp
        rw [h0eq]
        have hd1 : dist (v' (p m)) cm = 1 := by
          dsimp only [cm, centerOf]; rw [hv'_dist]; simpa [hq1, add_assoc] using (hp_adj2 m).2
        have hsq : u0 0 ^ 2 + u0 1 ^ 2 = 1 := by
          have : dist (v' (p m)) cm ^ 2 = 1 := by rw [hd1]; norm_num
          rwa [dist_sq_eq] at this
        have : u0 0 * (unitVec cm (v' (p m))) 0 + u0 1 * (unitVec cm (v' (p m))) 1 = 1 := by
          simp only [unitVec, hd1, inv_one, one_smul]
          dsimp only [u0] at hsq ⊢; linarith
        rw [this, Real.arccos_one]
      have hφd : φ d = θ_arc m := by
        dsimp only [φ]; rw [hidx_d]
        have hd1 : dist (v' (p m1)) cm = 1 := by
          dsimp only [cm, centerOf, m1]; rw [hv'_dist]
          have h1 := (hp_adj1 ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩).2
          have heq : (((m.val + 1) % k + (k - 1) / 2) % k) = (m.val + q + 1) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          have hidx_eq : (⟨((m.val + 1) % k + (k - 1) / 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(m.val + q + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext heq
          rwa [hidx_eq] at h1
        have hcos_eq : u0 0 * (unitVec cm (v' (p m1))) 0 + u0 1 * (unitVec cm (v' (p m1))) 1 = Real.cos (θ_arc m) := by
          simp only [unitVec, hd1, inv_one, one_smul, u0, PiLp.sub_apply]
          exact (harc_trig m).1
        rw [hcos_eq, Real.arccos_cos (harc_trig m).2.2.1.le (harc_trig m).2.2.2.le]
      rw [hφ0, hφd, sub_zero]
    · -- Shoelace telescoping for orient cm (v' x) (v' (x + 1)) - (v' x × v' (x + 1))!
      set cm := centerOf m
      let ψ : ℕ → ℝ := fun r =>
        cm 0 * v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) 1 -
        cm 1 * v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) 0
      have hdiff_r : ∀ r ∈ Finset.range d,
          orient cm (v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩)) (v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ + 1)) -
          (v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ + 1) 1 -
           v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ + 1) 0 * v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) 1) =
          -(ψ (r + 1) - ψ r) := by
        intro r _
        rw [hidx_succ r]; simp only [orient, ψ]; ring
      have htel : ∑ r ∈ Finset.range d,
          (orient cm (v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩)) (v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ + 1)) -
           (v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ + 1) 1 -
            v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩ + 1) 0 * v' (p m + ⟨r % 14, Nat.mod_lt _ (by omega)⟩) 1)) =
          -(ψ d - ψ 0) := by
        rw [Finset.sum_congr rfl hdiff_r, Finset.sum_neg_distrib, Finset.sum_range_sub ψ d]
      rw [Finset.sum_sub_distrib] at htel
      have hψ0 : ψ 0 = cm 0 * v' (p m) 1 - cm 1 * v' (p m) 0 := by
        dsimp only [ψ]; have h0eq : p m + (⟨0 % 14, Nat.mod_lt _ (by omega)⟩ : Fin 14) = p m := by ext; simp
        rw [h0eq]
      have hψd : ψ d = cm 0 * v' (p m1) 1 - cm 1 * v' (p m1) 0 := by
        dsimp only [ψ]; rw [hidx_d]
      have hor_end : orient cm (v' (p m)) (v' (p m1)) -
          (v' (p m) 0 * v' (p m1) 1 - v' (p m1) 0 * v' (p m) 1) = -(ψ d - ψ 0) := by
        rw [hψ0, hψd]; simp only [orient]; ring
      linarith
  -- Combine all k fibers via Finset.sum_fiberwise_of_maps_to!
  have hα_sum_pi : ∑ x : Fin 14, α x = Real.pi := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := arcOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_congr rfl (fun m _ => (hsum_α_arc m).1), hθ_sum_pi]
  have hcap_ge := sum_cap_ge α (fun x => ⟨(hx_props x).1.le, (hx_props x).2.1⟩) hα_sum_pi
  have harea_le : area v' ≤
      polyArea_k + ∑ m : Fin k, (θ_arc m - Real.sin (θ_arc m)) / 2 -
        ∑ x : Fin 14, (α x - Real.sin (α x)) / 2 := by
    have hdiff_sum : 2 * area v' - 2 * polyArea_k =
        ∑ m : Fin k, (∑ x ∈ Finset.univ.filter (fun x : Fin 14 => arcOf x = m),
          orient (centerOf m) (v' x) (v' (x + 1)) - Real.sin (θ_arc m)) := by
      rw [hpoly_p]
      have ha1 : 2 * area v' = ∑ x : Fin 14, (v' x 0 * v' (x + 1) 1 - v' (x + 1) 0 * v' x 1) := by
        unfold area; ring
      have ha2 : 2 * ((∑ m : Fin k, (v' (p m) 0 * v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 1 -
          v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m) 1)) / 2) =
          ∑ m : Fin k, (v' (p m) 0 * v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 1 -
          v' (p ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩) 0 * v' (p m) 1) := by ring
      rw [ha1, ha2]
      rw [← Finset.sum_fiberwise_of_maps_to (g := arcOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _
      have h1 := (hsum_α_arc m).2
      have h2 := (harc_trig m).2.1
      linarith
    have hor_le_sin : ∑ m : Fin k, ∑ x ∈ Finset.univ.filter (fun x : Fin 14 => arcOf x = m),
        orient (centerOf m) (v' x) (v' (x + 1)) ≤ ∑ x : Fin 14, Real.sin (α x) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := arcOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_le_sum; intro m _
      apply Finset.sum_le_sum; intro x hx
      have hax : arcOf x = m := (Finset.mem_filter.mp hx).2
      rw [← hax]; exact (hx_props x).2.2
    rw [Finset.sum_sub_distrib] at hdiff_sum
    have hs1 : ∑ m : Fin k, (θ_arc m - Real.sin (θ_arc m)) / 2 =
        (Real.pi - ∑ m : Fin k, Real.sin (θ_arc m)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hθ_sum_pi]
    have hs2 : ∑ x : Fin 14, (α x - Real.sin (α x)) / 2 =
        (Real.pi - ∑ x : Fin 14, Real.sin (α x)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hα_sum_pi]
    rw [hs1, hs2]; linarith
  have hlt_wit := odd_cycle_bound_lt_witness hk
  rw [← hv'_area]
  linarith


/-!
## Helper Section 9 (Step 6): Universal Staircase / Caterpillar Elimination & Main Theorem
Eliminates all monotone bipartite staircases (`R = 2` double stars and `R ≥ 3` caterpillars)
via the depth-mod-2 second-order rotation `w_rot θ r = rotPt (cos θ) (-sin θ) (x r) + y r`.
-/

/-- Canonical embedding `ℕ → Fin 14` via `n % 14`. -/
def toF (n : ℕ) : Fin 14 := ⟨n % 14, Nat.mod_lt _ (by omega)⟩

lemma toF_val {n : ℕ} (hn : n < 14) : (toF n).val = n := Nat.mod_eq_of_lt hn

lemma toF_zero : toF 0 = 0 := rfl

lemma toF_succ {n : ℕ} (_hn : n + 1 < 14) : toF n + 1 = toF (n + 1) := by
  ext; change (n % 14 + 1) % 14 = (n + 1) % 14; omega

lemma toF_fin (x : Fin 14) : toF x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- 2D cross product on `Pt`. -/
def crossPt (a b : Pt) : ℝ := a 0 * b 1 - a 1 * b 0

lemma crossPt_add_left (a b c : Pt) : crossPt (a + b) c = crossPt a c + crossPt b c := by
  simp only [crossPt, PiLp.add_apply]; ring

lemma crossPt_sub_left (a b c : Pt) : crossPt (a - b) c = crossPt a c - crossPt b c := by
  simp only [crossPt, PiLp.sub_apply]; ring

lemma crossPt_sub_right (a b c : Pt) : crossPt a (b - c) = crossPt a b - crossPt a c := by
  simp only [crossPt, PiLp.sub_apply]; ring

lemma crossPt_zero_left (b : Pt) : crossPt 0 b = 0 := by
  simp only [crossPt, PiLp.zero_apply]; ring

lemma crossPt_zero_right (a : Pt) : crossPt a 0 = 0 := by
  simp only [crossPt, PiLp.zero_apply]; ring

lemma crossPt_sum_left {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Pt) (b : Pt) :
    crossPt (∑ i ∈ s, f i) b = ∑ i ∈ s, crossPt (f i) b := by
  induction s using Finset.induction_on with
  | empty => simp [crossPt_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, crossPt_add_left, ih]

lemma area_shift_trans (v : Fin 14 → Pt) (shift : Fin 14) (c : Pt) :
    area (fun a => v (shift + a) - c) = area v := by
  have htr : area (fun a => v (shift + a) - c) = area (fun a => v (shift + a)) := by
    simpa [sub_eq_add_neg] using area_translate (fun a => v (shift + a)) (-c)
  rw [htr]; unfold area; congr 1
  have h1 : ∀ a : Fin 14, shift + (a + 1) = (shift + a) + 1 := fun a => by abel
  simp_rw [h1]
  exact Equiv.sum_comp (Equiv.addLeft shift)
    (fun a : Fin 14 => v a 0 * v (a + 1) 1 - v (a + 1) 0 * v a 1)

/-- Exact second-order area identity for rotating the `x`-component of `w = x + y` by `±θ`. -/
lemma area_rot_decomp (x y : Fin 14 → Pt) (θ : ℝ) :
    let w : Fin 14 → Pt := fun r => x r + y r
    let w_rot : ℝ → Fin 14 → Pt := fun t r => rotPt (Real.cos t) (-Real.sin t) (x r) + y r
    area (w_rot θ) + area (w_rot (-θ)) =
      2 * area w + 2 * (area x + area y - area w) * (1 - Real.cos θ) := by
  intro w w_rot
  unfold area
  rw [← add_div, ← Finset.sum_add_distrib]
  have hrhs :
      2 * ((∑ r : Fin 14, (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1)) / 2) +
      2 * ((∑ r : Fin 14, (x r 0 * x (r + 1) 1 - x (r + 1) 0 * x r 1)) / 2 +
           (∑ r : Fin 14, (y r 0 * y (r + 1) 1 - y (r + 1) 0 * y r 1)) / 2 -
           (∑ r : Fin 14, (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1)) / 2) * (1 - Real.cos θ) =
      (∑ r : Fin 14,
        (2 * (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1) +
         2 * ((x r 0 * x (r + 1) 1 - x (r + 1) 0 * x r 1) +
              (y r 0 * y (r + 1) 1 - y (r + 1) 0 * y r 1) -
              (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1)) * (1 - Real.cos θ))) / 2 := by
    have hmul :
        ∑ r : Fin 14,
          (2 * (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1) +
           2 * ((x r 0 * x (r + 1) 1 - x (r + 1) 0 * x r 1) +
                (y r 0 * y (r + 1) 1 - y (r + 1) 0 * y r 1) -
                (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1)) * (1 - Real.cos θ)) =
        2 * (∑ r : Fin 14, (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1)) +
        2 * ((∑ r : Fin 14, (x r 0 * x (r + 1) 1 - x (r + 1) 0 * x r 1)) +
             (∑ r : Fin 14, (y r 0 * y (r + 1) 1 - y (r + 1) 0 * y r 1)) -
             (∑ r : Fin 14, (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1))) * (1 - Real.cos θ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hmul]; ring
  rw [hrhs]; congr 1
  apply Finset.sum_congr rfl; intro r _
  simp only [w_rot, w, rotPt, mkPt_zero, mkPt_one, PiLp.add_apply, Real.cos_neg, Real.sin_neg]
  linear_combination (2 * (x r 0 * x (r + 1) 1 - x (r + 1) 0 * x r 1)) * (Real.cos_sq_add_sin_sq θ)

/-- Extract the exact 13-edge monotone staircase `(ci, cj)` and its `R ≥ 2` alternating runs
from a connected monotone bipartite diameter graph with H-first step `(1, p)`. -/
lemma staircase_extract {w : Fin 14 → Pt}
    (hconn : (diameterGraph w).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj w x y)
    {p : ℕ} (hp2 : 2 ≤ p) (hp12 : p ≤ 12)
    (hbip : ∀ a b : Fin 14, isAdj w a b →
      (a.val < p ∧ p ≤ b.val) ∨ (b.val < p ∧ p ≤ a.val))
    (hmon : ∀ i1 i2 j1 j2 : Fin 14, i1.val < p → i2.val < p → p ≤ j1.val → p ≤ j2.val →
      isAdj w i1 j1 → isAdj w i2 j2 → i1.val < i2.val → j1.val ≤ j2.val)
    (hH0 : isAdj w (toF 1) (toF p)) :
    ∃ (ci cj : ℕ → ℕ) (R : ℕ) (c : ℕ → ℕ),
      ci 0 = 0 ∧ cj 0 = p ∧ ci 12 = p - 1 ∧ cj 12 = 13 ∧
      (∀ k ≤ 12, ci k < p ∧ p ≤ cj k ∧ cj k < 14 ∧ ci k + cj k = p + k ∧
        isAdj w (toF (ci k)) (toF (cj k))) ∧
      (∀ k < 12, (ci (k + 1) = ci k + 1 ∧ cj (k + 1) = cj k) ∨
                 (ci (k + 1) = ci k ∧ cj (k + 1) = cj k + 1)) ∧
      (∀ a b : Fin 14, isAdj w a b →
        ∃ k ≤ 12, (a.val = ci k ∧ b.val = cj k) ∨ (b.val = ci k ∧ a.val = cj k)) ∧
      2 ≤ R ∧ R ≤ 12 ∧ c 0 = 0 ∧ c R = 12 ∧
      (∀ t < R, c t < c (t + 1)) ∧
      (∀ t < R, ∀ k, c t ≤ k → k < c (t + 1) →
        (t % 2 = 0 → ci (k + 1) = ci k + 1 ∧ cj (k + 1) = cj k) ∧
        (t % 2 = 1 → ci (k + 1) = ci k ∧ cj (k + 1) = cj k + 1)) := by
  have hedge_unique : ∀ i1 i2 j1 j2 : Fin 14, i1.val < p → i2.val < p → p ≤ j1.val → p ≤ j2.val →
      isAdj w i1 j1 → isAdj w i2 j2 → i1.val + j1.val = i2.val + j2.val → i1 = i2 ∧ j1 = j2 := by
    intro i1 i2 j1 j2 hi1 hi2 hj1 hj2 ha1 ha2 hsum
    by_cases hlt : i1.val < i2.val
    · have := hmon i1 i2 j1 j2 hi1 hi2 hj1 hj2 ha1 ha2 hlt; omega
    · by_cases hgt : i2.val < i1.val
      · have := hmon i2 i1 j2 j1 hi2 hi1 hj2 hj1 ha2 ha1 hgt; omega
      · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have h0p : isAdj w (toF 0) (toF p) := by
    obtain ⟨j0, hj0⟩ := hdeg (toF 0)
    have hj0_ge : p ≤ j0.val := by
      rcases hbip (toF 0) j0 hj0 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · rw [toF_val (by omega)] at h; omega
    obtain ⟨i0, hi0⟩ := hdeg (toF p)
    have hi0_lt : i0.val < p := by
      rcases hbip (toF p) i0 hi0 with ⟨h, _⟩ | ⟨h, _⟩
      · rw [toF_val (by omega)] at h; omega
      · exact h
    by_cases hj_eq : j0.val = p
    · have : j0 = toF p := by rw [← toF_fin j0, hj_eq]
      rwa [← this]
    · by_cases hi_eq : i0.val = 0
      · have : i0 = toF 0 := by rw [← toF_fin i0, hi_eq]
        exact isAdj_symm (this ▸ hi0)
      · have := hmon (toF 0) i0 j0 (toF p) (by rw [toF_val (by omega)]; omega) hi0_lt hj0_ge
          (by rw [toF_val (by omega)]) hj0 (isAdj_symm hi0) (by rw [toF_val (by omega)]; omega)
        rw [toF_val (by omega)] at this; omega
  have hstep_exists : ∀ i j : ℕ, i < p → p ≤ j → j < 14 →
      isAdj w (toF i) (toF j) → i + j < p + 12 →
      (i + 1 < p ∧ isAdj w (toF (i + 1)) (toF j)) ∨
      (j + 1 < 14 ∧ isAdj w (toF i) (toF (j + 1))) := by
    intro i j hi hjp hj14 hij hlt12
    let inL : Fin 14 → Prop := fun x => (x.val < p ∧ x.val ≤ i) ∨ (p ≤ x.val ∧ x.val ≤ j)
    have h0L : inL (toF 0) := Or.inl ⟨by rw [toF_val (by omega)]; omega, by rw [toF_val (by omega)]; omega⟩
    have hexR : ∃ r : Fin 14, ¬ inL r := by
      by_cases hi1 : i + 1 < p
      · refine ⟨toF (p - 1), ?_⟩
        dsimp only [inL]; rw [toF_val (by omega)]; omega
      · refine ⟨toF 13, ?_⟩
        dsimp only [inL]; rw [toF_val (by omega)]; omega
    obtain ⟨r, hrR⟩ := hexR
    obtain ⟨walk⟩ := hconn (toF 0) r
    have hwalk_cross : ∀ (s t : Fin 14), (diameterGraph w).Walk s t → inL s → ¬ inL t →
        ∃ u v : Fin 14, isAdj w u v ∧ inL u ∧ ¬ inL v := by
      intro s t wk
      induction wk with
      | nil => exact fun hs ht => absurd hs ht
      | @cons a b c hab _ ih =>
        intro ha hc
        by_cases hb : inL b
        · exact ih hb hc
        · exact ⟨a, b, (diameterGraph_adj_iff w a b).mp hab, ha, hb⟩
    obtain ⟨u, v, huv, huL, hvR⟩ := hwalk_cross (toF 0) r walk h0L hrR
    have hcases : ∃ a b : Fin 14, a.val < p ∧ p ≤ b.val ∧ isAdj w a b ∧
        ((a.val ≤ i ∧ j < b.val) ∨ (i < a.val ∧ b.val ≤ j)) := by
      rcases hbip u v huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · refine ⟨u, v, hu, hv, huv, Or.inl ⟨?_, ?_⟩⟩
        · rcases huL with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
        · by_contra hle; exact hvR (Or.inr ⟨hv, by omega⟩)
      · refine ⟨v, u, hv, hu, isAdj_symm huv, Or.inr ⟨?_, ?_⟩⟩
        · by_contra hle; exact hvR (Or.inl ⟨hv, by omega⟩)
        · rcases huL with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨a, b, ha_lt, hb_ge, hab, hcase⟩ := hcases
    rcases hcase with ⟨ha_le, hb_gt⟩ | ⟨ha_gt, hb_le⟩
    · have ha_eq : a.val = i := by
        by_contra hne
        have := hmon a (toF i) b (toF j) ha_lt (by rw [toF_val (by omega)]; omega) hb_ge
          (by rw [toF_val hj14]; omega) hab hij (by rw [toF_val (by omega)]; omega)
        rw [toF_val hj14] at this; omega
      have hj1_lt : j + 1 < 14 := by have := b.isLt; omega
      refine Or.inr ⟨hj1_lt, ?_⟩
      by_cases hb1 : b.val = j + 1
      · have ha' : a = toF i := by rw [← toF_fin a, ha_eq]
        have hb' : b = toF (j + 1) := by rw [← toF_fin b, hb1]
        rwa [← ha', ← hb']
      · obtain ⟨a', ha'⟩ := hdeg (toF (j + 1))
        have ha'_lt : a'.val < p := by
          rcases hbip (toF (j + 1)) a' ha' with ⟨h, _⟩ | ⟨h, _⟩
          · rw [toF_val hj1_lt] at h; omega
          · exact h
        have ha'_eq : a'.val = i := by
          by_cases h1 : a'.val < i
          · have := hmon a' (toF i) (toF (j + 1)) (toF j) ha'_lt (by rw [toF_val (by omega)]; omega)
              (by rw [toF_val hj1_lt]; omega) (by rw [toF_val hj14]; omega)
              (isAdj_symm ha') hij (by rw [toF_val (by omega)]; omega)
            rw [toF_val hj1_lt, toF_val hj14] at this; omega
          · by_cases h2 : i < a'.val
            · have := hmon a a' b (toF (j + 1)) ha_lt ha'_lt hb_ge
                (by rw [toF_val hj1_lt]; omega) hab (isAdj_symm ha') (by omega)
              rw [toF_val hj1_lt] at this; omega
            · omega
        have : a' = toF i := by rw [← toF_fin a', ha'_eq]
        exact isAdj_symm (this ▸ ha')
    · have hb_eq : b.val = j := by
        by_contra hne
        have := hmon (toF i) a (toF j) b (by rw [toF_val (by omega)]; omega) ha_lt
          (by rw [toF_val hj14]; omega) hb_ge hij hab (by rw [toF_val (by omega)]; omega)
        rw [toF_val hj14] at this; omega
      have hi1_lt : i + 1 < p := by omega
      refine Or.inl ⟨hi1_lt, ?_⟩
      by_cases ha1 : a.val = i + 1
      · have ha' : a = toF (i + 1) := by rw [← toF_fin a, ha1]
        have hb' : b = toF j := by rw [← toF_fin b, hb_eq]
        rwa [← ha', ← hb']
      · obtain ⟨b', hb'⟩ := hdeg (toF (i + 1))
        have hb'_ge : p ≤ b'.val := by
          rcases hbip (toF (i + 1)) b' hb' with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · rw [toF_val (by omega)] at h; omega
        have hb'_eq : b'.val = j := by
          by_cases h1 : b'.val < j
          · have := hmon (toF i) (toF (i + 1)) (toF j) b' (by rw [toF_val (by omega)]; omega)
              (by rw [toF_val (by omega)]; omega) (by rw [toF_val hj14]; omega) hb'_ge
              hij hb' (by rw [toF_val (by omega), toF_val (by omega)]; omega)
            rw [toF_val hj14] at this; omega
          · by_cases h2 : j < b'.val
            · have := hmon (toF (i + 1)) a b' b (by rw [toF_val (by omega)]; omega) ha_lt hb'_ge hb_ge
                hb' hab (by rw [toF_val (by omega)]; omega)
              omega
            · omega
        have : b' = toF j := by rw [← toF_fin b', hb'_eq]
        rwa [← this]
  -- Build (ci, cj) for k = 0..12
  have hchain : ∃ (ci cj : ℕ → ℕ),
      ci 0 = 0 ∧ cj 0 = p ∧
      (∀ k ≤ 12, ci k < p ∧ p ≤ cj k ∧ cj k < 14 ∧ ci k + cj k = p + k ∧
        isAdj w (toF (ci k)) (toF (cj k))) ∧
      (∀ k < 12, (ci (k + 1) = ci k + 1 ∧ cj (k + 1) = cj k) ∨
                 (ci (k + 1) = ci k ∧ cj (k + 1) = cj k + 1)) := by
    have hrec : ∀ m : ℕ, m ≤ 12 → ∃ (ci cj : ℕ → ℕ),
        ci 0 = 0 ∧ cj 0 = p ∧
        (∀ k ≤ m, ci k < p ∧ p ≤ cj k ∧ cj k < 14 ∧ ci k + cj k = p + k ∧
          isAdj w (toF (ci k)) (toF (cj k))) ∧
        (∀ k < m, (ci (k + 1) = ci k + 1 ∧ cj (k + 1) = cj k) ∨
                  (ci (k + 1) = ci k ∧ cj (k + 1) = cj k + 1)) := by
      intro m; induction m with
      | zero =>
        intro _
        refine ⟨fun _ => 0, fun _ => p, rfl, rfl, ?_, fun k hk => by omega⟩
        intro k hk; have hk0 : k = 0 := by omega
        subst hk0; dsimp only; exact ⟨by omega, le_rfl, by omega, by omega, h0p⟩
      | succ d ih =>
        intro hd12
        obtain ⟨ci, cj, h0i, h0j, hprop, hst⟩ := ih (by omega)
        obtain ⟨hi, hjp, hj14, hsum, hadj⟩ := hprop d le_rfl
        rcases hstep_exists (ci d) (cj d) hi hjp hj14 hadj (by omega) with ⟨hi1, ha1⟩ | ⟨hj1, ha2⟩
        · refine ⟨fun k => if k = d + 1 then ci d + 1 else ci k,
                  fun k => if k = d + 1 then cj d else cj k,
                  by simp [h0i], by simp [h0j], ?_, ?_⟩
          · intro k hk
            by_cases hkd : k = d + 1
            · subst hkd; dsimp only; rw [if_pos rfl, if_pos rfl]; exact ⟨hi1, hjp, hj14, by omega, ha1⟩
            · dsimp only; rw [if_neg hkd, if_neg hkd]; exact hprop k (by omega)
          · intro k hk
            by_cases hkd : k = d
            · subst hkd; dsimp only; rw [if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega)]
              exact Or.inl ⟨rfl, rfl⟩
            · dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              exact hst k (by omega)
        · refine ⟨fun k => if k = d + 1 then ci d else ci k,
                  fun k => if k = d + 1 then cj d + 1 else cj k,
                  by simp [h0i], by simp [h0j], ?_, ?_⟩
          · intro k hk
            by_cases hkd : k = d + 1
            · subst hkd; dsimp only; rw [if_pos rfl, if_pos rfl]; exact ⟨hi, by omega, hj1, by omega, ha2⟩
            · dsimp only; rw [if_neg hkd, if_neg hkd]; exact hprop k (by omega)
          · intro k hk
            by_cases hkd : k = d
            · subst hkd; dsimp only; rw [if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega)]
              exact Or.inr ⟨rfl, rfl⟩
            · dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              exact hst k (by omega)
    exact hrec 12 le_rfl
  obtain ⟨ci, cj, hci0, hcj0, hprop, hstep⟩ := hchain
  have hci12 : ci 12 = p - 1 := by have := hprop 12 le_rfl; omega
  have hcj12 : cj 12 = 13 := by have := hprop 12 le_rfl; omega
  have hci1 : ci 1 = 1 ∧ cj 1 = p := by
    obtain ⟨hi, hjp, hj14, hsum, hadj⟩ := hprop 1 (by omega)
    have hv1 : (toF (ci 1)).val = ci 1 := toF_val (by omega)
    have hv2 : (toF 1).val = 1 := toF_val (by omega)
    have hv3 : (toF (cj 1)).val = cj 1 := toF_val hj14
    have hv4 : (toF p).val = p := toF_val (by omega)
    have hu := hedge_unique (toF (ci 1)) (toF 1) (toF (cj 1)) (toF p)
      (by omega) (by omega) (by omega) (by omega) hadj hH0 (by omega)
    have h1 := congrArg Fin.val hu.1
    have h2 := congrArg Fin.val hu.2
    exact ⟨by omega, by omega⟩
  have hall_edges : ∀ a b : Fin 14, isAdj w a b →
      ∃ k ≤ 12, (a.val = ci k ∧ b.val = cj k) ∨ (b.val = ci k ∧ a.val = cj k) := by
    intro a b hab
    rcases hbip a b hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · set k := a.val + b.val - p
      have hk12 : k ≤ 12 := by have := b.isLt; omega
      obtain ⟨hi, hjp, hj14, hsum, hadj⟩ := hprop k hk12
      have hu := hedge_unique a (toF (ci k)) b (toF (cj k)) ha (by rw [toF_val (by omega)]; exact hi)
        hb (by rw [toF_val hj14]; exact hjp) hab hadj
        (by rw [toF_val (by omega), toF_val hj14]; omega)
      have h1 := congrArg Fin.val hu.1; rw [toF_val (by omega)] at h1
      have h2 := congrArg Fin.val hu.2; rw [toF_val hj14] at h2
      exact ⟨k, hk12, Or.inl ⟨h1, h2⟩⟩
    · set k := b.val + a.val - p
      have hk12 : k ≤ 12 := by have := a.isLt; omega
      obtain ⟨hi, hjp, hj14, hsum, hadj⟩ := hprop k hk12
      have hu := hedge_unique b (toF (ci k)) a (toF (cj k)) hb (by rw [toF_val (by omega)]; exact hi)
        ha (by rw [toF_val hj14]; exact hjp) (isAdj_symm hab) hadj
        (by rw [toF_val (by omega), toF_val hj14]; omega)
      have h1 := congrArg Fin.val hu.1; rw [toF_val (by omega)] at h1
      have h2 := congrArg Fin.val hu.2; rw [toF_val hj14] at h2
      exact ⟨k, hk12, Or.inr ⟨h1, h2⟩⟩
  let isH : ℕ → Bool := fun k => decide (ci (k + 1) = ci k + 1)
  have hisH_true : ∀ k < 12, isH k = true → ci (k + 1) = ci k + 1 ∧ cj (k + 1) = cj k := by
    intro k hk h; have h1 : ci (k + 1) = ci k + 1 := of_decide_eq_true h
    rcases hstep k hk with h2 | h2
    · exact h2
    · omega
  have hisH_false : ∀ k < 12, isH k = false → ci (k + 1) = ci k ∧ cj (k + 1) = cj k + 1 := by
    intro k hk h; have h1 : ci (k + 1) ≠ ci k + 1 := of_decide_eq_false h
    rcases hstep k hk with h2 | h2
    · exact absurd h2.1 h1
    · exact h2
  have hisH0 : isH 0 = true := by simp [isH, hci0, hci1.1]
  have hexV : ∃ k < 12, isH k = false := by
    by_contra hall; push Not at hall
    have hcj_const : ∀ m ≤ 12, cj m = p := by
      intro m; induction m with
      | zero => intro _; exact hcj0
      | succ d ih =>
        intro hd12
        have ht : isH d = true := by
          cases h : isH d
          · exact absurd h (hall d (by omega))
          · rfl
        rw [(hisH_true d (by omega) ht).2, ih (by omega)]
    have := hcj_const 12 le_rfl; omega
  have hbuild : ∀ M : ℕ, 1 ≤ M → M ≤ 12 → ∃ (R : ℕ) (c : ℕ → ℕ), 1 ≤ R ∧ R ≤ M ∧
      c 0 = 0 ∧ c R = M ∧ (∀ t < R, c t < c (t + 1)) ∧
      (∀ t < R, ∀ k, c t ≤ k → k < c (t + 1) → isH k = decide (t % 2 = 0)) := by
    intro M hM1; induction M with
    | zero => omega
    | succ d ih =>
      intro hd12
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨1, fun t => if t = 0 then 0 else 1, le_rfl, le_rfl, rfl, rfl, ?_, ?_⟩
        · intro t ht; have ht0 : t = 0 := by omega
          dsimp only; rw [ht0]; simp
        · intro t ht k hk1 hk2
          have ht0 : t = 0 := by omega
          dsimp only at hk1 hk2; rw [ht0] at hk1 hk2 ⊢
          rw [if_pos rfl] at hk1; rw [if_neg (by omega)] at hk2
          have hk0 : k = 0 := by omega
          rw [hk0]; simpa using hisH0
      · obtain ⟨R, c, hR1, hRd, hc0, hcR, hinc, hcol⟩ := ih (by omega) (by omega)
        by_cases hsame : isH d = decide ((R - 1) % 2 = 0)
        · refine ⟨R, fun t => if t = R then d + 1 else c t, hR1, by omega,
            by dsimp only; rw [if_neg (by omega), hc0], by dsimp only; rw [if_pos rfl], ?_, ?_⟩
          · intro t ht; dsimp only
            by_cases htr : t + 1 = R
            · rw [if_neg (by omega), if_pos htr]
              have := hinc t ht; rw [htr, hcR] at this; omega
            · rw [if_neg (by omega), if_neg htr]; exact hinc t ht
          · intro t ht k hk1 hk2; dsimp only at hk1 hk2
            by_cases htr : t + 1 = R
            · rw [if_neg (by omega)] at hk1; rw [if_pos htr] at hk2
              by_cases hkd : k = d
              · rw [hkd, hsame, show t = R - 1 by omega]
              · exact hcol t ht k hk1 (by rw [htr, hcR]; omega)
            · rw [if_neg (by omega)] at hk1; rw [if_neg htr] at hk2
              exact hcol t ht k hk1 hk2
        · have hnew : isH d = decide (R % 2 = 0) := by
            cases h : isH d <;> simp [h] at hsame ⊢ <;> omega
          refine ⟨R + 1, fun t => if t = R + 1 then d + 1 else c t, by omega, by omega,
            by dsimp only; rw [if_neg (by omega), hc0], by dsimp only; rw [if_pos rfl], ?_, ?_⟩
          · intro t ht; dsimp only
            by_cases htr : t = R
            · rw [htr, if_neg (by omega), if_pos rfl, hcR]; omega
            · rw [if_neg (by omega), if_neg (by omega)]; exact hinc t (by omega)
          · intro t ht k hk1 hk2; dsimp only at hk1 hk2
            by_cases htr : t = R
            · rw [htr, if_neg (by omega), hcR] at hk1; rw [htr, if_pos rfl] at hk2
              have hkd : k = d := by omega
              rw [hkd, htr]; exact hnew
            · rw [if_neg (by omega)] at hk1; rw [if_neg (by omega)] at hk2
              exact hcol t (by omega) k hk1 hk2
  obtain ⟨R, c, hR1, hR12, hc0, hcR, hinc, hcol⟩ := hbuild 12 (by omega) le_rfl
  have hR2 : 2 ≤ R := by
    by_contra hlt
    have hR_eq : R = 1 := by omega
    obtain ⟨k, hk12, hkV⟩ := hexV
    have := hcol 0 (by omega) k (by omega) (by rw [show (0 + 1 : ℕ) = R by omega, hcR]; omega)
    simp [hkV] at this
  have hc_le12 : ∀ t ≤ R, c t ≤ 12 := by
    have hmono : ∀ a b, a ≤ b → b ≤ R → c a ≤ c b := by
      intro a b hab hb; induction b with
      | zero => exact le_of_eq (congrArg c (by omega))
      | succ d ih =>
        by_cases had : a = d + 1
        · exact le_of_eq (congrArg c had)
        · exact le_trans (ih (by omega) (by omega)) (hinc d (by omega)).le
    intro t ht; rw [← hcR]; exact hmono t R ht le_rfl
  refine ⟨ci, cj, R, c, hci0, hcj0, hci12, hcj12, hprop, hstep, hall_edges, hR2, hR12, hc0, hcR, hinc, ?_⟩
  intro t ht k hk1 hk2
  have hk12 : k < 12 := by have := hc_le12 (t + 1) (by omega); omega
  have hc' := hcol t ht k hk1 hk2
  exact ⟨fun hev => hisH_true k hk12 (by rw [hc']; simp [hev]),
         fun hodd => hisH_false k hk12 (by rw [hc']; simp [hodd])⟩

/-- Depth-mod-2 decomposition `w = x + y` for an H-first monotone staircase with `2 * (area x + area y - area w) > 0`
and every staircase edge purely in `x` or purely in `y`. -/
lemma staircase_decomp_sigma_pos {w : Fin 14 → Pt} (hw : Admissible w) (hw0 : w 0 = 0)
    (hconn : (diameterGraph w).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj w x y)
    {p : ℕ} (hp2 : 2 ≤ p) (hp12 : p ≤ 12)
    (hbip : ∀ a b : Fin 14, isAdj w a b →
      (a.val < p ∧ p ≤ b.val) ∨ (b.val < p ∧ p ≤ a.val))
    (hmon : ∀ i1 i2 j1 j2 : Fin 14, i1.val < p → i2.val < p → p ≤ j1.val → p ≤ j2.val →
      isAdj w i1 j1 → isAdj w i2 j2 → i1.val < i2.val → j1.val ≤ j2.val)
    (hH0 : isAdj w (toF 1) (toF p)) :
    ∃ (x y : Fin 14 → Pt),
      (∀ r : Fin 14, x r + y r = w r) ∧
      (∀ a b : Fin 14, isAdj w a b → x b = x a ∨ y b = y a) ∧
      0 < 2 * (area x + area y - area w) := by
  obtain ⟨ci, cj, R, c, hci0, hcj0, hci12, hcj12, hprop, hstep, hall_edges,
          hR2, hR12, hc0, hcR, hc_inc, hc_step⟩ :=
    staircase_extract hconn hdeg hp2 hp12 hbip hmon hH0
  have hci_mono : ∀ a b, a ≤ b → b ≤ 12 → ci a ≤ ci b := by
    intro a b hab hb; induction b with
    | zero => exact le_of_eq (congrArg ci (by omega))
    | succ d ih =>
      by_cases had : a = d + 1
      · exact le_of_eq (congrArg ci had)
      · have h1 := ih (by omega) (by omega)
        rcases hstep d (by omega) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
  have hcj_mono : ∀ a b, a ≤ b → b ≤ 12 → cj a ≤ cj b := by
    intro a b hab hb; induction b with
    | zero => exact le_of_eq (congrArg cj (by omega))
    | succ d ih =>
      by_cases had : a = d + 1
      · exact le_of_eq (congrArg cj had)
      · have h1 := ih (by omega) (by omega)
        rcases hstep d (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hc_mono : ∀ a b, a ≤ b → b ≤ R → c a ≤ c b := by
    intro a b hab hb; induction b with
    | zero => exact le_of_eq (congrArg c (by omega))
    | succ d ih =>
      by_cases had : a = d + 1
      · exact le_of_eq (congrArg c had)
      · exact le_trans (ih (by omega) (by omega)) (hc_inc d (by omega)).le
  have hc_lt : ∀ a b, a < b → b ≤ R → c a < c b := fun a b hab hb =>
    lt_of_lt_of_le (hc_inc a (by omega)) (hc_mono (a + 1) b (by omega) hb)
  have hc_le12 : ∀ t ≤ R, c t ≤ 12 := fun t ht => by rw [← hcR]; exact hc_mono t R ht le_rfl
  have hrun_ci_const : ∀ t < R, t % 2 = 1 → ∀ m, c t ≤ m → m ≤ c (t + 1) →
      ci m = ci (c t) ∧ cj m = cj (c t) + (m - c t) := by
    intro t ht hodd m hm1 hm2; induction m with
    | zero =>
      have : c 0 < c t := hc_lt 0 t (by omega) (by omega)
      omega
    | succ d ih =>
      by_cases hct : d + 1 = c t
      · rw [hct]; simp
      · have hprev := ih (by omega) (by omega)
        have hst := (hc_step t ht d (by omega) (by omega)).2 hodd
        exact ⟨by omega, by omega⟩
  have hrun_cj_const : ∀ t < R, t % 2 = 0 → ∀ m, c t ≤ m → m ≤ c (t + 1) →
      cj m = cj (c t) ∧ ci m = ci (c t) + (m - c t) := by
    intro t ht heven m hm1 hm2; induction m with
    | zero =>
      have hct0 : c t = 0 := by omega
      rw [hct0]; simp
    | succ d ih =>
      by_cases hct : d + 1 = c t
      · rw [hct]; simp
      · have hprev := ih (by omega) (by omega)
        have hst := (hc_step t ht d (by omega) (by omega)).1 heven
        exact ⟨by omega, by omega⟩
  -- Staircase edge vectors u k := w (toF (cj k)) - w (toF (ci k))
  let u : ℕ → Pt := fun k => w (toF (cj k)) - w (toF (ci k))
  have hu_norm : ∀ k ≤ 12, u k 0 ^ 2 + u k 1 ^ 2 = 1 := by
    intro k hk
    have hd1 : dist (w (toF (cj k))) (w (toF (ci k))) = 1 := by
      rw [dist_comm]; exact (hprop k hk).2.2.2.2.2
    have hsq := dist_sq_eq (w (toF (cj k))) (w (toF (ci k)))
    rw [hd1] at hsq; simp only [u, PiLp.sub_apply]; linarith
  have hu_cross_pos : ∀ a b : ℕ, a < b → b ≤ 12 → 0 < crossPt (u a) (u b) := by
    intro a b hab hb
    have ha : a ≤ 12 := by omega
    obtain ⟨hia, hjpa, hja14, hsuma, _⟩ := hprop a ha
    obtain ⟨hib, hjpb, hjb14, hsumb, _⟩ := hprop b hb
    have hci_le := hci_mono a b hab.le hb
    have hcj_le := hcj_mono a b hab.le hb
    have hcyc : ∀ x y z : Fin 14, x.val < y.val → y.val < z.val → CyclicOrder x y z :=
      fun _ _ _ hxy hyz => cyclicOrder_of_val_lt hxy hyz
    have hv_ia : (toF (ci a)).val = ci a := toF_val (by omega)
    have hv_ib : (toF (ci b)).val = ci b := toF_val (by omega)
    have hv_ja : (toF (cj a)).val = cj a := toF_val hja14
    have hv_jb : (toF (cj b)).val = cj b := toF_val hjb14
    dsimp only [u]
    by_cases hci_eq : ci a = ci b
    · have hcj_lt : cj a < cj b := by omega
      have hcr : crossPt (w (toF (cj a)) - w (toF (ci a))) (w (toF (cj b)) - w (toF (ci b))) =
          orient (w (toF (ci a))) (w (toF (cj a))) (w (toF (cj b))) := by
        rw [hci_eq]; simp only [crossPt, orient, PiLp.sub_apply]
      rw [hcr]
      exact isConvex_to_cyclic hw.1 (hcyc (toF (ci a)) (toF (cj a)) (toF (cj b)) (by omega) (by omega))
    · by_cases hcj_eq : cj a = cj b
      · have hci_lt : ci a < ci b := by omega
        have hcr : crossPt (w (toF (cj a)) - w (toF (ci a))) (w (toF (cj b)) - w (toF (ci b))) =
            orient (w (toF (ci a))) (w (toF (ci b))) (w (toF (cj a))) := by
          rw [hcj_eq]; simp only [crossPt, orient, PiLp.sub_apply]; ring
        rw [hcr]
        exact isConvex_to_cyclic hw.1 (hcyc (toF (ci a)) (toF (ci b)) (toF (cj a)) (by omega) (by omega))
      · have hci_lt : ci a < ci b := by omega
        have hcj_lt : cj a < cj b := by omega
        have hcr : crossPt (w (toF (cj a)) - w (toF (ci a))) (w (toF (cj b)) - w (toF (ci b))) =
            orient (w (toF (ci a))) (w (toF (cj a))) (w (toF (cj b))) +
            orient (w (toF (ci a))) (w (toF (ci b))) (w (toF (cj a))) := by
          simp only [crossPt, orient, PiLp.sub_apply]; ring
        rw [hcr]
        have h1 := isConvex_to_cyclic hw.1 (hcyc (toF (ci a)) (toF (cj a)) (toF (cj b)) (by omega) (by omega))
        have h2 := isConvex_to_cyclic hw.1 (hcyc (toF (ci a)) (toF (ci b)) (toF (cj a)) (by omega) (by omega))
        linarith
  have hrun_cross_pos : ∀ t < R, c t + 2 ≤ c (t + 1) →
      0 < crossPt (u (c t)) (u (c (t + 1))) - crossPt (u (c t)) (u (c t + 1)) := by
    intro t ht hge2
    have hct12 : c t ≤ 12 := hc_le12 t (by omega)
    have hct1_12 : c t + 1 ≤ 12 := by have := hc_le12 (t + 1) (by omega); omega
    have hct2_12 : c (t + 1) ≤ 12 := hc_le12 (t + 1) (by omega)
    have hdot : 0 ≤ u (c t) 0 * u (c (t + 1)) 0 + u (c t) 1 * u (c (t + 1)) 1 := by
      have hdiff_sq : (u (c t) 0 - u (c (t + 1)) 0) ^ 2 + (u (c t) 1 - u (c (t + 1)) 1) ^ 2 ≤ 1 := by
        rcases Nat.mod_two_eq_zero_or_one t with heven | hodd
        · have hcj_eq := (hrun_cj_const t ht heven (c (t + 1)) (by omega) le_rfl).1
          have hd := hw.2.1 (toF (ci (c (t + 1)))) (toF (ci (c t)))
          have hd2 : dist (w (toF (ci (c (t + 1))))) (w (toF (ci (c t)))) ^ 2 ≤ 1 := by
            nlinarith only [hd, dist_nonneg (x := w (toF (ci (c (t + 1))))) (y := w (toF (ci (c t))))]
          rw [dist_sq_eq] at hd2
          simp only [u, hcj_eq, PiLp.sub_apply]; linarith
        · have hci_eq := (hrun_ci_const t ht hodd (c (t + 1)) (by omega) le_rfl).1
          have hd := hw.2.1 (toF (cj (c t))) (toF (cj (c (t + 1))))
          have hd2 : dist (w (toF (cj (c t)))) (w (toF (cj (c (t + 1))))) ^ 2 ≤ 1 := by
            nlinarith only [hd, dist_nonneg (x := w (toF (cj (c t)))) (y := w (toF (cj (c (t + 1)))))]
          rw [dist_sq_eq] at hd2
          simp only [u, hci_eq, PiLp.sub_apply]; linarith
      have h1 := hu_norm (c t) hct12
      have h2 := hu_norm (c (t + 1)) hct2_12
      linarith
    have hlt := unit_cross_lt_of_dot_nonneg (hu_norm (c t) hct12) (hu_norm (c t + 1) hct1_12)
      (hu_norm (c (t + 1)) hct2_12) (hu_cross_pos (c t) (c t + 1) (by omega) hct1_12)
      (hu_cross_pos (c t + 1) (c (t + 1)) (by omega) hct2_12)
      (hu_cross_pos (c t) (c (t + 1)) (by omega) hct2_12) hdot
    simp only [crossPt]; linarith
  have hrun_cross_ge : ∀ t < R, 0 ≤ crossPt (u (c t)) (u (c (t + 1))) - crossPt (u (c t)) (u (c t + 1)) := by
    intro t ht
    have hinc := hc_inc t ht
    by_cases hlen : c (t + 1) = c t + 1
    · rw [hlen, sub_self]
    · exact (hrun_cross_pos t ht (by omega)).le
  -- Partial sums A t, B t
  let A : ℕ → Pt := fun t => ∑ a ∈ (Finset.range (t + 1)).filter (fun a => a % 2 = 0), u (c a)
  let B : ℕ → Pt := fun t => ∑ b ∈ (Finset.range (t + 1)).filter (fun b => b % 2 = 1), u (c b)
  have hA0 : A 0 = u 0 := by
    dsimp only [A]; rw [Finset.range_one, Finset.filter_singleton, if_pos rfl, Finset.sum_singleton, hc0]
  have hB0 : B 0 = 0 := by
    dsimp only [B]; rw [Finset.range_one, Finset.filter_singleton, if_neg (by omega), Finset.sum_empty]
  have hA_succ_odd : ∀ t, t % 2 = 0 → A (t + 1) = A t := by
    intro t heven; dsimp only [A]
    rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
  have hB_succ_odd : ∀ t, t % 2 = 0 → B (t + 1) = B t + u (c (t + 1)) := by
    intro t heven; dsimp only [B]
    rw [Finset.range_add_one, Finset.filter_insert, if_pos (by omega),
      Finset.sum_insert (by simp), add_comm]
  have hA_succ_even : ∀ t, t % 2 = 1 → A (t + 1) = A t + u (c (t + 1)) := by
    intro t hodd; dsimp only [A]
    rw [Finset.range_add_one, Finset.filter_insert, if_pos (by omega),
      Finset.sum_insert (by simp), add_comm]
  have hB_succ_even : ∀ t, t % 2 = 1 → B (t + 1) = B t := by
    intro t hodd; dsimp only [B]
    rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
  -- Unique creation step for each vertex i ∈ {1..p-1} and j ∈ {p+1..13}
  have huniq_H : ∀ i : ℕ, 1 ≤ i → i < p → ∃! tm : ℕ × ℕ,
      tm.1 < R ∧ tm.1 % 2 = 0 ∧ c tm.1 < tm.2 ∧ tm.2 ≤ c (tm.1 + 1) ∧ ci tm.2 = i := by
    intro i hi1 hip
    classical
    have hex_k : ∃ k ≤ 12, ci k = i := by
      have hind : ∀ n ≤ 12, ∀ q, q ≤ ci n → ∃ k ≤ n, ci k = q := by
        intro n; induction n with
        | zero => intro _ q hq; exact ⟨0, le_rfl, by rw [hci0] at hq ⊢; omega⟩
        | succ d ih =>
          intro hd12 q hq
          rcases hstep d (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩
          · by_cases hqd : q ≤ ci d
            · obtain ⟨k, hk, hck⟩ := ih (by omega) q hqd; exact ⟨k, by omega, hck⟩
            · exact ⟨d + 1, le_rfl, by omega⟩
          · obtain ⟨k, hk, hck⟩ := ih (by omega) q (by omega); exact ⟨k, by omega, hck⟩
      exact hind 12 le_rfl i (by omega)
    set m := Nat.find (⟨hex_k.choose, hex_k.choose_spec.2⟩ : ∃ k, ci k = i)
    have hm_eq : ci m = i := Nat.find_spec (⟨hex_k.choose, hex_k.choose_spec.2⟩ : ∃ k, ci k = i)
    have hm_le : m ≤ 12 := le_trans (Nat.find_min' _ hex_k.choose_spec.2) hex_k.choose_spec.1
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      have : ci 0 = i := by rw [← hm0]; exact hm_eq
      omega
    have hm_prev : ci (m - 1) ≠ i := Nat.find_min (⟨hex_k.choose, hex_k.choose_spec.2⟩ : ∃ k, ci k = i) (by omega : m - 1 < m)
    have hex_t : ∃ t < R, c t ≤ m - 1 ∧ m - 1 < c (t + 1) := by
      have hind : ∀ T ≤ R, m - 1 < c T → ∃ t < T, c t ≤ m - 1 ∧ m - 1 < c (t + 1) := by
        intro T; induction T with
        | zero => intro _ h; rw [hc0] at h; omega
        | succ d ih =>
          intro hd hlt
          by_cases hcd : c d ≤ m - 1
          · exact ⟨d, Nat.lt_succ_self d, hcd, hlt⟩
          · obtain ⟨t, ht, h1, h2⟩ := ih (by omega) (by omega); exact ⟨t, by omega, h1, h2⟩
      exact hind R le_rfl (by rw [hcR]; omega)
    obtain ⟨t, htR, hct1, hct2⟩ := hex_t
    have hteven : t % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one t with he | ho
      · exact he
      · exfalso; have := (hc_step t htR (m - 1) hct1 hct2).2 ho
        rw [show m - 1 + 1 = m by omega] at this; exact hm_prev (by omega)
    refine ⟨(t, m), ?_, ?_⟩
    · dsimp only; exact ⟨htR, hteven, by omega, by omega, hm_eq⟩
    rintro ⟨t', m'⟩ ⟨ht'R, ht'e, h1', h2', hm'eq⟩
    dsimp only at ht'R ht'e h1' h2' hm'eq
    have hm'_eq : m' = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.find_min (⟨hex_k.choose, hex_k.choose_spec.2⟩ : ∃ k, ci k = i) hlt hm'eq
      · have hprev := (hrun_cj_const t' ht'R ht'e (m' - 1) (by omega) (by omega)).2
        have hcur := (hrun_cj_const t' ht'R ht'e m' (by omega) h2').2
        have : ci m ≤ ci (m' - 1) := hci_mono m (m' - 1) (by omega) (by have := hc_le12 (t' + 1) (by omega); omega)
        omega
    subst hm'_eq
    have ht'_eq : t' = t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hc_mono (t' + 1) t (by omega) (by omega); omega
      · have := hc_mono (t + 1) t' (by omega) (by omega); omega
    rw [ht'_eq]
  have huniq_V : ∀ j : ℕ, p < j → j < 14 → ∃! tm : ℕ × ℕ,
      tm.1 < R ∧ tm.1 % 2 = 1 ∧ c tm.1 < tm.2 ∧ tm.2 ≤ c (tm.1 + 1) ∧ cj tm.2 = j := by
    intro j hjp hj14
    classical
    have hex_k : ∃ k ≤ 12, cj k = j := by
      have hind : ∀ n ≤ 12, ∀ q, p ≤ q → q ≤ cj n → ∃ k ≤ n, cj k = q := by
        intro n; induction n with
        | zero => intro _ q hq1 hq2; exact ⟨0, le_rfl, by rw [hcj0] at hq2 ⊢; omega⟩
        | succ d ih =>
          intro hd12 q hq1 hq2
          rcases hstep d (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩
          · obtain ⟨k, hk, hck⟩ := ih (by omega) q hq1 (by omega); exact ⟨k, by omega, hck⟩
          · by_cases hqd : q ≤ cj d
            · obtain ⟨k, hk, hck⟩ := ih (by omega) q hq1 hqd; exact ⟨k, by omega, hck⟩
            · exact ⟨d + 1, le_rfl, by omega⟩
      exact hind 12 le_rfl j (by omega) (by omega)
    set m := Nat.find (⟨hex_k.choose, hex_k.choose_spec.2⟩ : ∃ k, cj k = j)
    have hm_eq : cj m = j := Nat.find_spec (⟨hex_k.choose, hex_k.choose_spec.2⟩ : ∃ k, cj k = j)
    have hm_le : m ≤ 12 := le_trans (Nat.find_min' _ hex_k.choose_spec.2) hex_k.choose_spec.1
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      have : cj 0 = j := by rw [← hm0]; exact hm_eq
      omega
    have hm_prev : cj (m - 1) ≠ j := Nat.find_min (⟨hex_k.choose, hex_k.choose_spec.2⟩ : ∃ k, cj k = j) (by omega : m - 1 < m)
    have hex_t : ∃ t < R, c t ≤ m - 1 ∧ m - 1 < c (t + 1) := by
      have hind : ∀ T ≤ R, m - 1 < c T → ∃ t < T, c t ≤ m - 1 ∧ m - 1 < c (t + 1) := by
        intro T; induction T with
        | zero => intro _ h; rw [hc0] at h; omega
        | succ d ih =>
          intro hd hlt
          by_cases hcd : c d ≤ m - 1
          · exact ⟨d, Nat.lt_succ_self d, hcd, hlt⟩
          · obtain ⟨t, ht, h1, h2⟩ := ih (by omega) (by omega); exact ⟨t, by omega, h1, h2⟩
      exact hind R le_rfl (by rw [hcR]; omega)
    obtain ⟨t, htR, hct1, hct2⟩ := hex_t
    have htodd : t % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one t with he | ho
      · exfalso; have := (hc_step t htR (m - 1) hct1 hct2).1 he
        rw [show m - 1 + 1 = m by omega] at this; exact hm_prev (by omega)
      · exact ho
    refine ⟨(t, m), ?_, ?_⟩
    · dsimp only; exact ⟨htR, htodd, by omega, by omega, hm_eq⟩
    rintro ⟨t', m'⟩ ⟨ht'R, ht'o, h1', h2', hm'eq⟩
    dsimp only at ht'R ht'o h1' h2' hm'eq
    have hm'_eq : m' = m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.find_min (⟨hex_k.choose, hex_k.choose_spec.2⟩ : ∃ k, cj k = j) hlt hm'eq
      · have hprev := (hrun_ci_const t' ht'R ht'o (m' - 1) (by omega) (by omega)).2
        have hcur := (hrun_ci_const t' ht'R ht'o m' (by omega) h2').2
        have : cj m ≤ cj (m' - 1) := hcj_mono m (m' - 1) (by omega) (by have := hc_le12 (t' + 1) (by omega); omega)
        omega
    subst hm'_eq
    have ht'_eq : t' = t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hc_mono (t' + 1) t (by omega) (by omega); omega
      · have := hc_mono (t + 1) t' (by omega) (by omega); omega
    rw [ht'_eq]
  -- Explicit depth-mod-2 decomposition x, y : Fin 14 → Pt
  let x : Fin 14 → Pt := fun r =>
    if hr0 : r.val = 0 then 0
    else if hrp : r.val < p then A (Classical.choose (huniq_H r.val (by omega) hrp).exists).1
    else if hrpeq : r.val = p then u 0
    else (let tm := Classical.choose (huniq_V r.val (by omega) r.isLt).exists; A tm.1 + u tm.2)
  let y : Fin 14 → Pt := fun r =>
    if hr0 : r.val = 0 then 0
    else if hrp : r.val < p then
      (let tm := Classical.choose (huniq_H r.val (by omega) hrp).exists; -B tm.1 - u tm.2)
    else if hrpeq : r.val = p then 0
    else -B (Classical.choose (huniq_V r.val (by omega) r.isLt).exists).1
  have hx0 : x 0 = 0 := by simp [x]
  have hy0 : y 0 = 0 := by simp [y]
  have hxp : x (toF p) = u 0 := by
    have hv : (toF p).val = p := toF_val (by omega)
    dsimp only [x]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hv]
  have hyp : y (toF p) = 0 := by
    have hv : (toF p).val = p := toF_val (by omega)
    dsimp only [y]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hv]
  have hxy_H : ∀ t < R, t % 2 = 0 → ∀ m, c t < m → m ≤ c (t + 1) →
      x (toF (ci m)) = A t ∧ y (toF (ci m)) = -B t - u m := by
    intro t ht heven m hm1 hm2
    have hm12 : m ≤ 12 := le_trans hm2 (hc_le12 (t + 1) (by omega))
    have hci_lt : ci m < p := (hprop m hm12).1
    have hci_pos : 1 ≤ ci m := by have := (hrun_cj_const t ht heven m hm1.le hm2).2; omega
    have hval : (toF (ci m)).val = ci m := toF_val (by omega)
    have hspec := Classical.choose_spec (huniq_H (toF (ci m)).val (by omega) (by omega)).exists
    have huniq : Classical.choose (huniq_H (toF (ci m)).val (by omega) (by omega)).exists = (t, m) :=
      (huniq_H (toF (ci m)).val (by omega) (by omega)).unique hspec ⟨ht, heven, hm1, hm2, hval.symm⟩
    constructor
    · dsimp only [x]; rw [dif_neg (by omega), dif_pos (by omega), huniq]
    · dsimp only [y]; rw [dif_neg (by omega), dif_pos (by omega), huniq]
  have hxy_V : ∀ t < R, t % 2 = 1 → ∀ m, c t < m → m ≤ c (t + 1) →
      x (toF (cj m)) = A t + u m ∧ y (toF (cj m)) = -B t := by
    intro t ht hodd m hm1 hm2
    have hm12 : m ≤ 12 := le_trans hm2 (hc_le12 (t + 1) (by omega))
    have hcj14 : cj m < 14 := (hprop m hm12).2.2.1
    have hcj_gt : p < cj m := by
      have := (hrun_ci_const t ht hodd m hm1.le hm2).2
      have := (hprop (c t) (hc_le12 t (by omega))).2.1; omega
    have hval : (toF (cj m)).val = cj m := toF_val hcj14
    have hspec := Classical.choose_spec (huniq_V (toF (cj m)).val (by omega) (toF (cj m)).isLt).exists
    have huniq : Classical.choose (huniq_V (toF (cj m)).val (by omega) (toF (cj m)).isLt).exists = (t, m) :=
      (huniq_V (toF (cj m)).val (by omega) (toF (cj m)).isLt).unique hspec ⟨ht, hodd, hm1, hm2, hval.symm⟩
    constructor
    · dsimp only [x]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), huniq]
    · dsimp only [y]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), huniq]
  have hxy_H_start : ∀ t < R, t % 2 = 0 →
      x (toF (ci (c t))) = A t - u (c t) ∧ y (toF (ci (c t))) = -B t ∧
      x (toF (cj (c t))) = A t ∧ y (toF (cj (c t))) = -B t := by
    intro t ht heven
    by_cases ht0 : t = 0
    · subst ht0; rw [hc0, hci0, hcj0, toF_zero, hx0, hy0, hxp, hyp, hA0, hB0]
      exact ⟨by ext j; simp only [PiLp.zero_apply, PiLp.sub_apply]; ring,
             by ext j; simp only [PiLp.zero_apply, PiLp.neg_apply]; ring, rfl,
             by ext j; simp only [PiLp.zero_apply, PiLp.neg_apply]; ring⟩
    · have ht1 : t - 1 + 1 = t := by omega
      have ht2 : t - 2 + 1 = t - 1 := by omega
      have hci_eq : ci (c t) = ci (c (t - 1)) := (hrun_ci_const (t - 1) (by omega) (by omega) (c t)
        (by rw [← ht1]; exact (hc_inc (t - 1) (by omega)).le) (by rw [ht1])).1
      have hHprev := hxy_H (t - 2) (by omega) (by omega) (c (t - 1))
        (by rw [← ht2]; exact hc_inc (t - 2) (by omega)) (by rw [ht2])
      have hVprev := hxy_V (t - 1) (by omega) (by omega) (c t)
        (by rw [← ht1]; exact hc_inc (t - 1) (by omega)) (by rw [ht1])
      have hA1 : A (t - 1) = A (t - 2) := by
        have := hA_succ_odd (t - 2) (by omega); rwa [ht2] at this
      have hA2 : A t = A (t - 1) + u (c t) := by
        have := hA_succ_even (t - 1) (by omega); rwa [ht1] at this
      have hB1 : B (t - 1) = B (t - 2) + u (c (t - 1)) := by
        have := hB_succ_odd (t - 2) (by omega); rwa [ht2] at this
      have hB2 : B t = B (t - 1) := by
        have := hB_succ_even (t - 1) (by omega); rwa [ht1] at this
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hci_eq, hHprev.1, hA2, hA1]; ext j; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
      · rw [hci_eq, hHprev.2, hB2, hB1]; ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]; ring
      · rw [hVprev.1, hA2]
      · rw [hVprev.2, hB2]
  have hxy_V_start : ∀ t < R, t % 2 = 1 →
      x (toF (cj (c t))) = A t ∧ y (toF (cj (c t))) = -B t + u (c t) ∧
      x (toF (ci (c t))) = A t ∧ y (toF (ci (c t))) = -B t := by
    intro t ht hodd
    have ht1 : t - 1 + 1 = t := by omega
    have hHprev := hxy_H (t - 1) (by omega) (by omega) (c t)
      (by rw [← ht1]; exact hc_inc (t - 1) (by omega)) (by rw [ht1])
    have hA1 : A t = A (t - 1) := by
      have := hA_succ_odd (t - 1) (by omega); rwa [ht1] at this
    have hB1 : B t = B (t - 1) + u (c t) := by
      have := hB_succ_odd (t - 1) (by omega); rwa [ht1] at this
    have hcj_eq : cj (c t) = cj (c (t - 1)) := (hrun_cj_const (t - 1) (by omega) (by omega) (c t)
      (by rw [← ht1]; exact (hc_inc (t - 1) (by omega)).le) (by rw [ht1])).1
    have hprevS := hxy_H_start (t - 1) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcj_eq, hprevS.2.2.1, hA1]
    · rw [hcj_eq, hprevS.2.2.2, hB1]; ext j; simp only [PiLp.add_apply, PiLp.neg_apply]; ring
    · rw [hHprev.1, hA1]
    · rw [hHprev.2, hB1]; ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]; ring
  -- Every staircase edge is pure-x or pure-y!
  have hxy_edge : ∀ k ≤ 12,
      (x (toF (cj k)) - x (toF (ci k)) = u k ∧ y (toF (cj k)) - y (toF (ci k)) = 0) ∨
      (x (toF (cj k)) - x (toF (ci k)) = 0 ∧ y (toF (cj k)) - y (toF (ci k)) = u k) := by
    intro k hk12
    by_cases hk0 : k = 0
    · subst hk0; rw [hci0, hcj0, toF_zero, hx0, hy0, hxp, hyp]
      exact Or.inl ⟨by ext j; simp only [PiLp.sub_apply, PiLp.zero_apply]; ring,
                    by ext j; simp only [PiLp.sub_apply, PiLp.zero_apply]; ring⟩
    · have hex_t : ∃ t < R, c t < k ∧ k ≤ c (t + 1) := by
        have hind : ∀ T ≤ R, k ≤ c T → ∃ t < T, c t < k ∧ k ≤ c (t + 1) := by
          intro T; induction T with
          | zero => intro _ h; rw [hc0] at h; omega
          | succ d ih =>
            intro hd hle
            by_cases hcd : c d < k
            · exact ⟨d, Nat.lt_succ_self d, hcd, hle⟩
            · obtain ⟨t, ht, h1, h2⟩ := ih (by omega) (by omega); exact ⟨t, by omega, h1, h2⟩
        exact hind R le_rfl (by rw [hcR]; omega)
      obtain ⟨t, htR, hct1, hct2⟩ := hex_t
      rcases Nat.mod_two_eq_zero_or_one t with heven | hodd
      · have hH := hxy_H t htR heven k hct1 hct2
        have hcj_eq := (hrun_cj_const t htR heven k hct1.le hct2).1
        have hS := hxy_H_start t htR heven
        rw [hcj_eq, hS.2.2.1, hS.2.2.2, hH.1, hH.2]
        exact Or.inr ⟨by ext j; simp only [PiLp.sub_apply, PiLp.zero_apply]; ring,
                      by ext j; simp only [PiLp.sub_apply, PiLp.neg_apply]; ring⟩
      · have hV := hxy_V t htR hodd k hct1 hct2
        have hci_eq := (hrun_ci_const t htR hodd k hct1.le hct2).1
        have hS := hxy_V_start t htR hodd
        rw [hci_eq, hS.2.2.1, hS.2.2.2, hV.1, hV.2]
        exact Or.inl ⟨by ext j; simp only [PiLp.add_apply, PiLp.sub_apply]; ring,
                      by ext j; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply]; ring⟩
  -- Verify x r + y r = w r for all r : Fin 14
  have hxy_sum : ∀ r : Fin 14, x r + y r = w r := by
    have hstep_sum : ∀ k ≤ 12,
        x (toF (ci k)) + y (toF (ci k)) = w (toF (ci k)) ∧
        x (toF (cj k)) + y (toF (cj k)) = w (toF (cj k)) := by
      intro k; induction k with
      | zero =>
        intro _; rw [hci0, hcj0, toF_zero, hx0, hy0, hxp, hyp]
        have hu0 : u 0 = w (toF p) - w 0 := by simp [u, hci0, hcj0, toF_zero]
        rw [hu0, hw0]
        exact ⟨by ext j; simp only [PiLp.add_apply, PiLp.zero_apply]; ring,
               by ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply]; ring⟩
      | succ d ih =>
        intro hd12
        obtain ⟨hprev_i, hprev_j⟩ := ih (by omega)
        have hdiff : (x (toF (cj (d + 1))) + y (toF (cj (d + 1)))) -
            (x (toF (ci (d + 1))) + y (toF (ci (d + 1)))) =
            w (toF (cj (d + 1))) - w (toF (ci (d + 1))) := by
          rcases hxy_edge (d + 1) hd12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · ext j
            have e1 := congrArg (fun q : Pt => q j) h1
            have e2 := congrArg (fun q : Pt => q j) h2
            simp only [u, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at e1 e2 ⊢; linarith
          · ext j
            have e1 := congrArg (fun q : Pt => q j) h1
            have e2 := congrArg (fun q : Pt => q j) h2
            simp only [u, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at e1 e2 ⊢; linarith
        rcases hstep d (by omega) with ⟨_, hcj_eq⟩ | ⟨hci_eq, _⟩
        · rw [hcj_eq] at hdiff ⊢
          refine ⟨?_, hprev_j⟩
          ext j
          have ej := congrArg (fun q : Pt => q j) hprev_j
          have ed := congrArg (fun q : Pt => q j) hdiff
          simp only [PiLp.add_apply, PiLp.sub_apply] at ej ed ⊢; linarith
        · rw [hci_eq] at hdiff ⊢
          refine ⟨hprev_i, ?_⟩
          ext j
          have ei := congrArg (fun q : Pt => q j) hprev_i
          have ed := congrArg (fun q : Pt => q j) hdiff
          simp only [PiLp.add_apply, PiLp.sub_apply] at ei ed ⊢; linarith
    intro r
    by_cases hr0 : r.val = 0
    · have : r = 0 := Fin.ext hr0; rw [this, hx0, hy0, hw0]; ext j; simp
    · by_cases hrp : r.val < p
      · obtain ⟨⟨t, m⟩, htR, _, _, hct2, hcm⟩ := (huniq_H r.val (by omega) hrp).exists
        dsimp only at htR hct2 hcm
        have hm12 : m ≤ 12 := le_trans hct2 (hc_le12 (t + 1) (by omega))
        have hr_eq : r = toF (ci m) := by rw [← toF_fin r, hcm]
        rw [hr_eq]; exact (hstep_sum m hm12).1
      · by_cases hrpeq : r.val = p
        · have hr_eq : r = toF (cj 0) := by rw [← toF_fin r, hrpeq, hcj0]
          rw [hr_eq]; exact (hstep_sum 0 (by omega)).2
        · obtain ⟨⟨t, m⟩, htR, _, _, hct2, hcm⟩ := (huniq_V r.val (by omega) r.isLt).exists
          dsimp only at htR hct2 hcm
          have hm12 : m ≤ 12 := le_trans hct2 (hc_le12 (t + 1) (by omega))
          have hr_eq : r = toF (cj m) := by rw [← toF_fin r, hcm]
          rw [hr_eq]; exact (hstep_sum m hm12).2
  -- Step 8: Prove Sigma := 2 * (area x + area y - area w) > 0 via exact run-by-run telescoping!
  set Sigma : ℝ := 2 * (area x + area y - area w)
  have hSigma_pos : 0 < Sigma := by
    let E : Fin 14 → ℝ := fun r => -(crossPt (x r) (y (r + 1)) + crossPt (y r) (x (r + 1)))
    have hSigma_eq : Sigma = ∑ r : Fin 14, E r := by
      dsimp only [Sigma, E]; unfold area
      have h1 : 2 * ((∑ r : Fin 14, (x r 0 * x (r + 1) 1 - x (r + 1) 0 * x r 1)) / 2 +
                     (∑ r : Fin 14, (y r 0 * y (r + 1) 1 - y (r + 1) 0 * y r 1)) / 2 -
                     (∑ r : Fin 14, (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1)) / 2) =
          ∑ r : Fin 14, ((x r 0 * x (r + 1) 1 - x (r + 1) 0 * x r 1) +
                         (y r 0 * y (r + 1) 1 - y (r + 1) 0 * y r 1) -
                         (w r 0 * w (r + 1) 1 - w (r + 1) 0 * w r 1)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      rw [h1]; apply Finset.sum_congr rfl; intro r _
      rw [← hxy_sum r, ← hxy_sum (r + 1)]; simp only [crossPt, PiLp.add_apply]; ring
    let stepContrib : ℕ → ℝ := fun k =>
      if ci (k + 1) = ci k + 1 then
        E (toF (ci k)) + crossPt (y (toF (ci k)) - y (toF (ci (k + 1)))) (u 0)
      else
        E (toF (cj k))
    have hSigma_steps : Sigma = ∑ k ∈ Finset.range 12, stepContrib k := by
      rw [hSigma_eq]
      have h14 : ∑ r : Fin 14, E r = ∑ r ∈ Finset.range 14, E (toF r) := by
        rw [← Fin.sum_univ_eq_sum_range (fun r => E (toF r))]
        apply Finset.sum_congr rfl; intro r _; rw [toF_fin]
      rw [h14]
      have hE13 : E (toF 13) = 0 := by
        have h13_1 : toF 13 + 1 = 0 := by decide
        simp only [E, h13_1, hx0, hy0, crossPt_zero_right]; ring
      have hEp1 : E (toF (p - 1)) =
          ∑ i ∈ Finset.range (p - 1), crossPt (y (toF i) - y (toF (i + 1))) (u 0) := by
        have hp_succ : toF (p - 1) + 1 = toF p := by
          rw [toF_succ (by omega), Nat.sub_add_cancel (by omega)]
        have hEp : E (toF (p - 1)) = -crossPt (y (toF (p - 1))) (u 0) := by
          simp only [E, hp_succ, hxp, hyp, crossPt_zero_right]; ring
        rw [hEp]
        let f : ℕ → ℝ := fun i => -crossPt (y (toF i)) (u 0)
        have htel := Finset.sum_range_sub f (p - 1)
        have hf0 : f 0 = 0 := by simp [f, toF_zero, hy0, crossPt_zero_left]
        rw [hf0, sub_zero] at htel
        change f (p - 1) = _
        rw [← htel]; apply Finset.sum_congr rfl; intro i _
        simp only [f, crossPt_sub_left]; ring
      have hsplit14 : ∑ r ∈ Finset.range 14, E (toF r) =
          (∑ i ∈ Finset.range (p - 1), (E (toF i) + crossPt (y (toF i) - y (toF (i + 1))) (u 0))) +
          (∑ j ∈ Finset.Ico p 13, E (toF j)) := by
        have h13 : Finset.range 14 = insert 13 (Finset.range 13) := Finset.range_add_one
        rw [h13, Finset.sum_insert (by simp), hE13, zero_add]
        rw [← Finset.sum_range_add_sum_Ico (fun r => E (toF r)) (by omega : p ≤ 13)]
        have hp_split : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
          have h1 : ∀ n, 1 ≤ n → Finset.range n = insert (n - 1) (Finset.range (n - 1)) := fun n hn => by
            cases n with
            | zero => omega
            | succ k => exact Finset.range_add_one
          exact h1 p (by omega)
        rw [hp_split, Finset.sum_insert (by simp), hEp1]
        rw [add_comm (∑ i ∈ Finset.range (p - 1), crossPt (y (toF i) - y (toF (i + 1))) (u 0)),
          ← Finset.sum_add_distrib]
      rw [hsplit14]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range 12) (fun k => ci (k + 1) = ci k + 1)]
      congr 1
      · symm
        refine Finset.sum_nbij ci ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          have := (hprop (k + 1) (by omega)).1; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk1 hk2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hci_mono (k1 + 1) k2 (by omega) (by omega); omega
          · have := hci_mono (k2 + 1) k1 (by omega) (by omega); omega
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_range] at hi
          obtain ⟨⟨t, m⟩, htR, heven, hct1, hct2, hcm⟩ := (huniq_H (i + 1) (by omega) (by omega)).exists
          dsimp only at htR heven hct1 hct2 hcm
          have hm12 : m ≤ 12 := le_trans hct2 (hc_le12 (t + 1) (by omega))
          have hst := (hc_step t htR (m - 1) (by omega) (by omega)).1 heven
          have hcm' : ci (m - 1 + 1) = i + 1 := by rwa [show m - 1 + 1 = m by omega]
          exact ⟨m - 1, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [stepContrib, hk.2, ↓reduceIte]
      · symm
        refine Finset.sum_nbij cj ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
          have hst : cj (k + 1) = cj k + 1 := by
            rcases hstep k hk.1 with h1 | h2
            · exact absurd h1.1 hk.2
            · exact h2.2
          have h2 := (hprop k (by omega)).2.1
          have h3 := (hprop (k + 1) (by omega)).2.2.1; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk1 hk2
          have hst1 : cj (k1 + 1) = cj k1 + 1 := by
            rcases hstep k1 hk1.1 with h1 | h2
            · exact absurd h1.1 hk1.2
            · exact h2.2
          have hst2 : cj (k2 + 1) = cj k2 + 1 := by
            rcases hstep k2 hk2.1 with h1 | h2
            · exact absurd h1.1 hk2.2
            · exact h2.2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hcj_mono (k1 + 1) k2 (by omega) (by omega); omega
          · have := hcj_mono (k2 + 1) k1 (by omega) (by omega); omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Ico] at hj
          obtain ⟨⟨t, m⟩, htR, hodd, hct1, hct2, hcm⟩ := (huniq_V (j + 1) (by omega) (by omega)).exists
          dsimp only at htR hodd hct1 hct2 hcm
          have hm12 : m ≤ 12 := le_trans hct2 (hc_le12 (t + 1) (by omega))
          have hst := (hc_step t htR (m - 1) (by omega) (by omega)).2 hodd
          have hcm' : cj (m - 1 + 1) = j + 1 := by rwa [show m - 1 + 1 = m by omega]
          exact ⟨m - 1, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [stepContrib, hk.2, ↓reduceIte]
    let runSum : ℕ → ℝ := fun t => ∑ k ∈ Finset.Ico (c t) (c (t + 1)), stepContrib k
    have hSigma_runs : Sigma = ∑ t ∈ Finset.range R, runSum t := by
      rw [hSigma_steps]
      have hpart : ∀ T ≤ R, ∑ k ∈ Finset.range (c T), stepContrib k =
          ∑ t ∈ Finset.range T, runSum t := by
        intro T; induction T with
        | zero => intro _; simp [hc0]
        | succ d ih =>
          intro hd
          rw [Finset.sum_range_succ, ← ih (by omega)]
          exact (Finset.sum_range_add_sum_Ico stepContrib (hc_inc d (by omega)).le).symm
      rw [← hcR]; exact hpart R le_rfl
    have hrunSum_H : ∀ t < R, t % 2 = 0 →
        runSum t = crossPt (A t - u 0) (u (c (t + 1))) -
          crossPt (u (c t)) (u (c t + 1)) + crossPt (B t) (u (c t)) := by
      intro t ht heven
      dsimp only [runSum]
      have hinc := hc_inc t ht
      have hsplit : Finset.Ico (c t) (c (t + 1)) =
          insert (c t) (Finset.Ico (c t + 1) (c (t + 1))) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hct12 : c t < 12 := by have := hc_le12 (t + 1) (by omega); omega
      have hfirst : stepContrib (c t) =
          crossPt (A t - u 0 - u (c t)) (u (c t + 1)) + crossPt (B t) (u (c t)) := by
        have hst := (hc_step t ht (c t) le_rfl hinc).1 heven
        dsimp only [stepContrib]; rw [if_pos hst.1]; dsimp only [E]
        have hS := hxy_H_start t ht heven
        have hH1 := hxy_H t ht heven (c t + 1) (by omega) (by omega)
        have hsucc : toF (ci (c t)) + 1 = toF (ci (c t + 1)) := by
          rw [toF_succ (by have := (hprop (c t + 1) (by omega)).1; omega), ← hst.1]
        rw [hsucc, hS.1, hS.2.1, hH1.1, hH1.2]
        simp only [crossPt, PiLp.sub_apply, PiLp.neg_apply]; ring
      have hrest : ∑ k ∈ Finset.Ico (c t + 1) (c (t + 1)), stepContrib k =
          crossPt (A t - u 0) (u (c (t + 1)) - u (c t + 1)) := by
        have hterm : ∀ k ∈ Finset.Ico (c t + 1) (c (t + 1)),
            stepContrib k = crossPt (A t - u 0) (u (k + 1)) - crossPt (A t - u 0) (u k) := by
          intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          have hk12 : k < 12 := by have := hc_le12 (t + 1) (by omega); omega
          have hst := (hc_step t ht k (by omega) hk2).1 heven
          dsimp only [stepContrib]; rw [if_pos hst.1]; dsimp only [E]
          have hHk := hxy_H t ht heven k (by omega) (by omega)
          have hHk1 := hxy_H t ht heven (k + 1) (by omega) (by omega)
          have hsucc : toF (ci k) + 1 = toF (ci (k + 1)) := by
            rw [toF_succ (by have := (hprop (k + 1) (by omega)).1; omega), ← hst.1]
          rw [hsucc, hHk.1, hHk.2, hHk1.1, hHk1.2]
          simp only [crossPt, PiLp.sub_apply, PiLp.neg_apply]; ring
        rw [Finset.sum_congr rfl hterm]
        have htel : ∀ a b : ℕ, a ≤ b → ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
          intro a b hab f
          have h1 := Finset.sum_range_add_sum_Ico (fun k => f (k + 1) - f k) hab
          rw [Finset.sum_range_sub f a, Finset.sum_range_sub f b] at h1; linarith
        rw [htel (c t + 1) (c (t + 1)) (by omega) (fun k => crossPt (A t - u 0) (u k))]
        exact (crossPt_sub_right _ _ _).symm
      rw [hfirst, hrest]; simp only [crossPt, PiLp.sub_apply]; ring
    have hrunSum_V : ∀ t < R, t % 2 = 1 →
        runSum t = crossPt (B t) (u (c (t + 1))) -
          crossPt (u (c t)) (u (c t + 1)) + crossPt (A t) (u (c t)) := by
      intro t ht hodd
      dsimp only [runSum]
      have hinc := hc_inc t ht
      have hsplit : Finset.Ico (c t) (c (t + 1)) =
          insert (c t) (Finset.Ico (c t + 1) (c (t + 1))) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hct12 : c t < 12 := by have := hc_le12 (t + 1) (by omega); omega
      have hfirst : stepContrib (c t) =
          crossPt (B t - u (c t)) (u (c t + 1)) + crossPt (A t) (u (c t)) := by
        have hst := (hc_step t ht (c t) le_rfl hinc).2 hodd
        simp only [stepContrib, show ci (c t + 1) ≠ ci (c t) + 1 by omega, ↓reduceIte, E]
        have hS := hxy_V_start t ht hodd
        have hV1 := hxy_V t ht hodd (c t + 1) (by omega) (by omega)
        have hsucc : toF (cj (c t)) + 1 = toF (cj (c t + 1)) := by
          rw [toF_succ (by have := (hprop (c t + 1) (by omega)).2.2.1; omega), ← hst.2]
        rw [hsucc, hS.1, hS.2.1, hV1.1, hV1.2]
        simp only [crossPt, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]; ring
      have hrest : ∑ k ∈ Finset.Ico (c t + 1) (c (t + 1)), stepContrib k =
          crossPt (B t) (u (c (t + 1)) - u (c t + 1)) := by
        have hterm : ∀ k ∈ Finset.Ico (c t + 1) (c (t + 1)),
            stepContrib k = crossPt (B t) (u (k + 1)) - crossPt (B t) (u k) := by
          intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          have hk12 : k < 12 := by have := hc_le12 (t + 1) (by omega); omega
          have hst := (hc_step t ht k (by omega) hk2).2 hodd
          simp only [stepContrib, show ci (k + 1) ≠ ci k + 1 by omega, ↓reduceIte, E]
          have hVk := hxy_V t ht hodd k (by omega) (by omega)
          have hVk1 := hxy_V t ht hodd (k + 1) (by omega) (by omega)
          have hsucc : toF (cj k) + 1 = toF (cj (k + 1)) := by
            rw [toF_succ (by have := (hprop (k + 1) (by omega)).2.2.1; omega), ← hst.2]
          rw [hsucc, hVk.1, hVk.2, hVk1.1, hVk1.2]
          simp only [crossPt, PiLp.add_apply, PiLp.neg_apply]; ring
        rw [Finset.sum_congr rfl hterm]
        have htel : ∀ a b : ℕ, a ≤ b → ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
          intro a b hab f
          have h1 := Finset.sum_range_add_sum_Ico (fun k => f (k + 1) - f k) hab
          rw [Finset.sum_range_sub f a, Finset.sum_range_sub f b] at h1; linarith
        rw [htel (c t + 1) (c (t + 1)) (by omega) (fun k => crossPt (B t) (u k))]
        exact (crossPt_sub_right _ _ _).symm
      rw [hfirst, hrest]; simp only [crossPt, PiLp.sub_apply]; ring
    have h01 : runSum 0 + runSum 1 =
        (crossPt (u (c 0)) (u (c 1)) - crossPt (u (c 0)) (u (c 0 + 1))) +
        (crossPt (u (c 1)) (u (c 2)) - crossPt (u (c 1)) (u (c 1 + 1))) := by
      rw [hrunSum_H 0 (by omega) rfl, hrunSum_V 1 (by omega) rfl]
      have hA1 : A 1 = u (c 0) := by rw [hA_succ_odd 0 rfl, hA0, hc0]
      have hB1 : B 1 = u (c 1) := by rw [hB_succ_odd 0 rfl, hB0, zero_add]
      rw [hA0, hB0, hA1, hB1, sub_self, crossPt_zero_left, crossPt_zero_left, hc0]; ring
    have hrun_gt0 : ∀ t, 2 ≤ t → t < R → 0 < runSum t := by
      intro t ht2 htR
      rcases Nat.mod_two_eq_zero_or_one t with heven | hodd
      · rw [hrunSum_H t htR heven]
        have hA_ge : crossPt (u (c t)) (u (c (t + 1))) ≤ crossPt (A t - u 0) (u (c (t + 1))) := by
          rw [crossPt_sub_left (A t) (u 0), crossPt_sum_left]
          have h0mem : 0 ∈ (Finset.range (t + 1)).filter (fun a => a % 2 = 0) := by simp
          have htmem : t ∈ (Finset.range (t + 1)).filter (fun a => a % 2 = 0) := by simp [heven]
          rw [← Finset.add_sum_erase _ _ h0mem, hc0]
          have htmem' : t ∈ ((Finset.range (t + 1)).filter (fun a => a % 2 = 0)).erase 0 :=
            Finset.mem_erase.mpr ⟨by omega, htmem⟩
          rw [← Finset.add_sum_erase _ _ htmem']
          have hrest_nn : 0 ≤ ∑ a ∈ (((Finset.range (t + 1)).filter (fun a => a % 2 = 0)).erase 0).erase t,
              crossPt (u (c a)) (u (c (t + 1))) := by
            apply Finset.sum_nonneg; intro a ha
            have ha_le : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))).1)
            exact (hu_cross_pos (c a) (c (t + 1)) (hc_lt a (t + 1) (by omega) (by omega))
              (hc_le12 (t + 1) (by omega))).le
          linarith
        have hB_pos : 0 < crossPt (B t) (u (c t)) := by
          rw [crossPt_sum_left]
          have hm1 : t - 1 ∈ (Finset.range (t + 1)).filter (fun b => b % 2 = 1) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [← Finset.add_sum_erase _ _ hm1]
          have h1 : 0 < crossPt (u (c (t - 1))) (u (c t)) :=
            hu_cross_pos (c (t - 1)) (c t) (hc_lt (t - 1) t (by omega) (by omega)) (hc_le12 t (by omega))
          have h2 : 0 ≤ ∑ b ∈ ((Finset.range (t + 1)).filter (fun b => b % 2 = 1)).erase (t - 1),
              crossPt (u (c b)) (u (c t)) := by
            apply Finset.sum_nonneg; intro b hb
            have hbf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)
            have hb_lt : b < t := by have := Finset.mem_range.mp hbf.1; have := hbf.2; omega
            exact (hu_cross_pos (c b) (c t) (hc_lt b t hb_lt (by omega)) (hc_le12 t (by omega))).le
          linarith
        linarith [hrun_cross_ge t htR]
      · rw [hrunSum_V t htR hodd]
        have hB_ge : crossPt (u (c t)) (u (c (t + 1))) ≤ crossPt (B t) (u (c (t + 1))) := by
          rw [crossPt_sum_left]
          have htmem : t ∈ (Finset.range (t + 1)).filter (fun b => b % 2 = 1) := by simp [hodd]
          rw [← Finset.add_sum_erase _ _ htmem]
          have hrest_nn : 0 ≤ ∑ b ∈ ((Finset.range (t + 1)).filter (fun b => b % 2 = 1)).erase t,
              crossPt (u (c b)) (u (c (t + 1))) := by
            apply Finset.sum_nonneg; intro b hb
            have hb_le : b ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1)
            exact (hu_cross_pos (c b) (c (t + 1)) (hc_lt b (t + 1) (by omega) (by omega))
              (hc_le12 (t + 1) (by omega))).le
          linarith
        have hA_pos : 0 < crossPt (A t) (u (c t)) := by
          rw [crossPt_sum_left]
          have hm1 : t - 1 ∈ (Finset.range (t + 1)).filter (fun a => a % 2 = 0) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [← Finset.add_sum_erase _ _ hm1]
          have h1 : 0 < crossPt (u (c (t - 1))) (u (c t)) :=
            hu_cross_pos (c (t - 1)) (c t) (hc_lt (t - 1) t (by omega) (by omega)) (hc_le12 t (by omega))
          have h2 : 0 ≤ ∑ a ∈ ((Finset.range (t + 1)).filter (fun a => a % 2 = 0)).erase (t - 1),
              crossPt (u (c a)) (u (c t)) := by
            apply Finset.sum_nonneg; intro a ha
            have haf := Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)
            have ha_lt : a < t := by have := Finset.mem_range.mp haf.1; have := haf.2; omega
            exact (hu_cross_pos (c a) (c t) (hc_lt a t ha_lt (by omega)) (hc_le12 t (by omega))).le
          linarith
        linarith [hrun_cross_ge t htR]
    rw [hSigma_runs]
    have hsplit2 : ∑ t ∈ Finset.range R, runSum t =
        (runSum 0 + runSum 1) + ∑ t ∈ Finset.Ico 2 R, runSum t := by
      rw [← Finset.sum_range_add_sum_Ico runSum hR2, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hsplit2]
    have h01_nn : 0 ≤ runSum 0 + runSum 1 := by
      rw [h01]; linarith [hrun_cross_ge 0 (by omega), hrun_cross_ge 1 (by omega)]
    by_cases hR_eq : R = 2
    · subst hR_eq
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [h01]
      by_cases hc1 : c 0 + 2 ≤ c 1
      · linarith [hrun_cross_pos 0 (by omega) hc1, hrun_cross_ge 1 (by omega)]
      · have hc2 : c 1 + 2 ≤ c 2 := by omega
        linarith [hrun_cross_ge 0 (by omega), hrun_cross_pos 1 (by omega) hc2]
    · have h2_mem : 2 ∈ Finset.Ico 2 R := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ h2_mem]
      have h2_pos := hrun_gt0 2 le_rfl (by omega)
      have hrest_nn : 0 ≤ ∑ t ∈ (Finset.Ico 2 R).erase 2, runSum t := by
        apply Finset.sum_nonneg; intro t ht
        have := Finset.mem_Ico.mp (Finset.mem_of_mem_erase ht)
        exact (hrun_gt0 t this.1 this.2).le
      linarith
  refine ⟨x, y, hxy_sum, ?_, hSigma_pos⟩
  intro a b hab
  obtain ⟨k, hk12, hdir⟩ := hall_edges a b hab
  rcases hxy_edge k hk12 with ⟨_, hy_eq⟩ | ⟨hx_eq, _⟩
  · right
    have hy_same : y (toF (cj k)) = y (toF (ci k)) := sub_eq_zero.mp hy_eq
    rcases hdir with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [← toF_fin a, ← toF_fin b, ha, hb, hy_same]
    · rw [← toF_fin a, ← toF_fin b, ha, hb, hy_same]
  · left
    have hx_same : x (toF (cj k)) = x (toF (ci k)) := sub_eq_zero.mp hx_eq
    rcases hdir with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [← toF_fin a, ← toF_fin b, ha, hb, hx_same]
    · rw [← toF_fin a, ← toF_fin b, ha, hb, hx_same]

/-- Core H-first staircase elimination: rotates the `x`-component of `w = x + y` by `±θ`,
preserving all unit-distance edges identically while strictly increasing average area. -/
lemma staircase_elim_H_first {w : Fin 14 → Pt} (hw : Admissible w) (hw0 : w 0 = 0)
    (hmax : ∀ w', Admissible w' → area w' ≤ area w)
    (hconn : (diameterGraph w).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj w x y)
    {p : ℕ} (hp2 : 2 ≤ p) (hp12 : p ≤ 12)
    (hbip : ∀ a b : Fin 14, isAdj w a b →
      (a.val < p ∧ p ≤ b.val) ∨ (b.val < p ∧ p ≤ a.val))
    (hmon : ∀ i1 i2 j1 j2 : Fin 14, i1.val < p → i2.val < p → p ≤ j1.val → p ≤ j2.val →
      isAdj w i1 j1 → isAdj w i2 j2 → i1.val < i2.val → j1.val ≤ j2.val)
    (hH0 : isAdj w (toF 1) (toF p)) : False := by
  obtain ⟨x, y, hxy_sum, hedge_pure, hSigma_pos⟩ :=
    staircase_decomp_sigma_pos hw hw0 hconn hdeg hp2 hp12 hbip hmon hH0
  let w_rot : ℝ → Fin 14 → Pt := fun θ r => rotPt (Real.cos θ) (-Real.sin θ) (x r) + y r
  have hw_rot_zero : w_rot 0 = w := by
    ext r c; simp only [w_rot, Real.cos_zero, Real.sin_zero, neg_zero]
    rw [← hxy_sum r]; fin_cases c <;> simp [rotPt]
  have hw_rot_cont : ∀ r : Fin 14, Continuous (fun θ : ℝ => w_rot θ r) := fun r => by
    have h0 : Continuous (fun θ : ℝ => (rotPt (Real.cos θ) (-Real.sin θ) (x r)) 0) := by
      simp only [rotPt, mkPt_zero]; fun_prop
    have h1 : Continuous (fun θ : ℝ => (rotPt (Real.cos θ) (-Real.sin θ) (x r)) 1) := by
      simp only [rotPt, mkPt_one]; fun_prop
    have hrot : Continuous (fun θ : ℝ => rotPt (Real.cos θ) (-Real.sin θ) (x r)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun j => by fin_cases j; exact h0; exact h1)
    exact hrot.add continuous_const
  have hedge_dist1 : ∀ θ : ℝ, ∀ a b : Fin 14, isAdj w a b → dist (w_rot θ a) (w_rot θ b) = 1 := by
    intro θ a b hab
    have hcs : Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1 := by
      rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ
    rcases hedge_pure a b hab with hx_same | hy_same
    · dsimp only [w_rot]; rw [hx_same, dist_add_left]
      have hwb : w b = x a + y b := by rw [← hxy_sum b, hx_same]
      have hwa : w a = x a + y a := (hxy_sum a).symm
      have hd := hab.2; rw [hwa, hwb, dist_add_left] at hd; exact hd
    · dsimp only [w_rot]; rw [hy_same, dist_add_right, dist_rotPt hcs]
      have hwb : w b = x b + y a := by rw [← hxy_sum b, hy_same]
      have hwa : w a = x a + y a := (hxy_sum a).symm
      have hd := hab.2; rw [hwa, hwb, dist_add_right] at hd; exact hd
  have hcont_o : ∀ a b : Fin 14, Continuous (fun θ : ℝ => orient (w_rot θ a) (w_rot θ (a + 1)) (w_rot θ b)) := by
    intro a b
    have hc : ∀ (r : Fin 14) (c : Fin 2), Continuous (fun θ : ℝ => (w_rot θ r) c) :=
      fun r c => (EuclideanSpace.proj c).continuous.comp (hw_rot_cont r)
    unfold orient
    exact (((hc (a + 1) 0).sub (hc a 0)).mul ((hc b 1).sub (hc a 1))).sub
      (((hc (a + 1) 1).sub (hc a 1)).mul ((hc b 0).sub (hc a 0)))
  have ho_ev : ∀ᶠ θ in nhds (0 : ℝ), ∀ a b : Fin 14, b ≠ a → b ≠ a + 1 →
      0 < orient (w_rot θ a) (w_rot θ (a + 1)) (w_rot θ b) := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    rw [Filter.eventually_all]; intro h1; rw [Filter.eventually_all]; intro h2
    exact (hcont_o a b).continuousAt.eventually
      (by dsimp only; rw [hw_rot_zero]; exact lt_mem_nhds (hw.1 a b h1 h2))
  have hd_ev : ∀ᶠ θ in nhds (0 : ℝ), ∀ a b : Fin 14, ¬ isAdj w a b → a ≠ b →
      dist (w_rot θ a) (w_rot θ b) < 1 := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    rw [Filter.eventually_all]; intro hna; rw [Filter.eventually_all]; intro hne
    have hlt : dist (w a) (w b) < 1 := lt_of_le_of_ne (hw.2.1 a b) (fun heq => hna ⟨hne, heq⟩)
    exact ((hw_rot_cont a).dist (hw_rot_cont b)).continuousAt.eventually
      (by dsimp only; rw [hw_rot_zero]; exact gt_mem_nhds hlt)
  have hgood_ev : ∀ᶠ θ in nhds (0 : ℝ), Admissible (w_rot θ) := by
    filter_upwards [ho_ev, hd_ev] with θ hθo hθd
    refine ⟨hθo, ?_, ⟨toF 1, toF p, hedge_dist1 θ (toF 1) (toF p) hH0⟩⟩
    intro a b
    by_cases hab_eq : a = b
    · subst hab_eq; simp
    · by_cases hadj : isAdj w a b
      · rw [hedge_dist1 θ a b hadj]
      · exact (hθd a b hadj hab_eq).le
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hgood_ev
  set θ := min (δ / 2) 1
  have hθ_pos : 0 < θ := lt_min (by linarith) (by norm_num)
  have hθ_lt_δ : θ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hadm_pos : Admissible (w_rot θ) :=
    hδ_sub (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; exact hθ_lt_δ)
  have hadm_neg : Admissible (w_rot (-θ)) :=
    hδ_sub (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hθ_pos]; exact hθ_lt_δ)
  have hcos_lt1 : Real.cos θ < 1 := by
    have hlt_pi : θ < Real.pi := by linarith [min_le_right (δ / 2) 1, Real.pi_gt_three]
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hlt_pi.le⟩ hθ_pos
    simpa [Real.cos_zero] using this
  have hdecomp := area_rot_decomp x y θ
  dsimp only at hdecomp
  have hxw : (fun r => x r + y r) = w := funext hxy_sum
  rw [hxw] at hdecomp
  have hsum_gt : 2 * area w < area (w_rot θ) + area (w_rot (-θ)) := by
    rw [hdecomp]
    have hprod : 0 < 2 * (area x + area y - area w) * (1 - Real.cos θ) :=
      mul_pos hSigma_pos (by linarith)
    linarith
  linarith [hmax (w_rot θ) hadm_pos, hmax (w_rot (-θ)) hadm_neg]

/-- General staircase elimination (handles both H-first and V-first via cyclic shift `shift + toF p`). -/
lemma staircase_elim {v : Fin 14 → Pt} (hv : Admissible v)
    (hmax : ∀ w, Admissible w → area w ≤ area v)
    (hconn : (diameterGraph v).Connected)
    (hdeg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y)
    {shift : Fin 14} {p : ℕ} (hp2 : 2 ≤ p) (hp12 : p ≤ 12)
    (hbip : ∀ a b : Fin 14, isAdj v (shift + a) (shift + b) →
      (a.val < p ∧ p ≤ b.val) ∨ (b.val < p ∧ p ≤ a.val))
    (hmon : ∀ i1 i2 j1 j2 : Fin 14, i1.val < p → i2.val < p → p ≤ j1.val → p ≤ j2.val →
      isAdj v (shift + i1) (shift + j1) → isAdj v (shift + i2) (shift + j2) →
      i1.val < i2.val → j1.val ≤ j2.val) : False := by
  have hshift_props : ∀ (sh : Fin 14),
      let w : Fin 14 → Pt := fun a => v (sh + a) - v sh
      Admissible w ∧ w 0 = 0 ∧ (∀ w', Admissible w' → area w' ≤ area w) ∧
      (diameterGraph w).Connected ∧ (∀ x, ∃ y, isAdj w x y) ∧
      (∀ a b, isAdj w a b ↔ isAdj v (sh + a) (sh + b)) := by
    intro sh
    dsimp only
    let w : Fin 14 → Pt := fun a => v (sh + a) - v sh
    have hdist : ∀ a b, dist (w a) (w b) = dist (v (sh + a)) (v (sh + b)) := fun a b => dist_sub_right _ _ _
    have hadj_iff : ∀ a b, isAdj w a b ↔ isAdj v (sh + a) (sh + b) := by
      intro a b; simp only [isAdj, hdist]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (add_left_cancel h), h2⟩,
             fun ⟨h1, h2⟩ => ⟨fun h => h1 (by rw [h]), h2⟩⟩
    have hconv_w : IsConvexPolygon w := by
      intro a b h1 h2
      have ho : orient (w a) (w (a + 1)) (w b) = orient (v (sh + a)) (v (sh + a + 1)) (v (sh + b)) := by
        have htr := orient_translate (v (sh + a)) (v (sh + (a + 1))) (v (sh + b)) (-v sh)
        have ha1 : sh + (a + 1) = sh + a + 1 := by abel
        simpa [w, sub_eq_add_neg, ha1] using htr
      rw [ho]
      exact hv.1 (sh + a) (sh + b) (fun h => h1 (add_left_cancel h))
        (fun h => h2 (add_left_cancel (by rw [show sh + (a + 1) = sh + a + 1 by abel]; exact h)))
    have hdiam_w : HasUnitDiameter w := by
      refine ⟨fun a b => by rw [hdist]; exact hv.2.1 _ _, ?_⟩
      obtain ⟨x, y, hxy⟩ := hv.2.2
      exact ⟨x - sh, y - sh, by rw [hdist, add_sub_cancel, add_sub_cancel]; exact hxy⟩
    have harea_w : area w = area v := area_shift_trans v sh (v sh)
    have hconn_w : (diameterGraph w).Connected := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨walk⟩ := hconn (sh + a) (sh + b)
      have hmap : ∀ x y : Fin 14, (diameterGraph v).Reachable x y →
          (diameterGraph w).Reachable (x - sh) (y - sh) := by
        intro x y ⟨wk⟩
        induction wk with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u1 u2 u3 h12 _ ih =>
          have h12' : (diameterGraph w).Adj (u1 - sh) (u2 - sh) := by
            rw [diameterGraph_adj_iff, hadj_iff, add_sub_cancel, add_sub_cancel]
            exact (diameterGraph_adj_iff v u1 u2).mp h12
          exact h12'.reachable.trans ih
      simpa using hmap (sh + a) (sh + b) ⟨walk⟩
    have hdeg_w : ∀ x, ∃ y, isAdj w x y := by
      intro x; obtain ⟨y, hy⟩ := hdeg (sh + x)
      exact ⟨y - sh, (hadj_iff x (y - sh)).mpr (by simpa using hy)⟩
    exact ⟨⟨hconv_w, hdiam_w⟩, by simp, fun w' hw' => by rw [harea_w]; exact hmax w' hw',
      hconn_w, hdeg_w, hadj_iff⟩
  by_cases hH0 : isAdj v (shift + toF 1) (shift + toF p)
  · obtain ⟨hw, hw0, hmaxw, hconnw, hdegw, hadjw⟩ := hshift_props shift
    exact staircase_elim_H_first hw hw0 hmaxw hconnw hdegw hp2 hp12
      (fun a b h => hbip a b ((hadjw a b).mp h))
      (fun i1 i2 j1 j2 hi1 hi2 hj1 hj2 h1 h2 =>
        hmon i1 i2 j1 j2 hi1 hi2 hj1 hj2 ((hadjw _ _).mp h1) ((hadjw _ _).mp h2))
      ((hadjw _ _).mpr hH0)
  · set sh' : Fin 14 := shift + toF p
    set p' : ℕ := 14 - p
    have hconv_idx : ∀ a : Fin 14, sh' + a = shift + toF (p + a.val) := by
      intro a; dsimp only [sh']; rw [add_assoc]; congr 1
      ext; change (p % 14 + a.val) % 14 = (p + a.val) % 14
      rw [Nat.mod_eq_of_lt (show p < 14 by omega)]
    have hbip' : ∀ a b : Fin 14, isAdj v (sh' + a) (sh' + b) →
        (a.val < p' ∧ p' ≤ b.val) ∨ (b.val < p' ∧ p' ≤ a.val) := by
      intro a b hab
      rw [hconv_idx a, hconv_idx b] at hab
      rcases hbip _ _ hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · change (p + a.val) % 14 < p at ha; change p ≤ (p + b.val) % 14 at hb
        have := a.isLt; have := b.isLt; exact Or.inr ⟨by omega, by omega⟩
      · change (p + b.val) % 14 < p at hb; change p ≤ (p + a.val) % 14 at ha
        have := a.isLt; have := b.isLt; exact Or.inl ⟨by omega, by omega⟩
    have hmon' : ∀ i1 i2 j1 j2 : Fin 14, i1.val < p' → i2.val < p' → p' ≤ j1.val → p' ≤ j2.val →
        isAdj v (sh' + i1) (sh' + j1) → isAdj v (sh' + i2) (sh' + j2) →
        i1.val < i2.val → j1.val ≤ j2.val := by
      intro i1 i2 j1 j2 hi1 hi2 hj1 hj2 h1 h2 hlt
      rw [hconv_idx i1, hconv_idx j1] at h1
      rw [hconv_idx i2, hconv_idx j2] at h2
      by_contra hgt; push Not at hgt
      have hj2lt := j2.isLt; have hj1lt := j1.isLt
      have := hmon (toF (p + j2.val)) (toF (p + j1.val)) (toF (p + i2.val)) (toF (p + i1.val))
        (show (p + j2.val) % 14 < p by omega) (show (p + j1.val) % 14 < p by omega)
        (show p ≤ (p + i2.val) % 14 by omega) (show p ≤ (p + i1.val) % 14 by omega)
        (isAdj_symm h2) (isAdj_symm h1) (show (p + j2.val) % 14 < (p + j1.val) % 14 by omega)
      change (p + i2.val) % 14 ≤ (p + i1.val) % 14 at this; omega
    have h0p1 : isAdj v (shift + toF 0) (shift + toF (p + 1)) := by
      let inL : Fin 14 → Prop := fun x => x = shift + toF 0 ∨ x = shift + toF p
      have h0L : inL (shift + toF 0) := Or.inl rfl
      have h1R : ¬ inL (shift + toF 1) := by
        rintro (h | h)
        · have h1 := congrArg Fin.val (add_left_cancel h)
          rw [toF_val (by omega), toF_val (by omega)] at h1; omega
        · have h1 := congrArg Fin.val (add_left_cancel h)
          rw [toF_val (by omega), toF_val (by omega)] at h1; omega
      obtain ⟨walk⟩ := hconn (shift + toF 0) (shift + toF 1)
      have hwalk_cross : ∀ (s t : Fin 14), (diameterGraph v).Walk s t → inL s → ¬ inL t →
          ∃ u1 u2 : Fin 14, isAdj v u1 u2 ∧ inL u1 ∧ ¬ inL u2 := by
        intro s t wk
        induction wk with
        | nil => exact fun hs ht => absurd hs ht
        | @cons a b c hab _ ih =>
          intro ha hc
          by_cases hb : inL b
          · exact ih hb hc
          · exact ⟨a, b, (diameterGraph_adj_iff v a b).mp hab, ha, hb⟩
      obtain ⟨u1, u2, hu12, hu1L, hu2R⟩ := hwalk_cross _ _ walk h0L h1R
      set b := u2 - shift
      have hu2_eq : u2 = shift + b := by simp [b]
      rcases hu1L with rfl | rfl
      · rw [hu2_eq] at hu12
        have hb_ge : p ≤ b.val := by
          rcases hbip (toF 0) b hu12 with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · rw [toF_val (by omega)] at h; omega
        have hb_gt : p < b.val := by
          by_contra hle
          have hbp : b = toF p := by rw [← toF_fin b]; congr 1; omega
          exact hu2R (Or.inr (by rw [hu2_eq, hbp]))
        by_cases hb1 : b.val = p + 1
        · have : b = toF (p + 1) := by rw [← toF_fin b, hb1]
          rwa [← this]
        · obtain ⟨a', ha'⟩ := hdeg (shift + toF (p + 1))
          set a := a' - shift
          have ha_adj : isAdj v (shift + toF (p + 1)) (shift + a) := by simpa [a] using ha'
          have ha_lt : a.val < p := by
            rcases hbip (toF (p + 1)) a ha_adj with ⟨h, _⟩ | ⟨h, _⟩
            · rw [toF_val (by omega)] at h; omega
            · exact h
          have ha_eq : a.val = 0 := by
            by_contra hne
            have := hmon (toF 0) a b (toF (p + 1)) (by rw [toF_val (by omega)]; omega) ha_lt hb_ge
              (by rw [toF_val (by omega)]; omega) hu12 (isAdj_symm ha_adj)
              (by rw [toF_val (by omega)]; omega)
            rw [toF_val (by omega)] at this; omega
          have : a = toF 0 := by rw [← toF_fin a, ha_eq]
          exact isAdj_symm (this ▸ ha_adj)
      · rw [hu2_eq] at hu12
        have hb_lt : b.val < p := by
          rcases hbip (toF p) b hu12 with ⟨h, _⟩ | ⟨h, _⟩
          · rw [toF_val (by omega)] at h; omega
          · exact h
        have hb_pos : 1 ≤ b.val := by
          by_contra h0
          have hb0 : b = toF 0 := by rw [← toF_fin b]; congr 1; omega
          exact hu2R (Or.inl (by rw [hu2_eq, hb0]))
        exfalso; apply hH0
        by_cases hb1 : b.val = 1
        · have : b = toF 1 := by rw [← toF_fin b, hb1]
          exact isAdj_symm (this ▸ hu12)
        · obtain ⟨c', hc'⟩ := hdeg (shift + toF 1)
          set c := c' - shift
          have hc_adj : isAdj v (shift + toF 1) (shift + c) := by simpa [c] using hc'
          have hc_ge : p ≤ c.val := by
            rcases hbip (toF 1) c hc_adj with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · rw [toF_val (by omega)] at h; omega
          have hc_eq : c.val = p := by
            by_contra hne
            have := hmon (toF 1) b c (toF p) (by rw [toF_val (by omega)]; omega) hb_lt hc_ge
              (by rw [toF_val (by omega)]) hc_adj (isAdj_symm hu12) (by rw [toF_val (by omega)]; omega)
            rw [toF_val (by omega)] at this; omega
          have hc_fin : c = toF p := by rw [← toF_fin c, hc_eq]
          dsimp only [sh']; rwa [← hc_fin]
    have hH0' : isAdj v (sh' + toF 1) (sh' + toF p') := by
      rw [hconv_idx (toF 1), hconv_idx (toF p')]
      have h1 : toF (p + (toF 1).val) = toF (p + 1) := by rw [toF_val (by omega)]
      have h2 : toF (p + (toF p').val) = toF 0 := by
        rw [toF_val (by omega)]; ext; change (p + (14 - p)) % 14 = 0 % 14
        rw [Nat.add_sub_of_le (by omega)]
      rw [h1, h2]; exact isAdj_symm h0p1
    obtain ⟨hw, hw0, hmaxw, hconnw, hdegw, hadjw⟩ := hshift_props sh'
    exact staircase_elim_H_first hw hw0 hmaxw hconnw hdegw (by omega) (by omega)
      (fun a b h => hbip' a b ((hadjw a b).mp h))
      (fun i1 i2 j1 j2 hi1 hi2 hj1 hj2 h1 h2 =>
        hmon' i1 i2 j1 j2 hi1 hi2 hj1 hj2 ((hadjw _ _).mp h1) ((hadjw _ _).mp h2))
      ((hadjw _ _).mpr hH0')

end Helpers

/-- Foster-Szabo (2007) theorem for `n = 14`: the unique diameter graph of a maximum-area
unit-diameter convex 14-gon is the 13-cycle with one pendant edge (`cyclePlusPendant`). -/
theorem main_proof : ∃ v : Fin 14 → Pt, Admissible v ∧ (∀ w, Admissible w → area w ≤ area v) ∧
    Nonempty (diameterGraph v ≃g cyclePlusPendant) := by
  obtain ⟨v, hv_ca, hv_max, hv_emax⟩ := exists_closed_maximizer
  have hv_conv : IsConvexPolygon v := closed_maximizer_isConvex hv_ca hv_max
  have hv_adm : Admissible v := ⟨hv_conv, hv_ca.2⟩
  have hv_max_adm : ∀ w, Admissible w → area w ≤ area v :=
    fun w hw => hv_max w (admissible_to_closed hw)
  have hv_conn : (diameterGraph v).Connected := graph_connected hv_conv hv_ca.2 hv_max hv_emax
  have hv_deg : ∀ x : Fin 14, ∃ y : Fin 14, isAdj v x y := by
    intro x
    obtain ⟨y, hne, hd⟩ := deg_ge_one hv_conv hv_ca.2 hv_max x
    exact ⟨y, hne.symm, hd⟩
  have hv_nostar : ¬ ∃ u : Fin 14, ∀ a b : Fin 14, isAdj v a b → a = u ∨ b = u := by
    rintro ⟨u, hu⟩
    exact star_elim hv_conv hv_ca.2 hv_max u (fun a b hne hd => hu a b ⟨hne, hd⟩)
  rcases graph_trichotomy hv_adm hv_conn hv_deg hv_nostar with
    ⟨k, _, p, hk, hp_inj, hp_mono, hp_adj1, hp_adj2, hp_core13⟩ |
    ⟨shift, p, hp2, hp12, hbip, hmon⟩
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; have hlt := odd_cycle_elim hv_adm (Or.inl rfl) p hp_inj hp_mono hp_adj1 hp_adj2
      have hw := hv_max_adm witness witness_admissible; rw [witness_area] at hw; linarith
    · exfalso; have hlt := odd_cycle_elim hv_adm (Or.inr (Or.inl rfl)) p hp_inj hp_mono hp_adj1 hp_adj2
      have hw := hv_max_adm witness witness_admissible; rw [witness_area] at hw; linarith
    · exfalso; have hlt := odd_cycle_elim hv_adm (Or.inr (Or.inr (Or.inl rfl))) p hp_inj hp_mono hp_adj1 hp_adj2
      have hw := hv_max_adm witness witness_admissible; rw [witness_area] at hw; linarith
    · exfalso; have hlt := odd_cycle_elim hv_adm (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) p hp_inj hp_mono hp_adj1 hp_adj2
      have hw := hv_max_adm witness witness_admissible; rw [witness_area] at hw; linarith
    · exfalso; have hlt := odd_cycle_elim hv_adm (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) p hp_inj hp_mono hp_adj1 hp_adj2
      have hw := hv_max_adm witness witness_admissible; rw [witness_area] at hw; linarith
    · exact ⟨v, hv_adm, hv_max_adm,
        cycle13_iso hv_adm hv_conn hv_deg p hp_inj (hp_core13 rfl) hp_adj1 hp_adj2⟩
  · exact False.elim (staircase_elim hv_adm hv_max_adm hv_conn hv_deg hp2 hp12 hbip hmon)


end OMA.P_community_largest_area_convex_even_gons_of_fixed_diameter

theorem OMA.solution : type_of% @OMA.S_community_largest_area_convex_even_gons_of_fixed_diameter.main :=
  OMA.P_community_largest_area_convex_even_gons_of_fixed_diameter.main_proof

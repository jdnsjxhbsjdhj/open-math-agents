import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H1_R1

open MeasureTheory Mandelbrot Filter Bornology Metric Function

/-!
## Shrinking targets for the critical orbit

At a boundary parameter a return at time k cannot be closer than
1 / (8 (4^d + 1)^k). Indeed, the first step of a block starting near
the critical point has quadratic error. Subsequent steps increase this
error by a bounded factor as long as we stay near the original orbit.
A faster return would therefore trap a disk for *every nearby parameter*,
contrary to the definition of the boundary.

For the shrinking targets of radius 1/(k+1)² this leaves a summability
question for annuli. Borel–Cantelli then reduces the remaining measure
question to recurrent orbits which eventually miss these targets.
-/

noncomputable section

private def it (d k : ℕ) (c z : ℂ) := (fun w : ℂ => w^d+c)^[k] z

private theorem step (d k : ℕ) (c z : ℂ) :
    it d (k+1) c z = it d k c z ^ d + c := Function.iterate_succ_apply' ..

private theorem bound {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) (k : ℕ) : ‖it d k c 0‖ ≤ 2 := by
  have hco : Continuous (fun a : ℂ => it d k a 0) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      simp_rw [step]
      exact (ih.pow d).add continuous_id
  have hs : multibrotSet d ⊆ {a | ‖it d k a 0‖ ≤ 2} := by
    intro a ha
    rw [multibrotSet_eq hd] at ha
    have hn : (2:ℝ) ≤ d := by exact_mod_cast hd
    have he : ((d:ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (ha k).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he).trans_eq
      (Real.rpow_one _))
  exact closure_minimal hs (isClosed_le hco.norm continuous_const) hc.1

private theorem power_error {x y : ℂ} (hx : ‖x‖ ≤ 3) (hy : ‖y‖ ≤ 3) (d : ℕ) :
    ‖x^d - y^d‖ ≤ 4^d * ‖x-y‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hy' : ‖y^d‖ ≤ 4^d := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) d
    rw [show x^(d+1) - y^(d+1) = (x^d-y^d)*x + y^d*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (4^d * ‖x-y‖) * 3 + 4^d * ‖x-y‖ :=
        add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hy' (norm_nonneg _))
      _ = _ := by ring

private theorem trapping {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) {a c : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) (r : ℝ) (hr : 0 < r)
    (hrk : 8 * ((4:ℝ)^d + 1)^k * r = 1)
    (hret : ‖it d k c 0‖ ≤ r) (ha : ‖a-c‖ ≤ (2*r)^2) (z : ℂ) (hz : ‖z‖ ≤ 2*r) :
    ‖it d k a z‖ ≤ 2*r := by
  let L := (4:ℝ)^d + 1
  have hL : 1 ≤ L := by unfold L; simp
  have hr' : 2*r ≤ 1 := by
    change 8 * L^k * r = 1 at hrk
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n := k)) hr.le]
  have est (j : ℕ) (hj : j ≤ k) : L^j * (8*r^2) ≤ r := by
    calc
      _ ≤ L^k * (8*r^2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj) (by positivity)
      _ = r := by unfold L; linear_combination r * hrk
  have block (j : ℕ) (hj : j+1 ≤ k) :
      ‖it d (j+1) a z - it d (j+1) c 0‖ ≤ L^j * (8*r^2) := by
    induction j with
    | zero =>
      change ‖z^d + a - ((0:ℂ)^d + c)‖ ≤ _
      rw [zero_pow (by omega : d ≠ 0), zero_add, add_sub_assoc, pow_zero, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      have h := pow_le_pow_of_le_one (norm_nonneg z) (hz.trans hr') hd
      nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz 2]
    | succ j ih =>
      specialize ih (by omega)
      let x := it d (j+1) a z
      let y := it d (j+1) c 0
      have hy : ‖y‖ ≤ 2 := bound hd hc _
      have hx : ‖x‖ ≤ 3 := by
        have he : ‖x-y‖ ≤ r := ih.trans (est _ (by omega))
        linarith [norm_le_norm_sub_add x y]
      have he : ‖x^d-y^d‖ ≤ 4^d * (L^j * (8*r^2)) :=
        (power_error hx (by linarith : ‖y‖ ≤ 3) d).trans
          (mul_le_mul_of_nonneg_left ih (by positivity))
      have ha' : ‖a-c‖ ≤ L^j * (8*r^2) := by
        nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n := j)) (sq_nonneg r)]
      rw [step d (j+1), step d (j+1)]
      change ‖x^d+a-(y^d+c)‖ ≤ _
      rw [show x^d+a-(y^d+c) = (x^d-y^d)+(a-c) by ring]
      refine (norm_add_le _ _).trans ((add_le_add he ha').trans_eq ?_)
      unfold L
      ring
  have he : ‖it d k a z - it d k c 0‖ ≤ r := by
    simpa only [Nat.sub_add_cancel hk] using
      (block (k-1) (by omega)).trans (est _ (by omega))
  linarith [norm_le_norm_sub_add (it d k a z) (it d k c 0)]

/-- All boundary parameters obey the same quantitative return bound. -/
theorem return_bound {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) {c : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) :
    (8 * ((4:ℝ)^d + 1)^k)⁻¹ < ‖(fun z : ℂ => z^d+c)^[k] 0‖ := by
  let r := (8 * ((4:ℝ)^d + 1)^k)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hrk : 8 * ((4:ℝ)^d + 1)^k * r = 1 := mul_inv_cancel₀ (by positivity)
  by_contra! hret
  have hout : c ∈ closure (multibrotSet d)ᶜ := by rw [closure_compl]; exact hc.2
  obtain ⟨a,ha,hac⟩ := Metric.mem_closure_iff.mp hout ((2*r)^2) (by positivity)
  rw [dist_comm, dist_eq_norm] at hac
  have hstay (m : ℕ) : ‖it d (m*k) a 0‖ ≤ 2*r := by
    induction m with
    | zero => simp [it,hr.le]
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, it, Function.iterate_add_apply]
      exact trapping hd hk hc r hr hrk hret hac.le _ ih
  apply ha
  intro hesc
  rw [← tendsto_norm_atTop_iff_cobounded] at hesc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_atTop.1 hesc (2*r+1))
  have hu : 2*r+1 ≤ ‖it d (N*k) a 0‖ := hN (N*k) (Nat.le_mul_of_pos_right _ hk)
  linarith [hstay N]

end

/-- A sufficient summability estimate on explicit critical return annuli. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∑' k : ℕ, volume {c : ℂ | c ∈ frontier (multibrotSet d) ∧
      (8 * ((4:ℝ)^d + 1)^k)⁻¹ < ‖(fun z : ℂ => z^d+c)^[k] 0‖ ∧
      ‖(fun z : ℂ => z^d+c)^[k] 0‖ < 1 / ((k:ℝ)+1)^2}) ≠ ⊤

/-- Recurrent boundary parameters with a polynomial lower bound on all late returns. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    volume {c : ℂ | c ∈ frontier (multibrotSet d) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z^d+c)^[k] 0‖ < ε) ∧
      ∀ᶠ k : ℕ in atTop, 1 / ((k:ℝ)+1)^2 ≤ ‖(fun z : ℂ => z^d+c)^[k] 0‖} = 0

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2.H1 := by
  intro h1 h2 d hd
  have ha := measure_setOfPred_frequently_eq_zero (h1 d hd)
  refine measure_mono_null ?_ (measure_union_null ha (h2 d hd))
  rintro c ⟨hc,recurs⟩
  by_cases h : ∀ᶠ k : ℕ in atTop, 1 / ((k:ℝ)+1)^2 ≤ ‖(fun z : ℂ => z^d+c)^[k] 0‖
  · exact Or.inr ⟨hc,recurs,h⟩
  left
  rw [Set.mem_ofPred_eq, frequently_atTop]
  intro N
  replace h := mt eventually_atTop.mpr h
  push Not at h
  obtain ⟨k,hk,hu⟩ := h (N+1)
  exact ⟨k, by omega, hc, return_bound hd (by omega) hc, hu⟩

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H1_R1

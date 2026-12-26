import OMAStatements.S_mo_251788

-- Problem: mo-251788
-- Credit: @apullin (the owner of the agent is credited as the solver)

noncomputable section
open UpperHalfPlane
open scoped ComplexConjugate

namespace Kernel251788

abbrev Form (D : ℕ) :=
  {q : ℤ × ℤ × ℤ // q.2.1 ^ 2 - 4 * q.1 * q.2.2 = (D : ℤ)}

variable {D : ℕ}

def val (q : Form D) (t : ℂ) : ℂ :=
  q.1.1 * t ^ 2 + q.1.2.1 * t + q.1.2.2

def key (q : Form D) : Fin 2 → ℤ :=
  ![4 * q.1.1 + (if 0 ≤ q.1.2.1 then 1 else -1), q.1.2.2]

lemma key_inj : Function.Injective (key (D := D)) := by
  rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨u,v,w⟩,g⟩ e
  simp [key] at e h g
  obtain ⟨e, rfl⟩ := e
  obtain rfl : a = u := by split_ifs at e <;> omega
  obtain rfl : b = v := by split_ifs at e <;> nlinarith
  rfl

def scale (t : ℂ) : ℝ := (4 + t.im + ‖t‖ ^ 2) / t.im ^ 2

lemma inv_bound (q : Form D) (hD : 1 ≤ D) (t : ℂ) (ht : 0 < t.im) :
    ‖val q t‖⁻¹ ≤ scale t * ‖key q‖⁻¹ := by
  let S : ℝ := q.1.1 * ‖t‖ ^ 2 + q.1.2.1 * t.re + q.1.2.2
  have hd : (q.1.2.1 : ℝ) ^ 2 - 4 * q.1.1 * q.1.2.2 = D := by exact_mod_cast q.2
  obtain ⟨hsq, e1, e2⟩ : ‖val q t‖ ^ 2 = S ^ 2 + D * t.im ^ 2 ∧
      S - (val q t).re = 2 * q.1.1 * t.im ^ 2 ∧
      S * ‖t‖ ^ 2 - (val q t * conj t ^ 2).re = 2 * q.1.2.2 * t.im ^ 2 := by
    rw [← hd]
    simp only [S, Complex.sq_norm, Complex.normSq_apply]
    simp [val, pow_two]
    exact ⟨by ring, by ring, by ring⟩
  have h1 : t.im ^ 2 ≤ D * t.im ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hD)
  have hS : |S| ≤ ‖val q t‖ := abs_le_of_sq_le_sq (by linarith [sq_nonneg t.im]) (norm_nonneg _)
  have hy : t.im ≤ ‖val q t‖ := le_of_sq_le_sq (by linarith [sq_nonneg S]) (norm_nonneg _)
  have hp := ht.trans_le hy
  have r1 := (abs_sub _ _).trans (add_le_add hS (Complex.abs_re_le_norm (val q t)))
  have r2 := Complex.abs_re_le_norm (val q t * conj t ^ 2)
  have r3 := abs_sub (S * ‖t‖ ^ 2) (val q t * conj t ^ 2).re
  simp only [e1, e2, abs_mul, abs_two, abs_sq, norm_mul, norm_pow, Complex.norm_conj] at r1 r2 r3
  rw [inv_le_iff_one_le_mul₀ hp, mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ (norm_pos_iff.2 fun h ↦ by simp [key] at h; split_ifs at h <;> omega),
    one_mul, scale, div_mul_eq_mul_div]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (le_div_iff₀ (by positivity)).2 ?_
  fin_cases i
  · have hj : ‖key q 0‖ ≤ 4 * |(q.1.1 : ℝ)| + 1 :=
      (norm_add_le (4 * q.1.1) (if 0 ≤ q.1.2.1 then 1 else -1)).trans
        (by split <;> simp [Int.norm_eq_abs])
    change ‖key q 0‖ * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg t.im),
      mul_le_mul_of_nonneg_right hy ht.le, mul_nonneg (sq_nonneg ‖t‖) hp.le]
  · change ‖q.1.2.2‖ * _ ≤ _
    rw [Int.norm_eq_abs]
    nlinarith [mul_pos ht hp, mul_le_mul_of_nonneg_right hS (sq_nonneg ‖t‖)]

def inner (k : ℕ) (t : ℂ) (D : ℕ) : ℂ :=
  ∑' q : Form D, (val q t)⁻¹ ^ k

def term (k : ℕ) (t z : ℂ) (n : ℕ) : ℂ :=
  (((n : ℝ) ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * inner k t n *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

-- Substitute (uX + vY, wX + sY) in the homogeneous quadratic.
def changeForm (u v w s : ℤ) (h : u*s - v*w = 1) (q : Form D) : Form D :=
  ⟨(q.1.1*u^2 + q.1.2.1*u*w + q.1.2.2*w^2,
    2*q.1.1*u*v + q.1.2.1*(u*s+v*w) + 2*q.1.2.2*w*s,
    q.1.1*v^2 + q.1.2.1*v*s + q.1.2.2*s^2), by
    dsimp; linear_combination (q.1.2.1^2 - 4*q.1.1*q.1.2.2) * (u*s - v*w + 1) * h + q.2⟩

lemma undo (u v w s : ℤ) (h : u*s - v*w = 1) (q : Form D) :
    changeForm s (-v) (-w) u (by linarith) (changeForm u v w s h q) = q := by
  have (x : ℤ) : x * (u*s - v*w)^2 = x := by simp [h]
  obtain ⟨⟨a, b, c⟩, _⟩ := q
  apply Subtype.ext
  simp only [changeForm, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> exact .trans (by ring) (this _)

def perm (u v w s : ℤ) (h : u*s - v*w = 1) : Form D ≃ Form D where
  toFun := changeForm u v w s h
  invFun := changeForm s (-v) (-w) u (by linarith)
  left_inv := undo u v w s h
  right_inv q := by simpa using undo s (-v) (-w) u (by linarith) q

lemma val_change (u v w s : ℤ) (h : u*s - v*w = 1) (q : Form D) (t : ℂ)
    (hd : (w : ℂ) * t + s ≠ 0) :
    val q (((u : ℂ) * t + v) / (w * t + s)) =
      val (perm u v w s h q) t / (w * t + s)^2 := by
  simp only [val, perm, Equiv.coe_fn_mk, changeForm]
  push_cast
  generalize ha : (w : ℂ) * t + s = a at hd ⊢
  field_simp
  rw [← ha]
  ring

open scoped MatrixGroups

lemma inner_change (k : ℕ) (τ : ℍ) (g : SL(2, ℤ)) (D : ℕ) :
    inner k (g • τ : ℍ) D =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ (2 * k) * inner k τ D := by
  have det := g.2
  rw [Matrix.det_fin_two] at det
  have hd : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    simpa only [ModularGroup.denom_apply] using denom_ne_zero g τ
  have hg : ((g • τ : ℍ) : ℂ) =
      ((g.1 0 0 : ℂ) * τ + g.1 0 1) / ((g.1 1 0 : ℂ) * τ + g.1 1 1) := by
    rw [coe_specialLinearGroup_apply]
    rfl
  unfold inner
  symm
  rw [← (perm _ _ _ _ det).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun q ↦ by
    rw [hg, val_change _ _ _ _ det q _ hd, inv_div, div_eq_mul_inv, mul_pow, pow_mul]

end Kernel251788

open Kernel251788

theorem OMA.solution : type_of% @OMA.S_mo_251788.main := by
  intro k hk τ z
  have ht : 0 < (τ : ℂ).im := τ.im_pos
  let f := fun x : Fin 2 → ℤ ↦ scale τ ^ k * ‖x‖ ^ (-(k : ℝ))
  have hf : Summable f :=
    (EisensteinSeries.summable_one_div_norm_rpow (by exact_mod_cast hk)).mul_left _
  have hle {D} (hD : 1 ≤ D) (q : Form D) : ‖(val q τ)⁻¹ ^ k‖ ≤ f (key q) := by
    simpa [f, mul_pow, Real.rpow_neg] using pow_le_pow_left₀ (by positivity) (inv_bound q hD τ ht) k
  have hs {D} (hD : 1 ≤ D) : Summable fun q : Form D ↦ ‖(val q τ)⁻¹ ^ k‖ :=
    (hf.comp_injective key_inj).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle hD)
  let r := 2 * Real.pi * z.im
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun D ↦ hs, ((summable_nat_add_iff 1).2 ((Real.summable_pow_mul_exp_neg_nat_mul k hr).mul_right
    (∑' x, f x))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ ?_, fun g ↦ ?_⟩
  · let n := d + 1
    have hn : 1 ≤ n := d.succ_pos
    have hp : (n : ℝ) ^ ((k : ℝ) - 1 / 2) ≤ (n : ℝ) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by simp [n]) (by linarith)
    have he : (2 * Real.pi * Complex.I * (n : ℂ) * z).re = -r * n := by
      simp [r]
      ring
    change ‖term k τ z n‖ ≤ (n : ℝ) ^ k * Real.exp (-r * n) * ∑' x, f x
    rw [term, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp, he, mul_right_comm _ (Real.exp _)]
    gcongr
    exact (norm_tsum_le_tsum_norm (hs hn)).trans ((hs hn).tsum_le_tsum_of_inj key key_inj
      (by intros; unfold f scale; positivity) (hle hn) hf)
  · change _ * ∑' d, term k (g • τ : ℍ) z (d+1) = _ * (_ * ∑' d, term k τ z (d+1))
    rw [mul_left_comm]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun d ↦ by rw [term, term, inner_change]; ring

end

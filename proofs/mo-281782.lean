import OMAStatements.S_mo_281782
import Mathlib

open OMA.S_mo_281782

theorem OMA.solution : type_of% @OMA.S_mo_281782.main := by
  have hexp_n : ∀ (a : ℝ) (n : ℕ) (x : ℝ),
      deriv^[n] (fun s : ℝ => Real.exp (a * s)) x = a ^ n * Real.exp (a * x) := by
    intro a n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      have heq : deriv^[n] (fun s : ℝ => Real.exp (a * s)) =
          fun s : ℝ => a ^ n * Real.exp (a * s) := funext ih
      rw [heq]
      have hl : HasDerivAt (fun s : ℝ => a * s) a x :=
        ((hasDerivAt_id x).const_mul a).congr_deriv (mul_one a)
      have hd : HasDerivAt (fun s : ℝ => a ^ n * Real.exp (a * s))
          (a ^ (n + 1) * Real.exp (a * x)) x :=
        (hl.exp.const_mul (a ^ n)).congr_deriv (by rw [pow_succ]; ring)
      exact hd.deriv
  have hcos2 : ∀ (a x : ℝ),
      -deriv (deriv (fun s : ℝ => Real.cos (a * s))) x = a ^ 2 * Real.cos (a * x) := fun a x => by
    have hd1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => Real.cos (a * u)) (-a * Real.sin (a * s)) s := fun s => by
      have hl : HasDerivAt (fun u : ℝ => a * u) a s :=
        ((hasDerivAt_id s).const_mul a).congr_deriv (mul_one a)
      exact hl.cos.congr_deriv (by ring)
    have h1eq : deriv (fun u : ℝ => Real.cos (a * u)) = fun s => -a * Real.sin (a * s) :=
      funext fun s => (hd1 s).deriv
    rw [h1eq]
    have hl : HasDerivAt (fun u : ℝ => a * u) a x :=
      ((hasDerivAt_id x).const_mul a).congr_deriv (mul_one a)
    have hd2 : HasDerivAt (fun s : ℝ => -a * Real.sin (a * s))
        (-(a ^ 2 * Real.cos (a * x))) x :=
      (hl.sin.const_mul (-a)).congr_deriv (by ring)
    rw [hd2.deriv]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exponential Fourier bispectral pair
    intro n x y
    constructor
    · have := hexp_n y n x
      simpa only [mul_comm y] using this
    · exact hexp_n x n y
  · -- (2) Cosine Sturm-Liouville bispectral pair
    intro x y
    constructor
    · have := hcos2 y x
      simpa only [mul_comm y] using this
    · exact hcos2 x y
  · -- (3) Airy bispectral pair
    intro Ai hAi x y
    have hshift : ∀ a b : ℝ, deriv (deriv (fun s => Ai (s + b))) a = (a + b) * Ai (a + b) := fun a b => by
      have hd1 : ∀ s : ℝ, deriv (fun u => Ai (u + b)) s = deriv Ai (s + b) := fun s => by
        have h := ((hAi (s + b)).1.hasDerivAt).comp s ((hasDerivAt_id s).add_const b)
        exact (h.congr_deriv (mul_one _)).deriv
      rw [funext hd1]
      have h : HasDerivAt (deriv Ai ∘ fun x : ℝ => x + b) (deriv (deriv Ai) (a + b)) a :=
        (((hAi (a + b)).2.1.hasDerivAt).comp a ((hasDerivAt_id' a).add_const b)).congr_deriv
          (mul_one _)
      change HasDerivAt (fun x : ℝ => deriv Ai (x + b)) (deriv (deriv Ai) (a + b)) a at h
      rw [h.deriv, (hAi (a + b)).2.2]
    constructor
    · rw [hshift x y]; ring
    · have heq : (fun t => Ai (x + t)) = (fun t => Ai (t + x)) := funext fun t => by rw [add_comm]
      rw [heq, hshift y x, add_comm y x]; ring
  · -- (4) Simple-spectrum diagonal centralizer
    intro K _ n e A hinj
    constructor
    · intro hcomm i j hij
      have hentry := congr_fun (congr_fun hcomm i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
      have hsub : (e i - e j) * A i j = 0 := by linear_combination hentry
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun heq => hij (hinj heq))
    · intro hdiag
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : i = j
      · subst hij; ring
      · rw [hdiag i j hij]; ring

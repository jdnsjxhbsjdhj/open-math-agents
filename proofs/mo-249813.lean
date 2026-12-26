import OMAStatements.S_mo_249813
import Mathlib

namespace OMA_Helpers

theorem evalCont {n : ℕ} (X : Set (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : X => MvPolynomial.eval x.1 p) :=
  (MvPolynomial.continuous_eval p).comp continuous_subtype_val

theorem polyApprox {n : ℕ} (X : Set (Fin n → ℝ)) [CompactSpace X] (h : C(X, ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : MvPolynomial (Fin n) ℝ, ∀ x : X, |MvPolynomial.eval x.1 r - h x| < δ := by
  let c : Fin n → C(X, ℝ) := fun i =>
    ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(X, ℝ) := MvPolynomial.aeval c
  have hφ : ∀ p (x : X), φ p x = MvPolynomial.eval x.1 p := by
    intro p x
    induction p using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]; left; simp [φ, c]
  have hsep : φ.range.SeparatesPoints := by
    intro x y hxy
    have : ∃ i, x.1 i ≠ y.1 i := by
      by_contra hc
      push Not at hc
      exact hxy (Subtype.ext (funext hc))
    obtain ⟨i, hi⟩ := this
    refine ⟨_, ⟨φ (MvPolynomial.X i), ⟨_, rfl⟩, rfl⟩, ?_⟩
    simpa [hφ] using hi
  obtain ⟨⟨g, r, hr⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints φ.range hsep h δ hδ
  refine ⟨r, fun x => ?_⟩
  have h1 := (ContinuousMap.norm_lt_iff _ hδ).1 hg x
  have h2 : g x = MvPolynomial.eval x.1 r := by
    rw [← hφ, ← hr]; rfl
  simpa [h2, Real.norm_eq_abs] using h1

theorem idealApprox {n : ℕ} (X : Set (Fin n → ℝ)) [CompactSpace X]
    (q : MvPolynomial (Fin n) ℝ) (g : C(X, ℝ))
    (hg : ∀ x : X, MvPolynomial.eval x.1 q = 0 → g x = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : MvPolynomial (Fin n) ℝ, ∀ x : X,
      |MvPolynomial.eval x.1 q * MvPolynomial.eval x.1 r - g x| < δ := by
  let Q : C(X, ℝ) := ⟨fun x => MvPolynomial.eval x.1 q, evalCont X q⟩
  have hmem : g ∈ (Ideal.span {Q}).closure := by
    rw [← ContinuousMap.idealOfSet_ofIdeal_eq_closure, ContinuousMap.mem_idealOfSet]
    intro x hx
    apply hg
    exact ContinuousMap.notMem_setOfIdeal.1 hx (Ideal.subset_span rfl)
  have hmem' : g ∈ closure ((Ideal.span {Q} : Ideal C(X, ℝ)) : Set C(X, ℝ)) := hmem
  obtain ⟨k, hk, hkg⟩ := Metric.mem_closure_iff.1 hmem' (δ/2) (by positivity)
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.1 hk
  have hQ : 0 < ‖Q‖ + 1 := by positivity
  obtain ⟨r, hr⟩ := polyApprox X h (δ / 2 / (‖Q‖ + 1)) (by positivity)
  refine ⟨r, fun x => ?_⟩
  have h1 : |g x - h x * Q x| < δ / 2 :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := g) (g := h * Q) x) hkg
  have h2 : |Q x| ≤ ‖Q‖ := Q.norm_coe_le_norm x
  have h3 : |Q x * (MvPolynomial.eval x.1 r - h x)| ≤ δ / 2 := by
    rw [abs_mul]
    calc _ ≤ (‖Q‖ + 1) * (δ / 2 / (‖Q‖ + 1)) :=
          mul_le_mul (by linarith) (hr x).le (abs_nonneg _) hQ.le
      _ = δ / 2 := by field_simp
  have h4 : MvPolynomial.eval x.1 q = Q x := rfl
  rw [h4]
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h3
  constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_249813.main := by
  intro n m X hX q p₀ f hf
  haveI : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have hfc : ∀ j, Continuous (fun x : X => (f x).1 j) := fun j => by fun_prop
  have key : ∀ j, ∃ r : MvPolynomial (Fin n) ℝ, ∀ x : X,
      |MvPolynomial.eval x.1 q * MvPolynomial.eval x.1 r
        - ((f x).1 j - MvPolynomial.eval x.1 (p₀ j))| < 1 / ((m:ℝ) + 1) := fun j =>
    OMA_Helpers.idealApprox X q
      ⟨fun x => (f x).1 j - MvPolynomial.eval x.1 (p₀ j),
        (hfc j).sub (OMA_Helpers.evalCont X (p₀ j))⟩
      (fun x hx => sub_eq_zero.2 (hf x hx j)) _ (by positivity)
  choose r hr using key
  let P : Fin m → MvPolynomial (Fin n) ℝ := fun j => p₀ j + q * r j
  let V : X → EuclideanSpace ℝ (Fin m) := fun x => WithLp.toLp 2 (fun j => MvPolynomial.eval x.1 (P j))
  have hV : Continuous V :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => OMA_Helpers.evalCont X (P j))
  have hfn : ∀ x, ‖(f x).1‖ = 1 := fun x => by simpa using (f x).2
  have hclose : ∀ x, ‖V x - (f x).1‖ < 1 := by
    intro x
    have hs : ‖V x - (f x).1‖ ^ 2 ≤ m * (1 / ((m:ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc _ ≤ ∑ _j : Fin m, (1 / ((m:ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            have h1 := (hr j x).le
            have h2 : (V x - (f x).1) j = MvPolynomial.eval x.1 q * MvPolynomial.eval x.1 (r j)
                - ((f x).1 j - MvPolynomial.eval x.1 (p₀ j)) := by
              simp [V, P]; ring
            rw [h2]; exact h1
        _ = _ := by simp
    have hm : (m:ℝ) * (1 / ((m:ℝ) + 1)) ^ 2 < 1 := by
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith
    nlinarith [norm_nonneg (V x - (f x).1)]
  let W : X × Set.Icc (0:ℝ) 1 → EuclideanSpace ℝ (Fin m) :=
    fun z => (f z.1).1 + z.2.1 • (V z.1 - (f z.1).1)
  have hW : Continuous W := by fun_prop
  have hW0 : ∀ z, W z ≠ 0 := by
    rintro ⟨x, t, ht0, ht1⟩ h0
    have h1 : (f x).1 = -(t • (V x - (f x).1)) := eq_neg_of_add_eq_zero_left h0
    have h2 := hfn x
    rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg ht0] at h2
    nlinarith [hclose x, norm_nonneg (V x - (f x).1)]
  have hW1 : ∀ x, W (x, 1) = V x := fun x => by simp [W]
  refine ⟨P, V, ⟨fun z => ⟨‖W z‖⁻¹ • W z, ?_⟩, ?_⟩, fun _ _ => rfl, fun x => ⟨?_, hclose x⟩,
    ?_, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hW0 z))]
  · exact ((hW.norm.inv₀ fun z => norm_ne_zero_iff.2 (hW0 z)).smul hW).subtype_mk _
  · rw [← hW1]; exact hW0 _
  · intro x
    apply Subtype.ext
    have : W (x, 0) = (f x).1 := by simp [W]
    simp only [ContinuousMap.coe_mk]
    rw [this, hfn]; simp
  · intro x
    simp only [ContinuousMap.coe_mk]
    rw [hW1]
  · intro x t hx
    apply Subtype.ext
    have hv : V x = (f x).1 := by
      ext j
      simp [V, P, hx, hf x hx j]
    have : W (x, t) = (f x).1 := by simp [W, hv]
    simp only [ContinuousMap.coe_mk]
    rw [this, hfn]; simp

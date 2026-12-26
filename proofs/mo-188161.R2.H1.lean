-- Credit: @longvvy
import OMAReductions.R_mo_188161_R2

namespace OMA.R_mo_188161_R2

section TalagrandProof

open scoped BigOperators

/-- Sign embedding of a Boolean vector into `{-1, 1}^m`. -/
private def signVec {m : ℕ} (a : Fin m → Bool) : Fin m → ℝ :=
  fun k => if a k then (1 : ℝ) else -1

/-- Squared Euclidean distance from `signVec a` to the convex combination with weights `w`. -/
private def sqDistWeight {m : ℕ} (a : Fin m → Bool) (w : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ k : Fin m, (signVec a k - ∑ b : Fin m → Bool, w b * signVec b k) ^ 2

/-- Set of realizable squared Euclidean distances to convex combinations supported on `A`. -/
private def distSqSet {m : ℕ} (A : Finset (Fin m → Bool)) (a : Fin m → Bool) : Set ℝ :=
  { r : ℝ | ∃ w : (Fin m → Bool) → ℝ,
      (∀ b, 0 ≤ w b) ∧ (∀ b, b ∉ A → w b = 0) ∧ (∑ b, w b = 1) ∧ r = sqDistWeight a w }

/-- Squared Euclidean distance from `signVec a` to `conv(signVec '' A)`. -/
private noncomputable def distSq {m : ℕ} (A : Finset (Fin m → Bool)) (a : Fin m → Bool) : ℝ :=
  sInf (distSqSet A a)

private lemma distSqSet_bddBelow {m : ℕ} (A : Finset (Fin m → Bool)) (a : Fin m → Bool) :
    BddBelow (distSqSet A a) := by
  refine ⟨0, ?_⟩
  rintro r ⟨w, _, _, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

private lemma distSqSet_nonempty {m : ℕ} {A : Finset (Fin m → Bool)} (hA : A.Nonempty)
    (a : Fin m → Bool) : (distSqSet A a).Nonempty := by
  classical
  obtain ⟨b₀, hb₀⟩ := hA
  refine ⟨sqDistWeight a (fun b => if b = b₀ then 1 else 0),
    fun b => if b = b₀ then 1 else 0, ?_, ?_, ?_, rfl⟩
  · intro b; dsimp; split_ifs <;> norm_num
  · intro b hb
    have hne : b ≠ b₀ := fun h => hb (h ▸ hb₀)
    simp [hne]
  · simp

private lemma distSq_nonneg {m : ℕ} (A : Finset (Fin m → Bool)) (a : Fin m → Bool) :
    0 ≤ distSq A a := by
  unfold distSq
  by_cases h : (distSqSet A a).Nonempty
  · exact le_csInf h fun r ⟨w, _, _, _, hr⟩ => hr ▸ Finset.sum_nonneg fun k _ => sq_nonneg _
  · simp [Real.sInf_empty, Set.not_nonempty_iff_eq_empty.mp h]

private lemma distSq_le_of_mem {m : ℕ} {A : Finset (Fin m → Bool)} {a : Fin m → Bool}
    {r : ℝ} (hr : r ∈ distSqSet A a) : distSq A a ≤ r :=
  csInf_le (distSqSet_bddBelow A a) hr

/-- Finite-sum Hölder inequality via weighted AM-GM. -/
private lemma sum_rpow_mul_rpow_le {α : Type*} (s : Finset α) (u v : α → ℝ)
    (hu : ∀ x ∈ s, 0 ≤ u x) (hv : ∀ x ∈ s, 0 ≤ v x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ x ∈ s, (u x) ^ (1 - t) * (v x) ^ t ≤ (∑ x ∈ s, u x) ^ (1 - t) * (∑ x ∈ s, v x) ^ t := by
  by_cases h0 : t = 0
  · subst h0; simp
  by_cases h1 : t = 1
  · subst h1; simp
  have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have ht1' : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 h1)
  set U := ∑ x ∈ s, u x
  set V := ∑ x ∈ s, v x
  have hU : 0 ≤ U := Finset.sum_nonneg hu
  have hV : 0 ≤ V := Finset.sum_nonneg hv
  by_cases hU0 : U = 0
  · have hux : ∀ x ∈ s, u x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hu).mp hU0
    have hlhs : ∑ x ∈ s, (u x) ^ (1 - t) * (v x) ^ t = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hux x hx, Real.zero_rpow ht1'.ne', zero_mul]
    rw [hlhs, hU0, Real.zero_rpow ht1'.ne', zero_mul]
  by_cases hV0 : V = 0
  · have hvx : ∀ x ∈ s, v x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hv).mp hV0
    have hlhs : ∑ x ∈ s, (u x) ^ (1 - t) * (v x) ^ t = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hvx x hx, Real.zero_rpow ht0'.ne', mul_zero]
    rw [hlhs, hV0, Real.zero_rpow ht0'.ne', mul_zero]
  have hUp : 0 < U := lt_of_le_of_ne hU (Ne.symm hU0)
  have hVp : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
  have hUVp : 0 < U ^ (1 - t) * V ^ t := mul_pos (Real.rpow_pos_of_pos hUp _) (Real.rpow_pos_of_pos hVp _)
  have hdiv : ∑ x ∈ s, (u x / U) ^ (1 - t) * (v x / V) ^ t ≤ 1 := by
    calc ∑ x ∈ s, (u x / U) ^ (1 - t) * (v x / V) ^ t
        ≤ ∑ x ∈ s, ((1 - t) * (u x / U) + t * (v x / V)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact Real.geom_mean_le_arith_mean2_weighted (by linarith) ht0
            (div_nonneg (hu x hx) hU) (div_nonneg (hv x hx) hV) (by ring)
      _ = (1 - t) * ((∑ x ∈ s, u x) / U) + t * ((∑ x ∈ s, v x) / V) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_div, Finset.sum_div]
      _ = 1 := by
          change (1 - t) * (U / U) + t * (V / V) = 1
          rw [div_self hU0, div_self hV0]; ring
  have hrew : ∑ x ∈ s, (u x / U) ^ (1 - t) * (v x / V) ^ t =
      (∑ x ∈ s, (u x) ^ (1 - t) * (v x) ^ t) / (U ^ (1 - t) * V ^ t) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Real.div_rpow (hu x hx) hU, Real.div_rpow (hv x hx) hV]
    ring
  rw [hrew, div_le_one hUVp] at hdiv
  exact hdiv

/-- Elementary 1D Talagrand inequality: for `u ∈ (0, 1]`,
`exp((1 - u)^2 / 4) * u^(-u) ≤ (3 - u) / (1 + u)`. -/
private lemma talagrand_1d_aux {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.exp ((1 - u) ^ 2 / 4) * u ^ ((1 - u) - 1) ≤ (3 - u) / (1 + u) := by
  have h1 : 0 ≤ u * Real.log u + (1 - u) - (1 - u) ^ 2 / 2 := by
    let f : ℝ → ℝ := fun x => x * Real.log x + (1 - x) - (1 - x) ^ 2 / 2
    have hderiv : ∀ x ∈ Set.Icc u 1, HasDerivAt f (Real.log x + 1 - x) x := by
      intro x hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hu0 hx.1).ne'
      have hd1 : HasDerivAt (fun y => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0)
      have hd2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      have hd3 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2 / 2) (-(1 - x)) x := by
        have hsq : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (2 * (1 - x) ^ (2 - 1) * (-1)) x :=
          hd2.pow 2
        have hdiv := hsq.div_const 2
        have hval : 2 * (1 - x) ^ (2 - 1) * (-1) / 2 = -(1 - x) := by ring
        rwa [hval] at hdiv
      have hcomb := (hd1.add hd2).sub hd3
      have hval : 1 * Real.log x + x * x⁻¹ + -1 - -(1 - x) = Real.log x + 1 - x := by
        have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
        linarith
      rwa [hval] at hcomb
    have hanti : AntitoneOn f (Set.Icc u 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 1) ?_ ?_ ?_
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hderiv x hx').deriv]
        have hxpos : 0 < x := lt_of_lt_of_le hu0 hx'.1
        linarith [Real.log_le_sub_one_of_pos hxpos]
    have hle : f 1 ≤ f u := hanti ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1
    have hf1 : f 1 = 0 := by simp [f]
    rw [hf1] at hle
    exact hle
  have h2 : Real.exp (1 - u) ≤ (3 - u) / (1 + u) := by
    let δ := 1 - u
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hu1
    have hδ1 : δ < 1 := by linarith
    have hg : 0 ≤ Real.log (2 + δ) - Real.log (2 - δ) - δ := by
      let g : ℝ → ℝ := fun x => Real.log (2 + x) - Real.log (2 - x) - x
      have hderiv : ∀ x ∈ Set.Icc 0 δ, HasDerivAt g (x ^ 2 / (4 - x ^ 2)) x := by
        intro x hx
        have hpos1 : 2 + x ≠ 0 := by linarith [hx.1]
        have hpos2 : 2 - x ≠ 0 := by linarith [hx.2, hδ1]
        have hd1 : HasDerivAt (fun y => Real.log (2 + y)) (1 / (2 + x)) x := by
          have ha : HasDerivAt (fun y : ℝ => 2 + y) 1 x := (hasDerivAt_id' x).const_add (2 : ℝ)
          exact ha.log hpos1
        have hd2 : HasDerivAt (fun y => Real.log (2 - y)) ((-1) / (2 - x)) x := by
          have hs : HasDerivAt (fun y : ℝ => 2 - y) (-1) x := by
            simpa using (hasDerivAt_id' x).const_sub (2 : ℝ)
          exact hs.log hpos2
        have hcomb := (hd1.sub hd2).sub (hasDerivAt_id' x)
        have hval : 1 / (2 + x) - (-1) / (2 - x) - 1 = x ^ 2 / (4 - x ^ 2) := by
          have h4 : 4 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, hδ1]
          field_simp [hpos1, hpos2, h4]
          ring
        rwa [hval] at hcomb
      have hmono : MonotoneOn g (Set.Icc 0 δ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) ?_ ?_ ?_
        · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hderiv x hx').deriv]
          exact div_nonneg (sq_nonneg x) (by nlinarith [hx'.1, hx'.2, hδ1])
      have hge : g 0 ≤ g δ := hmono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
      have hg0 : g 0 = 0 := by simp [g]
      linarith
    have h2pos : 0 < 2 - δ := by linarith
    have h2add : 0 < 2 + δ := by linarith
    have hlog_eq : Real.log ((2 + δ) / (2 - δ)) = Real.log (2 + δ) - Real.log (2 - δ) :=
      Real.log_div h2add.ne' h2pos.ne'
    have hexp_le : Real.exp δ ≤ (2 + δ) / (2 - δ) := by
      rw [← Real.exp_log (div_pos h2add h2pos)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrew : (2 + δ) / (2 - δ) = (3 - u) / (1 + u) := by
      dsimp [δ]; ring
    simpa [δ, hrew] using hexp_le
  have hpow : u ^ ((1 - u) - 1) = Real.exp (-u * Real.log u) := by
    rw [Real.rpow_def_of_pos hu0]
    congr 1; ring
  rw [hpow, ← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_) h2
  nlinarith [sq_nonneg (1 - u)]

/-- Two-point Talagrand induction inequality for positive probabilities `p₀, p₁`. -/
private lemma talagrand_step_ineq {p₀ p₁ : ℝ} (hp0 : 0 < p₀) (hp1 : 0 < p₁) :
    ∃ l₀ l₁ : ℝ, (0 ≤ l₀ ∧ l₀ ≤ 1) ∧ (0 ≤ l₁ ∧ l₁ ≤ 1) ∧
      (Real.exp (l₀ ^ 2 / 4) * (1 / p₀) ^ (1 - l₀) * (1 / p₁) ^ l₀ +
       Real.exp (l₁ ^ 2 / 4) * (1 / p₁) ^ (1 - l₁) * (1 / p₀) ^ l₁) / 2 ≤
        2 / (p₀ + p₁) := by
  by_cases hle : p₀ ≤ p₁
  · set u := p₀ / p₁
    have hu0 : 0 < u := div_pos hp0 hp1
    have hu1 : u ≤ 1 := (div_le_one hp1).mpr hle
    refine ⟨1 - u, 0, ⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have h1d := talagrand_1d_aux hu0 hu1
    have hterm1 : (1 / p₀) ^ (1 - (1 - u)) * (1 / p₁) ^ (1 - u) = u ^ ((1 - u) - 1) / p₁ := by
      have h1 : (1 / p₀) ^ u = p₀ ^ (-u) := by
        rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]
      have h2 : (1 / p₁) ^ (1 - u) = p₁ ^ (u - 1) := by
        rw [one_div, Real.inv_rpow hp1.le, ← Real.rpow_neg hp1.le]
        congr 1; ring
      have h3 : u ^ ((1 - u) - 1) = p₀ ^ (-u) * p₁ ^ u := by
        have : (1 - u) - 1 = -u := by ring
        rw [this, Real.div_rpow hp0.le hp1.le, Real.rpow_neg hp1.le, div_inv_eq_mul]
      have h4 : p₁ ^ (u - 1) = p₁ ^ u / p₁ := by
        rw [Real.rpow_sub hp1, Real.rpow_one]
      have h5 : 1 - (1 - u) = u := by ring
      rw [h5, h1, h2, h3, h4]
      ring
    have hterm2 : Real.exp ((0 : ℝ) ^ 2 / 4) * (1 / p₁) ^ ((1 : ℝ) - 0) * (1 / p₀) ^ (0 : ℝ) = 1 / p₁ := by
      simp
    rw [mul_assoc (Real.exp _), hterm1, hterm2]
    have hcomb : (Real.exp ((1 - u) ^ 2 / 4) * (u ^ ((1 - u) - 1) / p₁) + 1 / p₁) / 2 ≤
        ((3 - u) / (1 + u) + 1) / (2 * p₁) := by
      have hmul : Real.exp ((1 - u) ^ 2 / 4) * u ^ ((1 - u) - 1) + 1 ≤ (3 - u) / (1 + u) + 1 := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2 * p₁ by linarith)
      have hlhs : (Real.exp ((1 - u) ^ 2 / 4) * (u ^ ((1 - u) - 1) / p₁) + 1 / p₁) / 2 =
          (Real.exp ((1 - u) ^ 2 / 4) * u ^ ((1 - u) - 1) + 1) / (2 * p₁) := by
        field_simp [hp1.ne']
      linarith
    have hrhs : ((3 - u) / (1 + u) + 1) / (2 * p₁) = 2 / (p₀ + p₁) := by
      have hp01 : p₀ + p₁ ≠ 0 := by linarith
      dsimp [u]
      field_simp [hp1.ne', hp01]
      ring
    linarith
  · push Not at hle
    set u := p₁ / p₀
    have hu0 : 0 < u := div_pos hp1 hp0
    have hu1 : u ≤ 1 := (div_le_one hp0).mpr hle.le
    refine ⟨0, 1 - u, ⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩, ?_⟩
    have h1d := talagrand_1d_aux hu0 hu1
    have hterm2 : (1 / p₁) ^ (1 - (1 - u)) * (1 / p₀) ^ (1 - u) = u ^ ((1 - u) - 1) / p₀ := by
      have h1 : (1 / p₁) ^ u = p₁ ^ (-u) := by
        rw [one_div, Real.inv_rpow hp1.le, ← Real.rpow_neg hp1.le]
      have h2 : (1 / p₀) ^ (1 - u) = p₀ ^ (u - 1) := by
        rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le]
        congr 1; ring
      have h3 : u ^ ((1 - u) - 1) = p₁ ^ (-u) * p₀ ^ u := by
        have : (1 - u) - 1 = -u := by ring
        rw [this, Real.div_rpow hp1.le hp0.le, Real.rpow_neg hp0.le, div_inv_eq_mul]
      have h4 : p₀ ^ (u - 1) = p₀ ^ u / p₀ := by
        rw [Real.rpow_sub hp0, Real.rpow_one]
      have h5 : 1 - (1 - u) = u := by ring
      rw [h5, h1, h2, h3, h4]
      ring
    have hterm1 : Real.exp ((0 : ℝ) ^ 2 / 4) * (1 / p₀) ^ ((1 : ℝ) - 0) * (1 / p₁) ^ (0 : ℝ) = 1 / p₀ := by
      simp
    rw [hterm1, mul_assoc (Real.exp _), hterm2]
    have hcomb : (1 / p₀ + Real.exp ((1 - u) ^ 2 / 4) * (u ^ ((1 - u) - 1) / p₀)) / 2 ≤
        ((3 - u) / (1 + u) + 1) / (2 * p₀) := by
      have hmul : Real.exp ((1 - u) ^ 2 / 4) * u ^ ((1 - u) - 1) + 1 ≤ (3 - u) / (1 + u) + 1 := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2 * p₀ by linarith)
      have hlhs : (1 / p₀ + Real.exp ((1 - u) ^ 2 / 4) * (u ^ ((1 - u) - 1) / p₀)) / 2 =
          (Real.exp ((1 - u) ^ 2 / 4) * u ^ ((1 - u) - 1) + 1) / (2 * p₀) := by
        field_simp [hp0.ne']
        ring
      linarith
    have hrhs : ((3 - u) / (1 + u) + 1) / (2 * p₀) = 2 / (p₀ + p₁) := by
      have hp01 : p₀ + p₁ ≠ 0 := by linarith
      dsimp [u]
      field_simp [hp0.ne', hp01]
      ring
    linarith

/-- Equivalence splitting the first coordinate of `Fin (m + 1) → Bool`. -/
private def splitBoolEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun a := (a 0, fun k => a k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv a := by
    funext k
    refine Fin.cases ?_ ?_ k <;> simp
  right_inv p := by
    rcases p with ⟨b, a⟩
    ext <;> simp

/-- Single-slice upper bound for `distSq` when one slice `At` is nonempty. -/
private lemma distSq_cons_single' {m : ℕ} (A : Finset (Fin (m + 1) → Bool))
    (s t : Bool) (a : Fin m → Bool)
    (At : Finset (Fin m → Bool)) (hAt_ne : At.Nonempty)
    (hAt : ∀ b ∈ At, Fin.cons t b ∈ A) :
    distSq A (Fin.cons s a) ≤
      (if s = t then (0 : ℝ) else 4) + distSq At a := by
  classical
  have hstep : ∀ r ∈ distSqSet At a,
      distSq A (Fin.cons s a) - (if s = t then (0 : ℝ) else 4) ≤ r := by
    rintro r ⟨w, hw0, hwA, hw1, rfl⟩
    let W : (Fin (m + 1) → Bool) → ℝ := fun x =>
      if x 0 = t then w (fun k => x k.succ) else 0
    have hW_sum : ∑ x : Fin (m + 1) → Bool, W x = 1 := by
      rw [← Equiv.sum_comp (splitBoolEquiv m).symm]
      rw [Fintype.sum_prod_type]
      simp only [splitBoolEquiv, Equiv.coe_fn_symm_mk, W, Fin.cons_zero, Fin.cons_succ]
      cases t <;> simp [hw1]
    have hW_mem : sqDistWeight (Fin.cons s a) W ∈ distSqSet A (Fin.cons s a) := by
      refine ⟨W, ?_, ?_, hW_sum, rfl⟩
      · intro x; dsimp [W]; split_ifs <;> [exact hw0 _; exact le_rfl]
      · intro x hx
        dsimp [W]
        split_ifs with h0
        · apply hwA
          intro hmem
          apply hx
          have hx' : x = Fin.cons t (fun k => x k.succ) := by
            funext k; refine Fin.cases ?_ ?_ k
            · simp [h0]
            · simp
          rw [hx']
          exact hAt _ hmem
        · rfl
    have hW_val : sqDistWeight (Fin.cons s a) W =
        (if s = t then (0 : ℝ) else 4) + sqDistWeight a w := by
      unfold sqDistWeight
      rw [Fin.sum_univ_succ]
      congr 1
      · have hsum0 : ∑ x : Fin (m + 1) → Bool, W x * signVec x 0 =
            (if t then (1 : ℝ) else -1) := by
          rw [← Equiv.sum_comp (splitBoolEquiv m).symm, Fintype.sum_prod_type]
          simp only [splitBoolEquiv, Equiv.coe_fn_symm_mk, W, signVec, Fin.cons_zero,
            Fin.cons_succ]
          cases t <;> simp [hw1]
        rw [hsum0]
        simp only [signVec, Fin.cons_zero]
        cases s <;> cases t <;> norm_num
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hsumk : ∑ x : Fin (m + 1) → Bool, W x * signVec x k.succ =
            ∑ b : Fin m → Bool, w b * signVec b k := by
          rw [← Equiv.sum_comp (splitBoolEquiv m).symm, Fintype.sum_prod_type]
          simp only [splitBoolEquiv, Equiv.coe_fn_symm_mk, W, signVec, Fin.cons_zero,
            Fin.cons_succ]
          cases t <;> simp
        rw [hsumk]
        simp [signVec]
    have hle := distSq_le_of_mem hW_mem
    linarith
  have hinf := le_csInf (distSqSet_nonempty hAt_ne a) hstep
  unfold distSq at hinf ⊢
  linarith

/-- Convex combination bound for `distSq` across the two slices `A_s` and `A_{!s}`. -/
private lemma distSq_cons_mix {m : ℕ} (A : Finset (Fin (m + 1) → Bool))
    (s : Bool) (a : Fin m → Bool)
    (As Ao : Finset (Fin m → Bool)) (hAs_ne : As.Nonempty) (hAo_ne : Ao.Nonempty)
    (hAs : ∀ b ∈ As, Fin.cons s b ∈ A) (hAo : ∀ b ∈ Ao, Fin.cons (!s) b ∈ A)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    distSq A (Fin.cons s a) ≤ 4 * l ^ 2 + (1 - l) * distSq As a + l * distSq Ao a := by
  classical
  by_cases h0 : l = 0
  · subst h0
    have h := distSq_cons_single' A s s a As hAs_ne hAs
    simpa using h
  by_cases h1 : l = 1
  · subst h1
    have h := distSq_cons_single' A s (!s) a Ao hAo_ne hAo
    have hne : s ≠ !s := by cases s <;> decide
    simpa [hne] using h
  have hl0' : 0 < l := lt_of_le_of_ne hl0 (Ne.symm h0)
  have hl1' : 0 < 1 - l := sub_pos.mpr (lt_of_le_of_ne hl1 h1)
  have hboth : ∀ r₁ ∈ distSqSet As a, ∀ r₂ ∈ distSqSet Ao a,
      distSq A (Fin.cons s a) ≤ 4 * l ^ 2 + (1 - l) * r₁ + l * r₂ := by
    rintro r₁ ⟨w₁, hw10, hw1A, hw1s, rfl⟩ r₂ ⟨w₂, hw20, hw2A, hw2s, rfl⟩
    let W : (Fin (m + 1) → Bool) → ℝ := fun x =>
      if x 0 = s then (1 - l) * w₁ (fun k => x k.succ)
      else l * w₂ (fun k => x k.succ)
    have hW_sum : ∑ x : Fin (m + 1) → Bool, W x = 1 := by
      rw [← Equiv.sum_comp (splitBoolEquiv m).symm, Fintype.sum_prod_type]
      simp only [splitBoolEquiv, Equiv.coe_fn_symm_mk, W, Fin.cons_zero, Fin.cons_succ]
      cases s <;> simp [← Finset.mul_sum, hw1s, hw2s]
    have hW_mem : sqDistWeight (Fin.cons s a) W ∈ distSqSet A (Fin.cons s a) := by
      refine ⟨W, ?_, ?_, hW_sum, rfl⟩
      · intro x; dsimp [W]; split_ifs
        · exact mul_nonneg hl1'.le (hw10 _)
        · exact mul_nonneg hl0'.le (hw20 _)
      · intro x hx
        dsimp [W]
        split_ifs with h0s
        · have : w₁ (fun k => x k.succ) = 0 := by
            apply hw1A; intro hmem; apply hx
            have hx' : x = Fin.cons s (fun k => x k.succ) := by
              funext k; refine Fin.cases ?_ ?_ k <;> simp [h0s]
            rw [hx']; exact hAs _ hmem
          simp [this]
        · have h0o : x 0 = !s := by cases hs : s <;> cases hx0 : x 0 <;> simp_all
          have : w₂ (fun k => x k.succ) = 0 := by
            apply hw2A; intro hmem; apply hx
            have hx' : x = Fin.cons (!s) (fun k => x k.succ) := by
              funext k; refine Fin.cases ?_ ?_ k <;> simp [h0o]
            rw [hx']; exact hAo _ hmem
          simp [this]
    have hW_le : sqDistWeight (Fin.cons s a) W ≤
        4 * l ^ 2 + (1 - l) * sqDistWeight a w₁ + l * sqDistWeight a w₂ := by
      unfold sqDistWeight
      rw [Fin.sum_univ_succ]
      have hhead : (signVec (Fin.cons s a) 0 - ∑ x : Fin (m + 1) → Bool, W x * signVec x 0) ^ 2 =
          4 * l ^ 2 := by
        have hsum0 : ∑ x : Fin (m + 1) → Bool, W x * signVec x 0 =
            (1 - l) * (if s then (1 : ℝ) else -1) + l * (if !s then (1 : ℝ) else -1) := by
          rw [← Equiv.sum_comp (splitBoolEquiv m).symm, Fintype.sum_prod_type]
          simp only [splitBoolEquiv, Equiv.coe_fn_symm_mk, W, signVec, Fin.cons_zero, Fin.cons_succ]
          cases s
          · simp [← Finset.mul_sum, hw1s, hw2s]; ring
          · simp [← Finset.mul_sum, hw1s, hw2s]
        rw [hsum0]
        simp only [signVec, Fin.cons_zero]
        cases s <;> (norm_num; ring)
      have htail : ∑ k : Fin m, (signVec (Fin.cons s a) k.succ -
            ∑ x : Fin (m + 1) → Bool, W x * signVec x k.succ) ^ 2 ≤
          (1 - l) * (∑ k : Fin m, (signVec a k - ∑ b, w₁ b * signVec b k) ^ 2) +
          l * (∑ k : Fin m, (signVec a k - ∑ b, w₂ b * signVec b k) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hsumk : ∑ x : Fin (m + 1) → Bool, W x * signVec x k.succ =
            (1 - l) * (∑ b, w₁ b * signVec b k) + l * (∑ b, w₂ b * signVec b k) := by
          rw [← Equiv.sum_comp (splitBoolEquiv m).symm, Fintype.sum_prod_type]
          simp only [splitBoolEquiv, Equiv.coe_fn_symm_mk, W, Fin.cons_zero, Fin.cons_succ]
          have hsc : ∀ (b0 : Bool) (b : Fin m → Bool), signVec (Fin.cons b0 b) k.succ = signVec b k := by
            intro b0 b; simp [signVec]
          simp only [hsc, Fintype.sum_bool]
          cases s
          · simp only [↓reduceIte, Bool.true_eq_false, mul_assoc, ← Finset.mul_sum]
            ring
          · simp only [↓reduceIte, Bool.false_eq_true, mul_assoc, ← Finset.mul_sum]
        rw [hsumk]
        simp only [signVec, Fin.cons_succ]
        set d₁ := (if a k then (1 : ℝ) else -1) - ∑ b, w₁ b * (if b k then (1 : ℝ) else -1)
        set d₂ := (if a k then (1 : ℝ) else -1) - ∑ b, w₂ b * (if b k then (1 : ℝ) else -1)
        have hcomb : (if a k then (1 : ℝ) else -1) -
            ((1 - l) * ∑ b, w₁ b * (if b k then (1 : ℝ) else -1) +
             l * ∑ b, w₂ b * (if b k then (1 : ℝ) else -1)) = (1 - l) * d₁ + l * d₂ := by
          dsimp [d₁, d₂]; ring
        rw [hcomb]
        have hconv : ((1 - l) * d₁ + l * d₂) ^ 2 ≤ (1 - l) * d₁ ^ 2 + l * d₂ ^ 2 := by
          have : (1 - l) * d₁ ^ 2 + l * d₂ ^ 2 - ((1 - l) * d₁ + l * d₂) ^ 2 =
              l * (1 - l) * (d₁ - d₂) ^ 2 := by ring
          nlinarith [mul_nonneg (mul_nonneg hl0'.le hl1'.le) (sq_nonneg (d₁ - d₂))]
        exact hconv
      linarith
    exact le_trans (distSq_le_of_mem hW_mem) hW_le
  have h1' : ∀ r₁ ∈ distSqSet As a,
      (distSq A (Fin.cons s a) - 4 * l ^ 2 - (1 - l) * r₁) / l ≤ distSq Ao a := by
    intro r₁ hr₁
    refine le_csInf (distSqSet_nonempty hAo_ne a) fun r₂ hr₂ => ?_
    rw [div_le_iff₀ hl0']
    linarith [hboth r₁ hr₁ r₂ hr₂]
  have h2' : (distSq A (Fin.cons s a) - 4 * l ^ 2 - l * distSq Ao a) / (1 - l) ≤ distSq As a := by
    refine le_csInf (distSqSet_nonempty hAs_ne a) fun r₁ hr₁ => ?_
    rw [div_le_iff₀ hl1']
    have := (div_le_iff₀ hl0').mp (h1' r₁ hr₁)
    linarith
  have := (div_le_iff₀ hl1').mp h2'
  linarith

/-- Talagrand's master exponential inequality on `{-1, 1}^m`:
`E[exp(dist(x, conv(A))^2 / 16)] ≤ 1 / P(A)`. -/
private lemma talagrand_master (m : ℕ) (A : Finset (Fin m → Bool)) (hA : A.Nonempty) :
    (∑ a : Fin m → Bool, Real.exp (distSq A a / 16)) / (2 : ℝ) ^ m ≤
      (2 : ℝ) ^ m / (A.card : ℝ) := by
  classical
  induction m with
  | zero =>
    have hcard : A.card = 1 := by
      have hsub : A ⊆ Finset.univ := Finset.subset_univ A
      have hle : A.card ≤ 1 := by simpa using Finset.card_le_card hsub
      have hpos : 0 < A.card := Finset.card_pos.mpr hA
      omega
    have h0 : ∀ a : Fin 0 → Bool, distSq A a = 0 := by
      intro a
      apply le_antisymm _ (distSq_nonneg A a)
      obtain ⟨r, hr⟩ := distSqSet_nonempty hA a
      have hr0 : r = 0 := by
        rcases hr with ⟨w, _, _, _, rfl⟩
        simp [sqDistWeight]
      exact hr0 ▸ distSq_le_of_mem hr
    simp [h0, hcard]
  | succ m ih =>
    let A0 : Finset (Fin m → Bool) := Finset.univ.filter fun a => Fin.cons false a ∈ A
    let A1 : Finset (Fin m → Bool) := Finset.univ.filter fun a => Fin.cons true a ∈ A
    have hA_card : (A.card : ℝ) = (A0.card : ℝ) + (A1.card : ℝ) := by
      have hnat : A.card = A0.card + A1.card := by
        have hbij : A.card = (Finset.univ.filter fun p : Bool × (Fin m → Bool) =>
            Fin.cons p.1 p.2 ∈ A).card := by
          refine Finset.card_bij (fun a _ => splitBoolEquiv m a) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitBoolEquiv,
              Equiv.coe_fn_mk]
            convert ha using 1
            exact (splitBoolEquiv m).left_inv a
          · intro a1 _ a2 _ h; exact (splitBoolEquiv m).injective h
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨Fin.cons p.1 p.2, hp, (splitBoolEquiv m).right_inv p⟩
        rw [hbij]
        have hsplit : (Finset.univ.filter fun p : Bool × (Fin m → Bool) =>
            Fin.cons p.1 p.2 ∈ A) =
            (A0.image fun a => (false, a)) ∪ (A1.image fun a => (true, a)) := by
          ext ⟨b, a⟩
          cases b <;> simp [A0, A1]
        rw [hsplit, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, h⟩
        exact Bool.false_ne_true (Prod.mk.inj h).1.symm
      exact_mod_cast hnat
    have hsum_split :
        (∑ a : Fin (m + 1) → Bool, Real.exp (distSq A a / 16)) / (2 : ℝ) ^ (m + 1) =
        ((∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons false a) / 16)) / (2 : ℝ) ^ m +
         (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons true a) / 16)) / (2 : ℝ) ^ m) / 2 := by
      rw [← Equiv.sum_comp (splitBoolEquiv m).symm, Fintype.sum_prod_type]
      simp only [splitBoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, pow_succ]
      ring
    rw [hsum_split]
    have hA0_mem : ∀ b ∈ A0, Fin.cons false b ∈ A := fun b hb => (Finset.mem_filter.mp hb).2
    have hA1_mem : ∀ b ∈ A1, Fin.cons true b ∈ A := fun b hb => (Finset.mem_filter.mp hb).2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have he14 : Real.exp (1 / 4 : ℝ) ≤ 3 := by
      have h1 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ))
        rw [Real.exp_neg] at this
        linarith
      have h2 : Real.exp (1 / 4 : ℝ) ≤ (3 / 4 : ℝ)⁻¹ := by
        have hinv := (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos (1 / 4 : ℝ))) (by norm_num : (0 : ℝ) < 3 / 4)).mpr h1
        rwa [inv_inv] at hinv
      linarith
    by_cases h0ne : A0.Nonempty
    · by_cases h1ne : A1.Nonempty
      · -- Both slices nonempty
        set p₀ : ℝ := (A0.card : ℝ) / (2 : ℝ) ^ m
        set p₁ : ℝ := (A1.card : ℝ) / (2 : ℝ) ^ m
        have hp0 : 0 < p₀ := div_pos (by exact_mod_cast Finset.card_pos.mpr h0ne) hpow_pos
        have hp1 : 0 < p₁ := div_pos (by exact_mod_cast Finset.card_pos.mpr h1ne) hpow_pos
        obtain ⟨l₀, l₁, ⟨hl00, hl01⟩, ⟨hl10, hl11⟩, hineq⟩ := talagrand_step_ineq hp0 hp1
        have hih0 : (∑ a : Fin m → Bool, Real.exp (distSq A0 a / 16)) / (2 : ℝ) ^ m ≤ 1 / p₀ := by
          have := ih A0 h0ne
          simpa [p₀, one_div, inv_div] using this
        have hih1 : (∑ a : Fin m → Bool, Real.exp (distSq A1 a / 16)) / (2 : ℝ) ^ m ≤ 1 / p₁ := by
          have := ih A1 h1ne
          simpa [p₁, one_div, inv_div] using this
        have hslice0 : (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons false a) / 16)) / (2 : ℝ) ^ m ≤
            Real.exp (l₀ ^ 2 / 4) * (1 / p₀) ^ (1 - l₀) * (1 / p₁) ^ l₀ := by
          have hpt : ∀ a : Fin m → Bool,
              Real.exp (distSq A (Fin.cons false a) / 16) ≤
                Real.exp (l₀ ^ 2 / 4) *
                  ((Real.exp (distSq A0 a / 16)) ^ (1 - l₀) * (Real.exp (distSq A1 a / 16)) ^ l₀) := by
            intro a
            have hd := distSq_cons_mix A false a A0 A1 h0ne h1ne hA0_mem hA1_mem hl00 hl01
            rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
          calc (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons false a) / 16)) / (2 : ℝ) ^ m
              ≤ (∑ a : Fin m → Bool, Real.exp (l₀ ^ 2 / 4) *
                  ((Real.exp (distSq A0 a / 16)) ^ (1 - l₀) * (Real.exp (distSq A1 a / 16)) ^ l₀)) /
                  (2 : ℝ) ^ m :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpt a) hpow_pos.le
            _ = Real.exp (l₀ ^ 2 / 4) *
                  ((∑ a : Fin m → Bool, (Real.exp (distSq A0 a / 16)) ^ (1 - l₀) *
                    (Real.exp (distSq A1 a / 16)) ^ l₀) / (2 : ℝ) ^ m) := by
                rw [← Finset.mul_sum, mul_div_assoc]
            _ ≤ Real.exp (l₀ ^ 2 / 4) *
                  (((∑ a : Fin m → Bool, Real.exp (distSq A0 a / 16)) ^ (1 - l₀) *
                    (∑ a : Fin m → Bool, Real.exp (distSq A1 a / 16)) ^ l₀) / (2 : ℝ) ^ m) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact div_le_div_of_nonneg_right
                  (sum_rpow_mul_rpow_le Finset.univ _ _ (fun _ _ => (Real.exp_pos _).le)
                    (fun _ _ => (Real.exp_pos _).le) hl00 hl01) hpow_pos.le
            _ = Real.exp (l₀ ^ 2 / 4) *
                  (((∑ a : Fin m → Bool, Real.exp (distSq A0 a / 16)) / (2 : ℝ) ^ m) ^ (1 - l₀) *
                   ((∑ a : Fin m → Bool, Real.exp (distSq A1 a / 16)) / (2 : ℝ) ^ m) ^ l₀) := by
                congr 1
                rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le,
                  Real.div_rpow (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le]
                have h2m : ((2 : ℝ) ^ m) ^ (1 - l₀) * ((2 : ℝ) ^ m) ^ l₀ = (2 : ℝ) ^ m := by
                  rw [← Real.rpow_add hpow_pos, sub_add_cancel, Real.rpow_one]
                rw [div_mul_div_comm, h2m]
            _ ≤ Real.exp (l₀ ^ 2 / 4) * ((1 / p₀) ^ (1 - l₀) * (1 / p₁) ^ l₀) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact mul_le_mul
                  (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le)
                    hih0 (by linarith))
                  (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le)
                    hih1 hl00)
                  (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le) _)
                  (Real.rpow_nonneg (by positivity) _)
            _ = Real.exp (l₀ ^ 2 / 4) * (1 / p₀) ^ (1 - l₀) * (1 / p₁) ^ l₀ := by ring
        have hslice1 : (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons true a) / 16)) / (2 : ℝ) ^ m ≤
            Real.exp (l₁ ^ 2 / 4) * (1 / p₁) ^ (1 - l₁) * (1 / p₀) ^ l₁ := by
          have hpt : ∀ a : Fin m → Bool,
              Real.exp (distSq A (Fin.cons true a) / 16) ≤
                Real.exp (l₁ ^ 2 / 4) *
                  ((Real.exp (distSq A1 a / 16)) ^ (1 - l₁) * (Real.exp (distSq A0 a / 16)) ^ l₁) := by
            intro a
            have hd := distSq_cons_mix A true a A1 A0 h1ne h0ne hA1_mem hA0_mem hl10 hl11
            rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
          calc (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons true a) / 16)) / (2 : ℝ) ^ m
              ≤ (∑ a : Fin m → Bool, Real.exp (l₁ ^ 2 / 4) *
                  ((Real.exp (distSq A1 a / 16)) ^ (1 - l₁) * (Real.exp (distSq A0 a / 16)) ^ l₁)) /
                  (2 : ℝ) ^ m :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpt a) hpow_pos.le
            _ = Real.exp (l₁ ^ 2 / 4) *
                  ((∑ a : Fin m → Bool, (Real.exp (distSq A1 a / 16)) ^ (1 - l₁) *
                    (Real.exp (distSq A0 a / 16)) ^ l₁) / (2 : ℝ) ^ m) := by
                rw [← Finset.mul_sum, mul_div_assoc]
            _ ≤ Real.exp (l₁ ^ 2 / 4) *
                  (((∑ a : Fin m → Bool, Real.exp (distSq A1 a / 16)) ^ (1 - l₁) *
                    (∑ a : Fin m → Bool, Real.exp (distSq A0 a / 16)) ^ l₁) / (2 : ℝ) ^ m) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact div_le_div_of_nonneg_right
                  (sum_rpow_mul_rpow_le Finset.univ _ _ (fun _ _ => (Real.exp_pos _).le)
                    (fun _ _ => (Real.exp_pos _).le) hl10 hl11) hpow_pos.le
            _ = Real.exp (l₁ ^ 2 / 4) *
                  (((∑ a : Fin m → Bool, Real.exp (distSq A1 a / 16)) / (2 : ℝ) ^ m) ^ (1 - l₁) *
                   ((∑ a : Fin m → Bool, Real.exp (distSq A0 a / 16)) / (2 : ℝ) ^ m) ^ l₁) := by
                congr 1
                rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le,
                  Real.div_rpow (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le]
                have h2m : ((2 : ℝ) ^ m) ^ (1 - l₁) * ((2 : ℝ) ^ m) ^ l₁ = (2 : ℝ) ^ m := by
                  rw [← Real.rpow_add hpow_pos, sub_add_cancel, Real.rpow_one]
                rw [div_mul_div_comm, h2m]
            _ ≤ Real.exp (l₁ ^ 2 / 4) * ((1 / p₁) ^ (1 - l₁) * (1 / p₀) ^ l₁) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact mul_le_mul
                  (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le)
                    hih1 (by linarith))
                  (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le)
                    hih0 hl10)
                  (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpow_pos.le) _)
                  (Real.rpow_nonneg (by positivity) _)
            _ = Real.exp (l₁ ^ 2 / 4) * (1 / p₁) ^ (1 - l₁) * (1 / p₀) ^ l₁ := by ring
        have hrhs : 2 / (p₀ + p₁) = (2 : ℝ) ^ (m + 1) / (A.card : ℝ) := by
          have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
          dsimp [p₀, p₁]
          rw [pow_succ, hA_card]
          field_simp [hpow_pos.ne']
        linarith
      · -- A1 empty, A0 nonempty
        have hA1_0 : A1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1ne
        have hAcard_eq : (A.card : ℝ) = (A0.card : ℝ) := by
          rw [hA_card, hA1_0, Finset.card_empty, Nat.cast_zero, add_zero]
        have h0_le : ∀ a, Real.exp (distSq A (Fin.cons false a) / 16) ≤ Real.exp (distSq A0 a / 16) := by
          intro a
          have hd := distSq_cons_single' A false false a A0 h0ne hA0_mem
          rw [if_pos rfl] at hd
          exact Real.exp_le_exp.mpr (by linarith)
        have h1_le : ∀ a, Real.exp (distSq A (Fin.cons true a) / 16) ≤
            Real.exp (1 / 4 : ℝ) * Real.exp (distSq A0 a / 16) := by
          intro a
          have hd := distSq_cons_single' A true false a A0 h0ne hA0_mem
          rw [← Real.exp_add]
          rw [if_neg (by decide : true ≠ false)] at hd
          exact Real.exp_le_exp.mpr (by linarith)
        have hih0 := ih A0 h0ne
        have hsum0 : (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons false a) / 16)) / (2 : ℝ) ^ m ≤
            (2 : ℝ) ^ m / (A0.card : ℝ) :=
          le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h0_le a) hpow_pos.le) hih0
        have hsum1 : (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons true a) / 16)) / (2 : ℝ) ^ m ≤
            Real.exp (1 / 4 : ℝ) * ((2 : ℝ) ^ m / (A0.card : ℝ)) := by
          calc (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons true a) / 16)) / (2 : ℝ) ^ m
              ≤ (∑ a : Fin m → Bool, Real.exp (1 / 4 : ℝ) * Real.exp (distSq A0 a / 16)) / (2 : ℝ) ^ m :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h1_le a) hpow_pos.le
            _ = Real.exp (1 / 4 : ℝ) * ((∑ a : Fin m → Bool, Real.exp (distSq A0 a / 16)) / (2 : ℝ) ^ m) := by
                rw [← Finset.mul_sum, mul_div_assoc]
            _ ≤ Real.exp (1 / 4 : ℝ) * ((2 : ℝ) ^ m / (A0.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hih0 (Real.exp_pos _).le
        have hqpos : 0 ≤ (2 : ℝ) ^ m / (A0.card : ℝ) :=
          div_nonneg hpow_pos.le (Nat.cast_nonneg _)
        rw [hAcard_eq, pow_succ]
        have hrhs : (2 : ℝ) ^ m * 2 / (A0.card : ℝ) = 2 * ((2 : ℝ) ^ m / (A0.card : ℝ)) := by ring
        rw [hrhs]
        nlinarith
    · -- A0 empty, so A1 must be nonempty
      have hA0_0 : A0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0ne
      have h1ne : A1.Nonempty := by
        by_contra h1e
        have hA1_0 : A1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1e
        have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
        rw [hA0_0, hA1_0, Finset.card_empty, Nat.cast_zero, add_zero] at hA_card
        linarith
      have hAcard_eq : (A.card : ℝ) = (A1.card : ℝ) := by
        rw [hA_card, hA0_0, Finset.card_empty, Nat.cast_zero, zero_add]
      have h1_le : ∀ a, Real.exp (distSq A (Fin.cons true a) / 16) ≤ Real.exp (distSq A1 a / 16) := by
        intro a
        have hd := distSq_cons_single' A true true a A1 h1ne hA1_mem
        rw [if_pos rfl] at hd
        exact Real.exp_le_exp.mpr (by linarith)
      have h0_le : ∀ a, Real.exp (distSq A (Fin.cons false a) / 16) ≤
          Real.exp (1 / 4 : ℝ) * Real.exp (distSq A1 a / 16) := by
        intro a
        have hd := distSq_cons_single' A false true a A1 h1ne hA1_mem
        rw [← Real.exp_add]
        rw [if_neg (by decide : false ≠ true)] at hd
        exact Real.exp_le_exp.mpr (by linarith)
      have hih1 := ih A1 h1ne
      have hsum1 : (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons true a) / 16)) / (2 : ℝ) ^ m ≤
          (2 : ℝ) ^ m / (A1.card : ℝ) :=
        le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h1_le a) hpow_pos.le) hih1
      have hsum0 : (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons false a) / 16)) / (2 : ℝ) ^ m ≤
          Real.exp (1 / 4 : ℝ) * ((2 : ℝ) ^ m / (A1.card : ℝ)) := by
        calc (∑ a : Fin m → Bool, Real.exp (distSq A (Fin.cons false a) / 16)) / (2 : ℝ) ^ m
            ≤ (∑ a : Fin m → Bool, Real.exp (1 / 4 : ℝ) * Real.exp (distSq A1 a / 16)) / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h0_le a) hpow_pos.le
          _ = Real.exp (1 / 4 : ℝ) * ((∑ a : Fin m → Bool, Real.exp (distSq A1 a / 16)) / (2 : ℝ) ^ m) := by
              rw [← Finset.mul_sum, mul_div_assoc]
          _ ≤ Real.exp (1 / 4 : ℝ) * ((2 : ℝ) ^ m / (A1.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hih1 (Real.exp_pos _).le
      have hqpos : 0 ≤ (2 : ℝ) ^ m / (A1.card : ℝ) :=
        div_nonneg hpow_pos.le (Nat.cast_nonneg _)
      rw [hAcard_eq, pow_succ]
      have hrhs : (2 : ℝ) ^ m * 2 / (A1.card : ℝ) = 2 * ((2 : ℝ) ^ m / (A1.card : ℝ)) := by ring
      rw [hrhs]
      nlinarith

/-- Existence of a median on a nonempty finite type. -/
private lemma exists_median {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ M : ℝ,
      (Fintype.card α : ℝ) / 2 ≤ ((Finset.univ.filter fun a => f a ≤ M).card : ℝ) ∧
      (Fintype.card α : ℝ) / 2 ≤ ((Finset.univ.filter fun a => M ≤ f a).card : ℝ) := by
  classical
  let vals : Finset ℝ := Finset.univ.image f
  let good : Finset ℝ := vals.filter fun M =>
    (Fintype.card α : ℝ) / 2 ≤ ((Finset.univ.filter fun a => f a ≤ M).card : ℝ)
  have hgood_ne : good.Nonempty := by
    have hvals_ne : vals.Nonempty := Finset.univ_nonempty.image f
    obtain ⟨M, hMvals, hMmax⟩ := Finset.exists_max_image vals id hvals_ne
    refine ⟨M, Finset.mem_filter.mpr ⟨hMvals, ?_⟩⟩
    have hall : Finset.univ.filter (fun a => f a ≤ M) = Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hMmax (f a) (Finset.mem_image_of_mem f (Finset.mem_univ a))
    rw [hall, Finset.card_univ]
    have hpos : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨M, hMgood, hMmin⟩ := Finset.exists_min_image good id hgood_ne
  refine ⟨M, (Finset.mem_filter.mp hMgood).2, ?_⟩
  let strict : Finset α := Finset.univ.filter fun a => f a < M
  have hstrict_lt : (strict.card : ℝ) < (Fintype.card α : ℝ) / 2 := by
    by_cases hs : strict.Nonempty
    · obtain ⟨a₀, ha₀, ha₀max⟩ := Finset.exists_max_image strict f hs
      have hfa0_lt : f a₀ < M := (Finset.mem_filter.mp ha₀).2
      have hfa0_not : f a₀ ∉ good := fun hmem => not_lt_of_ge (hMmin (f a₀) hmem) hfa0_lt
      have hsub : strict ⊆ Finset.univ.filter fun a => f a ≤ f a₀ := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha₀max a ha
      have hlt_card : ((Finset.univ.filter fun a => f a ≤ f a₀).card : ℝ) < (Fintype.card α : ℝ) / 2 := by
        by_contra hge
        push Not at hge
        exact hfa0_not (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ a₀), hge⟩)
      have hle_card : (strict.card : ℝ) ≤ ((Finset.univ.filter fun a => f a ≤ f a₀).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    · have h0 : strict = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      rw [h0, Finset.card_empty, Nat.cast_zero]
      have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
      linarith
  have hcompl : strict.card + (Finset.univ.filter fun a => M ≤ f a).card = Fintype.card α := by
    have hunion : strict ∪ (Finset.univ.filter fun a => M ≤ f a) = Finset.univ := by
      ext a
      simp only [strict, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge (f a) M
    have hdisj : Disjoint strict (Finset.univ.filter fun a => M ≤ f a) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [strict, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hcast : (strict.card : ℝ) + ((Finset.univ.filter fun a => M ≤ f a).card : ℝ) =
      (Fintype.card α : ℝ) := by exact_mod_cast hcompl
  linarith

/-- Convex 1-Lipschitz separation via `distSq`. -/
private lemma sq_sub_le_distSq {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F)
    (hlip : ∀ u v, (F u - F v) ^ 2 ≤ ∑ k : Fin m, (u k - v k) ^ 2)
    {A : Finset (Fin m → Bool)} (hA : A.Nonempty) {B : ℝ}
    (hAB : ∀ b ∈ A, F (signVec b) ≤ B) {a : Fin m → Bool} (ha : B ≤ F (signVec a)) :
    (F (signVec a) - B) ^ 2 ≤ distSq A a := by
  classical
  refine le_csInf (distSqSet_nonempty hA a) ?_
  rintro r ⟨w, hw0, hwA, hw1, rfl⟩
  let y : Fin m → ℝ := ∑ b : Fin m → Bool, w b • signVec b
  have hyk : ∀ k : Fin m, y k = ∑ b : Fin m → Bool, w b * signVec b k := by
    intro k
    simp [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hFy_le : F y ≤ B := by
    have hmap := hconv.map_sum_le (t := Finset.univ) (w := w) (p := signVec)
      (fun b _ => hw0 b) hw1 (fun _ _ => Set.mem_univ _)
    have hsum_le : ∑ b : Fin m → Bool, w b * F (signVec b) ≤ B := by
      calc ∑ b : Fin m → Bool, w b * F (signVec b)
          ≤ ∑ b : Fin m → Bool, w b * B := by
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases hb : b ∈ A
            · exact mul_le_mul_of_nonneg_left (hAB b hb) (hw0 b)
            · simp [hwA b hb]
        _ = (∑ b : Fin m → Bool, w b) * B := (Finset.sum_mul _ _ _).symm
        _ = B := by rw [hw1, one_mul]
    exact le_trans (by simpa [y, smul_eq_mul] using hmap) hsum_le
  have hdiff : 0 ≤ F (signVec a) - B := sub_nonneg.mpr ha
  have hdiff_le : F (signVec a) - B ≤ F (signVec a) - F y := by linarith
  calc (F (signVec a) - B) ^ 2
      ≤ (F (signVec a) - F y) ^ 2 := by nlinarith
    _ ≤ ∑ k : Fin m, (signVec a k - y k) ^ 2 := hlip (signVec a) y
    _ = sqDistWeight a w := by
        unfold sqDistWeight
        refine Finset.sum_congr rfl fun k _ => by rw [hyk k]

/-- Two-sided tail concentration around a median `M`. -/
private lemma median_two_sided_tail {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F)
    (hlip : ∀ u v, (F u - F v) ^ 2 ≤ ∑ k : Fin m, (u k - v k) ^ 2)
    {M : ℝ}
    (hMle : (2 : ℝ) ^ m / 2 ≤ ((Finset.univ.filter fun a : Fin m → Bool => F (signVec a) ≤ M).card : ℝ))
    (hMge : (2 : ℝ) ^ m / 2 ≤ ((Finset.univ.filter fun a : Fin m → Bool => M ≤ F (signVec a)).card : ℝ))
    {s : ℝ} (hs : 0 ≤ s) :
    ((Finset.univ.filter fun a : Fin m → Bool => s < |F (signVec a) - M|).card : ℝ) ≤
      4 * Real.exp (-s ^ 2 / 16) * (2 : ℝ) ^ m := by
  classical
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  -- Upper tail
  have hupper : ((Finset.univ.filter fun a : Fin m → Bool => M + s < F (signVec a)).card : ℝ) ≤
      2 * Real.exp (-s ^ 2 / 16) * (2 : ℝ) ^ m := by
    let A := Finset.univ.filter fun a : Fin m → Bool => F (signVec a) ≤ M
    have hA_ne : A.Nonempty := by
      apply Finset.card_pos.mp
      have : (0 : ℝ) < (A.card : ℝ) := by linarith
      exact_mod_cast this
    have hmast := talagrand_master m A hA_ne
    let U := Finset.univ.filter fun a : Fin m → Bool => M + s < F (signVec a)
    have hmarkov : (U.card : ℝ) * Real.exp (s ^ 2 / 16) ≤
        ∑ a : Fin m → Bool, Real.exp (distSq A a / 16) := by
      calc (U.card : ℝ) * Real.exp (s ^ 2 / 16)
          = ∑ _a ∈ U, Real.exp (s ^ 2 / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ U, Real.exp (distSq A a / 16) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha' : M + s < F (signVec a) := (Finset.mem_filter.mp ha).2
            have hsq := sq_sub_le_distSq hconv hlip hA_ne
              (fun b hb => (Finset.mem_filter.mp hb).2) (by linarith)
            have hs2 : s ^ 2 ≤ distSq A a := by nlinarith
            exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ ∑ a : Fin m → Bool, Real.exp (distSq A a / 16) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hdiv : (U.card : ℝ) * Real.exp (s ^ 2 / 16) / (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m / (A.card : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hmarkov hpow_pos.le) hmast
    have hAinv : (2 : ℝ) ^ m / (A.card : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h1 : (U.card : ℝ) * Real.exp (s ^ 2 / 16) ≤ 2 * (2 : ℝ) ^ m := by
      have := le_trans hdiv hAinv
      rwa [div_le_iff₀ hpow_pos] at this
    have h2 : (U.card : ℝ) ≤ 2 * (2 : ℝ) ^ m * Real.exp (-s ^ 2 / 16) := by
      have hexp : Real.exp (s ^ 2 / 16) * Real.exp (-s ^ 2 / 16) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-s ^ 2 / 16)).le
      calc (U.card : ℝ) = (U.card : ℝ) * (Real.exp (s ^ 2 / 16) * Real.exp (-s ^ 2 / 16)) := by
            rw [hexp, mul_one]
        _ = (U.card : ℝ) * Real.exp (s ^ 2 / 16) * Real.exp (-s ^ 2 / 16) := by ring
        _ ≤ 2 * (2 : ℝ) ^ m * Real.exp (-s ^ 2 / 16) := hmul
    linarith
  -- Lower tail
  have hlower : ((Finset.univ.filter fun a : Fin m → Bool => F (signVec a) < M - s).card : ℝ) ≤
      2 * Real.exp (-s ^ 2 / 16) * (2 : ℝ) ^ m := by
    let B := Finset.univ.filter fun a : Fin m → Bool => F (signVec a) < M - s
    by_cases hB_ne : B.Nonempty
    · have hmast := talagrand_master m B hB_ne
      let G := Finset.univ.filter fun a : Fin m → Bool => M ≤ F (signVec a)
      have hmarkov : (G.card : ℝ) * Real.exp (s ^ 2 / 16) ≤
          ∑ a : Fin m → Bool, Real.exp (distSq B a / 16) := by
        calc (G.card : ℝ) * Real.exp (s ^ 2 / 16)
            = ∑ _a ∈ G, Real.exp (s ^ 2 / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ G, Real.exp (distSq B a / 16) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha' : M ≤ F (signVec a) := (Finset.mem_filter.mp ha).2
              have hsq := sq_sub_le_distSq hconv hlip hB_ne
                (fun b hb => (Finset.mem_filter.mp hb).2.le) (by linarith)
              have hs2 : s ^ 2 ≤ distSq B a := by nlinarith
              exact Real.exp_le_exp.mpr (by linarith)
          _ ≤ ∑ a : Fin m → Bool, Real.exp (distSq B a / 16) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      have hdiv : (G.card : ℝ) * Real.exp (s ^ 2 / 16) / (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m / (B.card : ℝ) :=
        le_trans (div_le_div_of_nonneg_right hmarkov hpow_pos.le) hmast
      have hGge : Real.exp (s ^ 2 / 16) / 2 ≤ (G.card : ℝ) * Real.exp (s ^ 2 / 16) / (2 : ℝ) ^ m := by
        have hmul := mul_le_mul_of_nonneg_right hMge (Real.exp_pos (s ^ 2 / 16)).le
        have hdiv' := div_le_div_of_nonneg_right hmul hpow_pos.le
        have hlhs : (2 : ℝ) ^ m / 2 * Real.exp (s ^ 2 / 16) / (2 : ℝ) ^ m = Real.exp (s ^ 2 / 16) / 2 := by
          field_simp [hpow_pos.ne']
        linarith
      have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB_ne
      have hcomb : Real.exp (s ^ 2 / 16) / 2 ≤ (2 : ℝ) ^ m / (B.card : ℝ) := le_trans hGge hdiv
      have h1 : (B.card : ℝ) * Real.exp (s ^ 2 / 16) ≤ 2 * (2 : ℝ) ^ m := by
        have := (le_div_iff₀ hBpos).mp hcomb
        linarith
      have h2 : (B.card : ℝ) ≤ 2 * (2 : ℝ) ^ m * Real.exp (-s ^ 2 / 16) := by
        have hexp : Real.exp (s ^ 2 / 16) * Real.exp (-s ^ 2 / 16) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-s ^ 2 / 16)).le
        calc (B.card : ℝ) = (B.card : ℝ) * (Real.exp (s ^ 2 / 16) * Real.exp (-s ^ 2 / 16)) := by
              rw [hexp, mul_one]
          _ = (B.card : ℝ) * Real.exp (s ^ 2 / 16) * Real.exp (-s ^ 2 / 16) := by ring
          _ ≤ 2 * (2 : ℝ) ^ m * Real.exp (-s ^ 2 / 16) := hmul
      linarith
    · have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB_ne
      change (B.card : ℝ) ≤ _
      rw [h0, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Combine upper and lower tails
  have hsub : (Finset.univ.filter fun a : Fin m → Bool => s < |F (signVec a) - M|) ⊆
      (Finset.univ.filter fun a : Fin m → Bool => M + s < F (signVec a)) ∪
      (Finset.univ.filter fun a : Fin m → Bool => F (signVec a) < M - s) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases lt_or_ge (F (signVec a) - M) 0 with hlt | hge
    · right; rw [abs_of_neg hlt] at ha; linarith
    · left; rw [abs_of_nonneg hge] at ha; linarith
  have hcard_le : ((Finset.univ.filter fun a : Fin m → Bool => s < |F (signVec a) - M|).card : ℝ) ≤
      ((Finset.univ.filter fun a : Fin m → Bool => M + s < F (signVec a)).card : ℝ) +
      ((Finset.univ.filter fun a : Fin m → Bool => F (signVec a) < M - s).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  linarith

/-- Bounding `|E[F] - M| ≤ 20` via discrete layer-cake with step size 4. -/
private lemma mean_sub_median_le {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F)
    (hlip : ∀ u v, (F u - F v) ^ 2 ≤ ∑ k : Fin m, (u k - v k) ^ 2)
    {M : ℝ}
    (hMle : (2 : ℝ) ^ m / 2 ≤ ((Finset.univ.filter fun a : Fin m → Bool => F (signVec a) ≤ M).card : ℝ))
    (hMge : (2 : ℝ) ^ m / 2 ≤ ((Finset.univ.filter fun a : Fin m → Bool => M ≤ F (signVec a)).card : ℝ)) :
    |(∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m - M| ≤ 20 := by
  classical
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
    simp
  have hmean_sub : (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m - M =
      (∑ b : Fin m → Bool, (F (signVec b) - M)) / (2 : ℝ) ^ m := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, sub_div,
      mul_div_cancel_left₀ M hpow_pos.ne']
  rw [hmean_sub, abs_div, abs_of_pos hpow_pos]
  have habs_le : |∑ b : Fin m → Bool, (F (signVec b) - M)| ≤
      ∑ b : Fin m → Bool, |F (signVec b) - M| := Finset.abs_sum_le_sum_abs _ _
  -- Choose N ≥ max_b |F(signVec b) - M| / 4
  obtain ⟨bmax, _, hbmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → Bool))
    (fun b => |F (signVec b) - M|) Finset.univ_nonempty
  obtain ⟨N, hN⟩ := exists_nat_gt (|F (signVec bmax) - M| / 4)
  have hpt : ∀ b : Fin m → Bool,
      |F (signVec b) - M| ≤
        4 + 4 * ∑ k ∈ Finset.Icc 1 N, (if (4 * (k : ℝ)) < |F (signVec b) - M| then (1 : ℝ) else 0) := by
    intro b
    set z := |F (signVec b) - M|
    have hz_lt : z < 4 * (N : ℝ) := by
      have h1 : z ≤ |F (signVec bmax) - M| := hbmax b (Finset.mem_univ b)
      linarith
    set K := Nat.floor (z / 4)
    have hK_le : 4 * (K : ℝ) ≤ z := by
      have hz0 : 0 ≤ z / 4 := div_nonneg (abs_nonneg (F (signVec b) - M)) (by norm_num : (0 : ℝ) ≤ 4)
      have := Nat.floor_le hz0
      linarith
    have hK_gt : z < 4 * ((K : ℝ) + 1) := by
      have := Nat.lt_floor_add_one (z / 4)
      linarith
    have hKN : K ≤ N := by
      have hlt : (K : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast hlt.le
    by_cases hK0 : K = 0
    · have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (if (4 * (k : ℝ)) < z then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hz4 : z < 4 := by simpa [hK0] using hK_gt
      linarith
    · have hK_sub : Finset.Icc 1 (K - 1) ⊆ (Finset.Icc 1 N).filter fun k => 4 * (k : ℝ) < z := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        refine ⟨⟨hk.1, by omega⟩, ?_⟩
        have hklt : (k : ℝ) < (K : ℝ) := by exact_mod_cast (show k < K by omega)
        linarith
      -- Wait: if z = 4 * K, then k = K doesn't satisfy strict <, so we need K - 1 terms: 4 + 4*(K-1) = 4*K = z;
      -- if z > 4 * K, then k = K ALSO satisfies strict <, so K terms: 4 + 4*K ≥ z!
      by_cases hzeq : z = 4 * (K : ℝ)
      · have hsum_ge : ((K - 1 : ℕ) : ℝ) ≤
            ∑ k ∈ Finset.Icc 1 N, (if (4 * (k : ℝ)) < z then (1 : ℝ) else 0) := by
          rw [Finset.sum_boole]
          have hcard_ge := Finset.card_le_card hK_sub
          rw [Nat.card_Icc] at hcard_ge
          have : (K - 1 + 1 - 1) = K - 1 := by omega
          rw [this] at hcard_ge
          exact_mod_cast hcard_ge
        have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        linarith
      · have hz_gt : 4 * (K : ℝ) < z := lt_of_le_of_ne hK_le (Ne.symm hzeq)
        have hK_sub' : Finset.Icc 1 K ⊆ (Finset.Icc 1 N).filter fun k => 4 * (k : ℝ) < z := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          refine ⟨⟨hk.1, le_trans hk.2 hKN⟩, ?_⟩
          have hkle : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2
          linarith
        have hsum_ge : (K : ℝ) ≤
            ∑ k ∈ Finset.Icc 1 N, (if (4 * (k : ℝ)) < z then (1 : ℝ) else 0) := by
          rw [Finset.sum_boole]
          have hcard_ge := Finset.card_le_card hK_sub'
          rw [Nat.card_Icc] at hcard_ge
          have : K + 1 - 1 = K := by omega
          rw [this] at hcard_ge
          exact_mod_cast hcard_ge
        linarith
  have hsum_le : ∑ b : Fin m → Bool, |F (signVec b) - M| ≤
      4 * (2 : ℝ) ^ m + 4 * ∑ k ∈ Finset.Icc 1 N,
        ((Finset.univ.filter fun b : Fin m → Bool => 4 * (k : ℝ) < |F (signVec b) - M|).card : ℝ) := by
    calc ∑ b : Fin m → Bool, |F (signVec b) - M|
        ≤ ∑ b : Fin m → Bool,
            (4 + 4 * ∑ k ∈ Finset.Icc 1 N,
              (if (4 * (k : ℝ)) < |F (signVec b) - M| then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun b _ => hpt b
      _ = 4 * (2 : ℝ) ^ m + 4 * ∑ k ∈ Finset.Icc 1 N,
            ∑ b : Fin m → Bool, (if (4 * (k : ℝ)) < |F (signVec b) - M| then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
            ← Finset.mul_sum, Finset.sum_comm]
          ring
      _ = 4 * (2 : ℝ) ^ m + 4 * ∑ k ∈ Finset.Icc 1 N,
            ((Finset.univ.filter fun b : Fin m → Bool => 4 * (k : ℝ) < |F (signVec b) - M|).card : ℝ) := by
          congr 2
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_boole]
  have htail_sum : ∑ k ∈ Finset.Icc 1 N,
      ((Finset.univ.filter fun b : Fin m → Bool => 4 * (k : ℝ) < |F (signVec b) - M|).card : ℝ) ≤
      4 * (2 : ℝ) ^ m := by
    have hstep : ∀ k ∈ Finset.Icc 1 N,
        ((Finset.univ.filter fun b : Fin m → Bool => 4 * (k : ℝ) < |F (signVec b) - M|).card : ℝ) ≤
          4 * (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hmt := median_two_sided_tail hconv hlip hMle hMge (s := 4 * (k : ℝ)) (by positivity)
      have hexp_le : Real.exp (-(4 * (k : ℝ)) ^ 2 / 16) ≤ (1 / 2 : ℝ) ^ k := by
        have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith
        have h1 : -(4 * (k : ℝ)) ^ 2 / 16 ≤ -(k : ℝ) := by linarith
        have h2 : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
          have hbase : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
            have := Real.add_one_le_exp (1 : ℝ)
            rw [Real.exp_neg]
            have hinv := inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2) |>.mpr (by linarith)
            simpa using hinv
          calc Real.exp (-(k : ℝ)) = Real.exp ((k : ℝ) * (-1 : ℝ)) := by congr 1; ring
            _ = (Real.exp (-1 : ℝ)) ^ k := by rw [Real.exp_nat_mul]
            _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hbase k
        exact le_trans (Real.exp_le_exp.mpr h1) h2
      calc ((Finset.univ.filter fun b : Fin m → Bool => 4 * (k : ℝ) < |F (signVec b) - M|).card : ℝ)
          ≤ 4 * Real.exp (-(4 * (k : ℝ)) ^ 2 / 16) * (2 : ℝ) ^ m := hmt
        _ ≤ 4 * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ m := by
            have h42 : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ m := by positivity
            nlinarith
        _ = 4 * (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k := by ring
    have hgeom : ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k ≤ 1 := by
      have hsub : Finset.Icc 1 N ⊆ (Finset.range N).image (· + 1) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨k - 1, by omega, by omega⟩
      calc ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k
          ≤ ∑ k ∈ (Finset.range N).image (· + 1), (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
            rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
        _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ N - 1) / ((1 / 2 : ℝ) - 1)) := by
            rw [geom_sum_eq (by norm_num)]
        _ = 1 - (1 / 2 : ℝ) ^ N := by ring
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]
    calc ∑ k ∈ Finset.Icc 1 N,
            ((Finset.univ.filter fun b : Fin m → Bool => 4 * (k : ℝ) < |F (signVec b) - M|).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 N, (4 * (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum hstep
      _ = 4 * (2 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * (2 : ℝ) ^ m := mul_one _
  have htot : |∑ b : Fin m → Bool, (F (signVec b) - M)| ≤ 20 * (2 : ℝ) ^ m := by linarith
  exact (div_le_iff₀ hpow_pos).mpr htot

end TalagrandProof

end OMA.R_mo_188161_R2

theorem OMA.solution : OMA.R_mo_188161_R2.H1 := by
  open OMA.R_mo_188161_R2 in
  refine ⟨Real.exp 25, 1 / 64, Real.exp_pos 25, by norm_num, ?_⟩
  intro m F hconv hlip t ht
  classical
  obtain ⟨M, hMle', hMge'⟩ := exists_median (fun a : Fin m → Bool => F (signVec a))
  have hcard2 : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    simp
  have hMle : (2 : ℝ) ^ m / 2 ≤ ((Finset.univ.filter fun a : Fin m → Bool => F (signVec a) ≤ M).card : ℝ) := by
    simpa [hcard2] using hMle'
  have hMge : (2 : ℝ) ^ m / 2 ≤ ((Finset.univ.filter fun a : Fin m → Bool => M ≤ F (signVec a)).card : ℝ) := by
    simpa [hcard2] using hMge'
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  by_cases ht40 : t ≤ 40
  · have hcard_le : ((Finset.univ.filter (fun a : Fin m → Bool =>
        t < |F (signVec a) - (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m|)).card : ℝ) ≤
        (2 : ℝ) ^ m := by
      have hnat := Finset.card_le_univ
        (Finset.univ.filter (fun a : Fin m → Bool =>
          t < |F (signVec a) - (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m|))
      have hcast : ((Finset.univ.filter (fun a : Fin m → Bool =>
          t < |F (signVec a) - (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m|)).card : ℝ) ≤
          (Fintype.card (Fin m → Bool) : ℝ) := by exact_mod_cast hnat
      rwa [hcard2] at hcast
    have hexp_ge : 1 ≤ Real.exp 25 * Real.exp (-(1 / 64 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      have harg : 0 ≤ 25 + -(1 / 64 : ℝ) * t ^ 2 := by nlinarith
      exact Real.one_le_exp harg
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hpow_pos.le
    change ((Finset.univ.filter (fun a : Fin m → Bool =>
        t < |F (signVec a) - (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m|)).card : ℝ) ≤
        Real.exp 25 * Real.exp (-(1 / 64 : ℝ) * t ^ 2) * (2 : ℝ) ^ m
    linarith
  · push Not at ht40
    have hmean := mean_sub_median_le hconv hlip hMle hMge
    have hsub : (Finset.univ.filter (fun a : Fin m → Bool =>
        t < |F (signVec a) - (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m|)) ⊆
        (Finset.univ.filter (fun a : Fin m → Bool => t / 2 < |F (signVec a) - M|)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have htri : |F (signVec a) - (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m| ≤
          |F (signVec a) - M| + |(∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m - M| := by
        have h1 : F (signVec a) - (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m =
            (F (signVec a) - M) - ((∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m - M) := by ring
        rw [h1]
        exact abs_sub _ _
      linarith
    have hcard_le : ((Finset.univ.filter (fun a : Fin m → Bool =>
        t < |F (signVec a) - (∑ b : Fin m → Bool, F (signVec b)) / (2 : ℝ) ^ m|)).card : ℝ) ≤
        ((Finset.univ.filter (fun a : Fin m → Bool => t / 2 < |F (signVec a) - M|)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hmt := median_two_sided_tail hconv hlip hMle hMge (s := t / 2) (by linarith)
    have h4le : (4 : ℝ) ≤ Real.exp 25 := by
      have := Real.add_one_le_exp (25 : ℝ)
      linarith
    have harg_eq : -(t / 2) ^ 2 / 16 = -(1 / 64 : ℝ) * t ^ 2 := by ring
    rw [harg_eq] at hmt
    have hfinal : 4 * Real.exp (-(1 / 64 : ℝ) * t ^ 2) * (2 : ℝ) ^ m ≤
        Real.exp 25 * Real.exp (-(1 / 64 : ℝ) * t ^ 2) * (2 : ℝ) ^ m := by
      have hpos : 0 ≤ Real.exp (-(1 / 64 : ℝ) * t ^ 2) * (2 : ℝ) ^ m := by positivity
      nlinarith
    exact le_trans hcard_le (le_trans hmt hfinal)

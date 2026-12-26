import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1.H2`:
finite-space independent random subsampling of `A k ⊆ U k` with probabilities `q k`.
On the finite product space `Ω = (ι × Fin n) → Bool` weighted by the independent
Bernoulli product measure, each of the four Stage-A/B/C statistics decomposes into a sum
of functions with pairwise disjoint coordinate supports. Hoeffding's MGF bound plus a
union bound yields a witness `ω` satisfying all strict concentration bounds simultaneously.
-/

namespace OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1_H2

open Finset SimpleGraph Real
open scoped Classical

private lemma hoeffding_mgf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    (1 - p) * exp (-p * s) + p * exp ((1 - p) * s) ≤ exp (s ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp only [sub_zero, one_mul, neg_zero, zero_mul, exp_zero, add_zero]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp only [sub_self, zero_mul, one_mul, exp_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  let g : ℝ → ℝ := fun x => (1 - p) * exp (-p * x) + p * exp ((1 - p) * x)
  have hg_pos : ∀ x, 0 < g x := fun x => by dsimp only [g]; positivity
  let q : ℝ → ℝ := fun x => p * exp ((1 - p) * x) / g x
  have hq0 : ∀ x, 0 ≤ q x := fun x => by dsimp only [q]; have := hg_pos x; positivity
  have hq1 : ∀ x, q x ≤ 1 := fun x => by
    dsimp only [q]
    rw [div_le_one (hg_pos x)]
    dsimp only [g]
    have hnonneg : 0 ≤ (1 - p) * exp (-p * x) := by positivity
    linarith
  have hg_deriv : ∀ x, HasDerivAt g (g x * (q x - p)) x := by
    intro x
    have h1 : HasDerivAt (fun t => -p * t) (-p) x := by
      simpa using (hasDerivAt_id x).const_mul (-p)
    have h2 : HasDerivAt (fun t => (1 - p) * t) (1 - p) x := by
      simpa using (hasDerivAt_id x).const_mul (1 - p)
    have h3 : HasDerivAt (fun t => (1 - p) * exp (-p * t)) ((1 - p) * (exp (-p * x) * (-p))) x :=
      (h1.exp).const_mul (1 - p)
    have h4 : HasDerivAt (fun t => p * exp ((1 - p) * t)) (p * (exp ((1 - p) * x) * (1 - p))) x :=
      (h2.exp).const_mul p
    have hsum : HasDerivAt g
        ((1 - p) * (exp (-p * x) * (-p)) + p * (exp ((1 - p) * x) * (1 - p))) x := h3.add h4
    have heq : (1 - p) * (exp (-p * x) * (-p)) + p * (exp ((1 - p) * x) * (1 - p)) =
        g x * (q x - p) := by
      have hne : g x ≠ 0 := (hg_pos x).ne'
      dsimp only [q]
      field_simp [hne]
      dsimp only [g]
      ring
    rwa [heq] at hsum
  have hlog_deriv : ∀ x, HasDerivAt (fun t => Real.log (g t)) (q x - p) x := by
    intro x
    have hne : g x ≠ 0 := (hg_pos x).ne'
    have h := (hg_deriv x).log hne
    have heq : g x * (q x - p) / g x = q x - p := mul_div_cancel_left₀ (q x - p) hne
    rwa [heq] at h
  have hq_deriv : ∀ x, HasDerivAt q (q x * (1 - q x)) x := by
    intro x
    have hne : g x ≠ 0 := (hg_pos x).ne'
    have hnum : HasDerivAt (fun t => p * exp ((1 - p) * t))
        (p * (exp ((1 - p) * x) * (1 - p))) x := by
      have h2 : HasDerivAt (fun t => (1 - p) * t) (1 - p) x := by
        simpa using (hasDerivAt_id x).const_mul (1 - p)
      exact (h2.exp).const_mul p
    have hdiv := hnum.div (hg_deriv x) hne
    have heq : (p * (exp ((1 - p) * x) * (1 - p)) * g x -
        p * exp ((1 - p) * x) * (g x * (q x - p))) / g x ^ 2 = q x * (1 - q x) := by
      have hqg : g x * q x = p * exp ((1 - p) * x) := mul_div_cancel₀ _ hne
      have hsqne : g x ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [div_eq_iff hsqne]
      calc
        p * (exp ((1 - p) * x) * (1 - p)) * g x -
            p * exp ((1 - p) * x) * (g x * (q x - p))
            = (g x * q x) * (1 - p) * g x - (g x * q x) * (g x * (q x - p)) := by
              have h1 : p * (exp ((1 - p) * x) * (1 - p)) = (p * exp ((1 - p) * x)) * (1 - p) := by ring
              rw [h1, ← hqg]
        _ = q x * (1 - q x) * g x ^ 2 := by ring
    rwa [heq] at hdiv
  let f : ℝ → ℝ := fun x => x ^ 2 / 8 - Real.log (g x)
  let f' : ℝ → ℝ := fun x => x / 4 - (q x - p)
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have h := (hasDerivAt_pow 2 x).div_const 8
      have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by norm_num; ring
      rwa [heq] at h
    exact hsq.sub (hlog_deriv x)
  have hf'_deriv : ∀ x, HasDerivAt f' (1 / 4 - q x * (1 - q x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact hlin.sub ((hq_deriv x).sub_const p)
  have hf'_mono : Monotone f' := by
    refine monotone_of_deriv_nonneg (fun x => (hf'_deriv x).differentiableAt) (fun x => ?_)
    rw [(hf'_deriv x).deriv]
    nlinarith [sq_nonneg (q x - 1 / 2)]
  have hf'_zero : f' 0 = 0 := by
    simp only [f', q, g, zero_div, mul_zero, exp_zero, mul_one]
    have h1 : (1 - p) + p = 1 := by ring
    rw [h1, div_one]
    ring
  have hf_zero : f 0 = 0 := by
    simp only [f, g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      mul_zero, exp_zero, mul_one]
    have h1 : (1 - p) + p = 1 := by ring
    rw [h1, Real.log_one, sub_self]
  have hf_nonneg : 0 ≤ f s := by
    rcases le_total 0 s with hs | hs
    · have hmono : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_deriv x).hasDerivWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            rw [← hf'_zero]
            exact hf'_mono (le_of_lt hx))
      simpa [hf_zero] using hmono (Set.mem_Ici.mpr le_rfl) hs hs
    · have hanti : AntitoneOn f (Set.Iic 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
          (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_deriv x).hasDerivWithinAt)
          (fun x hx => by
            rw [interior_Iic] at hx
            rw [← hf'_zero]
            exact hf'_mono (le_of_lt hx))
      simpa [hf_zero] using hanti hs (Set.mem_Iic.mpr le_rfl) hs
  have hlog_le : Real.log (g s) ≤ s ^ 2 / 8 := by dsimp only [f] at hf_nonneg; linarith
  calc g s = exp (Real.log (g s)) := (Real.exp_log (hg_pos s)).symm
    _ ≤ exp (s ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

private def wt {E : Type*} [Fintype E] (p : E → ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then p e else (1 - p e)

private def expVal {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) (h : (E → Bool) → ℝ) : ℝ :=
  ∑ ω : E → Bool, wt p ω * h ω

private lemma wt_nonneg {E : Type*} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (ω : E → Bool) : 0 ≤ wt p ω := by
  unfold wt
  apply Finset.prod_nonneg
  intro e _
  cases ω e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [(hp e).2]
  · simp only [↓reduceIte]
    exact (hp e).1

private lemma sum_wt_eq_one {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) :
    (∑ ω : E → Bool, wt p ω) = 1 := by
  unfold wt
  have h := Fintype.prod_sum (fun (e : E) (b : Bool) => if b then p e else 1 - p e)
  rw [← h]
  apply Finset.prod_eq_one
  intro e _
  simp

private lemma expVal_const {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) (c : ℝ) :
    expVal p (fun _ => c) = c := by
  unfold expVal
  rw [← Finset.sum_mul, sum_wt_eq_one, one_mul]

private lemma expVal_mul_of_disjoint_supp {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (A : Finset E) (g₁ g₂ : (E → Bool) → ℝ)
    (h1 : ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ A, ω₁ e = ω₂ e) → g₁ ω₁ = g₁ ω₂)
    (h2 : ∀ ω₁ ω₂ : E → Bool, (∀ e : E, e ∉ A → ω₁ e = ω₂ e) → g₂ ω₁ = g₂ ω₂) :
    expVal p (fun ω => g₁ ω * g₂ ω) = expVal p g₁ * expVal p g₂ := by
  let E₁ := {x : E // x ∈ A}
  let E₂ := {x : E // x ∉ A}
  let Ω₁ := E₁ → Bool
  let Ω₂ := E₂ → Bool
  let eqv : (E → Bool) ≃ Ω₁ × Ω₂ :=
    { toFun := fun ω => (fun x => ω x.1, fun x => ω x.1)
      invFun := fun pair x => if hx : x ∈ A then pair.1 ⟨x, hx⟩ else pair.2 ⟨x, hx⟩
      left_inv := fun ω => by funext x; by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun pair => by
        ext ⟨x, hx⟩
        · simp [hx]
        · simp [hx] }
  let p₁ : E₁ → ℝ := fun x => p x.1
  let p₂ : E₂ → ℝ := fun x => p x.1
  let G₁ : Ω₁ → ℝ := fun ω₁ => g₁ (eqv.symm (ω₁, fun _ => false))
  let G₂ : Ω₂ → ℝ := fun ω₂ => g₂ (eqv.symm (fun _ => false, ω₂))
  have hg1 : ∀ pair : Ω₁ × Ω₂, g₁ (eqv.symm pair) = G₁ pair.1 := fun pair =>
    h1 _ _ (fun x hx => by simp [eqv, hx])
  have hg2 : ∀ pair : Ω₁ × Ω₂, g₂ (eqv.symm pair) = G₂ pair.2 := fun pair =>
    h2 _ _ (fun x hx => by simp [eqv, hx])
  have hwt : ∀ pair : Ω₁ × Ω₂, wt p (eqv.symm pair) = wt p₁ pair.1 * wt p₂ pair.2 := by
    intro pair
    unfold wt
    let eSum : E ≃ E₁ ⊕ E₂ :=
      { toFun := fun x => if hx : x ∈ A then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x => by by_cases hx : x ∈ A <;> simp [hx]
        right_inv := fun s => by rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx] }
    rw [← eSum.symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro ⟨x, hx⟩ _
      simp [eSum, eqv, p₁, hx]
    · apply Finset.prod_congr rfl
      intro ⟨x, hx⟩ _
      simp [eSum, eqv, p₂, hx]
  have h12 : expVal p (fun ω => g₁ ω * g₂ ω) =
      (∑ ω₁ : Ω₁, wt p₁ ω₁ * G₁ ω₁) * (∑ ω₂ : Ω₂, wt p₂ ω₂ * G₂ ω₂) := by
    unfold expVal
    rw [← eqv.symm.sum_comp]
    simp_rw [hwt, hg1, hg2]
    rw [Fintype.sum_prod_type]
    have hrew : ∀ ω₁ : Ω₁, (∑ ω₂ : Ω₂, wt p₁ ω₁ * wt p₂ ω₂ * (G₁ ω₁ * G₂ ω₂)) =
        (wt p₁ ω₁ * G₁ ω₁) * (∑ ω₂ : Ω₂, wt p₂ ω₂ * G₂ ω₂) := by
      intro ω₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω₂ _
      ring
    simp_rw [hrew]
    rw [← Finset.sum_mul]
  have h1eq : expVal p g₁ = ∑ ω₁ : Ω₁, wt p₁ ω₁ * G₁ ω₁ := by
    unfold expVal
    rw [← eqv.symm.sum_comp]
    simp_rw [hwt, hg1]
    rw [Fintype.sum_prod_type]
    have hrew : ∀ ω₁ : Ω₁, (∑ ω₂ : Ω₂, wt p₁ ω₁ * wt p₂ ω₂ * G₁ ω₁) =
        wt p₁ ω₁ * G₁ ω₁ * (∑ ω₂ : Ω₂, wt p₂ ω₂) := by
      intro ω₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω₂ _
      ring
    have hsum2 : (∑ ω₂ : Ω₂, wt p₂ ω₂) = 1 := sum_wt_eq_one p₂
    simp_rw [hrew, hsum2, mul_one]
  have h2eq : expVal p g₂ = ∑ ω₂ : Ω₂, wt p₂ ω₂ * G₂ ω₂ := by
    unfold expVal
    rw [← eqv.symm.sum_comp]
    simp_rw [hwt, hg2]
    rw [Fintype.sum_prod_type]
    have hrew : ∀ ω₁ : Ω₁, (∑ ω₂ : Ω₂, wt p₁ ω₁ * wt p₂ ω₂ * G₂ ω₂) =
        wt p₁ ω₁ * (∑ ω₂ : Ω₂, wt p₂ ω₂ * G₂ ω₂) := by
      intro ω₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω₂ _
      ring
    simp_rw [hrew]
    rw [← Finset.sum_mul, sum_wt_eq_one p₁, one_mul]
  rw [h12, h1eq, h2eq]

private lemma expVal_prod_of_disjoint_supp {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (p : E → ℝ) (S : Finset ι) (supp : ι → Finset E) (f : ι → (E → Bool) → ℝ)
    (hdisj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (hdep : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂) :
    expVal p (fun ω => ∏ j ∈ S, f j ω) = ∏ j ∈ S, expVal p (f j) := by
  induction S using Finset.induction_on with
  | empty => simp [expVal_const]
  | @insert a S ha ih =>
    have hdisj' : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂) :=
      fun j₁ h1 j₂ h2 hne => hdisj j₁ (mem_insert_of_mem h1) j₂ (mem_insert_of_mem h2) hne
    have hdep' : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂ :=
      fun j hj => hdep j (mem_insert_of_mem hj)
    have hmul : expVal p (fun ω => ∏ j ∈ insert a S, f j ω) =
        expVal p (f a) * expVal p (fun ω => ∏ j ∈ S, f j ω) := by
      simp_rw [Finset.prod_insert ha]
      apply expVal_mul_of_disjoint_supp p (supp a) (f a) (fun ω => ∏ j ∈ S, f j ω)
      · exact hdep a (mem_insert_self a S)
      · intro ω₁ ω₂ heq
        apply Finset.prod_congr rfl
        intro j hj
        apply hdep' j hj
        intro e he
        have hnot : e ∉ supp a := by
          have hd := hdisj a (mem_insert_self a S) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
          exact Finset.disjoint_right.mp hd he
        exact heq e hnot
    rw [hmul, ih hdisj' hdep', Finset.prod_insert ha]

private lemma expVal_single_coord {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (e₀ : E) (φ : Bool → ℝ) :
    expVal p (fun ω : E → Bool => φ (ω e₀)) = p e₀ * φ true + (1 - p e₀) * φ false := by
  let E' := {x : E // x ≠ e₀}
  let Ω' := E' → Bool
  let eqv : (E → Bool) ≃ Bool × Ω' :=
    { toFun := fun ω => (ω e₀, fun x => ω x.1)
      invFun := fun pair x => if hx : x = e₀ then pair.1 else pair.2 ⟨x, hx⟩
      left_inv := fun ω => by funext x; by_cases hx : x = e₀ <;> simp [hx]
      right_inv := fun pair => by
        ext
        · simp
        · rename_i x; simp [x.2] }
  let p' : E' → ℝ := fun x => p x.1
  have hwt : ∀ pair : Bool × Ω',
      wt p (eqv.symm pair) = (if pair.1 then p e₀ else 1 - p e₀) * wt p' pair.2 := by
    intro pair
    unfold wt
    let eSum : E ≃ Unit ⊕ E' :=
      { toFun := fun x => if hx : x = e₀ then Sum.inl () else Sum.inr ⟨x, hx⟩
        invFun := Sum.elim (fun _ => e₀) Subtype.val
        left_inv := fun x => by by_cases hx : x = e₀ <;> simp [hx]
        right_inv := fun s => by
          rcases s with ⟨⟩ | ⟨x, hx⟩
          · simp
          · simp [hx] }
    rw [← eSum.symm.prod_comp, Fintype.prod_sum_type]
    simp only [Fintype.prod_unique, eSum]
    congr 1
    · simp [eqv]
    · apply Finset.prod_congr rfl
      intro ⟨x, hx⟩ _
      simp [eqv, p', hx]
  unfold expVal
  rw [← eqv.symm.sum_comp]
  have hev : ∀ pair : Bool × Ω', φ (eqv.symm pair e₀) = φ pair.1 := fun pair => by simp [eqv]
  simp_rw [hwt, hev]
  rw [Fintype.sum_prod_type]
  have hrew : ∀ b : Bool,
      (∑ ω' : Ω', (if b then p e₀ else 1 - p e₀) * wt p' ω' * φ b) =
        (if b then p e₀ else 1 - p e₀) * φ b * (∑ ω' : Ω', wt p' ω') := by
    intro b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω' _
    ring
  have hsum' : (∑ ω' : Ω', wt p' ω') = 1 := sum_wt_eq_one p'
  simp_rw [hrew, hsum', mul_one]
  rw [Fintype.sum_bool]
  simp

private lemma expVal_two_coords {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (e₁ e₂ : E) (hne : e₁ ≠ e₂) (φ : Bool → Bool → ℝ) :
    expVal p (fun ω : E → Bool => φ (ω e₁) (ω e₂)) =
      p e₁ * p e₂ * φ true true +
      p e₁ * (1 - p e₂) * φ true false +
      (1 - p e₁) * p e₂ * φ false true +
      (1 - p e₁) * (1 - p e₂) * φ false false := by
  let E' := {x : E // x ≠ e₁ ∧ x ≠ e₂}
  let Ω' := E' → Bool
  let eqv : (E → Bool) ≃ (Bool × Bool) × Ω' :=
    { toFun := fun ω => ((ω e₁, ω e₂), fun x => ω x.1)
      invFun := fun pair x =>
        if hx1 : x = e₁ then pair.1.1 else if hx2 : x = e₂ then pair.1.2 else pair.2 ⟨x, hx1, hx2⟩
      left_inv := fun ω => by
        funext x
        by_cases hx1 : x = e₁
        · simp [hx1]
        · by_cases hx2 : x = e₂
          · dsimp only; rw [dif_neg hx1, dif_pos hx2, hx2]
          · simp [hx1, hx2]
      right_inv := fun pair => by
        rcases pair with ⟨⟨b₁, b₂⟩, g⟩
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp
        · simp [hne.symm]
        · funext ⟨x, hx1, hx2⟩; simp [hx1, hx2] }
  let p' : E' → ℝ := fun x => p x.1
  have hwt : ∀ pair : (Bool × Bool) × Ω',
      wt p (eqv.symm pair) =
        (if pair.1.1 then p e₁ else 1 - p e₁) * (if pair.1.2 then p e₂ else 1 - p e₂) *
          wt p' pair.2 := by
    intro pair
    unfold wt
    let eSum : E ≃ Bool ⊕ E' :=
      { toFun := fun x => if hx1 : x = e₁ then Sum.inl true
          else if hx2 : x = e₂ then Sum.inl false else Sum.inr ⟨x, hx1, hx2⟩
        invFun := Sum.elim (fun b => if b then e₁ else e₂) Subtype.val
        left_inv := fun x => by
          by_cases hx1 : x = e₁
          · simp [hx1]
          · by_cases hx2 : x = e₂
            · simp [hx2, hne.symm]
            · simp [hx1, hx2]
        right_inv := fun s => by
          rcases s with b | ⟨x, hx1, hx2⟩
          · cases b <;> simp [hne.symm]
          · simp [hx1, hx2] }
    rw [← eSum.symm.prod_comp, Fintype.prod_sum_type]
    have hbool : (∏ b : Bool, if eqv.symm pair (eSum.symm (Sum.inl b)) then p (eSum.symm (Sum.inl b))
        else 1 - p (eSum.symm (Sum.inl b))) =
        (if pair.1.1 then p e₁ else 1 - p e₁) * (if pair.1.2 then p e₂ else 1 - p e₂) := by
      rw [Fintype.prod_bool]
      simp [eSum, eqv, hne.symm]
    rw [hbool]
    congr 1
    apply Finset.prod_congr rfl
    intro ⟨x, hx1, hx2⟩ _
    simp [eSum, eqv, p', hx1, hx2]
  unfold expVal
  rw [← eqv.symm.sum_comp]
  have hev : ∀ pair : (Bool × Bool) × Ω',
      φ (eqv.symm pair e₁) (eqv.symm pair e₂) = φ pair.1.1 pair.1.2 := fun pair => by
    simp [eqv, hne.symm]
  simp_rw [hwt, hev]
  rw [Fintype.sum_prod_type]
  have hrew : ∀ bb : Bool × Bool,
      (∑ ω' : Ω', (if bb.1 then p e₁ else 1 - p e₁) * (if bb.2 then p e₂ else 1 - p e₂) *
        wt p' ω' * φ bb.1 bb.2) =
      (if bb.1 then p e₁ else 1 - p e₁) * (if bb.2 then p e₂ else 1 - p e₂) * φ bb.1 bb.2 *
        (∑ ω' : Ω', wt p' ω') := by
    intro bb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω' _
    ring
  have hsum' : (∑ ω' : Ω', wt p' ω') = 1 := sum_wt_eq_one p'
  simp_rw [hrew, hsum', mul_one]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma mgf_pair_and {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (e₁ e₂ : E) (s : ℝ) :
    expVal p (fun ω =>
      exp (s * ((if ω e₁ = true ∧ ω e₂ = true then (1 : ℝ) else 0) -
        (∏ e ∈ ({e₁, e₂} : Finset E), p e)))) ≤ exp (s ^ 2 / 8) := by
  by_cases h : e₁ = e₂
  · subst h
    have hprod : (∏ e ∈ ({e₁, e₁} : Finset E), p e) = p e₁ := by simp
    simp_rw [hprod, and_self]
    rw [expVal_single_coord p e₁ (fun b => exp (s * ((if b = true then (1 : ℝ) else 0) - p e₁)))]
    simp only [↓reduceIte, Bool.false_eq_true, zero_sub, mul_neg]
    have h1 : s * (1 - p e₁) = (1 - p e₁) * s := by ring
    have h2 : -(s * p e₁) = -p e₁ * s := by ring
    rw [h1, h2]
    have hadd : p e₁ * exp ((1 - p e₁) * s) + (1 - p e₁) * exp (-p e₁ * s) =
        (1 - p e₁) * exp (-p e₁ * s) + p e₁ * exp ((1 - p e₁) * s) := by ring
    rw [hadd]
    exact hoeffding_mgf (p e₁) (hp e₁).1 (hp e₁).2 s
  · have hprod : (∏ e ∈ ({e₁, e₂} : Finset E), p e) = p e₁ * p e₂ := by
      rw [Finset.prod_pair h]
    simp_rw [hprod]
    rw [expVal_two_coords p e₁ e₂ h
      (fun b₁ b₂ => exp (s * ((if b₁ = true ∧ b₂ = true then (1 : ℝ) else 0) - p e₁ * p e₂)))]
    simp only [and_self, ↓reduceIte, Bool.false_eq_true, and_false, false_and, zero_sub, mul_neg]
    have h1 : s * (1 - p e₁ * p e₂) = (1 - p e₁ * p e₂) * s := by ring
    have h2 : -(s * (p e₁ * p e₂)) = -(p e₁ * p e₂) * s := by ring
    rw [h1, h2]
    have hcomb :
        p e₁ * p e₂ * exp ((1 - p e₁ * p e₂) * s) +
        p e₁ * (1 - p e₂) * exp (-(p e₁ * p e₂) * s) +
        (1 - p e₁) * p e₂ * exp (-(p e₁ * p e₂) * s) +
        (1 - p e₁) * (1 - p e₂) * exp (-(p e₁ * p e₂) * s) =
        (1 - p e₁ * p e₂) * exp (-(p e₁ * p e₂) * s) +
        (p e₁ * p e₂) * exp ((1 - p e₁ * p e₂) * s) := by ring
    rw [hcomb]
    exact hoeffding_mgf (p e₁ * p e₂) (mul_nonneg (hp e₁).1 (hp e₂).1)
      (mul_le_one₀ (hp e₁).2 (hp e₂).1 (hp e₂).2) s

private lemma weighted_markov_exp_bound {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (X : (E → Bool) → ℝ) (t lam B : ℝ) (hlam : 0 ≤ lam)
    (hmgf : expVal p (fun ω => exp (lam * X ω)) ≤ B) :
    (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ X ω), wt p ω) ≤ exp (-lam * t) * B := by
  let bad := univ.filter (fun ω : E → Bool => t ≤ X ω)
  have hle1 : exp (lam * t) * (∑ ω ∈ bad, wt p ω) ≤ ∑ ω ∈ bad, wt p ω * exp (lam * X ω) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω hω
    have ht : t ≤ X ω := (mem_filter.mp hω).2
    have hwt_nn : 0 ≤ wt p ω := wt_nonneg p hp ω
    calc exp (lam * t) * wt p ω = wt p ω * exp (lam * t) := mul_comm _ _
      _ ≤ wt p ω * exp (lam * X ω) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hlam)) hwt_nn
  have hle2 : ∑ ω ∈ bad, wt p ω * exp (lam * X ω) ≤ expVal p (fun ω => exp (lam * X ω)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun ω _ _ => mul_nonneg (wt_nonneg p hp ω) (Real.exp_pos _).le)
  have hle3 : exp (lam * t) * (∑ ω ∈ bad, wt p ω) ≤ B := (hle1.trans hle2).trans hmgf
  have hmul := mul_le_mul_of_nonneg_left hle3 (Real.exp_pos (-lam * t)).le
  have hcancel : exp (-lam * t) * (exp (lam * t) * (∑ ω ∈ bad, wt p ω)) = ∑ ω ∈ bad, wt p ω := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -lam * t + lam * t = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

private lemma sum_wt_union_le {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (A B : Finset (E → Bool)) :
    (∑ ω ∈ A ∪ B, wt p ω) ≤ (∑ ω ∈ A, wt p ω) + (∑ ω ∈ B, wt p ω) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := wt p)
  have hnn : 0 ≤ ∑ ω ∈ A ∩ B, wt p ω := Finset.sum_nonneg fun ω _ => wt_nonneg p hp ω
  linarith

private lemma weighted_two_sided_hoeffding {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (S : Finset ι) (supp : ι → Finset E) (c : ι → ℝ) (f : ι → (E → Bool) → ℝ)
    (V : ℝ) (hV : 0 < V) (hsum_sq : (∑ j ∈ S, (c j) ^ 2) ≤ V) (t : ℝ) (ht : 0 ≤ t)
    (hdisj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (hdep : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂)
    (hmgf : ∀ j ∈ S, ∀ s : ℝ, expVal p (fun ω => exp (s * f j ω)) ≤ exp (s ^ 2 / 8)) :
    (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, c j * f j ω|), wt p ω) ≤
      2 * exp (-2 * t ^ 2 / V) := by
  let lam : ℝ := 4 * t / V
  have hlam : 0 ≤ lam := by positivity
  have hexp_bound : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      expVal p (fun ω => exp (lam * (sgn * ∑ j ∈ S, c j * f j ω))) ≤ exp (V * lam ^ 2 / 8) := by
    intro sgn hsgn
    have hprod : (fun ω => exp (lam * (sgn * ∑ j ∈ S, c j * f j ω))) =
        (fun ω => ∏ j ∈ S, exp ((lam * sgn * c j) * f j ω)) := by
      funext ω
      rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hprod]
    rw [expVal_prod_of_disjoint_supp p S supp (fun j ω => exp ((lam * sgn * c j) * f j ω)) hdisj
      (fun j hj ω₁ ω₂ heq => by rw [hdep j hj ω₁ ω₂ heq])]
    have hle_prod : ∏ j ∈ S, expVal p (fun ω => exp ((lam * sgn * c j) * f j ω)) ≤
        ∏ j ∈ S, exp ((lam * sgn * c j) ^ 2 / 8) := by
      apply Finset.prod_le_prod
      · intro j _
        unfold expVal
        exact Finset.sum_nonneg fun ω _ => mul_nonneg (wt_nonneg p hp ω) (Real.exp_pos _).le
      · intro j hj
        exact hmgf j hj (lam * sgn * c j)
    have hprod_eq : ∏ j ∈ S, exp ((lam * sgn * c j) ^ 2 / 8) =
        exp ((∑ j ∈ S, (c j) ^ 2) * (lam ^ 2 / 8)) := by
      rw [← Real.exp_sum, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have : (lam * sgn * c j) ^ 2 = (c j) ^ 2 * lam ^ 2 := by
        calc (lam * sgn * c j) ^ 2 = lam ^ 2 * sgn ^ 2 * (c j) ^ 2 := by ring
          _ = (c j) ^ 2 * lam ^ 2 := by rw [hsgn]; ring
      rw [this]
      ring
    have hle_V : exp ((∑ j ∈ S, (c j) ^ 2) * (lam ^ 2 / 8)) ≤ exp (V * lam ^ 2 / 8) := by
      apply Real.exp_le_exp.mpr
      have hnonneg : 0 ≤ lam ^ 2 / 8 := by positivity
      have := mul_le_mul_of_nonneg_right hsum_sq hnonneg
      linarith
    exact hle_prod.trans (hprod_eq ▸ hle_V)
  have hcal : exp (-lam * t) * exp (V * lam ^ 2 / 8) = exp (-2 * t ^ 2 / V) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [lam]
    field_simp [hV.ne']
    ring
  have hpos_tail := weighted_markov_exp_bound p hp (fun ω => ∑ j ∈ S, c j * f j ω) t lam
    (exp (V * lam ^ 2 / 8)) hlam (by simpa using hexp_bound 1 (by norm_num))
  have hneg_tail := weighted_markov_exp_bound p hp (fun ω => -(∑ j ∈ S, c j * f j ω)) t lam
    (exp (V * lam ^ 2 / 8)) hlam (by simpa using hexp_bound (-1) (by norm_num))
  rw [hcal] at hpos_tail hneg_tail
  have hsub : univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, c j * f j ω|) ⊆
      univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, c j * f j ω) ∪
      univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, c j * f j ω)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    rcases le_total 0 (∑ j ∈ S, c j * f j ω) with h | h
    · left; rwa [abs_of_nonneg h] at hω
    · right; rwa [abs_of_nonpos h] at hω
  have hsum_union : (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, c j * f j ω|), wt p ω) ≤
      (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, c j * f j ω), wt p ω) +
      (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, c j * f j ω)), wt p ω) := by
    calc (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, c j * f j ω|), wt p ω)
        ≤ ∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, c j * f j ω) ∪
            univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, c j * f j ω)), wt p ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => wt_nonneg p hp ω)
      _ ≤ _ := sum_wt_union_le p hp _ _
  linarith

private lemma sum_wt_biUnion_le {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (I : Finset ι) (F : ι → Finset (E → Bool)) :
    (∑ ω ∈ I.biUnion F, wt p ω) ≤ ∑ i ∈ I, ∑ ω ∈ F i, wt p ω := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_wt_union_le p hp (F a) (s.biUnion F)
    linarith

private lemma finset_eq_pair_of_card_one_or_two {α : Type*} [DecidableEq α]
    (X : Finset α) (h1 : 1 ≤ X.card) (h2 : X.card ≤ 2) :
    ∃ a b : α, X = {a, b} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  by_cases hsub : (X.erase a).card = 0
  · refine ⟨a, a, ?_⟩
    have hempty : X.erase a = ∅ := Finset.card_eq_zero.mp hsub
    ext x
    simp only [mem_insert, mem_singleton, or_self]
    constructor
    · intro hx
      by_contra hne
      have : x ∈ X.erase a := mem_erase.mpr ⟨hne, hx⟩
      rw [hempty] at this
      exact notMem_empty _ this
    · rintro rfl; exact ha
  · obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hsub)
    have hba : b ≠ a := (mem_erase.mp hb).1
    have hbX : b ∈ X := (mem_erase.mp hb).2
    have hcard_er : (X.erase a).card = X.card - 1 := Finset.card_erase_of_mem ha
    have hX2 : X.card = 2 := by omega
    have hpair_sub : ({a, b} : Finset α) ⊆ X := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hbX
    have hpair_card : ({a, b} : Finset α).card = 2 := Finset.card_pair hba.symm
    exact ⟨a, b, (Finset.eq_of_subset_of_card_le hpair_sub (by omega)).symm⟩

theorem solve :
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1.H2 := by
  intro n ι _ _ H U q Ksub Jsub pK eJ N t hN hnN hιN ht hq heJ hbudget
  let E := ι × Fin n
  let p : E → ℝ := fun e => q e.1
  have hp : ∀ e : E, 0 ≤ p e ∧ p e ≤ 1 := fun e => hq e.1
  let Aof (ω : E → Bool) (k : ι) : Finset (Fin n) := (U k).filter (fun v => ω (k, v))
  have hVpos : (0 : ℝ) < 4 * (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrat_eq : -2 * t ^ 2 / (4 * (N : ℝ)) = -t ^ 2 / (2 * (N : ℝ)) := by
    field_simp [hNne]; ring
  let bad1 (xy : Fin n × Fin n) : Finset (E → Bool) :=
    let X : Finset (Fin n) := {xy.1, xy.2}
    univ.filter fun ω =>
      t ≤ |(∑ k ∈ Ksub, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ Aof ω k then (1 : ℝ) else 0) -
           (∑ k ∈ Ksub, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ U k then (q k) ^ X.card else 0)|
  let bad2 (idx : Option (Fin n × Fin n) × (ι × ι)) : Finset (E → Bool) :=
    let X : Finset (Fin n) := match idx.1 with | none => ∅ | some (x₁, x₂) => {x₁, x₂}
    let Y : Finset ι := {idx.2.1, idx.2.2}
    univ.filter fun ω =>
      t ≤ |((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ Aof ω k).card : ℝ) -
           (∏ k ∈ Y, q k) * ((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k).card : ℝ)|
  let bad3 (xy : Fin n × Fin n) : Finset (E → Bool) :=
    let X : Finset (Fin n) := {xy.1, xy.2}
    univ.filter fun ω =>
      t ≤ |((Jsub.filter fun k => ∀ x ∈ X, x ∈ Aof ω k).card : ℝ) -
           (∑ k ∈ Jsub, if ∀ x ∈ X, x ∈ U k then (q k) ^ X.card else 0)|
  let bad4 (xy : Fin n × Fin n) : Finset (E → Bool) :=
    univ.filter fun ω =>
      t ≤ |(∑ k ∈ Jsub, if xy.2 ∈ Aof ω k then (eJ k xy.1 : ℝ) else 0) -
           (∑ k ∈ Jsub, if xy.2 ∈ U k then q k * (eJ k xy.1 : ℝ) else 0)|
  -- Bound 1: Ksub slots
  have hbad1 : ∀ xy : Fin n × Fin n, (∑ ω ∈ bad1 xy, wt p ω) ≤ 2 * exp (-t ^ 2 / (2 * (N : ℝ))) := by
    rintro ⟨x₁, x₂⟩
    let X : Finset (Fin n) := {x₁, x₂}
    let c (k : ι) : ℝ := ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ U k then (1 : ℝ) else 0
    let supp (k : ι) : Finset E := {(k, x₁), (k, x₂)}
    let f (k : ι) (ω : E → Bool) : ℝ :=
      (if ω (k, x₁) = true ∧ ω (k, x₂) = true then (1 : ℝ) else 0) - (q k) ^ X.card
    have hq_prod : ∀ k : ι, (q k) ^ X.card = ∏ e ∈ supp k, p e := by
      intro k
      by_cases h12 : x₁ = x₂
      · subst h12; simp [X, supp, p]
      · have hne : ((k, x₁) : E) ≠ (k, x₂) := fun h => h12 (Prod.mk.inj h).2
        rw [show X.card = 2 from Finset.card_pair h12, Finset.prod_pair hne]
        simp only [p, sq]
    have hsum_eq : ∀ ω : E → Bool,
        (∑ k ∈ Ksub, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ Aof ω k then (1 : ℝ) else 0) -
        (∑ k ∈ Ksub, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ U k then (q k) ^ X.card else 0) =
        ∑ k ∈ Ksub, c k * f k ω := by
      intro ω
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c, f]
      rw [mul_sub, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hiff : (∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ Aof ω k) ↔
          (∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ U k) ∧ (ω (k, x₁) = true ∧ ω (k, x₂) = true) := by
        simp only [X, Aof, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_filter]
        tauto
      by_cases hU : ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ U k
      · by_cases hω : ω (k, x₁) = true ∧ ω (k, x₂) = true
        · have hA : ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ Aof ω k := hiff.mpr ⟨hU, hω⟩
          simp only [if_pos hA, if_pos hU, if_pos hω]; ring
        · have hA : ¬ ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ Aof ω k := fun h => hω (hiff.mp h).2
          simp only [if_neg hA, if_pos hU, if_neg hω]; ring
      · have hA : ¬ ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ Aof ω k := fun h => hU (hiff.mp h).1
        simp only [if_neg hA, if_neg hU]; ring
    have hbad_eq : bad1 (x₁, x₂) = univ.filter fun ω => t ≤ |∑ k ∈ Ksub, c k * f k ω| := by
      ext ω; simp only [bad1, mem_filter, mem_univ, true_and]; rw [hsum_eq ω]
    rw [hbad_eq, ← hrat_eq]
    apply weighted_two_sided_hoeffding p hp Ksub supp c f (4 * (N : ℝ)) hVpos _ t (le_of_lt ht)
    · intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [supp, mem_insert, mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> exact hne (Prod.mk.inj h).1
    · intro k _ ω₁ ω₂ heq
      dsimp only [f]
      rw [heq (k, x₁) (by simp [supp]), heq (k, x₂) (by simp [supp])]
    · intro k _ s
      dsimp only [f]
      rw [hq_prod k]
      exact mgf_pair_and p hp (k, x₁) (k, x₂) s
    · have hck : ∀ k ∈ Ksub, (c k) ^ 2 ≤ 4 := by
        intro k _
        have h0 : 0 ≤ c k := Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
        have h2 : c k ≤ 2 := by
          calc c k ≤ ∑ _b : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun b _ => by split_ifs <;> norm_num
            _ = 2 := by simp
        nlinarith
      calc ∑ k ∈ Ksub, (c k) ^ 2 ≤ ∑ _k ∈ Ksub, (4 : ℝ) := Finset.sum_le_sum hck
        _ = (Ksub.card : ℝ) * 4 := by simp
        _ ≤ (N : ℝ) * 4 := by
          have hle : Ksub.card ≤ N := (Finset.card_le_univ Ksub).trans hιN
          have : (Ksub.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
          linarith
        _ = 4 * (N : ℝ) := by ring
  -- Bound 2: H-neighborhoods intersected with A k
  have hbad2 : ∀ idx : Option (Fin n × Fin n) × (ι × ι),
      (∑ ω ∈ bad2 idx, wt p ω) ≤ 2 * exp (-t ^ 2 / (2 * (N : ℝ))) := by
    rintro ⟨ox, k₁, k₂⟩
    let X : Finset (Fin n) := match ox with | none => ∅ | some (x₁, x₂) => {x₁, x₂}
    let Y : Finset ι := {k₁, k₂}
    let S : Finset (Fin n) := univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k
    let supp (z : Fin n) : Finset E := {(k₁, z), (k₂, z)}
    let f (z : Fin n) (ω : E → Bool) : ℝ :=
      (if ω (k₁, z) = true ∧ ω (k₂, z) = true then (1 : ℝ) else 0) - ∏ k ∈ Y, q k
    have hq_prod : ∀ z : Fin n, (∏ k ∈ Y, q k) = ∏ e ∈ supp z, p e := by
      intro z
      by_cases h12 : k₁ = k₂
      · subst h12; simp [Y, supp, p]
      · have hne : ((k₁, z) : E) ≠ (k₂, z) := fun h => h12 (Prod.mk.inj h).1
        rw [Finset.prod_pair h12, Finset.prod_pair hne]
    have hsum_eq : ∀ ω : E → Bool,
        ((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ Aof ω k).card : ℝ) -
        (∏ k ∈ Y, q k) * ((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k).card : ℝ) =
        ∑ z ∈ S, 1 * f z ω := by
      intro ω
      have hinter : (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ Aof ω k) =
          S.filter (fun z => ω (k₁, z) = true ∧ ω (k₂, z) = true) := by
        ext z
        simp only [S, Y, Aof, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          forall_eq_or_imp, forall_eq]
        tauto
      rw [hinter, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul, f, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ) (∏ k ∈ Y, q k)]
      rfl
    have hbad_eq : bad2 (ox, k₁, k₂) = univ.filter fun ω => t ≤ |∑ z ∈ S, 1 * f z ω| := by
      ext ω; simp only [bad2, mem_filter, mem_univ, true_and]; rw [hsum_eq ω]
    rw [hbad_eq, ← hrat_eq]
    apply weighted_two_sided_hoeffding p hp S supp (fun _ => 1) f (4 * (N : ℝ)) hVpos _ t (le_of_lt ht)
    · intro z₁ _ z₂ _ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [supp, mem_insert, mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> exact hne (Prod.mk.inj h).2
    · intro z _ ω₁ ω₂ heq
      dsimp only [f]
      rw [heq (k₁, z) (by simp [supp]), heq (k₂, z) (by simp [supp])]
    · intro z _ s
      dsimp only [f]
      rw [hq_prod z]
      exact mgf_pair_and p hp (k₁, z) (k₂, z) s
    · simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : S.card ≤ N := (by simpa [Fintype.card_fin] using Finset.card_le_univ S : S.card ≤ n).trans hnN
      have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
  -- Bound 3: Jsub trees containing X
  have hbad3 : ∀ xy : Fin n × Fin n, (∑ ω ∈ bad3 xy, wt p ω) ≤ 2 * exp (-t ^ 2 / (2 * (N : ℝ))) := by
    rintro ⟨x₁, x₂⟩
    let X : Finset (Fin n) := {x₁, x₂}
    let S : Finset ι := Jsub.filter fun k => ∀ x ∈ X, x ∈ U k
    let supp (k : ι) : Finset E := {(k, x₁), (k, x₂)}
    let f (k : ι) (ω : E → Bool) : ℝ :=
      (if ω (k, x₁) = true ∧ ω (k, x₂) = true then (1 : ℝ) else 0) - (q k) ^ X.card
    have hq_prod : ∀ k : ι, (q k) ^ X.card = ∏ e ∈ supp k, p e := by
      intro k
      by_cases h12 : x₁ = x₂
      · subst h12; simp [X, supp, p]
      · have hne : ((k, x₁) : E) ≠ (k, x₂) := fun h => h12 (Prod.mk.inj h).2
        rw [show X.card = 2 from Finset.card_pair h12, Finset.prod_pair hne]
        simp only [p, sq]
    have hsum_eq : ∀ ω : E → Bool,
        ((Jsub.filter fun k => ∀ x ∈ X, x ∈ Aof ω k).card : ℝ) -
        (∑ k ∈ Jsub, if ∀ x ∈ X, x ∈ U k then (q k) ^ X.card else 0) =
        ∑ k ∈ S, 1 * f k ω := by
      intro ω
      have hinter : (Jsub.filter fun k => ∀ x ∈ X, x ∈ Aof ω k) =
          S.filter (fun k => ω (k, x₁) = true ∧ ω (k, x₂) = true) := by
        ext k
        simp only [S, X, Aof, mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        tauto
      have hsumU : (∑ k ∈ Jsub, if ∀ x ∈ X, x ∈ U k then (q k) ^ X.card else 0) =
          ∑ k ∈ S, (q k) ^ X.card := by
        rw [← Finset.sum_filter]
      rw [hinter, hsumU, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [f]
    have hbad_eq : bad3 (x₁, x₂) = univ.filter fun ω => t ≤ |∑ k ∈ S, 1 * f k ω| := by
      ext ω; simp only [bad3, mem_filter, mem_univ, true_and]; rw [hsum_eq ω]
    rw [hbad_eq, ← hrat_eq]
    apply weighted_two_sided_hoeffding p hp S supp (fun _ => 1) f (4 * (N : ℝ)) hVpos _ t (le_of_lt ht)
    · intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [supp, mem_insert, mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> exact hne (Prod.mk.inj h).1
    · intro k _ ω₁ ω₂ heq
      dsimp only [f]
      rw [heq (k, x₁) (by simp [supp]), heq (k, x₂) (by simp [supp])]
    · intro k _ s
      dsimp only [f]
      rw [hq_prod k]
      exact mgf_pair_and p hp (k, x₁) (k, x₂) s
    · simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : S.card ≤ N := (Finset.card_le_univ S).trans hιN
      have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
  -- Bound 4: eJ weighted by y in A k
  have hbad4 : ∀ xy : Fin n × Fin n, (∑ ω ∈ bad4 xy, wt p ω) ≤ 2 * exp (-t ^ 2 / (2 * (N : ℝ))) := by
    rintro ⟨x, y⟩
    let S : Finset ι := Jsub.filter fun k => y ∈ U k
    let supp (k : ι) : Finset E := {(k, y)}
    let c (k : ι) : ℝ := (eJ k x : ℝ)
    let f (k : ι) (ω : E → Bool) : ℝ := (if ω (k, y) then (1 : ℝ) else 0) - q k
    have hsum_eq : ∀ ω : E → Bool,
        (∑ k ∈ Jsub, if y ∈ Aof ω k then (eJ k x : ℝ) else 0) -
        (∑ k ∈ Jsub, if y ∈ U k then q k * (eJ k x : ℝ) else 0) =
        ∑ k ∈ S, c k * f k ω := by
      intro ω
      have h1 : (∑ k ∈ Jsub, if y ∈ Aof ω k then (eJ k x : ℝ) else 0) =
          ∑ k ∈ S, (eJ k x : ℝ) * (if ω (k, y) then (1 : ℝ) else 0) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun k : ι => y ∈ U k) Jsub)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hyU : y ∈ U k := (mem_filter.mp hk).2
          by_cases hω : ω (k, y) = true <;> simp [Aof, hyU, hω]
        · intro k hk hnot
          have hyU : y ∉ U k := fun h => hnot (mem_filter.mpr ⟨hk, h⟩)
          have hyA : y ∉ Aof ω k := fun h => hyU (mem_filter.mp h).1
          simp [hyA]
      have h2 : (∑ k ∈ Jsub, if y ∈ U k then q k * (eJ k x : ℝ) else 0) =
          ∑ k ∈ S, (eJ k x : ℝ) * q k := by
        rw [← Finset.sum_filter (p := fun k : ι => y ∈ U k)]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [c, f]; ring
    have hbad_eq : bad4 (x, y) = univ.filter fun ω => t ≤ |∑ k ∈ S, c k * f k ω| := by
      ext ω; simp [bad4, hsum_eq]
    rw [hbad_eq, ← hrat_eq]
    apply weighted_two_sided_hoeffding p hp S supp c f (4 * (N : ℝ)) hVpos _ t (le_of_lt ht)
    · intro k₁ _ k₂ _ hne
      simp only [supp, Finset.disjoint_singleton]
      intro h; exact hne (Prod.mk.inj h).1
    · intro k _ ω₁ ω₂ heq
      dsimp only [f]
      rw [heq (k, y) (Finset.mem_singleton_self _)]
    · intro k _ s
      dsimp only [f]
      rw [expVal_single_coord p (k, y) (fun b => exp (s * ((if b then (1 : ℝ) else 0) - q k)))]
      simp only [↓reduceIte, Bool.false_eq_true, zero_sub, mul_neg]
      have hrew1 : s * (1 - q k) = (1 - q k) * s := by ring
      have hrew2 : -(s * q k) = -q k * s := by ring
      rw [hrew1, hrew2]
      have hadd : p (k, y) * exp ((1 - q k) * s) + (1 - p (k, y)) * exp (-q k * s) =
          (1 - q k) * exp (-q k * s) + q k * exp ((1 - q k) * s) := by dsimp only [p]; ring
      rw [hadd]
      exact hoeffding_mgf (q k) (hq k).1 (hq k).2 s
    · have hc : ∀ k ∈ S, (c k) ^ 2 ≤ 1 := by
        intro k _
        have hle : (c k) ≤ 1 := by dsimp only [c]; exact_mod_cast heJ k x
        have h0 : 0 ≤ c k := Nat.cast_nonneg _
        nlinarith
      calc ∑ k ∈ S, (c k) ^ 2 ≤ ∑ _k ∈ S, (1 : ℝ) := Finset.sum_le_sum hc
        _ = (S.card : ℝ) := by simp
        _ ≤ 4 * (N : ℝ) := by
          have hle : S.card ≤ N := (Finset.card_le_univ S).trans hιN
          have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
          linarith
  -- Union bound
  let allBad : Finset (E → Bool) :=
    (univ.biUnion bad1) ∪ (univ.biUnion bad2) ∪ (univ.biUnion bad3) ∪ (univ.biUnion bad4)
  have hallBad_lt : (∑ ω ∈ allBad, wt p ω) < 1 := by
    let B : ℝ := 2 * exp (-t ^ 2 / (2 * (N : ℝ)))
    have hBpos : 0 ≤ B := by positivity
    have h1 : (∑ ω ∈ univ.biUnion bad1, wt p ω) ≤ (n ^ 2 : ℝ) * B := by
      calc (∑ ω ∈ univ.biUnion bad1, wt p ω)
          ≤ ∑ xy : Fin n × Fin n, ∑ ω ∈ bad1 xy, wt p ω := sum_wt_biUnion_le p hp univ bad1
        _ ≤ ∑ _xy : Fin n × Fin n, B := Finset.sum_le_sum fun xy _ => hbad1 xy
        _ = (n ^ 2 : ℝ) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
    have h2 : (∑ ω ∈ univ.biUnion bad2, wt p ω) ≤ ((1 + n ^ 2) * (Fintype.card ι) ^ 2 : ℝ) * B := by
      calc (∑ ω ∈ univ.biUnion bad2, wt p ω)
          ≤ ∑ idx : Option (Fin n × Fin n) × (ι × ι), ∑ ω ∈ bad2 idx, wt p ω :=
            sum_wt_biUnion_le p hp univ bad2
        _ ≤ ∑ _idx : Option (Fin n × Fin n) × (ι × ι), B := Finset.sum_le_sum fun idx _ => hbad2 idx
        _ = ((1 + n ^ 2) * (Fintype.card ι) ^ 2 : ℝ) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_option,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h3 : (∑ ω ∈ univ.biUnion bad3, wt p ω) ≤ (n ^ 2 : ℝ) * B := by
      calc (∑ ω ∈ univ.biUnion bad3, wt p ω)
          ≤ ∑ xy : Fin n × Fin n, ∑ ω ∈ bad3 xy, wt p ω := sum_wt_biUnion_le p hp univ bad3
        _ ≤ ∑ _xy : Fin n × Fin n, B := Finset.sum_le_sum fun xy _ => hbad3 xy
        _ = (n ^ 2 : ℝ) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
    have h4 : (∑ ω ∈ univ.biUnion bad4, wt p ω) ≤ (n ^ 2 : ℝ) * B := by
      calc (∑ ω ∈ univ.biUnion bad4, wt p ω)
          ≤ ∑ xy : Fin n × Fin n, ∑ ω ∈ bad4 xy, wt p ω := sum_wt_biUnion_le p hp univ bad4
        _ ≤ ∑ _xy : Fin n × Fin n, B := Finset.sum_le_sum fun xy _ => hbad4 xy
        _ = (n ^ 2 : ℝ) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
    have hu1 := sum_wt_union_le p hp ((univ.biUnion bad1) ∪ (univ.biUnion bad2) ∪ (univ.biUnion bad3))
      (univ.biUnion bad4)
    have hu2 := sum_wt_union_le p hp ((univ.biUnion bad1) ∪ (univ.biUnion bad2)) (univ.biUnion bad3)
    have hu3 := sum_wt_union_le p hp (univ.biUnion bad1) (univ.biUnion bad2)
    have hcnt_le : (n ^ 2 : ℝ) + ((1 + n ^ 2) * (Fintype.card ι) ^ 2 : ℝ) + (n ^ 2 : ℝ) + (n ^ 2 : ℝ) ≤
        ((4 * (N + 1) ^ 4 : ℕ) : ℝ) := by
      have hnat : n ^ 2 + (1 + n ^ 2) * (Fintype.card ι) ^ 2 + n ^ 2 + n ^ 2 ≤ 4 * (N + 1) ^ 4 := by
        have hn2 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hnN 2
        have hι2 : (Fintype.card ι) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hιN 2
        have hprod : (1 + n ^ 2) * (Fintype.card ι) ^ 2 ≤ (1 + N ^ 2) * N ^ 2 :=
          Nat.mul_le_mul (by omega) hι2
        have hexp : (N + 1) ^ 4 = N ^ 4 + 4 * N ^ 3 + 6 * N ^ 2 + 4 * N + 1 := by ring
        have hprod2 : (1 + N ^ 2) * N ^ 2 = N ^ 4 + N ^ 2 := by ring
        omega
      have hcast : ((n ^ 2 + (1 + n ^ 2) * (Fintype.card ι) ^ 2 + n ^ 2 + n ^ 2 : ℕ) : ℝ) ≤
          ((4 * (N + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
    have htot : (∑ ω ∈ allBad, wt p ω) ≤ ((4 * (N + 1) ^ 4 : ℕ) : ℝ) * B := by
      dsimp only [allBad]
      have hsum_le : (∑ ω ∈ ((univ.biUnion bad1) ∪ (univ.biUnion bad2) ∪ (univ.biUnion bad3)) ∪
          (univ.biUnion bad4), wt p ω) ≤
          ((n ^ 2 : ℝ) + ((1 + n ^ 2) * (Fintype.card ι) ^ 2 : ℝ) + (n ^ 2 : ℝ) + (n ^ 2 : ℝ)) * B := by
        linarith
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hcnt_le hBpos)
    have hbudget' : ((4 * (N + 1) ^ 4 : ℕ) : ℝ) * B < 1 := by
      dsimp only [B]; linarith
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω : E → Bool, ω ∉ allBad := by
    by_contra hno
    push Not at hno
    have hall : allBad = univ := by ext ω; simp [hno ω]
    have hsum1 : (∑ ω ∈ allBad, wt p ω) = 1 := by rw [hall]; exact sum_wt_eq_one p
    linarith
  refine ⟨Aof ω, fun k => Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro X hX1 hX2
    obtain ⟨x₁, x₂, rfl⟩ := finset_eq_pair_of_card_one_or_two X hX1 hX2
    by_contra h
    push Not at h
    apply hω
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨(x₁, x₂), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)))
  · intro X Y hX hY
    by_cases hY0 : Y.card = 0
    · have hYe : Y = ∅ := Finset.card_eq_zero.mp hY0
      subst hYe
      simpa using ht
    · obtain ⟨k₁, k₂, rfl⟩ := finset_eq_pair_of_card_one_or_two Y (by omega) hY
      by_cases hX0 : X.card = 0
      · have hXe : X = ∅ := Finset.card_eq_zero.mp hX0
        subst hXe
        by_contra h
        push Not at h
        apply hω
        exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨(none, k₁, k₂), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)))
      · obtain ⟨x₁, x₂, rfl⟩ := finset_eq_pair_of_card_one_or_two X (by omega) hX
        by_contra h
        push Not at h
        apply hω
        exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨(some (x₁, x₂), k₁, k₂), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)))
  · intro X hX
    by_cases hX0 : X.card = 0
    · have hXe : X = ∅ := Finset.card_eq_zero.mp hX0
      subst hXe
      simp [ht]
    · obtain ⟨x₁, x₂, rfl⟩ := finset_eq_pair_of_card_one_or_two X (by omega) hX
      by_contra h
      push Not at h
      apply hω
      exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨(x₁, x₂), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
  · intro x y
    by_contra h
    push Not at h
    apply hω
    exact mem_union_right _ (mem_biUnion.mpr ⟨(x, y), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)

end OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1_H2

theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1.H2 :=
  OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1_H2.solve

import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1.H3` (Stage B):
1. Weighted random orientation concentration on an undirected graph `H` via Hoeffding's inequality.
2. Deterministic parity correction via Hall's marriage theorem and greedy pair assignment.
3. Exact incident edge accounting from orientation asymmetry.
-/

namespace OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1_H3

namespace Orient

open Finset SimpleGraph Real
open scoped Classical

private lemma hoeffding_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ) :
    p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) ≤ exp (a ^ 2 / 8) := by
  by_cases h0 : p = 0
  · subst h0; simp only [zero_mul, zero_add, sub_zero, neg_zero, exp_zero, mul_one]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : p = 1
  · subst h1; simp only [sub_self, zero_mul, exp_zero, mul_one, add_zero]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hq_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hden_pos : ∀ x : ℝ, 0 < p * exp x + (1 - p) := fun x => by positivity
  let f (x : ℝ) : ℝ := x ^ 2 / 8 + p * x - log (p * exp x + (1 - p))
  let df (x : ℝ) : ℝ := x / 4 + p - (p * exp x) / (p * exp x + (1 - p))
  have hdf : ∀ x : ℝ, HasDerivAt f (df x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have h0 := (hasDerivAt_pow 2 x).div_const 8
      have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by norm_num; ring
      rwa [heq] at h0
    have h2 : HasDerivAt (fun t : ℝ => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun t : ℝ => p * exp t + (1 - p)) (p * exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul p).add_const (1 - p)
    have h4 : HasDerivAt (fun t : ℝ => log (p * exp t + (1 - p)))
        ((p * exp x) / (p * exp x + (1 - p))) x :=
      h3.log (ne_of_gt (hden_pos x))
    exact (h1.add h2).sub h4
  have hddf : ∀ x : ℝ, HasDerivAt df
      (1 / 4 - (p * exp x * (1 - p)) / (p * exp x + (1 - p)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t / 4 + p) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const 4).add_const p
    have hnum : HasDerivAt (fun t : ℝ => p * exp t) (p * exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t : ℝ => p * exp t + (1 - p)) (p * exp x) x := by
      simpa using hnum.add_const (1 - p)
    have hq := hnum.div hden (ne_of_gt (hden_pos x))
    have hsimp : (p * exp x * (p * exp x + (1 - p)) - p * exp x * (p * exp x)) /
        (p * exp x + (1 - p)) ^ 2 = (p * exp x * (1 - p)) / (p * exp x + (1 - p)) ^ 2 := by
      ring
    rw [hsimp] at hq
    exact h1.sub hq
  have hdf_mono : Monotone df := by
    apply monotone_of_deriv_nonneg (fun x => (hddf x).differentiableAt)
    intro x
    rw [(hddf x).deriv]
    have hd := hden_pos x
    have hsq : 0 ≤ (p * exp x - (1 - p)) ^ 2 := sq_nonneg _
    have hle : p * exp x * (1 - p) / (p * exp x + (1 - p)) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hdf0 : df 0 = 0 := by
    dsimp only [df]; simp [exp_zero]
  have hf0 : f 0 = 0 := by
    dsimp only [f]; simp [exp_zero]
  have hf_nonneg : 0 ≤ f a := by
    rcases le_total 0 a with ha | ha
    · have hmono : MonotoneOn f (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun x _ => (hdf x).differentiableAt.continuousAt.continuousWithinAt
        · exact fun x _ => (hdf x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hdf x).deriv]
          have hx0 : (0 : ℝ) ≤ x := le_of_lt (by simpa using hx)
          rw [← hdf0]
          exact hdf_mono hx0
      simpa [hf0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
    · have hanti : AntitoneOn f (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun x _ => (hdf x).differentiableAt.continuousAt.continuousWithinAt
        · exact fun x _ => (hdf x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hdf x).deriv]
          have hx0 : x ≤ (0 : ℝ) := le_of_lt (by simpa using hx)
          rw [← hdf0]
          exact hdf_mono hx0
      simpa [hf0] using hanti (Set.mem_Iic.mpr ha) (Set.mem_Iic.mpr le_rfl) ha
  have hlog : log (p * exp a + (1 - p)) ≤ a ^ 2 / 8 + p * a := by
    dsimp only [f] at hf_nonneg; linarith
  have hexp_le : p * exp a + (1 - p) ≤ exp (a ^ 2 / 8 + p * a) := by
    calc p * exp a + (1 - p) = exp (log (p * exp a + (1 - p))) := (exp_log (hden_pos a)).symm
      _ ≤ exp (a ^ 2 / 8 + p * a) := exp_le_exp.mpr hlog
  have hmul := mul_le_mul_of_nonneg_left hexp_le (le_of_lt (exp_pos (-p * a)))
  have hlhs : exp (-p * a) * (p * exp a + (1 - p)) =
      p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := by
    have : exp (-p * a) * exp a = exp ((1 - p) * a) := by rw [← exp_add]; ring_nf
    calc exp (-p * a) * (p * exp a + (1 - p))
        = p * (exp (-p * a) * exp a) + (1 - p) * exp (-p * a) := by ring
      _ = p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := by rw [this]
  have hrhs : exp (-p * a) * exp (a ^ 2 / 8 + p * a) = exp (a ^ 2 / 8) := by
    rw [← exp_add]; ring_nf
  linarith

private lemma sum_pi_bool_split {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (f g : (α → Bool) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ a ∈ B, ω₁ a = ω₂ a) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ a ∉ B, ω₁ a = ω₂ a) → g ω₁ = g ω₂) :
    (∑ ω : α → Bool, f ω * g ω) / (2 : ℝ) ^ Fintype.card α =
      ((∑ ω : α → Bool, f ω) / (2 : ℝ) ^ Fintype.card α) *
      ((∑ ω : α → Bool, g ω) / (2 : ℝ) ^ Fintype.card α) := by
  let split : (α → Bool) ≃ (({a : α // a ∈ B} → Bool) × ({a : α // a ∉ B} → Bool)) :=
    { toFun := fun ω => (fun a => ω a.1, fun a => ω a.1)
      invFun := fun p a => if h : a ∈ B then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩
      left_inv := fun ω => by funext a; by_cases h : a ∈ B <;> simp [h]
      right_inv := fun p => by
        ext a
        · simp [a.2]
        · simp [a.2] }
  let f₀ (x : {a : α // a ∈ B} → Bool) : ℝ := f (split.symm (x, fun _ => false))
  let g₀ (y : {a : α // a ∉ B} → Bool) : ℝ := g (split.symm (fun _ => false, y))
  have hf_eq : ∀ ω, f ω = f₀ (split ω).1 := by
    intro ω; apply hf; intro a ha; simp [split, ha]
  have hg_eq : ∀ ω, g ω = g₀ (split ω).2 := by
    intro ω; apply hg; intro a ha; simp [split, ha]
  have hprod : ∑ ω : α → Bool, f ω * g ω =
      (∑ x : {a : α // a ∈ B} → Bool, f₀ x) * (∑ y : {a : α // a ∉ B} → Bool, g₀ y) := by
    rw [Fintype.sum_equiv split _ (fun p => f₀ p.1 * g₀ p.2) (fun ω => by rw [hf_eq ω, hg_eq ω])]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hsum_f : ∑ ω : α → Bool, f ω =
      (∑ x : {a : α // a ∈ B} → Bool, f₀ x) * (2 : ℝ) ^ Fintype.card {a : α // a ∉ B} := by
    rw [Fintype.sum_equiv split _ (fun p => f₀ p.1) (fun ω => hf_eq ω)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum, mul_comm]
  have hsum_g : ∑ ω : α → Bool, g ω =
      (2 : ℝ) ^ Fintype.card {a : α // a ∈ B} * (∑ y : {a : α // a ∉ B} → Bool, g₀ y) := by
    rw [Fintype.sum_equiv split _ (fun p => g₀ p.2) (fun ω => hg_eq ω)]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Fintype.card_bool]
  have hcard : Fintype.card {a : α // a ∈ B} + Fintype.card {a : α // a ∉ B} = Fintype.card α := by
    rw [Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (fun a : α => a ∈ B)
    omega
  have hpow : (2 : ℝ) ^ Fintype.card {a : α // a ∈ B} * (2 : ℝ) ^ Fintype.card {a : α // a ∉ B} =
      (2 : ℝ) ^ Fintype.card α := by
    rw [← pow_add, hcard]
  have h2ne : (2 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
  rw [hprod, hsum_f, hsum_g]
  field_simp [h2ne]
  rw [← hpow]
  ring

private lemma expect_prod_indep {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (S : Finset ι) (B : ι → Finset α) (g : ι → (α → Bool) → ℝ)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hdep : ∀ i ∈ S, ∀ ω₁ ω₂, (∀ a ∈ B i, ω₁ a = ω₂ a) → g i ω₁ = g i ω₂) :
    (∑ ω : α → Bool, ∏ i ∈ S, g i ω) / (2 : ℝ) ^ Fintype.card α =
      ∏ i ∈ S, ((∑ ω : α → Bool, g i ω) / (2 : ℝ) ^ Fintype.card α) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [Fintype.card_bool]
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint B :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hdep_s : ∀ i ∈ s, ∀ ω₁ ω₂, (∀ e ∈ B i, ω₁ e = ω₂ e) → g i ω₁ = g i ω₂ :=
      fun i hi => hdep i (Finset.mem_insert_of_mem hi)
    have hprod_dep : ∀ ω₁ ω₂, (∀ e ∉ B a, ω₁ e = ω₂ e) →
        (∏ i ∈ s, g i ω₁) = ∏ i ∈ s, g i ω₂ := by
      intro ω₁ ω₂ hagree
      refine Finset.prod_congr rfl fun i hi => hdep_s i hi ω₁ ω₂ fun e he => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have hdis : Disjoint (B a) (B i) := hdisj (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hi) hne
      exact hagree e (Finset.disjoint_right.mp hdis he)
    simp_rw [Finset.prod_insert ha]
    rw [sum_pi_bool_split (B a) (g a) (fun ω => ∏ i ∈ s, g i ω)
      (hdep a (Finset.mem_insert_self a s)) hprod_dep, ih hdisj_s hdep_s]

private lemma hoeffding_tail_bool {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (S : Finset ι) (B : ι → Finset α) (X : ι → (α → Bool) → Bool) (w : ι → ℝ)
    (p W t : ℝ) (n : ℕ)
    (hn : 0 < n) (hSn : S.card ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hW : 1 ≤ W) (ht : 0 ≤ t)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ W)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hdep : ∀ i ∈ S, ∀ ω₁ ω₂, (∀ a ∈ B i, ω₁ a = ω₂ a) → X i ω₁ = X i ω₂)
    (hprob : ∀ i ∈ S,
      (∑ ω : α → Bool, if X i ω then (1 : ℝ) else 0) / (2 : ℝ) ^ Fintype.card α = p) :
    let Z (ω : α → Bool) : ℝ := ∑ i ∈ S, w i * ((if X i ω then (1 : ℝ) else 0) - p)
    ((univ.filter fun ω : α → Bool => t ≤ |Z ω|).card : ℝ) / (2 : ℝ) ^ Fintype.card α ≤
      2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
  intro Z
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  have hWn_pos : 0 < W ^ 2 * (n : ℝ) := by positivity
  have hone_side : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) / (2 : ℝ) ^ Fintype.card α ≤
        exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
    intro sgn hsgn
    let lam : ℝ := 4 * t / (W ^ 2 * (n : ℝ))
    have hlam : 0 ≤ lam := by positivity
    have hmarkov : ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) * exp (lam * t) ≤
        ∑ ω : α → Bool, exp (lam * (sgn * Z ω)) := by
      have hcard_sum : ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) * exp (lam * t) =
          ∑ ω : α → Bool, if t ≤ sgn * Z ω then exp (lam * t) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h
      · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam)
      · exact le_of_lt (exp_pos _)
    have hmgf : (∑ ω : α → Bool, exp (lam * (sgn * Z ω))) / (2 : ℝ) ^ Fintype.card α ≤
        exp ((n : ℝ) * (lam * W) ^ 2 / 8) := by
      have hrew : ∀ ω, exp (lam * (sgn * Z ω)) =
          ∏ i ∈ S, exp (lam * sgn * w i * ((if X i ω then (1 : ℝ) else 0) - p)) := by
        intro ω
        dsimp only [Z]
        rw [Finset.mul_sum, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; ring
      simp_rw [hrew]
      rw [expect_prod_indep S B
        (fun i ω => exp (lam * sgn * w i * ((if X i ω then (1 : ℝ) else 0) - p))) hdisj
        (fun i hi ω₁ ω₂ h => by rw [hdep i hi ω₁ ω₂ h])]
      have hfactor : ∀ i ∈ S,
          (∑ ω : α → Bool, exp (lam * sgn * w i * ((if X i ω then (1 : ℝ) else 0) - p))) /
            (2 : ℝ) ^ Fintype.card α ≤ exp ((lam * W) ^ 2 / 8) := by
        intro i hi
        let a := lam * sgn * w i
        have hsplit : ∑ ω : α → Bool, exp (a * ((if X i ω then (1 : ℝ) else 0) - p)) =
            (∑ ω : α → Bool, if X i ω then (1 : ℝ) else 0) * exp ((1 - p) * a) +
            ((2 : ℝ) ^ Fintype.card α - ∑ ω : α → Bool, if X i ω then (1 : ℝ) else 0) *
              exp (-p * a) := by
          have h1 : ∑ ω : α → Bool, exp (a * ((if X i ω then (1 : ℝ) else 0) - p)) =
              ∑ ω : α → Bool, ((if X i ω then (1 : ℝ) else 0) * exp ((1 - p) * a) +
                (1 - if X i ω then (1 : ℝ) else 0) * exp (-p * a)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            cases X i ω
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, zero_mul, sub_zero, zero_add,
                one_mul]
              congr 1; ring
            · simp only [↓reduceIte, one_mul, sub_self, zero_mul, add_zero]
              congr 1; ring
          rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, nsmul_eq_mul, mul_one]
          simp
        have hmean : (∑ ω : α → Bool, exp (a * ((if X i ω then (1 : ℝ) else 0) - p))) /
            (2 : ℝ) ^ Fintype.card α = p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := by
          rw [hsplit, add_div, mul_div_right_comm, mul_div_right_comm, hprob i hi, sub_div,
            div_self (ne_of_gt h2pos), hprob i hi]
        have hmean' : (∑ ω : α → Bool, exp (lam * sgn * w i * ((if X i ω then (1 : ℝ) else 0) - p))) /
            (2 : ℝ) ^ Fintype.card α = p * exp ((1 - p) * a) + (1 - p) * exp (-p * a) := hmean
        rw [hmean']
        have hsq_le : a ^ 2 ≤ (lam * W) ^ 2 := by
          have hwi := hw i hi
          have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have ha2 : a ^ 2 = (lam * w i) ^ 2 := by
            dsimp only [a]; calc (lam * sgn * w i) ^ 2 = sgn ^ 2 * (lam * w i) ^ 2 := by ring
              _ = (lam * w i) ^ 2 := by rw [hsgn2, one_mul]
          rw [ha2]
          exact pow_le_pow_left₀ (mul_nonneg hlam hwi.1) (mul_le_mul_of_nonneg_left hwi.2 hlam) 2
        exact (hoeffding_bernoulli hp0 hp1 a).trans
          (exp_le_exp.mpr (div_le_div_of_nonneg_right hsq_le (by norm_num)))
      calc ∏ i ∈ S, ((∑ ω : α → Bool, exp (lam * sgn * w i *
              ((if X i ω then (1 : ℝ) else 0) - p))) / (2 : ℝ) ^ Fintype.card α)
          ≤ ∏ _i ∈ S, exp ((lam * W) ^ 2 / 8) :=
            Finset.prod_le_prod (fun i _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
              le_of_lt (exp_pos _)) (le_of_lt h2pos)) hfactor
        _ = exp ((S.card : ℝ) * ((lam * W) ^ 2 / 8)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ exp ((n : ℝ) * (lam * W) ^ 2 / 8) := by
            apply exp_le_exp.mpr
            have hSn' : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
            have hnn : 0 ≤ (lam * W) ^ 2 / 8 := by positivity
            linarith [mul_le_mul_of_nonneg_right hSn' hnn]
    have hdiv : ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) /
        (2 : ℝ) ^ Fintype.card α * exp (lam * t) ≤ exp ((n : ℝ) * (lam * W) ^ 2 / 8) := by
      have h1 : ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) /
          (2 : ℝ) ^ Fintype.card α * exp (lam * t) =
          (((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) * exp (lam * t)) /
          (2 : ℝ) ^ Fintype.card α := by ring
      rw [h1]
      exact (div_le_div_of_nonneg_right hmarkov (le_of_lt h2pos)).trans hmgf
    have hstep := mul_le_mul_of_nonneg_right hdiv (le_of_lt (exp_pos (-(lam * t))))
    have hcancel : exp (lam * t) * exp (-(lam * t)) = 1 := by rw [← exp_add]; simp
    have hcalc : (n : ℝ) * (lam * W) ^ 2 / 8 + -(lam * t) = -2 * t ^ 2 / (W ^ 2 * (n : ℝ)) := by
      dsimp only [lam]
      field_simp [ne_of_gt hWn_pos]
      ring
    calc ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) / (2 : ℝ) ^ Fintype.card α
        = ((univ.filter fun ω : α → Bool => t ≤ sgn * Z ω).card : ℝ) / (2 : ℝ) ^ Fintype.card α *
          (exp (lam * t) * exp (-(lam * t))) := by rw [hcancel, mul_one]
      _ ≤ exp ((n : ℝ) * (lam * W) ^ 2 / 8) * exp (-(lam * t)) := by linarith
      _ = exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by rw [← exp_add, hcalc]
  have hsub : (univ.filter fun ω : α → Bool => t ≤ |Z ω|) ⊆
      (univ.filter fun ω : α → Bool => t ≤ 1 * Z ω) ∪
      (univ.filter fun ω : α → Bool => t ≤ (-1) * Z ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · left; linarith
    · right; linarith
  have hcard : ((univ.filter fun ω : α → Bool => t ≤ |Z ω|).card : ℝ) ≤
      ((univ.filter fun ω : α → Bool => t ≤ 1 * Z ω).card : ℝ) +
      ((univ.filter fun ω : α → Bool => t ≤ (-1) * Z ω).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := hone_side 1 (Or.inl rfl)
  have h2 := hone_side (-1) (Or.inr rfl)
  have hdiv := div_le_div_of_nonneg_right hcard (le_of_lt h2pos)
  rw [add_div] at hdiv
  linarith

private lemma prob_single_coord {α : Type*} [Fintype α] [DecidableEq α] (e : α) (b : Bool) :
    (∑ ω : α → Bool, if ω e = b then (1 : ℝ) else 0) / (2 : ℝ) ^ Fintype.card α = 1 / 2 := by
  let split : (α → Bool) ≃ (Bool × ({a : α // a ≠ e} → Bool)) :=
    { toFun := fun ω => (ω e, fun a => ω a.1)
      invFun := fun p a => if h : a = e then p.1 else p.2 ⟨a, h⟩
      left_inv := fun ω => by funext a; by_cases h : a = e <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i a; simp [a.2] }
  have hsum : ∑ ω : α → Bool, (if ω e = b then (1 : ℝ) else 0) =
      (2 : ℝ) ^ Fintype.card {a : α // a ≠ e} := by
    rw [Fintype.sum_equiv split (fun ω => if ω e = b then (1 : ℝ) else 0)
      (fun p => if p.1 = b then (1 : ℝ) else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    cases b <;> simp [Fintype.card_bool]
  have hcard : Fintype.card {a : α // a ≠ e} + 1 = Fintype.card α := by
    have h1 : Fintype.card {a : α // a ≠ e} = (univ.erase e).card := by
      rw [Fintype.card_subtype]
      congr 1; ext a; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨e⟩
    omega
  rw [hsum, ← hcard, pow_succ]
  have hne : (2 : ℝ) ^ Fintype.card {a : α // a ≠ e} ≠ 0 := by positivity
  field_simp [hne]

private lemma prob_two_coords {α : Type*} [Fintype α] [DecidableEq α] {e₁ e₂ : α} (hne : e₁ ≠ e₂)
    (b₁ b₂ : Bool) :
    (∑ ω : α → Bool, if ω e₁ = b₁ ∧ ω e₂ = b₂ then (1 : ℝ) else 0) /
      (2 : ℝ) ^ Fintype.card α = 1 / 4 := by
  have hmul : ∀ ω : α → Bool, (if ω e₁ = b₁ ∧ ω e₂ = b₂ then (1 : ℝ) else 0) =
      (if ω e₁ = b₁ then (1 : ℝ) else 0) * (if ω e₂ = b₂ then (1 : ℝ) else 0) := by
    intro ω; by_cases h1 : ω e₁ = b₁ <;> by_cases h2 : ω e₂ = b₂ <;> simp [h1, h2]
  simp_rw [hmul]
  rw [sum_pi_bool_split {e₁}
    (fun ω => if ω e₁ = b₁ then (1 : ℝ) else 0)
    (fun ω => if ω e₂ = b₂ then (1 : ℝ) else 0)
    (fun ω₁ ω₂ h => by rw [h e₁ (Finset.mem_singleton_self e₁)])
    (fun ω₁ ω₂ h => by rw [h e₂ (by simp [hne.symm])])]
  rw [prob_single_coord e₁ b₁, prob_single_coord e₂ b₂]
  norm_num


lemma orient_main :
    ∀ (n : ℕ) (I : Type) [Fintype I] (H : SimpleGraph (Fin n)) (W : ℝ)
      (w₁ : Fin n → Fin n → ℝ) (w₂ : Fin n → Fin n → Fin n → ℝ)
      (L : I → Finset (Fin n)) (t : ℝ),
      1 ≤ W → 0 ≤ t →
      (∀ v u, 0 ≤ w₁ v u ∧ w₁ v u ≤ W) →
      (∀ x y u, 0 ≤ w₂ x y u ∧ w₂ x y u ≤ W) →
      ((n + n ^ 2 + Fintype.card I * n ^ 2 : ℕ) : ℝ) * 2 *
        Real.exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) < 1 →
      ∃ D : Fin n → Finset (Fin n),
        (∀ u v, v ∈ D u → u ∉ D v) ∧
        (∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v) ∧
        (∀ v, |(∑ u ∈ H.neighborFinset v, if v ∈ D u then w₁ v u else 0) -
          (∑ u ∈ H.neighborFinset v, w₁ v u) / 2| < t) ∧
        (∀ x y, x ≠ y → |(∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
          if x ∈ D u ∧ y ∈ D u then w₂ x y u else 0) -
          (∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y, w₂ x y u) / 4| < t) ∧
        (∀ i x y, x ≠ y → |((D x ∩ D y ∩ L i).card : ℝ) -
          ((H.neighborFinset x ∩ H.neighborFinset y ∩ L i).card : ℝ) / 4| < t) := by
  intro n I _ H W w₁ w₂ L t hW ht hw₁ hw₂ hbudget
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun u => Fin.elim0 u,
      fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun _ u => Fin.elim0 u⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let E := H.edgeFinset
  let Ω := {e : Sym2 (Fin n) // e ∈ E} → Bool
  let orient (ω : Ω) (u : Fin n) : Finset (Fin n) :=
    H.neighborFinset u |>.filter fun v =>
      ∃ h : s(u, v) ∈ E, (u < v ∧ ω ⟨s(u, v), h⟩ = true) ∨ (v < u ∧ ω ⟨s(u, v), h⟩ = false)
  have hmem_E : ∀ {u v : Fin n}, H.Adj u v → s(u, v) ∈ E := fun h =>
    SimpleGraph.mem_edgeFinset.mpr h
  have horient_iff : ∀ (ω : Ω) (u v : Fin n) (h : H.Adj u v),
      v ∈ orient ω u ↔ ω ⟨s(u, v), hmem_E h⟩ = decide (u < v) := by
    intro ω u v h
    have hne : u ≠ v := H.ne_of_adj h
    simp only [orient, Finset.mem_filter, SimpleGraph.mem_neighborFinset, h, true_and]
    constructor
    · rintro ⟨_, (⟨huv, htrue⟩ | ⟨hvu, hfalse⟩)⟩
      · simp [huv, htrue]
      · have hnot : ¬ u < v := not_lt.mpr (le_of_lt hvu)
        simp [hnot, hfalse]
    · intro heq
      refine ⟨hmem_E h, ?_⟩
      rcases lt_or_gt_of_ne hne with huv | hvu
      · left; exact ⟨huv, by simpa [huv] using heq⟩
      · right; exact ⟨hvu, by simpa [not_lt.mpr (le_of_lt hvu)] using heq⟩
  have hasym : ∀ ω u v, v ∈ orient ω u → u ∉ orient ω v := by
    intro ω u v hv hu
    have hadj : H.Adj u v := (SimpleGraph.mem_neighborFinset H u v).mp (Finset.mem_filter.mp hv).1
    have h1 := (horient_iff ω u v hadj).mp hv
    have h2 := (horient_iff ω v u hadj.symm).mp hu
    have hswap : (⟨s(v, u), hmem_E hadj.symm⟩ : {e // e ∈ E}) = ⟨s(u, v), hmem_E hadj⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [hswap, h1] at h2
    have hne : u ≠ v := H.ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with huv | hvu
    · have : ¬ v < u := not_lt.mpr (le_of_lt huv)
      simp [huv, this] at h2
    · have : ¬ u < v := not_lt.mpr (le_of_lt hvu)
      simp [hvu, this] at h2
  have hcover : ∀ ω u v, (v ∈ orient ω u ∨ u ∈ orient ω v) ↔ H.Adj u v := by
    intro ω u v
    constructor
    · rintro (h | h)
      · exact (SimpleGraph.mem_neighborFinset H u v).mp (Finset.mem_filter.mp h).1
      · exact ((SimpleGraph.mem_neighborFinset H v u).mp (Finset.mem_filter.mp h).1).symm
    · intro hadj
      rw [horient_iff ω u v hadj, horient_iff ω v u hadj.symm]
      have hswap : (⟨s(v, u), hmem_E hadj.symm⟩ : {e // e ∈ E}) = ⟨s(u, v), hmem_E hadj⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hswap]
      have hne : u ≠ v := H.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with huv | hvu
      · have hnot : ¬ v < u := not_lt.mpr (le_of_lt huv)
        simp only [huv, hnot, decide_true, decide_false]
        cases ω ⟨s(u, v), hmem_E hadj⟩ <;> simp
      · have hnot : ¬ u < v := not_lt.mpr (le_of_lt hvu)
        simp only [hvu, hnot, decide_true, decide_false]
        cases ω ⟨s(u, v), hmem_E hadj⟩ <;> simp
  let bad1 (v : Fin n) (ω : Ω) : Prop :=
    t ≤ |(∑ u ∈ H.neighborFinset v, if v ∈ orient ω u then w₁ v u else 0) -
      (∑ u ∈ H.neighborFinset v, w₁ v u) / 2|
  let bad2 (p : Fin n × Fin n) (ω : Ω) : Prop :=
    p.1 ≠ p.2 ∧ t ≤ |(∑ u ∈ H.neighborFinset p.1 ∩ H.neighborFinset p.2,
      if p.1 ∈ orient ω u ∧ p.2 ∈ orient ω u then w₂ p.1 p.2 u else 0) -
      (∑ u ∈ H.neighborFinset p.1 ∩ H.neighborFinset p.2, w₂ p.1 p.2 u) / 4|
  let bad3 (q : I × Fin n × Fin n) (ω : Ω) : Prop :=
    q.2.1 ≠ q.2.2 ∧ t ≤ |((orient ω q.2.1 ∩ orient ω q.2.2 ∩ L q.1).card : ℝ) -
      ((H.neighborFinset q.2.1 ∩ H.neighborFinset q.2.2 ∩ L q.1).card : ℝ) / 4|
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} := by positivity
  have htail1 : ∀ v : Fin n,
      ((univ.filter fun ω : Ω => bad1 v ω).card : ℝ) /
        (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} ≤
      2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
    intro v
    let S := H.neighborFinset v
    let B (u : Fin n) : Finset {e : Sym2 (Fin n) // e ∈ E} :=
      if h : H.Adj u v then {⟨s(u, v), hmem_E h⟩} else ∅
    let X (u : Fin n) (ω : Ω) : Bool := decide (v ∈ orient ω u)
    have hZ : ∀ ω : Ω,
        (∑ u ∈ S, if v ∈ orient ω u then w₁ v u else 0) - (∑ u ∈ S, w₁ v u) / 2 =
        ∑ u ∈ S, w₁ v u * ((if X u ω then (1 : ℝ) else 0) - (1 / 2 : ℝ)) := by
      intro ω
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [X]
      by_cases h : v ∈ orient ω u <;> simp [h] <;> ring
    have hfeq : (univ.filter fun ω : Ω => bad1 v ω) =
        (univ.filter fun ω : Ω => t ≤ |∑ u ∈ S, w₁ v u * ((if X u ω then (1 : ℝ) else 0) - 1 / 2)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad1]
      rw [hZ ω]
    rw [hfeq]
    apply hoeffding_tail_bool
      S B X (w₁ v) (1 / 2) W t n hn (by simpa using Finset.card_le_univ S) (by norm_num)
      (by norm_num) hW ht (fun u _ => hw₁ v u)
    · intro u₁ hu₁ u₂ hu₂ hne
      have h1 : H.Adj u₁ v := ((SimpleGraph.mem_neighborFinset H v u₁).mp hu₁).symm
      have h2 : H.Adj u₂ v := ((SimpleGraph.mem_neighborFinset H v u₂).mp hu₂).symm
      dsimp only [Function.onFun, B]
      rw [dif_pos h1, dif_pos h2, Finset.disjoint_singleton]
      intro heq
      have hsym := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne h
      · exact H.ne_of_adj (h ▸ h1) rfl
    · intro u hu ω₁ ω₂ hagree
      have hadj : H.Adj u v := ((SimpleGraph.mem_neighborFinset H v u).mp hu).symm
      dsimp only [X]
      simp only [horient_iff _ u v hadj]
      rw [hagree ⟨s(u, v), hmem_E hadj⟩ (by simp [B, hadj])]
    · intro u hu
      have hadj : H.Adj u v := ((SimpleGraph.mem_neighborFinset H v u).mp hu).symm
      have hrew : ∀ ω : Ω, (if X u ω then (1 : ℝ) else 0) =
          if ω ⟨s(u, v), hmem_E hadj⟩ = decide (u < v) then 1 else 0 := by
        intro ω; simp [X, horient_iff ω u v hadj]
      simp_rw [hrew]
      exact prob_single_coord
        (⟨s(u, v), hmem_E hadj⟩ : {e : Sym2 (Fin n) // e ∈ E}) (decide (u < v))
  have htail2 : ∀ p : Fin n × Fin n,
      ((univ.filter fun ω : Ω => bad2 p ω).card : ℝ) /
        (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} ≤
      2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
    intro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      have hempty : (univ.filter fun ω : Ω => bad2 (x, x) ω) = ∅ := by
        ext ω; simp [bad2]
      rw [hempty]; simp; positivity
    let S := H.neighborFinset x ∩ H.neighborFinset y
    let B (u : Fin n) : Finset {e : Sym2 (Fin n) // e ∈ E} :=
      if h : H.Adj u x ∧ H.Adj u y then
        {⟨s(u, x), hmem_E h.1⟩, ⟨s(u, y), hmem_E h.2⟩}
      else ∅
    let X (u : Fin n) (ω : Ω) : Bool := decide (x ∈ orient ω u ∧ y ∈ orient ω u)
    have hZ : ∀ ω : Ω,
        (∑ u ∈ S, if x ∈ orient ω u ∧ y ∈ orient ω u then w₂ x y u else 0) -
          (∑ u ∈ S, w₂ x y u) / 4 =
        ∑ u ∈ S, w₂ x y u * ((if X u ω then (1 : ℝ) else 0) - (1 / 4 : ℝ)) := by
      intro ω
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [X]
      by_cases h : x ∈ orient ω u ∧ y ∈ orient ω u <;> simp [h] <;> ring
    have hfeq : (univ.filter fun ω : Ω => bad2 (x, y) ω) =
        (univ.filter fun ω : Ω => t ≤ |∑ u ∈ S, w₂ x y u * ((if X u ω then (1 : ℝ) else 0) - 1 / 4)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad2, hxy, ne_eq,
        not_false_eq_true, true_and]
      rw [hZ ω]
    rw [hfeq]
    apply hoeffding_tail_bool
      S B X (w₂ x y) (1 / 4) W t n hn (by simpa using Finset.card_le_univ S) (by norm_num)
      (by norm_num) hW ht (fun u _ => hw₂ x y u)
    · intro u₁ hu₁ u₂ hu₂ hne
      have h1 : H.Adj u₁ x ∧ H.Adj u₁ y := by
        have hm := Finset.mem_inter.mp hu₁
        exact ⟨((SimpleGraph.mem_neighborFinset H x u₁).mp hm.1).symm,
          ((SimpleGraph.mem_neighborFinset H y u₁).mp hm.2).symm⟩
      have h2 : H.Adj u₂ x ∧ H.Adj u₂ y := by
        have hm := Finset.mem_inter.mp hu₂
        exact ⟨((SimpleGraph.mem_neighborFinset H x u₂).mp hm.1).symm,
          ((SimpleGraph.mem_neighborFinset H y u₂).mp hm.2).symm⟩
      dsimp only [Function.onFun, B]
      rw [dif_pos h1, dif_pos h2]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with heq | heq
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.1) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.1) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
    · intro u hu ω₁ ω₂ hagree
      have h1 : H.Adj u x ∧ H.Adj u y := by
        have hm := Finset.mem_inter.mp hu
        exact ⟨((SimpleGraph.mem_neighborFinset H x u).mp hm.1).symm,
          ((SimpleGraph.mem_neighborFinset H y u).mp hm.2).symm⟩
      dsimp only [X]
      simp only [horient_iff _ u x h1.1, horient_iff _ u y h1.2]
      rw [hagree ⟨s(u, x), hmem_E h1.1⟩ (by simp [B, h1]),
        hagree ⟨s(u, y), hmem_E h1.2⟩ (by simp [B, h1])]
    · intro u hu
      have h1 : H.Adj u x ∧ H.Adj u y := by
        have hm := Finset.mem_inter.mp hu
        exact ⟨((SimpleGraph.mem_neighborFinset H x u).mp hm.1).symm,
          ((SimpleGraph.mem_neighborFinset H y u).mp hm.2).symm⟩
      have hne_e : (⟨s(u, x), hmem_E h1.1⟩ : {e // e ∈ E}) ≠ ⟨s(u, y), hmem_E h1.2⟩ := by
        intro heq
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩
        · exact hxy h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
      have hrew : ∀ ω : Ω, (if X u ω then (1 : ℝ) else 0) =
          if ω ⟨s(u, x), hmem_E h1.1⟩ = decide (u < x) ∧
             ω ⟨s(u, y), hmem_E h1.2⟩ = decide (u < y) then 1 else 0 := by
        intro ω; simp [X, horient_iff ω u x h1.1, horient_iff ω u y h1.2]
      simp_rw [hrew]
      exact prob_two_coords
        hne_e (decide (u < x)) (decide (u < y))
  have htail3 : ∀ q : I × Fin n × Fin n,
      ((univ.filter fun ω : Ω => bad3 q ω).card : ℝ) /
        (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} ≤
      2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
    intro ⟨i, x, y⟩
    by_cases hxy : x = y
    · subst hxy
      have hempty : (univ.filter fun ω : Ω => bad3 (i, x, x) ω) = ∅ := by
        ext ω; simp [bad3]
      rw [hempty]; simp; positivity
    let S := H.neighborFinset x ∩ H.neighborFinset y ∩ L i
    let B (z : Fin n) : Finset {e : Sym2 (Fin n) // e ∈ E} :=
      if h : H.Adj x z ∧ H.Adj y z then
        {⟨s(x, z), hmem_E h.1⟩, ⟨s(y, z), hmem_E h.2⟩}
      else ∅
    let X (z : Fin n) (ω : Ω) : Bool := decide (z ∈ orient ω x ∧ z ∈ orient ω y)
    have hZ : ∀ ω : Ω,
        ((orient ω x ∩ orient ω y ∩ L i).card : ℝ) - (S.card : ℝ) / 4 =
        ∑ z ∈ S, (1 : ℝ) * ((if X z ω then (1 : ℝ) else 0) - (1 / 4 : ℝ)) := by
      intro ω
      have hcard_eq : (orient ω x ∩ orient ω y ∩ L i).card =
          ∑ z ∈ S, if z ∈ orient ω x ∧ z ∈ orient ω y then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1
        ext z
        simp only [S, Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hzx, hzy⟩, hzL⟩
          exact ⟨⟨⟨(Finset.mem_filter.mp hzx).1, (Finset.mem_filter.mp hzy).1⟩, hzL⟩, hzx, hzy⟩
        · rintro ⟨⟨_, hzL⟩, hzx, hzy⟩
          exact ⟨⟨hzx, hzy⟩, hzL⟩
      rw [hcard_eq]
      push_cast
      have hSdiv : (S.card : ℝ) / 4 = ∑ _z ∈ S, (1 / 4 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hSdiv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [X]
      by_cases h : z ∈ orient ω x ∧ z ∈ orient ω y <;> simp [h]
    have hfeq : (univ.filter fun ω : Ω => bad3 (i, x, y) ω) =
        (univ.filter fun ω : Ω => t ≤ |∑ z ∈ S, (1 : ℝ) * ((if X z ω then (1 : ℝ) else 0) - 1 / 4)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad3, hxy, ne_eq,
        not_false_eq_true, true_and]
      rw [hZ ω]
    rw [hfeq]
    apply hoeffding_tail_bool
      S B X (fun _ => (1 : ℝ)) (1 / 4) W t n hn (by simpa using Finset.card_le_univ S) (by norm_num)
      (by norm_num) hW ht (fun _ _ => ⟨by norm_num, hW⟩)
    · intro z₁ hz₁ z₂ hz₂ hne
      have h1 : H.Adj x z₁ ∧ H.Adj y z₁ := by
        have hm := Finset.mem_inter.mp (Finset.mem_inter.mp hz₁).1
        exact ⟨(SimpleGraph.mem_neighborFinset H x z₁).mp hm.1,
          (SimpleGraph.mem_neighborFinset H y z₁).mp hm.2⟩
      have h2 : H.Adj x z₂ ∧ H.Adj y z₂ := by
        have hm := Finset.mem_inter.mp (Finset.mem_inter.mp hz₂).1
        exact ⟨(SimpleGraph.mem_neighborFinset H x z₂).mp hm.1,
          (SimpleGraph.mem_neighborFinset H y z₂).mp hm.2⟩
      dsimp only [Function.onFun, B]
      rw [dif_pos h1, dif_pos h2]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with heq | heq
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.1) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.1) rfl
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
    · intro z hz ω₁ ω₂ hagree
      have h1 : H.Adj x z ∧ H.Adj y z := by
        have hm := Finset.mem_inter.mp (Finset.mem_inter.mp hz).1
        exact ⟨(SimpleGraph.mem_neighborFinset H x z).mp hm.1,
          (SimpleGraph.mem_neighborFinset H y z).mp hm.2⟩
      dsimp only [X]
      simp only [horient_iff _ x z h1.1, horient_iff _ y z h1.2]
      rw [hagree ⟨s(x, z), hmem_E h1.1⟩ (by simp [B, h1]),
        hagree ⟨s(y, z), hmem_E h1.2⟩ (by simp [B, h1])]
    · intro z hz
      have h1 : H.Adj x z ∧ H.Adj y z := by
        have hm := Finset.mem_inter.mp (Finset.mem_inter.mp hz).1
        exact ⟨(SimpleGraph.mem_neighborFinset H x z).mp hm.1,
          (SimpleGraph.mem_neighborFinset H y z).mp hm.2⟩
      have hne_e : (⟨s(x, z), hmem_E h1.1⟩ : {e // e ∈ E}) ≠ ⟨s(y, z), hmem_E h1.2⟩ := by
        intro heq
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨_, h⟩
        · exact hxy h
        · exact H.ne_of_adj (h ▸ h1.2) rfl
      have hrew : ∀ ω : Ω, (if X z ω then (1 : ℝ) else 0) =
          if ω ⟨s(x, z), hmem_E h1.1⟩ = decide (x < z) ∧
             ω ⟨s(y, z), hmem_E h1.2⟩ = decide (y < z) then 1 else 0 := by
        intro ω; simp [X, horient_iff ω x z h1.1, horient_iff ω y z h1.2]
      simp_rw [hrew]
      exact prob_two_coords
        hne_e (decide (x < z)) (decide (y < z))
  let badCount (ω : Ω) : ℕ :=
    (univ.filter fun v : Fin n => bad1 v ω).card +
    (univ.filter fun p : Fin n × Fin n => bad2 p ω).card +
    (univ.filter fun q : I × Fin n × Fin n => bad3 q ω).card
  have hsum_bad : (∑ ω : Ω, (badCount ω : ℝ)) < (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} := by
    have hswap1 : ∑ ω : Ω, ((univ.filter fun v : Fin n => bad1 v ω).card : ℝ) =
        ∑ v : Fin n, ((univ.filter fun ω : Ω => bad1 v ω).card : ℝ) := by
      simp_rw [Finset.card_filter]; push_cast; rw [Finset.sum_comm]
    have hswap2 : ∑ ω : Ω, ((univ.filter fun p : Fin n × Fin n => bad2 p ω).card : ℝ) =
        ∑ p : Fin n × Fin n, ((univ.filter fun ω : Ω => bad2 p ω).card : ℝ) := by
      simp_rw [Finset.card_filter]; push_cast; rw [Finset.sum_comm]
    have hswap3 : ∑ ω : Ω, ((univ.filter fun q : I × Fin n × Fin n => bad3 q ω).card : ℝ) =
        ∑ q : I × Fin n × Fin n, ((univ.filter fun ω : Ω => bad3 q ω).card : ℝ) := by
      simp_rw [Finset.card_filter]; push_cast; rw [Finset.sum_comm]
    have htot : (∑ ω : Ω, (badCount ω : ℝ)) /
        (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} < 1 := by
      dsimp only [badCount]
      push_cast
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap1, hswap2, hswap3,
        add_div, add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div]
      calc (∑ v : Fin n, ((univ.filter fun ω : Ω => bad1 v ω).card : ℝ) /
              (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E}) +
            (∑ p : Fin n × Fin n, ((univ.filter fun ω : Ω => bad2 p ω).card : ℝ) /
              (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E}) +
            (∑ q : I × Fin n × Fin n, ((univ.filter fun ω : Ω => bad3 q ω).card : ℝ) /
              (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E})
          ≤ (∑ _v : Fin n, 2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ)))) +
            (∑ _p : Fin n × Fin n, 2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ)))) +
            (∑ _q : I × Fin n × Fin n, 2 * exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ)))) :=
            add_le_add (add_le_add (Finset.sum_le_sum fun v _ => htail1 v)
              (Finset.sum_le_sum fun p _ => htail2 p))
              (Finset.sum_le_sum fun q _ => htail3 q)
        _ = ((n + n ^ 2 + Fintype.card I * n ^ 2 : ℕ) : ℝ) * 2 *
            exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
        _ < 1 := hbudget
    exact (div_lt_one h2pos).mp htot
  have hsum_lt : (∑ ω : Ω, badCount ω) < ∑ _ω : Ω, 1 := by
    have hrhs : (∑ _ω : Ω, (1 : ℝ)) = (2 : ℝ) ^ Fintype.card {e : Sym2 (Fin n) // e ∈ E} := by
      dsimp only [Ω]
      simp [Fintype.card_bool]
    have hreal : ((∑ ω : Ω, badCount ω : ℕ) : ℝ) < ((∑ _ω : Ω, 1 : ℕ) : ℝ) := by
      push_cast; rw [hrhs]; exact hsum_bad
    exact_mod_cast hreal
  obtain ⟨ω, _, hlt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hzero : badCount ω = 0 := by omega
  have hb1 : ∀ v : Fin n, ¬ bad1 v ω := by
    intro v hv
    have hpos : 0 < (univ.filter fun v : Fin n => bad1 v ω).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    dsimp only [badCount] at hzero; omega
  have hb2 : ∀ x y : Fin n, x ≠ y → ¬ bad2 (x, y) ω := by
    intro x y hxy hv
    have hpos : 0 < (univ.filter fun p : Fin n × Fin n => bad2 p ω).card :=
      Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    dsimp only [badCount] at hzero; omega
  have hb3 : ∀ i x y, x ≠ y → ¬ bad3 (i, x, y) ω := by
    intro i x y hxy hv
    have hpos : 0 < (univ.filter fun q : I × Fin n × Fin n => bad3 q ω).card :=
      Finset.card_pos.mpr ⟨(i, x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    dsimp only [badCount] at hzero; omega
  refine ⟨orient ω, hasym ω, hcover ω, ?_, ?_, ?_⟩
  · intro v; exact lt_of_not_ge (hb1 v)
  · intro x y hxy; exact lt_of_not_ge fun h => hb2 x y hxy ⟨hxy, h⟩
  · intro i x y hxy; exact lt_of_not_ge fun h => hb3 i x y hxy ⟨hxy, h⟩

end Orient

namespace Parity

open Finset Function
open scoped Classical

private lemma hall_matching_step1 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n))
    (O : Finset (Fin n)) (α : ℝ)
    (hK : 4 * n ≤ 3 * (2 * Fintype.card ι)) (hα : 0 < α)
    (hα10 : 10 ≤ α * (2 * Fintype.card ι : ℝ))
    (hdeg : ∀ v : Fin n, α * (2 * Fintype.card ι : ℝ) ≤
      ((univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card : ℝ))
    (hcodeg : ∀ x y : Fin n, x ≠ y →
      ((univ.filter fun s : ι × Fin 2 =>
        x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
      (11 / 10 : ℝ) * α ^ 2 * (2 * Fintype.card ι : ℝ)) :
    ∃ φ : O → ι × Fin 2, Injective φ ∧ ∀ v : O, v.1 ∈ D (par (φ v)) ∧ v.1 ∈ A (φ v).1 := by
  let t (v : O) : Finset (ι × Fin 2) := univ.filter fun s => v.1 ∈ D (par s) ∧ v.1 ∈ A s.1
  have hhall : ∀ X : Finset O, X.card ≤ (X.biUnion t).card := by
    intro X
    by_cases hX0 : X.card = 0
    · omega
    have hXpos : 1 ≤ X.card := Nat.one_le_iff_ne_zero.mpr hX0
    let U := X.biUnion t
    let d (s : ι × Fin 2) : ℝ := ((X.filter fun v => s ∈ t v).card : ℝ)
    let S : ℝ := (2 * Fintype.card ι : ℝ)
    have hSpos : 0 < S := by
      have : 0 < α * S := by linarith
      nlinarith
    have hX_le_n : (X.card : ℝ) ≤ (n : ℝ) := by
      have h1 : X.card ≤ Fintype.card O := Finset.card_le_univ X
      have h2 : Fintype.card O = O.card := Fintype.card_coe O
      have h3 : O.card ≤ n := by simpa using Finset.card_le_univ O
      exact_mod_cast (h1.trans (h2.le.trans h3))
    have hX_le_S : (X.card : ℝ) ≤ (3 / 4 : ℝ) * S := by
      have hK' : (4 * n : ℝ) ≤ 3 * S := by dsimp only [S]; exact_mod_cast hK
      linarith
    have hE_eq : ∑ s ∈ U, d s = ∑ v ∈ X, ((t v).card : ℝ) := by
      have hnat : ∑ s ∈ U, (X.filter fun v => s ∈ t v).card = ∑ v ∈ X, (t v).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hsub : t v ⊆ U := Finset.subset_biUnion_of_mem t hv
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, smul_eq_mul, mul_one]
      dsimp only [d]
      exact_mod_cast hnat
    have hE_lo : (X.card : ℝ) * (α * S) ≤ ∑ s ∈ U, d s := by
      rw [hE_eq]
      calc (X.card : ℝ) * (α * S) = ∑ _v ∈ X, (α * S) := by simp
        _ ≤ ∑ v ∈ X, ((t v).card : ℝ) := Finset.sum_le_sum fun v _ => hdeg v.1
    have hE_pos : 0 < ∑ s ∈ U, d s := by
      have hX1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXpos
      nlinarith
    have hE2_eq : ∑ s ∈ U, d s ^ 2 =
        (∑ v ∈ X, ((t v).card : ℝ)) +
        ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, ((t v₁ ∩ t v₂).card : ℝ) := by
      have hnat : ∑ s ∈ U, (X.filter fun v => s ∈ t v).card ^ 2 =
          (∑ v ∈ X, (t v).card) +
          ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, (t v₁ ∩ t v₂).card := by
        have hsq : ∀ s ∈ U, (X.filter fun v => s ∈ t v).card ^ 2 =
            (X.filter fun v => s ∈ t v).card +
            ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, if s ∈ t v₁ ∩ t v₂ then 1 else 0 := by
          intro s _
          let Fs := X.filter fun v => s ∈ t v
          have h1 : Fs.card ^ 2 = Fs.card + Fs.card * (Fs.card - 1) := by
            cases h : Fs.card with
            | zero => simp
            | succ m => simp; ring
          rw [h1]
          congr 1
          have h2 : ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, (if s ∈ t v₁ ∩ t v₂ then 1 else 0) =
              ∑ v₁ ∈ Fs, (Fs.erase v₁).card := by
            trans ∑ v₁ ∈ X, if s ∈ t v₁ then (Fs.erase v₁).card else 0
            · refine Finset.sum_congr rfl fun v₁ _ => ?_
              by_cases hv₁ : s ∈ t v₁
              · simp only [hv₁, if_true]
                trans ∑ v₂ ∈ X.erase v₁, if s ∈ t v₂ then 1 else 0
                · refine Finset.sum_congr rfl fun v₂ _ => by simp [mem_inter, hv₁]
                · rw [← Finset.card_filter]
                  congr 1
                  ext v₂
                  simp only [Fs, mem_filter, mem_erase]
                  tauto
              · simp only [hv₁, if_false]
                refine Finset.sum_eq_zero fun v₂ _ => by simp [mem_inter, hv₁]
            · rw [← Finset.sum_filter]
          rw [h2]
          have h3 : ∀ v₁ ∈ Fs, (Fs.erase v₁).card = Fs.card - 1 := fun v₁ hv₁ =>
            Finset.card_erase_of_mem hv₁
          rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hsub : t v ⊆ U := Finset.subset_biUnion_of_mem t hv
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            Finset.sum_const, smul_eq_mul, mul_one]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          have hsub : t v₁ ∩ t v₂ ⊆ U :=
            Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem t hv₁)
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            Finset.sum_const, smul_eq_mul, mul_one]
      dsimp only [d]
      exact_mod_cast hnat
    have hE2_hi : ∑ s ∈ U, d s ^ 2 ≤
        (∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S) := by
      rw [hE2_eq, ← hE_eq]
      gcongr
      calc ∑ v₁ ∈ X, ∑ v₂ ∈ X.erase v₁, ((t v₁ ∩ t v₂).card : ℝ)
          ≤ ∑ v₁ ∈ X, ∑ _v₂ ∈ X.erase v₁, ((11 / 10 : ℝ) * α ^ 2 * S) := by
            refine Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ hv₂ => ?_
            have hne : v₁.1 ≠ v₂.1 := fun h => (Finset.mem_erase.mp hv₂).1 (Subtype.ext h.symm)
            have hfeq : t v₁ ∩ t v₂ = univ.filter fun s : ι × Fin 2 =>
                v₁.1 ∈ D (par s) ∧ v₂.1 ∈ D (par s) ∧ v₁.1 ∈ A s.1 ∧ v₂.1 ∈ A s.1 := by
              ext s; simp only [t, mem_inter, mem_filter, mem_univ, true_and]; tauto
            rw [hfeq]
            exact hcodeg v₁.1 v₂.1 hne
        _ ≤ ∑ _v₁ ∈ X, ((X.card : ℝ) * ((11 / 10 : ℝ) * α ^ 2 * S)) := by
            refine Finset.sum_le_sum fun v₁ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle : ((X.erase v₁).card : ℝ) ≤ (X.card : ℝ) := by
              exact_mod_cast Finset.card_erase_le
            have hnn : 0 ≤ (11 / 10 : ℝ) * α ^ 2 * S := by positivity
            exact mul_le_mul_of_nonneg_right hle hnn
        _ = (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcs : (∑ s ∈ U, d s) ^ 2 ≤ (U.card : ℝ) * ∑ s ∈ U, d s ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) d
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact h
    have hden_pos : 0 < (∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S) :=
      add_pos_of_pos_of_nonneg hE_pos (by positivity)
    have hmain : (X.card : ℝ) * ((∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) ≤
        (∑ s ∈ U, d s) ^ 2 := by
      have hterm1 : (X.card : ℝ) * (∑ s ∈ U, d s) ≤ (1 / 10 : ℝ) * (∑ s ∈ U, d s) ^ 2 := by
        have h1 : 10 * (X.card : ℝ) ≤ (X.card : ℝ) * (α * S) := by nlinarith
        have h2 : 10 * (X.card : ℝ) ≤ ∑ s ∈ U, d s := by linarith
        nlinarith
      have hterm2 : (X.card : ℝ) * ((X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) ≤
          (33 / 40 : ℝ) * (∑ s ∈ U, d s) ^ 2 := by
        have hsq : ((X.card : ℝ) * (α * S)) ^ 2 ≤ (∑ s ∈ U, d s) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hE_lo 2
        have hnn : 0 ≤ (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S) := by positivity
        calc (X.card : ℝ) * ((X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S))
            ≤ ((3 / 4 : ℝ) * S) * ((X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) :=
              mul_le_mul_of_nonneg_right hX_le_S hnn
          _ = (33 / 40 : ℝ) * ((X.card : ℝ) * (α * S)) ^ 2 := by ring
          _ ≤ (33 / 40 : ℝ) * (∑ s ∈ U, d s) ^ 2 := by linarith
      rw [mul_add]
      linarith [sq_nonneg (∑ s ∈ U, d s)]
    have hU_ge : (X.card : ℝ) ≤ (U.card : ℝ) := by
      have h1 : (X.card : ℝ) * ((∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) ≤
          (U.card : ℝ) * ((∑ s ∈ U, d s) + (X.card : ℝ) ^ 2 * ((11 / 10 : ℝ) * α ^ 2 * S)) :=
        hmain.trans (hcs.trans (mul_le_mul_of_nonneg_left hE2_hi (Nat.cast_nonneg _)))
      exact le_of_mul_le_mul_right h1 hden_pos
    exact_mod_cast hU_ge
  obtain ⟨φ, hφinj, hφmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact ⟨φ, hφinj, fun v => (Finset.mem_filter.mp (hφmem v)).2⟩

private lemma flatMap_pair_length {β : Type*} (Q : List (β × β)) :
    (Q.flatMap fun p => [p.1, p.2]).length = 2 * Q.length := by
  induction Q with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    ring

private lemma flatMap_pair_even {β : Type*} (Q : List (β × β)) (i : Fin Q.length) :
    (Q.flatMap fun p => [p.1, p.2])[2 * i.1]'(by rw [flatMap_pair_length]; omega) = Q[i].1 := by
  induction Q with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [Nat.mul_succ, Nat.add_assoc] using ih j

private lemma flatMap_pair_odd {β : Type*} (Q : List (β × β)) (i : Fin Q.length) :
    (Q.flatMap fun p => [p.1, p.2])[2 * i.1 + 1]'(by rw [flatMap_pair_length]; omega) = Q[i].2 := by
  induction Q with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [Nat.mul_succ, Nat.add_assoc] using ih j

private lemma perm_flatMap_pair {β : Type*} {l₁ l₂ : List (β × β)} (h : l₁.Perm l₂) :
    (l₁.flatMap fun p => [p.1, p.2]).Perm (l₂.flatMap fun p => [p.1, p.2]) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma exists_perm_cons {β : Type*} {l : List β} {x : β} (hx : x ∈ l) :
    ∃ l₀ : List β, l.Perm (x :: l₀) := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨as, List.Perm.refl _⟩
    · obtain ⟨l₀, hperm⟩ := ih h
      exact ⟨a :: l₀, (hperm.cons a).trans (List.Perm.swap x a l₀)⟩

private lemma bad_index_card_le {β : Type*} [DecidableEq β]
    (compat : β → β → Prop) (R : Finset β) (Δ : ℕ)
    (hbad : ∀ s ∈ R, (R.filter fun s' => s' ≠ s ∧ ¬ compat s s').card ≤ Δ)
    (P : List (β × β)) (a : β) (haR : a ∈ R)
    (f : β × β → β)
    (hfR : ∀ p ∈ P, f p ∈ R)
    (hfne : ∀ p ∈ P, f p ≠ a)
    (hfinj : Function.Injective fun i : Fin P.length => f P[i]) :
    ((univ : Finset (Fin P.length)).filter fun i => ¬ compat a (f P[i])).card ≤ Δ := by
  let bad := (univ : Finset (Fin P.length)).filter fun i => ¬ compat a (f P[i])
  have hmap : bad.image (fun i : Fin P.length => f P[i]) ⊆
      R.filter fun s' => s' ≠ a ∧ ¬ compat a s' := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    have hi' := (Finset.mem_filter.mp hi).2
    have hp : P[i] ∈ P := List.getElem_mem i.2
    exact Finset.mem_filter.mpr ⟨hfR P[i] hp, hfne P[i] hp, hi'⟩
  calc bad.card = (bad.image fun i : Fin P.length => f P[i]).card :=
        (Finset.card_image_of_injective bad hfinj).symm
    _ ≤ (R.filter fun s' => s' ≠ a ∧ ¬ compat a s').card := Finset.card_le_card hmap
    _ ≤ Δ := hbad a haR

private lemma exists_compat_pairing {β : Type*} [DecidableEq β]
    (compat : β → β → Prop)
    (hsym : ∀ a b, compat a b → compat b a)
    (R : Finset β) (Δ : ℕ)
    (heven : Even R.card)
    (hbad : ∀ s ∈ R, (R.filter fun s' => s' ≠ s ∧ ¬ compat s s').card ≤ Δ)
    (hroom : 5 * Δ + 2 ≤ R.card) :
    ∃ P : List (β × β),
      (∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2) ∧
      (P.flatMap fun p => [p.1, p.2]).Nodup ∧
      (P.flatMap fun p => [p.1, p.2]).toFinset = R := by
  have haux : ∀ k : ℕ, ∀ P : List (β × β),
      (∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2) →
      (P.flatMap fun p => [p.1, p.2]).Nodup →
      (R \ (P.flatMap fun p => [p.1, p.2]).toFinset).card = 2 * k →
      ∃ Q : List (β × β),
        (∀ p ∈ Q, p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2) ∧
        (Q.flatMap fun p => [p.1, p.2]).Nodup ∧
        (Q.flatMap fun p => [p.1, p.2]).toFinset = R := by
    intro k
    induction k with
    | zero =>
      intro P hP hnodup hrem
      refine ⟨P, hP, hnodup, ?_⟩
      have hsub : (P.flatMap fun p => [p.1, p.2]).toFinset ⊆ R := by
        intro x hx
        rw [List.mem_toFinset, List.mem_flatMap] at hx
        obtain ⟨p, hp, hxp⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
        rcases hxp with rfl | rfl
        · exact (hP p hp).1
        · exact (hP p hp).2.1
      have hempty : R \ (P.flatMap fun p => [p.1, p.2]).toFinset = ∅ :=
        Finset.card_eq_zero.mp (by simpa using hrem)
      exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    | succ k ih =>
      intro P hP hnodup hrem
      let M := (P.flatMap fun p => [p.1, p.2]).toFinset
      let U := R \ M
      have hMsub : M ⊆ R := by
        intro x hx
        rw [List.mem_toFinset, List.mem_flatMap] at hx
        obtain ⟨p, hp, hxp⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
        rcases hxp with rfl | rfl
        · exact (hP p hp).1
        · exact (hP p hp).2.1
      have hMcard : M.card = 2 * P.length := by
        rw [List.toFinset_card_of_nodup hnodup, flatMap_pair_length P]
      have hUcard : U.card = 2 * (k + 1) := hrem
      have hUpos : 2 ≤ U.card := by omega
      obtain ⟨a, haU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have haR : a ∈ R := (Finset.mem_sdiff.mp haU).1
      have haM : a ∉ M := (Finset.mem_sdiff.mp haU).2
      have hUa_pos : 0 < (U.erase a).card := by
        rw [Finset.card_erase_of_mem haU]; omega
      by_cases hgood : ∃ b ∈ U.erase a, compat a b
      · obtain ⟨b, hbUa, hab_c⟩ := hgood
        have hba : b ≠ a := (Finset.mem_erase.mp hbUa).1
        have hbU : b ∈ U := (Finset.mem_erase.mp hbUa).2
        have hbR : b ∈ R := (Finset.mem_sdiff.mp hbU).1
        have hbM : b ∉ M := (Finset.mem_sdiff.mp hbU).2
        let P' := (a, b) :: P
        have hP' : ∀ p ∈ P', p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨haR, hbR, hba.symm, hab_c⟩
          · exact hP p hp
        have hnodup' : (P'.flatMap fun p => [p.1, p.2]).Nodup := by
          simp only [P', List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
            List.mem_cons]
          refine ⟨fun h => ?_, fun h => hbM (List.mem_toFinset.mpr h), hnodup⟩
          rcases h with rfl | h
          · exact hba rfl
          · exact haM (List.mem_toFinset.mpr h)
        have hM' : (P'.flatMap fun p => [p.1, p.2]).toFinset = insert a (insert b M) := by
          ext x; simp [P', M]
        have hrem' : (R \ (P'.flatMap fun p => [p.1, p.2]).toFinset).card = 2 * k := by
          rw [hM']
          have h1 : R \ insert a (insert b M) = (U.erase a).erase b := by
            ext x; simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [h1, Finset.card_erase_of_mem hbUa, Finset.card_erase_of_mem haU]
          omega
        exact ih P' hP' hnodup' hrem'
      · push Not at hgood
        obtain ⟨b, hbUa⟩ := Finset.card_pos.mp hUa_pos
        have hba : b ≠ a := (Finset.mem_erase.mp hbUa).1
        have hbU : b ∈ U := (Finset.mem_erase.mp hbUa).2
        have hbR : b ∈ R := (Finset.mem_sdiff.mp hbU).1
        have hbM : b ∉ M := (Finset.mem_sdiff.mp hbU).2
        have hUa_sub : U.erase a ⊆ R.filter fun s' => s' ≠ a ∧ ¬ compat a s' := by
          intro c hc
          have hca : c ≠ a := (Finset.mem_erase.mp hc).1
          have hcR : c ∈ R := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hc).2).1
          exact Finset.mem_filter.mpr ⟨hcR, hca, hgood c hc⟩
        have hUle : U.card - 1 ≤ Δ := by
          have := (Finset.card_le_card hUa_sub).trans (hbad a haR)
          rw [Finset.card_erase_of_mem haU] at this
          exact this
        have hRsplit : U.card + M.card = R.card := Finset.card_sdiff_add_card_eq_card hMsub
        have hPlen : 2 * Δ < P.length := by omega
        -- Find an index i < P.length with compat a (P[i].1) ∧ compat b (P[i].2)
        have hP_inj1 : Function.Injective (fun i : Fin P.length => P[i].1) := by
          intro i j heq
          by_contra hne
          have h1 := List.nodup_iff_injective_getElem.mp hnodup
          have hlen := flatMap_pair_length P
          have h2 : (⟨2 * i.1, by omega⟩ : Fin (P.flatMap fun p => [p.1, p.2]).length) =
              ⟨2 * j.1, by omega⟩ := by
            apply h1
            simpa only [flatMap_pair_even P i, flatMap_pair_even P j] using heq
          have : 2 * i.1 = 2 * j.1 := congrArg Fin.val h2
          exact hne (Fin.ext (by omega))
        have hP_inj2 : Function.Injective (fun i : Fin P.length => P[i].2) := by
          intro i j heq
          by_contra hne
          have h1 := List.nodup_iff_injective_getElem.mp hnodup
          have hlen := flatMap_pair_length P
          have h2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (P.flatMap fun p => [p.1, p.2]).length) =
              ⟨2 * j.1 + 1, by omega⟩ := by
            apply h1
            simpa only [flatMap_pair_odd P i, flatMap_pair_odd P j] using heq
          have : 2 * i.1 + 1 = 2 * j.1 + 1 := congrArg Fin.val h2
          exact hne (Fin.ext (by omega))
        let bad1 := (univ : Finset (Fin P.length)).filter fun i => ¬ compat a P[i].1
        let bad2 := (univ : Finset (Fin P.length)).filter fun i => ¬ compat b P[i].2
        have hbad1 : bad1.card ≤ Δ :=
          bad_index_card_le compat R Δ hbad P a haR Prod.fst (fun p hp => (hP p hp).1)
            (fun p hp h => haM (h ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)))
            hP_inj1
        have hbad2 : bad2.card ≤ Δ :=
          bad_index_card_le compat R Δ hbad P b hbR Prod.snd (fun p hp => (hP p hp).2.1)
            (fun p hp h => hbM (h ▸ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)))
            hP_inj2
        have hex_i : ∃ i : Fin P.length, compat a P[i].1 ∧ compat b P[i].2 := by
          have hcard : (bad1 ∪ bad2).card < (univ : Finset (Fin P.length)).card := by
            have := Finset.card_union_le bad1 bad2
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          simp only [Finset.mem_union, bad1, bad2, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_not] at hi
          exact ⟨i, hi.1, hi.2⟩
        obtain ⟨i, hax, hby⟩ := hex_i
        let x := P[i].1
        let y := P[i].2
        have hxy_mem : (x, y) ∈ P := by
          change (P[i].1, P[i].2) ∈ P
          exact List.getElem_mem i.2
        obtain ⟨P₀, hperm⟩ := exists_perm_cons hxy_mem
        let P' := (a, x) :: (b, y) :: P₀
        have hP₀_mem : ∀ p ∈ P₀, p ∈ P := fun p hp => hperm.symm.subset (List.mem_cons_of_mem _ hp)
        have hP' : ∀ p ∈ P', p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≠ p.2 ∧ compat p.1 p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · have hxM : x ∈ M := by
              rw [List.mem_toFinset, List.mem_flatMap]; exact ⟨(x, y), hxy_mem, by simp⟩
            refine ⟨haR, (hP _ hxy_mem).1, ?_, hax⟩
            intro h; dsimp only at h; exact haM (h ▸ hxM)
          · rcases List.mem_cons.mp hp with rfl | hp
            · have hyM : y ∈ M := by
                rw [List.mem_toFinset, List.mem_flatMap]; exact ⟨(x, y), hxy_mem, by simp⟩
              refine ⟨hbR, (hP _ hxy_mem).2.1, ?_, hby⟩
              intro h; dsimp only at h; exact hbM (h ▸ hyM)
            · exact hP p (hP₀_mem p hp)
        have hflat_perm : (P.flatMap fun p => [p.1, p.2]).Perm
            (x :: y :: P₀.flatMap fun p => [p.1, p.2]) := by
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append] using
            perm_flatMap_pair hperm
        have hnodup_xy : (x :: y :: P₀.flatMap fun p => [p.1, p.2]).Nodup :=
          (List.Perm.nodup_iff hflat_perm).mp hnodup
        have hnodup' : (P'.flatMap fun p => [p.1, p.2]).Nodup := by
          have hperm' : (P'.flatMap fun p => [p.1, p.2]).Perm
              (a :: b :: x :: y :: P₀.flatMap fun p => [p.1, p.2]) := by
            simp only [P', List.flatMap_cons, List.cons_append, List.nil_append]
            exact List.Perm.cons a (List.Perm.swap b x _)
          rw [List.Perm.nodup_iff hperm', List.nodup_cons, List.nodup_cons]
          refine ⟨fun h => ?_, fun h => ?_, hnodup_xy⟩
          · rcases List.mem_cons.mp h with rfl | h
            · exact hba rfl
            · exact haM (List.mem_toFinset.mpr ((List.Perm.mem_iff hflat_perm).mpr h))
          · exact hbM (List.mem_toFinset.mpr ((List.Perm.mem_iff hflat_perm).mpr h))
        have hM' : (P'.flatMap fun p => [p.1, p.2]).toFinset = insert a (insert b M) := by
          ext z
          simp only [M, P', List.mem_toFinset, List.flatMap_cons, List.cons_append,
            List.nil_append, List.mem_cons, Finset.mem_insert]
          rw [List.Perm.mem_iff hflat_perm]
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | rfl | rfl | rfl | hz)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
          · rintro (rfl | rfl | rfl | rfl | hz)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
        have hrem' : (R \ (P'.flatMap fun p => [p.1, p.2]).toFinset).card = 2 * k := by
          rw [hM']
          have h1 : R \ insert a (insert b M) = (U.erase a).erase b := by
            ext z
            simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨fun ⟨hzR, hza, hzb, hzM⟩ => ⟨hzb, hza, hzR, hzM⟩,
              fun ⟨hzb, hza, hzR, hzM⟩ => ⟨hzR, hza, hzb, hzM⟩⟩
          rw [h1, Finset.card_erase_of_mem hbUa, Finset.card_erase_of_mem haU]
          omega
        exact ih P' hP' hnodup' hrem'
  obtain ⟨k, hk⟩ := heven
  exact haux k [] (by simp) (by simp) (by simp; omega)

private lemma greedy_pair_assign {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n))
    (O : Finset (Fin n)) (Δ M : ℕ)
    (hasym : ∀ u v, v ∈ D u → u ∉ D v) (hM1 : 1 ≤ M)
    (hparLoad : ∀ u : Fin n, (univ.filter fun s : ι × Fin 2 => par s = u).card ≤ Δ)
    (hpair : ∀ s₁ s₂ : ι × Fin 2, s₁.1 ≠ s₂.1 → par s₁ ≠ par s₂ →
      Fintype.card ι / M + 2 * Δ + 2 < (D (par s₁) ∩ D (par s₂) ∩ (A s₁.1 ∩ A s₂.1)).card)
    (w₀ : ι × Fin 2 → Option (Fin n))
    (dom₀ : Finset (ι × Fin 2))
    (hdom₀ : ∀ s, (w₀ s).isSome ↔ s ∈ dom₀)
    (hmem₀ : ∀ s v, w₀ s = some v → v ∈ D (par s) ∧ v ∈ A s.1)
    (htree₀ : ∀ k v₀ v₁, w₀ (k, 0) = some v₀ → w₀ (k, 1) = some v₁ → v₀ ≠ v₁)
    (huniq₀ : ∀ s₁ s₂ v₁ v₂, s₁ ≠ s₂ → w₀ s₁ = some v₁ → w₀ s₂ = some v₂ →
      s(par s₁, v₁) ≠ s(par s₂, v₂))
    (hcnt₀ : ∀ v : Fin n, (univ.filter fun s => w₀ s = some v).card = if v ∈ O then 1 else 0)
    (P : List ((ι × Fin 2) × (ι × Fin 2)))
    (hP_len : P.length ≤ Fintype.card ι)
    (hP_compat : ∀ p ∈ P, p.1.1 ≠ p.2.1 ∧ par p.1 ≠ par p.2)
    (hP_nodup : (P.flatMap fun p => [p.1, p.2]).Nodup)
    (hP_disj : ∀ s ∈ P.flatMap (fun p => [p.1, p.2]), s ∉ dom₀) :
    ∃ (w : ι × Fin 2 → Option (Fin n)) (load : Fin n → ℕ),
      (∀ s, (w s).isSome ↔ s ∈ dom₀ ∨ s ∈ P.flatMap fun p => [p.1, p.2]) ∧
      (∀ s v, w s = some v → v ∈ D (par s) ∧ v ∈ A s.1) ∧
      (∀ k v₀ v₁, w (k, 0) = some v₀ → w (k, 1) = some v₁ → v₀ ≠ v₁) ∧
      (∀ s₁ s₂ v₁ v₂, s₁ ≠ s₂ → w s₁ = some v₁ → w s₂ = some v₂ →
        s(par s₁, v₁) ≠ s(par s₂, v₂)) ∧
      (∀ v : Fin n, (univ.filter fun s => w s = some v).card =
        (if v ∈ O then 1 else 0) + 2 * load v) ∧
      (∀ v : Fin n, load v ≤ M) ∧
      (∑ v : Fin n, load v = P.length) := by
  induction P with
  | nil =>
    refine ⟨w₀, fun _ => 0, ?_, hmem₀, htree₀, huniq₀, ?_, fun _ => Nat.zero_le M, by simp⟩
    · intro s; simp [hdom₀]
    · intro v; simp [hcnt₀]
  | cons p Ps ih =>
    have hPs_len : Ps.length ≤ Fintype.card ι := by simp at hP_len; omega
    have hPs_compat : ∀ q ∈ Ps, q.1.1 ≠ q.2.1 ∧ par q.1 ≠ par q.2 :=
      fun q hq => hP_compat q (List.mem_cons_of_mem _ hq)
    have hflat_eq : ((p :: Ps).flatMap fun q => [q.1, q.2]) =
        p.1 :: p.2 :: Ps.flatMap fun q => [q.1, q.2] := by simp
    rw [hflat_eq] at hP_nodup hP_disj
    have hPs_nodup : (Ps.flatMap fun q => [q.1, q.2]).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp hP_nodup).2).2
    have hPs_disj : ∀ s ∈ Ps.flatMap (fun q => [q.1, q.2]), s ∉ dom₀ :=
      fun s hs => hP_disj s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
    obtain ⟨w, load, hdom, hmem, htree, huniq, hcnt, hload_le, hload_sum⟩ :=
      ih hPs_len hPs_compat hPs_nodup hPs_disj
    have hp1_not : p.1 ∉ dom₀ ∧ p.1 ∉ Ps.flatMap (fun q => [q.1, q.2]) :=
      ⟨hP_disj p.1 (List.mem_cons_self ..), fun h =>
        (List.nodup_cons.mp hP_nodup).1 (List.mem_cons_of_mem _ h)⟩
    have hp2_not : p.2 ∉ dom₀ ∧ p.2 ∉ Ps.flatMap (fun q => [q.1, q.2]) :=
      ⟨hP_disj p.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        (List.nodup_cons.mp (List.nodup_cons.mp hP_nodup).2).1⟩
    have hp12_ne : p.1 ≠ p.2 := fun h =>
      (List.nodup_cons.mp hP_nodup).1 (h ▸ List.mem_cons_self ..)
    have hw_p1 : w p.1 = none := Option.not_isSome_iff_eq_none.mp (by rw [hdom]; tauto)
    have hw_p2 : w p.2 = none := Option.not_isSome_iff_eq_none.mp (by rw [hdom]; tauto)
    let Full := (univ : Finset (Fin n)).filter fun v => M ≤ load v
    have hFull : Full.card ≤ Fintype.card ι / M := by
      have hmul : M * Full.card ≤ Fintype.card ι := by
        calc M * Full.card = ∑ _v ∈ Full, M := by simp [mul_comm]
          _ ≤ ∑ v ∈ Full, load v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
          _ ≤ ∑ v : Fin n, load v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = Ps.length := hload_sum
          _ ≤ Fintype.card ι := hPs_len
      exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by rw [mul_comm]; exact hmul)
    let Used1 := (univ : Finset (Fin n)).filter fun v => ∃ s, par s = par p.1 ∧ w s = some v
    let Used2 := (univ : Finset (Fin n)).filter fun v => ∃ s, par s = par p.2 ∧ w s = some v
    have hUsed_le : ∀ u : Fin n,
        ((univ : Finset (Fin n)).filter fun v => ∃ s, par s = u ∧ w s = some v).card ≤ Δ := by
      intro u
      let S_u := (univ.filter fun s : ι × Fin 2 => par s = u)
      have hsub : ((univ : Finset (Fin n)).filter fun v => ∃ s, par s = u ∧ w s = some v) ⊆
          S_u.biUnion (fun s => (w s).toFinset) := by
        intro v hv
        obtain ⟨s, hs1, hs2⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩,
          by simp [hs2]⟩
      calc ((univ : Finset (Fin n)).filter fun v => ∃ s, par s = u ∧ w s = some v).card
          ≤ (S_u.biUnion fun s => (w s).toFinset).card := Finset.card_le_card hsub
        _ ≤ ∑ s ∈ S_u, (w s).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S_u, 1 := Finset.sum_le_sum fun s _ => by cases w s <;> simp
        _ = S_u.card := by simp
        _ ≤ Δ := hparLoad u
    let other (s : ι × Fin 2) : ι × Fin 2 := (s.1, if s.2 = 0 then 1 else 0)
    let Part1 := (w (other p.1)).toFinset
    let Part2 := (w (other p.2)).toFinset
    have hPart1 : Part1.card ≤ 1 := by dsimp only [Part1]; cases w (other p.1) <;> simp
    have hPart2 : Part2.card ≤ 1 := by dsimp only [Part2]; cases w (other p.2) <;> simp
    let Bad := Full ∪ Used1 ∪ Used2 ∪ Part1 ∪ Part2
    have hBad : Bad.card ≤ Fintype.card ι / M + 2 * Δ + 2 := by
      have h1 := Finset.card_union_le (Full ∪ Used1 ∪ Used2 ∪ Part1) Part2
      have h2 := Finset.card_union_le (Full ∪ Used1 ∪ Used2) Part1
      have h3 := Finset.card_union_le (Full ∪ Used1) Used2
      have h4 := Finset.card_union_le Full Used1
      have hu1 : Used1.card ≤ Δ := hUsed_le (par p.1)
      have hu2 : Used2.card ≤ Δ := hUsed_le (par p.2)
      dsimp only [Bad]
      omega
    let Cand := D (par p.1) ∩ D (par p.2) ∩ (A p.1.1 ∩ A p.2.1)
    have hp_c := hP_compat p (List.mem_cons_self ..)
    have hCand : Bad.card < Cand.card := hBad.trans_lt (hpair p.1 p.2 hp_c.1 hp_c.2)
    obtain ⟨v, hvCand, hvNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hCand
    have hvFull : load v < M := by
      by_contra h
      exact hvNotBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)))))
    have hvUsed1 : ∀ s, par s = par p.1 → w s ≠ some v := by
      intro s hs hws
      exact hvNotBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hws⟩)))))
    have hvUsed2 : ∀ s, par s = par p.2 → w s ≠ some v := by
      intro s hs hws
      exact hvNotBad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hws⟩))))
    have hvPart1 : w (other p.1) ≠ some v := by
      intro hws
      exact hvNotBad (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [Part1, hws])))
    have hvPart2 : w (other p.2) ≠ some v := by
      intro hws
      exact hvNotBad (Finset.mem_union_right _ (by simp [Part2, hws]))
    have hvD1 : v ∈ D (par p.1) := (Finset.mem_inter.mp (Finset.mem_inter.mp hvCand).1).1
    have hvD2 : v ∈ D (par p.2) := (Finset.mem_inter.mp (Finset.mem_inter.mp hvCand).1).2
    have hvA1 : v ∈ A p.1.1 := (Finset.mem_inter.mp (Finset.mem_inter.mp hvCand).2).1
    have hvA2 : v ∈ A p.2.1 := (Finset.mem_inter.mp (Finset.mem_inter.mp hvCand).2).2
    let w' (s : ι × Fin 2) : Option (Fin n) := if s = p.1 ∨ s = p.2 then some v else w s
    let load' (x : Fin n) : ℕ := if x = v then load x + 1 else load x
    refine ⟨w', load', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      dsimp only [w']
      by_cases hs : s = p.1 ∨ s = p.2
      · simp only [hs, if_true, Option.isSome_some, true_iff, hflat_eq, List.mem_cons]
        tauto
      · simp only [hs, if_false, hdom, hflat_eq, List.mem_cons]
        tauto
    · intro s x hx
      dsimp only [w'] at hx
      by_cases hs : s = p.1 ∨ s = p.2
      · rw [if_pos hs] at hx
        cases hx
        rcases hs with rfl | rfl
        · exact ⟨hvD1, hvA1⟩
        · exact ⟨hvD2, hvA2⟩
      · rw [if_neg hs] at hx
        exact hmem s x hx
    · intro k v₀ v₁ h0 h1
      dsimp only [w'] at h0 h1
      by_cases hs0 : (k, (0 : Fin 2)) = p.1 ∨ (k, (0 : Fin 2)) = p.2
      · by_cases hs1 : (k, (1 : Fin 2)) = p.1 ∨ (k, (1 : Fin 2)) = p.2
        · exfalso
          rcases hs0 with h0a | h0b <;> rcases hs1 with h1a | h1b
          · have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (h0a.trans h1a.symm)
            exact absurd h01 (by decide)
          · have hp1 : p.1.1 = k := (congrArg Prod.fst h0a).symm
            have hp2 : p.2.1 = k := (congrArg Prod.fst h1b).symm
            exact hp_c.1 (hp1.trans hp2.symm)
          · have hp1 : p.1.1 = k := (congrArg Prod.fst h1a).symm
            have hp2 : p.2.1 = k := (congrArg Prod.fst h0b).symm
            exact hp_c.1 (hp1.trans hp2.symm)
          · have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (h0b.trans h1b.symm)
            exact absurd h01 (by decide)
        · rw [if_pos hs0] at h0
          rw [if_neg hs1] at h1
          cases h0
          rcases hs0 with h0a | h0b
          · have hoth : other p.1 = (k, 1) := by rw [← h0a]; simp [other]
            exact fun heq => hvPart1 (hoth.symm ▸ heq ▸ h1)
          · have hoth : other p.2 = (k, 1) := by rw [← h0b]; simp [other]
            exact fun heq => hvPart2 (hoth.symm ▸ heq ▸ h1)
      · by_cases hs1 : (k, (1 : Fin 2)) = p.1 ∨ (k, (1 : Fin 2)) = p.2
        · rw [if_neg hs0] at h0
          rw [if_pos hs1] at h1
          cases h1
          rcases hs1 with h1a | h1b
          · have hoth : other p.1 = (k, 0) := by rw [← h1a]; simp [other]
            exact fun heq => hvPart1 (hoth.symm ▸ heq.symm ▸ h0)
          · have hoth : other p.2 = (k, 0) := by rw [← h1b]; simp [other]
            exact fun heq => hvPart2 (hoth.symm ▸ heq.symm ▸ h0)
        · rw [if_neg hs0] at h0
          rw [if_neg hs1] at h1
          exact htree k v₀ v₁ h0 h1
    · intro s₁ s₂ v₁ v₂ hne h1 h2 heq
      have hD_one : ∀ s x, w' s = some x → x ∈ D (par s) := by
        intro s x hx
        dsimp only [w'] at hx
        by_cases hs : s = p.1 ∨ s = p.2
        · rw [if_pos hs] at hx; cases hx; rcases hs with rfl | rfl <;> assumption
        · rw [if_neg hs] at hx; exact (hmem s x hx).1
      rcases Sym2.eq_iff.mp heq with ⟨hp_eq, hv_eq⟩ | ⟨h12, h21⟩
      · dsimp only [w'] at h1 h2
        by_cases hs1 : s₁ = p.1 ∨ s₁ = p.2
        · by_cases hs2 : s₂ = p.1 ∨ s₂ = p.2
          · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
            · exact hne rfl
            · exact hp_c.2 hp_eq
            · exact hp_c.2 hp_eq.symm
            · exact hne rfl
          · rw [if_pos hs1] at h1; rw [if_neg hs2] at h2
            cases h1; subst hv_eq
            rcases hs1 with rfl | rfl
            · exact hvUsed1 s₂ hp_eq.symm h2
            · exact hvUsed2 s₂ hp_eq.symm h2
        · by_cases hs2 : s₂ = p.1 ∨ s₂ = p.2
          · rw [if_neg hs1] at h1; rw [if_pos hs2] at h2
            cases h2; subst hv_eq
            rcases hs2 with rfl | rfl
            · exact hvUsed1 s₁ hp_eq h1
            · exact hvUsed2 s₁ hp_eq h1
          · rw [if_neg hs1] at h1; rw [if_neg hs2] at h2
            exact huniq s₁ s₂ v₁ v₂ hne h1 h2 (by rw [hp_eq, hv_eq])
      · have hd1 := hD_one s₁ v₁ h1
        have hd2 := hD_one s₂ v₂ h2
        rw [h12, h21] at hd1
        exact hasym (par s₂) v₂ hd2 hd1
    · intro x
      by_cases hxv : x = v
      · subst x
        have hfeq : (univ.filter fun s => w' s = some v) =
            insert p.1 (insert p.2 (univ.filter fun s => w s = some v)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, w']
          by_cases hs : s = p.1 ∨ s = p.2
          · rw [if_pos hs]
            exact ⟨fun _ => hs.imp id Or.inl, fun _ => rfl⟩
          · rw [if_neg hs]
            refine ⟨fun h => Or.inr (Or.inr h), fun h => ?_⟩
            rcases h with rfl | rfl | h
            · exact absurd (Or.inl rfl) hs
            · exact absurd (Or.inr rfl) hs
            · exact h
        have hp1_nf : p.1 ∉ univ.filter fun s => w s = some v := by simp [hw_p1]
        have hp2_nf : p.2 ∉ univ.filter fun s => w s = some v := by simp [hw_p2]
        rw [hfeq, Finset.card_insert_of_notMem (by simp [hp12_ne, hp1_nf]),
          Finset.card_insert_of_notMem hp2_nf, hcnt v]
        simp [load']
        omega
      · have hfeq : (univ.filter fun s => w' s = some x) = (univ.filter fun s => w s = some x) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, w']
          by_cases hs : s = p.1 ∨ s = p.2
          · rw [if_pos hs]
            have hwn : w s = none := by rcases hs with rfl | rfl <;> assumption
            rw [hwn]
            simp [Ne.symm hxv]
          · rw [if_neg hs]
        rw [hfeq, hcnt x]
        simp [load', hxv]
    · intro x
      dsimp only [load']
      split_ifs with hxv
      · subst hxv; omega
      · exact hload_le x
    · have hsum : ∑ x : Fin n, load' x = (∑ x : Fin n, load x) + 1 := by
        have hstep : ∀ x : Fin n, load' x = load x + if x = v then 1 else 0 := by
          intro x; dsimp only [load']; split_ifs <;> omega
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
      rw [hsum, hload_sum]
      simp


lemma parity_main :
    ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
      (D : Fin n → Finset (Fin n))
      (par : ι × Fin 2 → Fin n)
      (A : ι → Finset (Fin n))
      (O : Finset (Fin n))
      (α : ℝ) (Δ M : ℕ),
      (∀ u v, v ∈ D u → u ∉ D v) →
      4 * n ≤ 3 * (2 * Fintype.card ι) →
      Even O.card →
      0 < α → 1 ≤ M →
      10 ≤ α * (2 * Fintype.card ι : ℝ) →
      (∀ u : Fin n, (univ.filter fun s : ι × Fin 2 => par s = u).card ≤ Δ) →
      5 * Δ + 2 ≤ 2 * Fintype.card ι - n →
      (∀ v : Fin n, α * (2 * Fintype.card ι : ℝ) ≤
        ((univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card : ℝ)) →
      (∀ x y : Fin n, x ≠ y →
        ((univ.filter fun s : ι × Fin 2 =>
          x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
        (11 / 10 : ℝ) * α ^ 2 * (2 * Fintype.card ι : ℝ)) →
      (∀ s₁ s₂ : ι × Fin 2, s₁.1 ≠ s₂.1 → par s₁ ≠ par s₂ →
        Fintype.card ι / M + 2 * Δ + 2 <
        (D (par s₁) ∩ D (par s₂) ∩ (A s₁.1 ∩ A s₂.1)).card) →
      ∃ w : ι × Fin 2 → Fin n,
        (∀ s, w s ∈ D (par s) ∧ w s ∈ A s.1) ∧
        (∀ k : ι, w (k, 0) ≠ w (k, 1)) ∧
        (∀ s₁ s₂, s₁ ≠ s₂ → s(par s₁, w s₁) ≠ s(par s₂, w s₂)) ∧
        (∀ v : Fin n, Odd (univ.filter fun s : ι × Fin 2 => w s = v).card ↔ v ∈ O) ∧
        (∀ v : Fin n, (univ.filter fun s : ι × Fin 2 => w s = v).card ≤ 2 * M + 1) := by
  intro n ι _ _ D par A O α Δ M hasym hK hOeven hα hM1 hα10 hparLoad hΔroom hdeg hcodeg hpair
  obtain ⟨φ, hφinj, hφmem⟩ :=
    hall_matching_step1
      D par A O α hK hα hα10 hdeg hcodeg
  let dom₀ : Finset (ι × Fin 2) := univ.image φ
  have hdom₀_card : dom₀.card = O.card := by
    rw [Finset.card_image_of_injective _ hφinj, Finset.card_univ, Fintype.card_coe]
  let R : Finset (ι × Fin 2) := univ \ dom₀
  have hO_le_n : O.card ≤ n := by simpa using Finset.card_le_univ O
  have hR_card : R.card = 2 * Fintype.card ι - O.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hdom₀_card, mul_comm]
  have hR_even : Even R.card := by
    rw [hR_card]
    obtain ⟨k, hk⟩ := hOeven
    refine ⟨Fintype.card ι - k, ?_⟩
    omega
  let compat (s₁ s₂ : ι × Fin 2) : Prop := s₁.1 ≠ s₂.1 ∧ par s₁ ≠ par s₂
  have hcompat_sym : ∀ a b, compat a b → compat b a := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  have hbad : ∀ s ∈ R, (R.filter fun s' => s' ≠ s ∧ ¬ compat s s').card ≤ Δ := by
    intro s _
    let B1 := (univ : Finset (ι × Fin 2)).filter fun s' => s' ≠ s ∧ s'.1 = s.1
    let B2 := (univ : Finset (ι × Fin 2)).filter fun s' => s' ≠ s ∧ par s' = par s
    have hsub : (R.filter fun s' => s' ≠ s ∧ ¬ compat s s') ⊆ B1 ∪ B2 := by
      intro s' hs'
      have ⟨_, hne, hnc⟩ := Finset.mem_filter.mp hs'
      simp only [compat, not_and_or, not_not] at hnc
      simp only [Finset.mem_union, B1, B2, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hnc with h1 | h2
      · exact Or.inl ⟨hne, h1.symm⟩
      · exact Or.inr ⟨hne, h2.symm⟩
    have hB1 : B1.card ≤ 1 := by
      have hsub1 : B1 ⊆ {(s.1, if s.2 = 0 then 1 else 0)} := by
        intro s' hs'
        have ⟨hne, h1⟩ := (Finset.mem_filter.mp hs').2
        rw [Finset.mem_singleton]
        ext
        · exact h1
        · have h2 : s'.2 ≠ s.2 := fun h => hne (Prod.ext h1 h)
          rcases s with ⟨s1, s2⟩
          rcases s' with ⟨s'1, s'2⟩
          dsimp only at h2 ⊢
          fin_cases s2 <;> fin_cases s'2 <;> simp_all
      exact (Finset.card_le_card hsub1).trans (by simp)
    have hB2 : B2.card + 1 ≤ Δ := by
      have hsub2 : insert s B2 ⊆ univ.filter fun s' => par s' = par s := by
        intro s' hs'
        rcases Finset.mem_insert.mp hs' with rfl | hs'
        · simp
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs').2.2⟩
      have hs_not : s ∉ B2 := by simp [B2]
      have hc := (Finset.card_le_card hsub2).trans (hparLoad (par s))
      rw [Finset.card_insert_of_notMem hs_not] at hc
      exact hc
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le B1 B2).trans (by omega))
  obtain ⟨P, hP_mem, hP_nodup, hP_finset⟩ :=
    exists_compat_pairing
      compat hcompat_sym R Δ hR_even (fun s hs => by convert hbad s hs) (by omega)
  let w₀ (s : ι × Fin 2) : Option (Fin n) :=
    if hs : ∃ v : O, φ v = s then some (Classical.choose hs).1 else none
  have hw₀_phi : ∀ v : O, w₀ (φ v) = some v.1 := by
    intro v
    have hex : ∃ u : O, φ u = φ v := ⟨v, rfl⟩
    simp only [w₀, dif_pos hex]
    congr 1
    exact congrArg Subtype.val (hφinj (Classical.choose_spec hex))
  have hdom₀ : ∀ s, (w₀ s).isSome ↔ s ∈ dom₀ := by
    intro s
    simp only [w₀, dom₀, Finset.mem_image, Finset.mem_univ, true_and]
    split_ifs with hs
    · simp [hs]
    · simp [hs]
  have hmem₀ : ∀ s v, w₀ s = some v → v ∈ D (par s) ∧ v ∈ A s.1 := by
    intro s v hws
    dsimp only [w₀] at hws
    by_cases hex : ∃ u : O, φ u = s
    · rw [dif_pos hex] at hws
      have hv : (Classical.choose hex).1 = v := Option.some.inj hws
      rw [← hv]
      have hspec : φ (Classical.choose hex) = s := Classical.choose_spec hex
      have h := hφmem (Classical.choose hex)
      rw [hspec] at h
      exact h
    · rw [dif_neg hex] at hws
      cases hws
  have hw₀_inj : ∀ s₁ s₂ v, w₀ s₁ = some v → w₀ s₂ = some v → s₁ = s₂ := by
    intro s₁ s₂ v h1 h2
    dsimp only [w₀] at h1 h2
    by_cases hex1 : ∃ u : O, φ u = s₁
    · by_cases hex2 : ∃ u : O, φ u = s₂
      · rw [dif_pos hex1] at h1
        rw [dif_pos hex2] at h2
        have h1' : (Classical.choose hex1).1 = v := Option.some.inj h1
        have h2' : (Classical.choose hex2).1 = v := Option.some.inj h2
        have hv_eq : Classical.choose hex1 = Classical.choose hex2 :=
          Subtype.ext (h1'.trans h2'.symm)
        rw [← Classical.choose_spec hex1, ← Classical.choose_spec hex2, hv_eq]
      · rw [dif_neg hex2] at h2; cases h2
    · rw [dif_neg hex1] at h1; cases h1
  have htree₀ : ∀ k v₀ v₁, w₀ (k, 0) = some v₀ → w₀ (k, 1) = some v₁ → v₀ ≠ v₁ := by
    intro k v₀ v₁ h0 h1 heq
    subst heq
    have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (hw₀_inj (k, 0) (k, 1) v₀ h0 h1)
    exact absurd h01 (by decide)
  have huniq₀ : ∀ s₁ s₂ v₁ v₂, s₁ ≠ s₂ → w₀ s₁ = some v₁ → w₀ s₂ = some v₂ →
      s(par s₁, v₁) ≠ s(par s₂, v₂) := by
    intro s₁ s₂ v₁ v₂ hne h1 h2 heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨h12, h21⟩
    · subst hv
      exact hne (hw₀_inj s₁ s₂ v₁ h1 h2)
    · have hd1 := (hmem₀ s₁ v₁ h1).1
      have hd2 := (hmem₀ s₂ v₂ h2).1
      rw [h12, h21] at hd1
      exact hasym (par s₂) v₂ hd2 hd1
  have hcnt₀ : ∀ v : Fin n, (univ.filter fun s => w₀ s = some v).card = if v ∈ O then 1 else 0 := by
    intro v
    by_cases hv : v ∈ O
    · simp only [hv, if_true]
      have hfeq : (univ.filter fun s => w₀ s = some v) = {φ ⟨v, hv⟩} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hs; exact hw₀_inj s (φ ⟨v, hv⟩) v hs (hw₀_phi ⟨v, hv⟩)
        · rintro rfl; exact hw₀_phi ⟨v, hv⟩
      rw [hfeq, Finset.card_singleton]
    · simp only [hv, if_false]
      apply Finset.card_eq_zero.mpr
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hs
      dsimp only [w₀] at hs
      by_cases hex : ∃ u : O, φ u = s
      · rw [dif_pos hex] at hs
        have h1 : (Classical.choose hex).1 = v := Option.some.inj hs
        exact hv (h1 ▸ (Classical.choose hex).2)
      · rw [dif_neg hex] at hs
        cases hs
  have hP_len : P.length ≤ Fintype.card ι := by
    have hlen :=
      flatMap_pair_length P
    have hc : 2 * P.length = R.card := by
      rw [← hlen, ← List.toFinset_card_of_nodup hP_nodup, hP_finset]
    omega
  have hP_disj : ∀ s ∈ P.flatMap (fun p => [p.1, p.2]), s ∉ dom₀ := by
    intro s hs
    have : s ∈ R := hP_finset ▸ List.mem_toFinset.mpr hs
    exact (Finset.mem_sdiff.mp this).2
  obtain ⟨w, load, hdom, hmem, htree, huniq, hcnt, hload_le, _⟩ :=
    greedy_pair_assign
      D par A O Δ M hasym hM1 hparLoad hpair w₀ dom₀ hdom₀ hmem₀ htree₀ huniq₀ hcnt₀ P
      hP_len (fun p hp => (hP_mem p hp).2.2.2) hP_nodup hP_disj
  have hall_some : ∀ s : ι × Fin 2, (w s).isSome := by
    intro s
    rw [hdom]
    by_cases hs : s ∈ dom₀
    · exact Or.inl hs
    · right
      have hsR : s ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩
      rw [← hP_finset, List.mem_toFinset] at hsR
      exact hsR
  let wval (s : ι × Fin 2) : Fin n := (w s).get (hall_some s)
  have hwval_eq : ∀ s, w s = some (wval s) := fun s => (Option.some_get (hall_some s)).symm
  refine ⟨wval, fun s => hmem s (wval s) (hwval_eq s),
    fun k => htree k (wval (k, 0)) (wval (k, 1)) (hwval_eq (k, 0)) (hwval_eq (k, 1)),
    fun s₁ s₂ hne => huniq s₁ s₂ (wval s₁) (wval s₂) hne (hwval_eq s₁) (hwval_eq s₂), ?_, ?_⟩
  · intro v
    have hfeq : (univ.filter fun s => wval s = v) = (univ.filter fun s => w s = some v) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hwval_eq s, Option.some.injEq]
    rw [hfeq, hcnt v]
    by_cases hv : v ∈ O
    · simp only [hv, if_true, iff_true]; exact ⟨load v, by ring⟩
    · simp only [hv, if_false, iff_false, Nat.not_odd_iff_even]; exact ⟨load v, by ring⟩
  · intro v
    have hfeq : (univ.filter fun s => wval s = v) = (univ.filter fun s => w s = some v) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hwval_eq s, Option.some.injEq]
    rw [hfeq, hcnt v]
    have hlv := hload_le v
    split_ifs <;> omega

end Parity

open Finset SimpleGraph Real Function
open scoped Classical

private lemma weighted_sum_slots_one {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n))
    (hcover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v)
    (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (v : Fin n) :
    ((univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset v,
        if v ∈ D u then
          ((univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card : ℝ)
        else 0 := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset v,
        if v ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card
        else 0 := by
    have hite : ∀ u, (if v ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card
        else 0) =
        (if v ∈ D u then univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1 else ∅).card :=
      fun u => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hvD, hvA⟩
        have hadj : H.Adj v (par s) := ((hcover (par s) v).mp (Or.inl hvD)).symm
        refine ⟨par s, hadj, ?_⟩
        simp [hvD, hvA]
      · rintro ⟨u, _, hu⟩
        split_ifs at hu with hvD
        · simp only [mem_filter, mem_univ, true_and] at hu
          exact ⟨hu.1 ▸ hvD, hu.2⟩
        · simp at hu
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      split_ifs at hs₁ hs₂
      all_goals simp only [mem_filter, mem_univ, true_and, notMem_empty] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

private lemma weighted_sum_slots_one_undir {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (v : Fin n) :
    ((univ.filter fun s : ι × Fin 2 => H.Adj (par s) v ∧ v ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset v,
        ((univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card : ℝ) := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 => H.Adj (par s) v ∧ v ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset v,
        (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, hvA⟩
        exact ⟨par s, hadj.symm, rfl, hvA⟩
      · rintro ⟨u, hadj, rfl, hvA⟩
        exact ⟨hadj.symm, hvA⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  rfl

private lemma weighted_sum_slots_two {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n))
    (hcover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v)
    (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (x y : Fin n) :
    ((univ.filter fun s : ι × Fin 2 =>
      x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then
          ((univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ)
        else 0 := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 =>
        x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card
        else 0 := by
    have hite : ∀ u, (if x ∈ D u ∧ y ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card
        else 0) =
        (if x ∈ D u ∧ y ∈ D u then
          univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1 else ∅).card :=
      fun u => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxD, hyD, hxA, hyA⟩
        have hadjx : H.Adj x (par s) := ((hcover (par s) x).mp (Or.inl hxD)).symm
        have hadjy : H.Adj y (par s) := ((hcover (par s) y).mp (Or.inl hyD)).symm
        refine ⟨par s, ⟨hadjx, hadjy⟩, ?_⟩
        simp [hxD, hyD, hxA, hyA]
      · rintro ⟨u, _, hu⟩
        split_ifs at hu with hxyD
        · simp only [mem_filter, mem_univ, true_and] at hu
          exact ⟨hu.1 ▸ hxyD.1, hu.1 ▸ hxyD.2, hu.2.1, hu.2.2⟩
        · simp at hu
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      split_ifs at hs₁ hs₂
      all_goals simp only [mem_filter, mem_univ, true_and, notMem_empty] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

private lemma weighted_sum_slots_two_undir {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (x y : Fin n) :
    ((univ.filter fun s : ι × Fin 2 =>
      H.Adj (par s) x ∧ H.Adj (par s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        ((univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 =>
        H.Adj (par s) x ∧ H.Adj (par s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hx, hy, hxA, hyA⟩
        exact ⟨par s, ⟨hx.symm, hy.symm⟩, rfl, hxA, hyA⟩
      · rintro ⟨u, ⟨hx, hy⟩, rfl, hxA, hyA⟩
        exact ⟨hx.symm, hy.symm, hxA, hyA⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  rfl

private lemma filter_card_eq_card {α : Type*} [Fintype α]
    {P : α → Prop} {inst : DecidablePred P} {s : Finset α} (h : ∀ a, P a ↔ a ∈ s) :
    (@Finset.filter α P inst univ).card = s.card := by
  have heq : @Finset.filter α P inst univ = s := by ext a; simp [h]
  rw [heq]

private lemma inc_card_of_oriented_edges {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n)) (hasym : ∀ u v, v ∈ D u → u ∉ D v)
    (par w : ι × Fin 2 → Fin n)
    (hmem : ∀ s, w s ∈ D (par s))
    (huniq : ∀ s₁ s₂, s₁ ≠ s₂ → s(par s₁, w s₁) ≠ s(par s₂, w s₂)) :
    let E : Finset (Sym2 (Fin n)) := univ.image fun s => s(par s, w s)
    E.card = 2 * Fintype.card ι ∧
    ∀ x : Fin n, (univ.filter fun y : Fin n => s(x, y) ∈ E).card =
      (univ.filter fun s : ι × Fin 2 => par s = x).card +
      (univ.filter fun s : ι × Fin 2 => w s = x).card := by
  intro E
  have hinj_e : Injective (fun s : ι × Fin 2 => s(par s, w s)) := by
    intro s₁ s₂ heq
    by_contra hne
    exact huniq s₁ s₂ hne heq
  have hEcard : E.card = 2 * Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj_e, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_comm]
  refine ⟨hEcard, fun x => ?_⟩
  let P := univ.filter fun s : ι × Fin 2 => par s = x
  let Q := univ.filter fun s : ι × Fin 2 => w s = x
  let outE := P.image w
  let inE := Q.image par
  have hdisj_oi : Disjoint outE inE := by
    rw [Finset.disjoint_left]
    intro y hyO hyI
    obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp hyO
    obtain ⟨s₂, hs₂, hpar2⟩ := mem_image.mp hyI
    have h1 : w s₁ ∈ D x := (mem_filter.mp hs₁).2 ▸ hmem s₁
    have h2 : x ∈ D (w s₁) := by
      have hw2 : w s₂ = x := (mem_filter.mp hs₂).2
      have := hmem s₂
      rwa [hw2, hpar2] at this
    exact hasym x (w s₁) h1 h2
  have hunion : (univ.filter fun y : Fin n => s(x, y) ∈ E) = outE ∪ inE := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, outE, inE, mem_image, P, Q, E]
    constructor
    · rintro ⟨s, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨s, h1, h2⟩
      · exact Or.inr ⟨s, h2, h1⟩
    · rintro (⟨s, h1, h2⟩ | ⟨s, h1, h2⟩)
      · exact ⟨s, by rw [h1, h2]⟩
      · exact ⟨s, by rw [h1, h2, Sym2.eq_swap]⟩
  have hinj_out : Set.InjOn w (P : Set (ι × Fin 2)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    apply hinj_e
    have hp1 : par s₁ = x := (mem_filter.mp hs₁).2
    have hp2 : par s₂ = x := (mem_filter.mp hs₂).2
    dsimp only
    rw [hp1, hp2, heq]
  have hinj_in : Set.InjOn par (Q : Set (ι × Fin 2)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    apply hinj_e
    have hw1 : w s₁ = x := (mem_filter.mp hs₁).2
    have hw2 : w s₂ = x := (mem_filter.mp hs₂).2
    dsimp only
    rw [hw1, hw2, heq]
  rw [hunion, Finset.card_union_of_disjoint hdisj_oi,
    Finset.card_image_of_injOn hinj_out, Finset.card_image_of_injOn hinj_in]

theorem solve :
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1.H3 := by
  intro n ι _ _ H pK A O μ p ε' t Δ M hμ hμ1 hp0 hp_half hε'_pos hε'_hun hΔ1 hM1
    ht0 ht_up hKcard hO_even hn_alpha hbudget hparLoad hpairMargin hKslot hHpair
  let w₁ (v u : Fin n) : ℝ :=
    ((univ.filter fun s : ι × Fin 2 => pK s = u ∧ v ∈ A s.1).card : ℝ)
  let w₂ (x y u : Fin n) : ℝ :=
    ((univ.filter fun s : ι × Fin 2 => pK s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ)
  let Lpair (pair : ι × ι) : Finset (Fin n) := A pair.1 ∩ A pair.2
  have hw₁_bound : ∀ v u, 0 ≤ w₁ v u ∧ w₁ v u ≤ (Δ : ℝ) := by
    intro v u
    dsimp only [w₁]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Finset.card_le_card (show (univ.filter fun s : ι × Fin 2 =>
      pK s = u ∧ v ∈ A s.1) ⊆ univ.filter fun s : ι × Fin 2 => pK s = u from
      fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩)).trans (hparLoad u)
  have hw₂_bound : ∀ x y u, 0 ≤ w₂ x y u ∧ w₂ x y u ≤ (Δ : ℝ) := by
    intro x y u
    dsimp only [w₂]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Finset.card_le_card (show (univ.filter fun s : ι × Fin 2 =>
      pK s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1) ⊆ univ.filter fun s : ι × Fin 2 => pK s = u from
      fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩)).trans (hparLoad u)
  have hbudget' : ((n + n ^ 2 + Fintype.card (ι × ι) * n ^ 2 : ℕ) : ℝ) * 2 *
      Real.exp (-2 * t ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) < 1 := by
    simpa [Fintype.card_prod, sq] using hbudget
  obtain ⟨D, hDasym, hDcover, hDw₁, hDw₂, hDL⟩ :=
    Orient.orient_main n (ι × ι) H (Δ : ℝ) w₁ w₂ Lpair t (by exact_mod_cast hΔ1) ht0
      hw₁_bound hw₂_bound hbudget'
  let α : ℝ := (98 / 100 : ℝ) * (μ * p / 2)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hn_le_2K : (n : ℝ) ≤ (2 * Fintype.card ι : ℝ) := by
    have : n ≤ 2 * Fintype.card ι := by omega
    exact_mod_cast this
  have hα10 : 10 ≤ α * (2 * Fintype.card ι : ℝ) :=
    hn_alpha.trans (mul_le_mul_of_nonneg_left hn_le_2K (le_of_lt hα_pos))
  have hΔroom : 5 * Δ + 2 ≤ 2 * Fintype.card ι - n := by
    have hpm : p ^ 2 * μ ^ 2 ≤ 1 / 4 := by
      have h1 : p ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hp0, hp_half]
      have h2 : μ ^ 2 ≤ 1 := by nlinarith only [hμ, hμ1]
      nlinarith only [h1, h2, hp0]
    have h1e : 1 - ε' ≤ 1 := by linarith only [hε'_pos]
    have hup : ((Fintype.card ι / M + 2 * Δ + 2 : ℕ) : ℝ) ≤ (n : ℝ) / 16 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpm0 : 0 ≤ p ^ 2 * μ ^ 2 * (n : ℝ) := by positivity
      nlinarith only [hpairMargin, ht0, h1e, hpm, hn0, hpm0]
    have hnat : 16 * (2 * Δ + 2) ≤ n := by
      have hle : ((2 * Δ + 2 : ℕ) : ℝ) ≤ ((Fintype.card ι / M + 2 * Δ + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left (2 * Δ + 2) (Fintype.card ι / M)
      have hreal : ((16 * (2 * Δ + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hmul : ((16 * (2 * Δ + 2) : ℕ) : ℝ) = 16 * ((2 * Δ + 2 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hmul]
        linarith only [hle, hup]
      exact_mod_cast hreal
    omega
  have hD_B1 : ∀ v : Fin n, α * (2 * Fintype.card ι : ℝ) ≤
      ((univ.filter fun s : ι × Fin 2 => v ∈ D (pK s) ∧ v ∈ A s.1).card : ℝ) := by
    intro v
    have hrew := weighted_sum_slots_one H D hDcover pK A v
    have hund := weighted_sum_slots_one_undir H pK A v
    have hconc := (abs_lt.mp (hDw₁ v)).1
    have hslot := hKslot {v} (by simp) (by simp)
    rw [Finset.card_singleton, pow_one, filter_card_eq_card
      (s := univ.filter fun s : ι × Fin 2 => H.Adj (pK s) v ∧ v ∈ A s.1)
      (fun s => by simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq])] at hslot
    have hpmK : 0 ≤ p * μ * (2 * Fintype.card ι : ℝ) := by positivity
    have h1 := (abs_le.mp hslot).1
    have hlo : (99 / 100 : ℝ) * (μ * p * (2 * Fintype.card ι : ℝ)) ≤
        ((univ.filter fun s : ι × Fin 2 => H.Adj (pK s) v ∧ v ∈ A s.1).card : ℝ) := by
      rw [mul_comm μ p]
      nlinarith only [h1, hε'_hun, hpmK]
    have ht_small : t ≤ (1 / 100 : ℝ) * (μ * p / 2) * (2 * Fintype.card ι : ℝ) := by
      have hmp : μ * p ≤ 1 := by nlinarith only [hp0, hp_half, hμ, hμ1]
      have hmp0 : 0 ≤ μ * p := by positivity
      have hsq : (μ * p) ^ 2 ≤ μ * p := by nlinarith only [hmp, hmp0]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hstep1 : (μ * p) ^ 2 * (n : ℝ) ≤ (μ * p) * (2 * Fintype.card ι : ℝ) := by
        nlinarith only [hsq, hn_le_2K, hmp0, hn0]
      have hstep2 : (μ * p) * (2 * Fintype.card ι : ℝ) / 400 ≤
          (1 / 100 : ℝ) * (μ * p / 2) * (2 * Fintype.card ι : ℝ) := by
        have h2K0 : (0 : ℝ) ≤ (2 * Fintype.card ι : ℝ) := by positivity
        have hmul0 : 0 ≤ (μ * p) * (2 * Fintype.card ι : ℝ) := mul_nonneg hmp0 h2K0
        have heq : (1 / 100 : ℝ) * (μ * p / 2) * (2 * Fintype.card ι : ℝ) =
            (μ * p) * (2 * Fintype.card ι : ℝ) / 200 := by ring
        rw [heq]
        linarith only [hmul0]
      linarith only [ht_up, hstep1, hstep2]
    dsimp only [α, w₁] at hconc ⊢
    rw [← hrew, ← hund] at hconc
    have hdiv2 : (99 / 100 : ℝ) * (μ * p * (2 * Fintype.card ι : ℝ)) / 2 =
        (99 / 100 : ℝ) * (μ * p / 2) * (2 * Fintype.card ι : ℝ) := by ring
    linarith only [hconc, hlo, ht_small, hdiv2]
  have hD_B2 : ∀ x y : Fin n, x ≠ y →
      ((univ.filter fun s : ι × Fin 2 =>
        x ∈ D (pK s) ∧ y ∈ D (pK s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
      (11 / 10 : ℝ) * α ^ 2 * (2 * Fintype.card ι : ℝ) := by
    intro x y hxy
    have hrew := weighted_sum_slots_two H D hDcover pK A x y
    have hund := weighted_sum_slots_two_undir H pK A x y
    have hconc := (abs_lt.mp (hDw₂ x y hxy)).2
    have hslot := hKslot {x, y} (by rw [Finset.card_pair hxy]; omega) (by rw [Finset.card_pair hxy])
    rw [Finset.card_pair hxy, filter_card_eq_card
      (s := univ.filter fun s : ι × Fin 2 =>
        H.Adj (pK s) x ∧ H.Adj (pK s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1)
      (fun s => by
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          forall_eq_or_imp, forall_eq]; tauto)] at hslot
    have hpmK : 0 ≤ (p * μ) ^ 2 * (2 * Fintype.card ι : ℝ) := by positivity
    have h1 := (abs_le.mp hslot).2
    have hhi : ((univ.filter fun s : ι × Fin 2 =>
        H.Adj (pK s) x ∧ H.Adj (pK s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
        (101 / 100 : ℝ) * ((μ * p) ^ 2 * (2 * Fintype.card ι : ℝ)) := by
      rw [mul_comm μ p]
      nlinarith only [h1, hε'_hun, hpmK]
    have ht_small : t ≤ (1 / 100 : ℝ) * (μ * p / 2) ^ 2 * (2 * Fintype.card ι : ℝ) := by
      have hmp0 : 0 ≤ (μ * p) ^ 2 := by positivity
      nlinarith only [ht_up, hn_le_2K, hmp0]
    have hpmK' : 0 ≤ (μ * p / 2) ^ 2 * (2 * Fintype.card ι : ℝ) := by positivity
    have hdiv4 : (101 / 100 : ℝ) * ((μ * p) ^ 2 * (2 * Fintype.card ι : ℝ)) / 4 =
        (101 / 100 : ℝ) * (μ * p / 2) ^ 2 * (2 * Fintype.card ι : ℝ) := by ring
    have hrhs : (11 / 10 : ℝ) * ((98 / 100 : ℝ) * (μ * p / 2)) ^ 2 * (2 * Fintype.card ι : ℝ) =
        (11 / 10 * (98 / 100) ^ 2 : ℝ) * (μ * p / 2) ^ 2 * (2 * Fintype.card ι : ℝ) := by ring
    dsimp only [α, w₂] at hconc ⊢
    rw [← hrew, ← hund] at hconc
    rw [hrhs]
    linarith only [hconc, hhi, ht_small, hpmK', hdiv4]
  have hD_B3 : ∀ s₁ s₂ : ι × Fin 2, s₁.1 ≠ s₂.1 → pK s₁ ≠ pK s₂ →
      Fintype.card ι / M + 2 * Δ + 2 <
      (D (pK s₁) ∩ D (pK s₂) ∩ (A s₁.1 ∩ A s₂.1)).card := by
    intro s₁ s₂ hneK hneP
    have hconc := (abs_lt.mp (hDL (s₁.1, s₂.1) (pK s₁) (pK s₂) hneP)).1
    have hqr := hHpair (pK s₁) (pK s₂) s₁.1 s₂.1 hneP hneK
    have hlo : (1 - ε') * p ^ 2 * μ ^ 2 * (n : ℝ) ≤
        ((H.neighborFinset (pK s₁) ∩ H.neighborFinset (pK s₂) ∩ (A s₁.1 ∩ A s₂.1)).card : ℝ) := by
      have h1 := (abs_le.mp hqr).1
      linarith only [h1]
    have hstrict : ((Fintype.card ι / M + 2 * Δ + 2 : ℕ) : ℝ) <
        ((D (pK s₁) ∩ D (pK s₂) ∩ (A s₁.1 ∩ A s₂.1)).card : ℝ) := by
      dsimp only [Lpair] at hconc
      linarith only [hconc, hlo, hpairMargin]
    exact_mod_cast hstrict
  obtain ⟨w, hw_memD, hw_tree, hw_uniq, hw_odd, hw_load⟩ :=
    Parity.parity_main n ι D pK A O α Δ M hDasym hKcard hO_even hα_pos hM1
      hα10 hparLoad hΔroom hD_B1 hD_B2 hD_B3
  obtain ⟨hEK_card, hinc_eq⟩ := inc_card_of_oriented_edges D hDasym pK w
    (fun s => (hw_memD s).1) hw_uniq
  refine ⟨w, fun s => ⟨(hDcover (pK s) (w s)).mp (Or.inl (hw_memD s).1), (hw_memD s).2⟩,
    hw_tree, hw_uniq, hw_odd, hw_load, hEK_card, hinc_eq⟩

end OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1_H3

theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1.H3 :=
  OMA.P_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1_H3.solve

import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Positivity for a cycle of Euler factors

A complete cycle at a prime is a power of one minus a monomial. Its
reciprocal is a power of a geometric series. Nonnegativity of signed
forward differences is preserved under products and pointwise limits,
so it passes from each exponential to the full Euler product.
-/

namespace Ray

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

open scoped ComplexOrder

private def landD (l : List ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  l.foldr (fun h (g : ℝ → ℂ) => fun y => g y - g (y+h)) f

private def landCM (f : ℝ → ℂ) : Prop :=
  ∀ l : List ℝ, (∀ t ∈ l, 0 < t) → ∀ x : ℝ, 1 < x → 0 ≤ landD l f x

private lemma landD_add (l : List ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    landD l (fun y => f y + g y) x = landD l f x + landD l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change landD l (fun y => f y + g y) x - landD l (fun y => f y + g y) (x+a) =
      landD l f x - landD l f (x+a) + (landD l g x - landD l g (x+a))
    rw [ih, ih]
    ring

private lemma landD_shift (l : List ℝ) (f : ℝ → ℂ) (t x : ℝ) :
    landD l (fun y => f (y+t)) x = landD l f (x+t) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change landD l (fun y => f (y+t)) x - landD l (fun y => f (y+t)) (x+a) =
      landD l f (x+t) - landD l f (x+t+a)
    rw [ih, ih, add_right_comm x a t]

private lemma landCM.shift {f : ℝ → ℂ} (hf : landCM f) {t : ℝ} (ht : 0 < t) :
    landCM (fun y => f (y+t)) := by
  intro l hl x hx
  rw [landD_shift]
  exact hf l hl _ (by linarith)

private lemma landCM.diff {f : ℝ → ℂ} (hf : landCM f) {t : ℝ} (ht : 0 < t) :
    landCM (fun y => f y - f (y+t)) := by
  intro l hl x hx
  have h := hf (l ++ [t]) (by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hl v h
    · exact (List.mem_singleton.mp h).symm ▸ ht) x hx
  simpa only [landD, List.foldr_append, List.foldr_cons, List.foldr_nil] using h

private lemma landCM.mul {f g : ℝ → ℂ} (hf : landCM f) (hg : landCM g) :
    landCM (fun y => f y * g y) := by
  intro l hl x hx
  induction l using List.reverseRecOn generalizing f g with
  | nil => exact mul_nonneg (hf [] (by simp) _ hx) (hg [] (by simp) _ hx)
  | append_singleton l a ih =>
    have ha := hl a (by simp)
    have hl' : ∀ t ∈ l, 0 < t := fun t ht => hl t (by simp [ht])
    have h : (fun y => f y * g y - f (y+a) * g (y+a)) =
        (fun y => (f y - f (y+a)) * g y + f (y+a) * (g y - g (y+a))) := by
      funext y
      ring
    simp only [landD, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [h]
    change 0 ≤ landD l (fun y => (f y - f (y+a)) * g y + f (y+a) * (g y - g (y+a))) x
    rw [landD_add l (fun y => (f y - f (y+a)) * g y) (fun y => f (y+a) * (g y - g (y+a)))]
    exact add_nonneg (ih (hf.diff ha) hg hl') (ih (hf.shift ha) (hg.diff ha) hl')

private lemma landCM.const (c : ℂ) (hc : 0 ≤ c) : landCM (fun _ => c) := by
  intro l hl x _
  clear hl
  have h : ∀ y : ℝ, landD l (fun _ => c) y = if l = [] then c else 0 := by
    induction l with
    | nil => intro y; rfl
    | cons a l ih =>
      intro y
      change landD l (fun _ => c) y - landD l (fun _ => c) (y+a) = _
      rw [ih, ih]
      simp
  rw [h]
  split <;> simp [hc]

private lemma landCM.pow {f : ℝ → ℂ} (hf : landCM f) (n : ℕ) :
    landCM (fun y => f y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact landCM.const _ zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

private lemma landCM.sum {ι : Type} (S : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i, landCM (f i)) : landCM (fun y => ∑ i ∈ S, f i y) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact landCM.const _ le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    intro l hl x hx
    rw [landD_add l (f i) (fun y => ∑ j ∈ s, f j y)]
    exact add_nonneg (hf i _ hl _ hx) (ih _ hl _ hx)

private lemma landCM.limit {ι : Type} {L : Filter ι} [L.NeBot]
    {f : ι → ℝ → ℂ} {g : ℝ → ℂ} (hf : ∀ i, landCM (f i))
    (hg : ∀ x : ℝ, 1 < x → Tendsto (fun i => f i x) L (𝓝 (g x))) : landCM g := by
  intro l hl x hx
  have h : Tendsto (fun i => landD l (f i) x) L (𝓝 (landD l g x)) := by
    induction l generalizing x with
    | nil => exact hg x hx
    | cons a l ih =>
      have ha := hl a (by simp)
      have hl' : ∀ t ∈ l, 0 < t := fun t ht => hl t (by simp [ht])
      exact (ih hl' _ hx).sub (ih hl' (x+a) (by linarith))
  exact ge_of_tendsto h (Eventually.of_forall (fun i => hf i _ hl _ hx))

private lemma land_cycles {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : IsPrimitiveRoot c d)
    (k : ℕ) (X : ℂ) :
    (∏ j ∈ Finset.range (d*k), (1 - c ^ (j+1) * X)) = (1 - X ^ d) ^ k := by
  have hfirst : (∏ j ∈ Finset.range d, (1 - c ^ (j+1) * X)) = 1 - X ^ d := by
    have hx : (c * X) ^ d = X ^ d := by rw [mul_pow, hc.pow_eq_one, one_mul]
    have hf := congrArg (Polynomial.eval (1 : ℂ)) (X_pow_sub_C_eq_prod hc hd hx)
    simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, one_pow, pow_succ, mul_assoc] using hf.symm
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift (j : ℕ) : c ^ (d*k + j + 1) = c ^ (j+1) := by
      rw [Nat.add_assoc, pow_add, pow_mul, hc.pow_eq_one, one_pow, one_mul]
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ (1 - X ^ d)]
    simp only [hshift, hfirst]

private lemma land_root (m : ℕ) (hm : 0 < m) (c : ℂ) (hc : c ^ m = 1) :
    ∃ d k : ℕ, 0 < d ∧ 0 < k ∧ ∀ X : ℂ,
      (∏ j ∈ Finset.range m, (1 - c ^ (j+1) * X)) = (1 - X ^ d) ^ k := by
  have hd := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hc) hm
  obtain ⟨k, rfl⟩ := orderOf_dvd_of_pow_eq_one hc
  have hk := Nat.pos_of_dvd_of_pos (dvd_mul_left k (orderOf c)) hm
  exact ⟨orderOf c, k, hd, hk, land_cycles hd (IsPrimitiveRoot.orderOf c) k⟩

private lemma landCM.factor {q : ℝ} (hq : 1 < q) :
    landCM (fun x => ((q ^ (-x) : ℝ) : ℂ)) := by
  have hq' : 0 < q := zero_lt_one.trans hq
  intro l hl x _
  have h : ∃ a : ℂ, 0 ≤ a ∧ ∀ y : ℝ,
      landD l (fun z => ((q ^ (-z) : ℝ) : ℂ)) y = a * ((q ^ (-y) : ℝ) : ℂ) := by
    induction l with
    | nil => exact ⟨1, zero_le_one, fun y => (one_mul _).symm⟩
    | cons t l ih =>
      have ht := hl t (by simp)
      obtain ⟨a,ha,he⟩ := ih (fun v hv => hl v (by simp [hv]))
      have ht' : 0 ≤ 1 - ((q ^ (-t) : ℝ) : ℂ) := by
        rw [sub_nonneg, ← Complex.ofReal_one, Complex.real_le_real]
        exact (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr ht)).le
      refine ⟨_, mul_nonneg ha ht', fun y => ?_⟩
      change landD l _ y - landD l _ (y+t) = _
      rw [he, he, neg_add, Real.rpow_add hq', Complex.ofReal_mul]
      ring
  obtain ⟨a,ha,he⟩ := h
  rw [he]
  exact mul_nonneg ha (Complex.zero_le_real.mpr (Real.rpow_nonneg hq'.le _))

private lemma land_geom {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 0 < d) :
    let f := fun x : ℝ => (1 - ((q ^ (-x) : ℝ) : ℂ) ^ d)⁻¹
    1 ≤ f 2 ∧ landCM f := by
  have hb (x : ℝ) (hx : 1 < x) : 0 ≤ (q ^ (-x) : ℝ) ^ d ∧ (q ^ (-x) : ℝ) ^ d < 1 := by
    have hp := Real.rpow_nonneg (zero_le_one.trans hq.le) (-x)
    exact ⟨pow_nonneg hp _, pow_lt_one₀ hp
      (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)) hd.ne'⟩
  constructor
  · obtain ⟨h₁,h₂⟩ := hb 2 (by norm_num)
    dsimp only
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, Complex.real_le_real]
    exact (one_le_inv₀ (sub_pos.mpr h₂)).mpr (sub_le_self _ h₁)
  · apply landCM.limit (L := atTop (α := ℕ))
      (f := fun n y => ∑ i ∈ Finset.range n, (((q ^ (-y) : ℝ) : ℂ) ^ d) ^ i)
    · exact fun n => landCM.sum (Finset.range n)
        (f := fun i y => (((q ^ (-y) : ℝ) : ℂ) ^ d) ^ i) (fun i => ((landCM.factor hq).pow d).pow i)
    · intro x hx
      have ht := (hasSum_geometric_of_lt_one (hb x hx).1 (hb x hx).2).tendsto_sum_nat
      simpa only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_pow,
        Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto _).comp ht

private lemma land_local (m : ℕ) (hm : 0 < m) (q : ℝ) (hq : 1 < q)
    (c : ℂ) (hc : c = 0 ∨ c ^ m = 1) :
    let f := fun x : ℝ =>
      (∏ j ∈ Finset.range m, (1 - c ^ (j+1) * ((q ^ (-x) : ℝ) : ℂ)))⁻¹
    1 ≤ f 2 ∧ landCM f := by
  rcases hc with rfl | hc
  · simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero,
      Finset.prod_const_one, inv_one]
    exact ⟨le_rfl, landCM.const _ zero_le_one⟩
  obtain ⟨d,k,hd,_,he⟩ := land_root m hm c hc
  simp only [he, ← inv_pow]
  exact ⟨one_le_pow₀ (land_geom hq hd).1, (land_geom hq hd).2.pow k⟩

private lemma land_finite {ι : Type} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i, 1 ≤ f i 2 ∧ landCM (f i)) :
    1 ≤ (∏ i ∈ S, f i 2) ∧ landCM (fun y => ∏ i ∈ S, f i y) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨le_rfl, landCM.const _ zero_le_one⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ⟨one_le_mul_of_one_le_of_one_le (hf i).1 ih.1, (hf i).2.mul ih.2⟩

theorem land_positive : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro ι m hm q hq c hc B hB
  let f := fun (i : ι) (x : ℝ) =>
    ∏ j ∈ Finset.range m, (1 - c i ^ (j+1) * ((q i ^ (-x) : ℝ) : ℂ))
  let A (S : Finset ι) (x : ℝ) := ∏ i ∈ S, (f i x)⁻¹
  have hap (S : Finset ι) : 1 ≤ A S 2 ∧ landCM (A S) :=
    land_finite S (fun i y => (f i y)⁻¹) (fun i => land_local m hm _ (hq i) _ (hc i))
  have ht (x : ℝ) (hx : 1 < x) : Tendsto (fun S => A S x) atTop (𝓝 (B x)) := by
    obtain ⟨E,hE,he⟩ := hB x hx
    have hn : E ≠ 0 := right_ne_zero_of_mul_eq_one he
    have ht' : Tendsto (fun S : Finset ι => ∏ i ∈ S, f i x) atTop (𝓝 E) := hE
    rw [← inv_eq_of_mul_eq_one_left he]
    simpa only [A, Finset.prod_inv_distrib] using ht'.inv₀ hn
  exact ⟨ge_of_tendsto (ht 2 (by norm_num)) (Eventually.of_forall (fun S => (hap S).1)),
    landCM.limit (f := A) (fun S => (hap S).2) ht⟩

end

end Ray

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := Ray.land_positive

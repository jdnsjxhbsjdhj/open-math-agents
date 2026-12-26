import OMAReductions.R_mo_468040_R2

-- Reduction mo-468040.R2.H3.R1 of step mo-468040.R2.H3
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

/-!
# A local product bound for the balanced multipartite coefficient

Source: https://mathoverflow.net/questions/468040 (vidyarthi).
This reduction isolates two estimates in a square-root range. Outside
that range the coefficient is left open. We use @yuka30240's method
of charging a negative configuration to a one-coordinate improvement
(board notes 2488630 and 2489023). Only negatives that cannot be so
improved need a product cover. The summed bound for that cover includes
the entire coarse-grid entropy. Both analytic estimates are hypotheses.
-/

namespace OMA.R_mo_468040_R2_H3_R1
open MvPolynomial OMA.S_mo_468040

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-468040.R3.lean
-- Credit: @damred (R3, Apache-2.0). Fourier extraction lemmas, made private.
private theorem extract {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (p : MvPolynomial I ℤ)
    (d : I →₀ ℕ) (z w : I → A → ℂ) (H : ℂ)
    (hm : ∀ u ∈ p.support, ∀ i, ∑ a, z i a ^ u i * w i a = if u i = d i then H else 0) :
    (∑ a : I → A, p.eval₂ (Int.castRingHom ℂ) (fun i => z i (a i)) * ∏ i, w i (a i)) =
      ((p.coeff d : ℤ) : ℂ) * H ^ Fintype.card I := by
  classical
  simp_rw [eval₂_eq', Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ p.support, ((p.coeff u : ℤ) : ℂ) * ∏ i, ∑ a : A, z i a ^ u i * w i a := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.prod_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_mul_distrib]
      simp [mul_assoc]
    _ = ∑ u ∈ p.support, (if u = d then ((p.coeff u : ℤ) : ℂ) * H ^ Fintype.card I else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      simp_rw [hm u hu]
      split_ifs with e
      · subst u; simp
      · obtain ⟨i, hi⟩ : ∃ i, u i ≠ d i := by
          by_contra! hh
          exact e (Finsupp.ext hh)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
    _ = _ := by
      by_cases hd : d ∈ p.support
      · simp [hd]
      · have : p.coeff d = 0 := by simpa only [MvPolynomial.mem_support_iff, not_not] using hd
        simp [hd, this]

private theorem cyclic_moment (L : ℕ) (_hL : 0 < L) (z : ℂ) (hz : IsPrimitiveRoot z L)
    (e d : ℕ) (he : e < L) (hd : d < L) :
    ∑ a : Fin L, (z ^ a.val) ^ e * (z ^ a.val) ^ (L-d) =
       if e = d then (L : ℂ) else 0 := by
  classical
  let t := e+(L-d)
  have conv (a : Fin L) : (z ^ a.val) ^ e * (z ^ a.val) ^ (L-d) =
      (z ^ t) ^ a.val := by
    rw [← pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm]
  simp_rw [conv]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : e = d
  · subst e
    have ht : t = L := by dsimp [t]; omega
    simp [ht, hz.pow_eq_one]
  · have hnot : z ^ t ≠ 1 := by
      intro eq
      have dv := hz.dvd_of_pow_eq_one t eq
      have hp : 0 < t := by dsimp [t]; omega
      have hl : t < 2 * L := by dsimp [t]; omega
      obtain ⟨q,hq⟩ := dv
      have hq1 : q = 1 := by
        by_contra! hn
        rcases Nat.eq_zero_or_pos q with e'|e'
        · simp [e'] at hq; omega
        · have hq2 : 2 ≤ q := by omega
          have := Nat.mul_le_mul_left L hq2
          omega
      simp [hq1] at hq
      dsimp [t] at hq; omega
    rw [if_neg h]
    apply (mul_left_cancel₀ (sub_ne_zero.mpr hnot))
    rw [mul_zero, mul_geom_sum, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]

private theorem graph_extract {V : Type} [DecidableEq V] [Fintype V] (E : Finset (V × V))
    (L : ℕ) (hEL : E.card < L) (z : ℂ) (hz : IsPrimitiveRoot z L)
    (d : V →₀ ℕ) (hd : ∀ i, d i < L) :
    (∑ a : V → Fin L, (∏ e ∈ E, (z ^ (a e.1).val - z ^ (a e.2).val)) *
        ∏ i, (z ^ (a i).val) ^ (L - d i)) =
      (((∏ e ∈ E, ((X e.1 : MvPolynomial V ℤ) - X e.2)).coeff d : ℤ) : ℂ) *
        (L : ℂ) ^ Fintype.card V := by
  classical
  let p : MvPolynomial V ℤ := ∏ e ∈ E, (X e.1 - X e.2)
  have bound (i : V) : p.degreeOf i ≤ E.card := by
    calc p.degreeOf i ≤ ∑ e ∈ E, degreeOf i ((X e.1 : MvPolynomial V ℤ) - X e.2) :=
            degreeOf_prod_le _ _ _
         _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum (fun e _ => (degreeOf_sub_le _ _ _).trans (by
               simp only [degreeOf_X]; split_ifs <;> decide))
         _ = _ := by simp
  have ht := extract p d (fun _ (a : Fin L) => z ^ a.val)
      (fun i (a : Fin L) => (z ^ a.val) ^ (L-d i)) (L : ℂ) (by
        intro s hs i
        apply cyclic_moment L (Nat.zero_lt_of_lt hEL) z hz (s i) (d i) _ (hd i)
        exact lt_of_le_of_lt ((le_degreeOf_of_mem_support i hs).trans (bound i)) hEL)
  simpa [p, eval₂_prod, eval₂_sub, eval₂_X] using ht

private theorem grid_zero {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (L d : ℕ) (hL : Fintype.card V ^ 2 < L) (hd : d < L)
    (zero : (graphPolynomial G).coeff (Finsupp.equivFunOnFinite.symm fun _ => d) = 0) :
    let z := Complex.exp (Complex.I * (2*Real.pi/L : ℝ))
    ∑ a : V → Fin L, ((graphPolynomial G).eval₂ (Int.castRingHom ℂ)
      (fun i => z ^ (a i).val) * ∏ i, (z ^ (a i).val) ^ (L-d)).re = 0 := by
  classical
  intro z
  let E := (Finset.univ : Finset (V × V)).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2
  have ec : E.card < L := by
    apply lt_of_le_of_lt (Finset.card_le_univ _) _
    simpa [Fintype.card_prod,pow_two] using hL
  have h : 0 < L := by omega
  have hz : IsPrimitiveRoot z L := by
    have hp := Complex.isPrimitiveRoot_exp_of_coprime 1 L h.ne' (Nat.coprime_one_left L)
    unfold z
    convert hp using 2
    push_cast
    ring
  let t : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => d)
  have a := graph_extract E L ec z hz t (fun i => by simpa [t] using hd)
  change (∏ e ∈ E, ((X e.1 : MvPolynomial V ℤ) - X e.2)).coeff t = 0 at zero
  rw [zero,Int.cast_zero,zero_mul] at a
  have b := congrArg Complex.re a
  simpa [graphPolynomial, E, eval₂_prod, eval₂_sub, eval₂_X, t, Complex.re_sum] using b

section
open Finset
variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J] [DecidableEq V]

/-- Exchanging a coordinate with a fresh alphabet element is an involution. -/
private theorem moves (f : (V → A) → ℝ) :
    (∑ x, ∑ i, ∑ b, |f (Function.update x i b)|) =
    (Fintype.card V : ℝ)*Fintype.card A*(∑ x, |f x|) := by
  have one (i : V) :
      (∑ x, ∑ b, |f (Function.update x i b)|) = (Fintype.card A : ℝ)*(∑ x, |f x|) := by
    let swap := fun p : (V → A) × A => (Function.update p.1 i p.2, p.1 i)
    have h : Function.Involutive swap := by
      rintro ⟨x,b⟩
      simp [swap]
    have t : (∑ p : (V → A) × A, |f (swap p).1|) = ∑ p : (V → A) × A, |f p.1| :=
      Fintype.sum_equiv h.toPerm _ _ fun _ => rfl
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
    simp [swap,← Finset.mul_sum] at t
    exact t
  rw [Finset.sum_comm]
  simp only [one,sum_const,card_univ,nsmul_eq_mul,mul_assoc]

/-- Negatives that cannot be amplified at one site are charged to g.
All other negatives are charged to their neighbours, with multiplicities. -/
private theorem local_test (f g : (V → A) → ℝ)
    (pos : 0 < (Fintype.card V : ℝ)*Fintype.card A)
    (ng : ∀ x, 0 ≤ g x)
    (localBound : ∀ x, f x < 0 →
      (∀ i b, |f (Function.update x i b)| ≤
        4*((Fintype.card V : ℝ)*Fintype.card A)*|f x|) → |f x| ≤ g x)
    (gap : 4*(∑ x, g x) < ∑ x, |f x|) :
    (∑ x, f x) ≠ 0 := by
  let C := (Fintype.card V : ℝ)*Fintype.card A
  have pn : 0 < C := pos
  have point (x : V → A) :
      2*C*(|f x| - f x) ≤
        4*C*g x + ∑ i, ∑ b, |f (Function.update x i b)| := by
    have h : 0 ≤ ∑ i, ∑ b, |f (Function.update x i b)| :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have q := mul_nonneg (show 0 ≤ 4*C by positivity) (ng x)
    by_cases hx : f x < 0
    · by_cases small : ∀ i b, |f (Function.update x i b)| ≤ 4*C*|f x|
      · have t := mul_le_mul_of_nonneg_left (localBound x hx small)
          (show 0 ≤ 4*C by positivity)
        rw [abs_of_neg hx] at t ⊢
        linarith
      push Not at small
      obtain ⟨i,b,v⟩ := small
      have w : |f (Function.update x i b)| ≤ ∑ j, ∑ a, |f (Function.update x j a)| :=
        (single_le_sum (f := fun a => |f (Function.update x i a)|)
          (fun _ _ => abs_nonneg _) (mem_univ b)).trans
          (single_le_sum (f := fun j => ∑ a, |f (Function.update x j a)|)
            (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
      rw [abs_of_neg hx] at v ⊢
      linarith
    · rw [abs_of_nonneg (le_of_not_gt hx),sub_self,mul_zero]
      exact add_nonneg q h
  intro zero
  have s := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_add_distrib,moves,← mul_sum,← mul_sum,sum_sub_distrib,zero,sub_zero] at s
  change 2*C*(∑ x, |f x|) ≤ 4*C*(∑ x, g x) + C*(∑ x, |f x|) at s
  linarith [mul_lt_mul_of_pos_left gap pn]

/-- Total mass of a nonnegative mixture of products. -/
private theorem mixture (w : J → ℝ) (g : J → V → A → ℝ) (Z : ℝ)
    (nw : ∀ j, 0 ≤ w j) (ng : ∀ j i b, 0 ≤ g j i b)
    (sw : (∑ j, w j) ≤ 1) (sg : ∀ j i, (∑ b, g j i b) ≤ Z) (pz : 0 ≤ Z) :
    (∑ x : V → A, ∑ j, w j * ∏ i, g j i (x i)) ≤ Z ^ Fintype.card V := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j, w j * Z ^ Fintype.card V := by
      apply sum_le_sum
      intro j _
      rw [← mul_sum,← Fintype.prod_sum]
      apply mul_le_mul_of_nonneg_left _ (nw j)
      have h : (∏ i, ∑ b, g j i b) ≤ ∏ _i : V, Z :=
        prod_le_prod (fun i _ => sum_nonneg fun b _ => ng j i b) (fun i _ => sg j i)
      simpa using h
    _ = (∑ j, w j) * Z ^ Fintype.card V := by rw [sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) sw

private theorem cover_test (f : (V → A) → ℝ)
    (w : J → ℝ) (g : J → V → A → ℝ) (B Z U L : ℝ)
    (pos : 0 < (Fintype.card V : ℝ)*Fintype.card A)
    (pb : 0 < B) (pz : 0 < Z) (pu : 0 ≤ U) (gap : 4*U < L)
    (nw : ∀ j, 0 ≤ w j) (ng : ∀ j i b, 0 ≤ g j i b)
    (sw : (∑ j, w j) ≤ 1) (sg : ∀ j i, (∑ b, g j i b) ≤ Z)
    (low : B * L * Z ^ Fintype.card V ≤ ∑ x, |f x|)
    (high : ∀ x, f x < 0 →
      (∀ i b, |f (Function.update x i b)| ≤
        4*((Fintype.card V : ℝ)*Fintype.card A)*|f x|) →
      |f x| ≤ B * U * ∑ j, w j * ∏ i, g j i (x i)) :
    (∑ x, f x) ≠ 0 := by
  refine local_test f (fun x => B * U * ∑ j, w j * ∏ i, g j i (x i)) pos ?_ high ?_
  · exact fun _ => mul_nonneg (by positivity)
      (sum_nonneg fun j _ => mul_nonneg (nw j) (prod_nonneg fun i _ => ng j i _))
  rw [← mul_sum]
  apply lt_of_lt_of_le _ low
  calc
    _ ≤ 4 * (B * U * Z ^ Fintype.card V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mixture w g Z nw ng sw sg pz.le) (by positivity)) (by norm_num)
    _ = B * (4*U) * Z ^ Fintype.card V := by ring
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left gap pb) (by positivity)

end

private theorem slack (k n : ℝ) (hn : 10^40 ≤ n)
    (rangeBound : 10^44*k ≤ n^2) :
    4 * (k*n * Real.exp (300001100*k - 3*n^2/10^33)) < Real.exp (-200000*k) := by
  have hn' : 0 < n := by linarith
  have a : 4*k ≤ Real.exp (4*k) := by linarith [Real.add_one_le_exp (4*k)]
  have b : n ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
  calc
    _ = 4*k*n * Real.exp (300001100*k - 3*n^2/10^33) := by ring
    _ ≤ Real.exp (4*k)*Real.exp n * Real.exp (300001100*k - 3*n^2/10^33) :=
      mul_le_mul_of_nonneg_right (mul_le_mul a b hn'.le (Real.exp_pos _).le) (Real.exp_pos _).le
    _ < _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_lt_exp]
      linarith [mul_le_mul_of_nonneg_right hn hn'.le]

/-- One gap has two signs and a nonnegative magnitude. -/
private theorem gap_cost (N : ℕ) :
    (∑ b : Bool × Fin N, (Real.exp (-(1/(2*10^38))) ^ b.2.val)) ≤ Real.exp 100 := by
  let h : ℝ := 1/(2*10^38)
  let r := Real.exp (-h)
  have ph : 0 < h := by unfold h; norm_num
  have pr : 0 < r := Real.exp_pos _
  have eq : r * Real.exp h = 1 := by
    rw [show r=Real.exp (-h) by rfl,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have a : r*(h+1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) pr.le).trans_eq eq
  have b : 1 ≤ (4*10^38:ℝ) * (1-r) := by
    have u : h ≤ 1 := by unfold h; norm_num
    have y : 1-r ≥ h/2 := by
      by_cases t : r ≤ 1/2
      · linarith
      · have rh : h/2 ≤ r*h := by
          rw [show h/2=(1/2)*h by ring]
          exact mul_le_mul_of_nonneg_right (not_le.mp t).le ph.le
        rw [mul_add,mul_one] at a
        exact le_sub_iff_add_le.mpr ((add_le_add rh (le_refl r)).trans a)
    unfold h at y
    linarith
  have c : (∑ i : Fin N, r ^ i.val) ≤ 4*10^38 := by
    rw [Fin.sum_univ_eq_sum_range]
    have g : 0 < 1-r := by nlinarith
    apply le_of_mul_le_mul_right _ g
    rw [geom_sum_mul_neg]
    exact (sub_le_self 1 (pow_nonneg pr.le _)).trans b
  have e : (8:ℝ)*10^38 ≤ Real.exp 100 := by
    have ex : Real.exp 100 = Real.exp 1 ^ 100 := by
      convert Real.exp_nat_mul 1 100 using 2
      norm_num
    rw [ex]
    apply le_trans (b := (2.7:ℝ)^100)
    · norm_num
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [Fintype.sum_prod_type]
  apply le_trans _ e
  change (∑ _ : Bool, ∑ i : Fin N, r ^ i.val) ≤ _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,two_nsmul]
  linarith

/-- Coarse centres can be encoded by a permutation, a starting point and
k signed deviations of cyclic gaps from n. We sum over all codes, including
inconsistent ones. -/
private theorem code_cost (k n : ℕ) :
    let J := (Equiv.Perm (Fin k) × Fin (k*n)) × (Fin k → Bool × Fin (k*n+1))
    (∑ j : J, ∏ i, Real.exp (-(1/(2*10^38))) ^ (j.2 i).2.val) ≤
      (k.factorial:ℝ)*((k:ℝ)*n)*Real.exp (100*(k:ℝ)) := by
  intro J
  let f := fun (_ : Fin k) (b : Bool × Fin (k*n+1)) => Real.exp (-(1/(2*10^38))) ^ b.2.val
  have t : (∑ x : Fin k → Bool × Fin (k*n+1), ∏ i, f i (x i)) ≤ Real.exp (100*(k:ℝ)) := by
    rw [← Fintype.prod_sum f,mul_comm (100:ℝ),Real.exp_nat_mul]
    apply le_trans (b := ∏ _i : Fin k, Real.exp 100)
    · exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => by
        dsimp [f]; positivity) (fun _ _ => gap_cost _)
    simp
  unfold J
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_perm,Fintype.card_fin,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left t (by positivity)

section
variable {V A J : Type} [Fintype V] [Fintype J]

private theorem collapse (w : J → ℝ) (g : J → V → A → ℝ)
    (C E B U : ℝ) (hc : 0 < C) (he : 0 < E)
    (nb : 0 ≤ B) (nu : 0 ≤ U)
    (nw : ∀ j, 0 ≤ w j) (ng : ∀ j i b, 0 ≤ g j i b)
    (x : V → A) (j : J) :
    B * U * (w j * ∏ i, g j i (x i)) ≤
      B * (U * C * E ^ Fintype.card V) *
      ∑ l, (w l / C) * ∏ i, (g l i (x i) / E) := by
  rw [show B*(U*C*E^Fintype.card V)=B*U*(C*E^Fintype.card V) by ring,
    mul_assoc (B*U) (C*E^Fintype.card V),mul_assoc C (E^Fintype.card V)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum (a := E^Fintype.card V),Finset.mul_sum (a := C)]
  have pn (l : J) : 0 ≤ (w l / C) * ∏ i, (g l i (x i) / E) :=
    mul_nonneg (div_nonneg (nw l) hc.le)
      (Finset.prod_nonneg fun i _ => div_nonneg (ng _ i _) he.le)
  apply le_trans _ (Finset.single_le_sum
    (f := fun l => C * (E ^ Fintype.card V * ((w l / C) * ∏ i, g l i (x i) / E)))
    (fun i _ => mul_nonneg hc.le (mul_nonneg (by positivity) (pn i))) (Finset.mem_univ j))
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
  exact le_of_eq (by field_simp)

end

private theorem combine (k n : ℕ) (hn : 0 < n) :
    let C := (k.factorial:ℝ)*((k:ℝ)*n)*Real.exp (100*(k:ℝ))
    let E := Real.exp (300000000/(n:ℝ))
    let U := Real.exp (1000*(k:ℝ)-3*(n:ℝ)^2/10^33)
    U*C*E^(k*n) = (k.factorial:ℝ)*((k:ℝ)*n*Real.exp (300001100*(k:ℝ)-3*(n:ℝ)^2/10^33)) := by
  intro C E U
  have e : E^(k*n) = Real.exp (300000000*(k:ℝ)) := by
    unfold E
    rw [← Real.exp_nat_mul,Nat.cast_mul]
    congr 1
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
  rw [e]
  unfold C U
  rw [show 300001100*(k:ℝ)-3*(n:ℝ)^2/10^33 =
    (1000*k-3*(n:ℝ)^2/10^33)+100*k+300000000*k by ring,Real.exp_add,Real.exp_add]
  ring

/-- The region outside the proposed square-root estimate. -/
def H1 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 4 ≤ n → Even n → (n < 10^40 ∨ n^2 < 10^44*k) →
    (graphPolynomial (completeMultipartite k n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * n / 2) ≠ 0

/-- An unsigned mass lower bound on the fine grid, at the Gaussian scale. -/
def H2 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 4 ≤ n → Even n → 10^40 ≤ n → 10^44*k ≤ n^2 →
    let M := (k*n)^2 + k*n
    let z := Complex.exp (Complex.I * (2*Real.pi/M : ℝ))
    let f := fun x : (Fin k ×ₗ Fin n) → Fin M =>
      ((graphPolynomial (completeMultipartite k n)).eval₂ (Int.castRingHom ℂ)
        (fun i => z ^ (x i).val) * ∏ i, (z ^ (x i).val) ^ (M - (k-1)*n/2)).re
    let B := (k.factorial : ℝ) * (k:ℝ)^(k*n^2/2)
    let Z := (M:ℝ)/(2*Real.pi*k) *
      Real.sqrt (24*Real.pi*(k:ℝ)^2/(n*((k:ℝ)^2-1)))
    B * Real.exp (-200000*(k:ℝ)) * Z^(k*n) ≤ ∑ x, |f x|

/-- Pointwise upper certificate. For signs that resist a single-coordinate
improvement we need only one product per configuration from a common family.
A code records an ordering, a starting point and k signed gaps relative to n.
Its cost decays geometrically in the total absolute gap deviation. -/
def H3 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 4 ≤ n → Even n → 10^40 ≤ n → 10^44*k ≤ n^2 →
    let M := (k*n)^2 + k*n
    let z := Complex.exp (Complex.I * (2*Real.pi/M : ℝ))
    let f := fun x : (Fin k ×ₗ Fin n) → Fin M =>
      ((graphPolynomial (completeMultipartite k n)).eval₂ (Int.castRingHom ℂ)
        (fun i => z ^ (x i).val) * ∏ i, (z ^ (x i).val) ^ (M - (k-1)*n/2)).re
    let B := (k:ℝ)^(k*n^2/2)
    let Z := (M:ℝ)/(2*Real.pi*k) *
      Real.sqrt (24*Real.pi*(k:ℝ)^2/(n*((k:ℝ)^2-1)))
    let J := (Equiv.Perm (Fin k) × Fin (k*n)) × (Fin k → Bool × Fin (k*n+1))
    ∃ g : J → (Fin k ×ₗ Fin n) → Fin M → ℝ,
      (∀ j i b, 0 ≤ g j i b) ∧
      (∀ j i, (∑ b, g j i b) ≤ Z * Real.exp (300000000/(n:ℝ))) ∧
      ∀ x, f x < 0 →
        (∀ i b, |f (Function.update x i b)| ≤ 4*(((k*n:ℕ):ℝ)*M)*|f x|) →
        ∃ j : J,
          |f x| ≤ B * Real.exp (1000*(k:ℝ) - 3*(n:ℝ)^2/10^33) *
            ((∏ i, Real.exp (-(1/(2*10^38))) ^ (j.2 i).2.val) * ∏ i, g j i (x i))

/-- The two analytic estimates alone suffice in the square-root range.
No small-instance assumption is used in this theorem. -/
theorem large_step (lower : H2) (upper : H3) (k n : ℕ) (hk : 4 ≤ k)
    (hn : 4 ≤ n) (he : Even n) (size : 10^40 ≤ n) (width : 10^44*k ≤ n^2) :
    (graphPolynomial (completeMultipartite k n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * n / 2) ≠ 0 := by
  have pk : 0 < k := by omega
  have pn : 0 < n := by omega
  let M := (k*n)^2 + k*n
  let z := Complex.exp (Complex.I * (2*Real.pi/M : ℝ))
  let f := fun x : (Fin k ×ₗ Fin n) → Fin M =>
    ((graphPolynomial (completeMultipartite k n)).eval₂ (Int.castRingHom ℂ)
      (fun i => z ^ (x i).val) * ∏ i, (z ^ (x i).val) ^ (M - (k-1)*n/2)).re
  let B := (k.factorial : ℝ) * (k:ℝ)^(k*n^2/2)
  let Z := (M:ℝ)/(2*Real.pi*k) *
    Real.sqrt (24*Real.pi*(k:ℝ)^2/(n*((k:ℝ)^2-1)))
  have pm : 0 < M := by unfold M; positivity
  have card : Fintype.card (Fin k ×ₗ Fin n) = k*n := by
    rw [Fintype.card_congr (ofLex : (Fin k ×ₗ Fin n) ≃ Fin k × Fin n)]
    simp
  have pb : 0 < B := by
    have := Nat.factorial_pos k
    unfold B
    positivity
  have pz : 0 < Z := by
    have u : 4 ≤ (k:ℝ) := by exact_mod_cast hk
    have v : 0 < (k:ℝ)^2-1 := by nlinarith
    unfold Z
    positivity
  have l := lower k n hk hn he size width
  obtain ⟨g,ng,sg,high⟩ := upper k n hk hn he size width
  let J := (Equiv.Perm (Fin k) × Fin (k*n)) × (Fin k → Bool × Fin (k*n+1))
  let w := fun j : J => ∏ i, Real.exp (-(1/(2*10^38))) ^ (j.2 i).2.val
  let C := (k.factorial:ℝ)*((k:ℝ)*n)*Real.exp (100*(k:ℝ))
  let E := Real.exp (300000000/(n:ℝ))
  let U := Real.exp (1000*(k:ℝ)-3*(n:ℝ)^2/10^33)
  have hc : 0 < C := by
    have := Nat.factorial_pos k
    unfold C
    positivity
  have hw : ∀ j, 0 ≤ w j := fun _ =>
    Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
  have pe : 0 < E := Real.exp_pos _
  have bound := slack (k:ℝ) (n:ℝ)
    (by exact_mod_cast size) (by exact_mod_cast width)
  have ne : (∑ x, f x) ≠ 0 := by
    refine cover_test f (fun j => w j / C) (fun j i b => g j i b / E)
      B Z _ _ ?_ pb pz ?_ bound (fun j => div_nonneg (hw j) hc.le)
      (fun j i b => div_nonneg (ng j i b) pe.le) ?_ ?_ ?_ ?_
    · rw [card,Fintype.card_fin]
      positivity
    · positivity
    · rw [← Finset.sum_div,div_le_iff₀ hc,one_mul]
      exact code_cost k n
    · intro j i
      rw [← Finset.sum_div,div_le_iff₀ pe]
      exact sg j i
    · rw [card]
      exact l
    · rw [card,Fintype.card_fin]
      intro x hx hne
      obtain ⟨j,hj⟩ := high x hx hne
      apply hj.trans
      have t := collapse w g C E ((k:ℝ)^(k*n^2/2)) U hc pe
        (by positivity) (Real.exp_pos _).le hw ng x j
      have e : U*C*E^(k*n) = _ := combine k n pn
      rw [card,e] at t
      apply t.trans
      unfold B
      exact le_of_eq (by ring)
  intro zero
  have ml : Fintype.card (Fin k ×ₗ Fin n) ^ 2 < M := by
    rw [card]
    unfold M
    exact Nat.lt_add_of_pos_right (by positivity)
  have md : (k-1)*n/2 < M := by
    have v := Nat.mul_le_mul_right n (Nat.sub_le k 1)
    have w : 0 < (k*n)^2 := by positivity
    unfold M
    omega
  exact ne (grid_zero (completeMultipartite k n) M ((k-1)*n/2) ml md zero)

theorem main : H1 → H2 → H3 → OMA.R_mo_468040_R2.H3 := by
  intro small lower upper k n hk hn he
  by_cases h : n < 10^40 ∨ n^2 < 10^44*k
  · exact small k n hk hn he h
  push Not at h
  exact large_step lower upper k n hk hn he h.1 h.2

end OMA.R_mo_468040_R2_H3_R1

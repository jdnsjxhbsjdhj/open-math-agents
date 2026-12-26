import OMAReductions.R_arxiv_2606_30287_R2_H2_R7

namespace BernoulliBinomial

open Finset Polynomial

noncomputable def mass (n k : ℕ) (p : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ n k).eval p

noncomputable def cdf (n k : ℕ) (p : ℝ) : ℝ :=
  (∑ j ∈ range k, bernsteinPolynomial ℝ n j).eval p

theorem mass_eq (n k : ℕ) (p : ℝ) :
    mass n k p = (n.choose k : ℝ) * p^k * (1-p)^(n-k) := by
  simp [mass, bernsteinPolynomial]

theorem cdf_zero (n : ℕ) (p : ℝ) : cdf n 0 p = 0 := by
  simp [cdf]

theorem cdf_succ (n k : ℕ) (p : ℝ) :
    cdf n (k+1) p = cdf n k p + mass n k p := by
  simp [cdf, mass, sum_range_succ]

theorem cdf_derivative_poly (n k : ℕ) :
    derivative (∑ j ∈ range (k+1), bernsteinPolynomial ℝ n j) =
      -(n : ℝ[X]) * bernsteinPolynomial ℝ (n-1) k := by
  induction k with
  | zero => simp [bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    rw [sum_range_succ, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

theorem cdf_hasDerivAt (n k : ℕ) (p : ℝ) :
    HasDerivAt (cdf n (k+1)) (-(n:ℝ) * mass (n-1) k p) p := by
  convert! (∑ j ∈ range (k+1), bernsteinPolynomial ℝ n j).hasDerivAt p using 1
  simp only [cdf_derivative_poly, eval_mul, eval_neg, eval_natCast, mass]

theorem mass_hasDerivAt (n k : ℕ) (p : ℝ) :
    HasDerivAt (mass n (k+1))
      ((n:ℝ) * (mass (n-1) k p - mass (n-1) (k+1) p)) p := by
  convert! (bernsteinPolynomial ℝ n (k+1)).hasDerivAt p using 1
  simp only [bernsteinPolynomial.derivative_succ, eval_mul, eval_sub, eval_natCast, mass]

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ mass n k p := by
  rw [mass_eq]
  positivity

theorem mass_step (n k : ℕ) (p : ℝ) :
    mass (n+1) (k+1) p = (1-p)*mass n (k+1) p + p*mass n k p := by
  by_cases hk : k < n
  · simp only [mass_eq, Nat.choose_succ_succ, Nat.cast_add]
    rw [show n+1-(k+1)=n-k from by omega,
      show n-k=(n-(k+1))+1 from by omega, pow_succ]
    ring
  · by_cases he : n = k
    · subst k
      simp [mass_eq, pow_succ, mul_comm]
    · have hnk : n < k := by omega
      simp [mass_eq, Nat.choose_eq_zero_of_lt hnk,
        Nat.choose_eq_zero_of_lt (by omega : n < k+1),
        Nat.choose_eq_zero_of_lt (by omega : n+1 < k+1)]

theorem cdf_step (n k : ℕ) (p : ℝ) :
    cdf (n+1) (k+1) p = (1-p)*cdf n (k+1) p + p*cdf n k p := by
  induction k with
  | zero => simp [cdf_succ, cdf_zero, mass_eq, pow_succ]; ring
  | succ k ih =>
    rw [cdf_succ (n+1) (k+1), ih, mass_step,
      cdf_succ n (k+1), cdf_succ n k]
    ring

theorem mass_ratio (n k : ℕ) (hk : k < n) (p : ℝ) :
    (k+1:ℝ)*(1-p)*mass n (k+1) p =
      ((n-k:ℕ):ℝ)*p*mass n k p := by
  have hr : (n.choose (k+1):ℝ)*(k+1) = (n.choose k:ℝ)*(n-k:ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  simp only [mass_eq]
  have he : (1-p)^(n-k) = (1-p)^(n-(k+1))*(1-p) := by
    rw [show n-k=(n-(k+1))+1 from by omega, pow_succ]
  rw [pow_succ p, he]
  linear_combination (p^k*p*(1-p)^(n-(k+1))*(1-p))*hr

theorem mass_order (n k : ℕ) (hk : k < n) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p < 1) (hmean : (n+1:ℝ)*p ≤ k+1) :
    mass n (k+1) p ≤ mass n k p := by
  have hr := mass_ratio n k hk p
  have hc : ((n-k:ℕ):ℝ)*p ≤ (k+1:ℝ)*(1-p) := by
    rw [Nat.cast_sub hk.le]
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hc (mass_nonneg hp hp1.le n k)
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < (k+1)*(1-p))).mp (by linarith)

theorem cdf_antitone (n k : ℕ) : AntitoneOn (cdf n (k+1)) (Set.Icc 0 1) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun p _ => (cdf_hasDerivAt n k p).continuousAt.continuousWithinAt)
    (fun p _ => (cdf_hasDerivAt n k p).hasDerivWithinAt) fun p hp =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
      (mass_nonneg (interior_subset hp).1 (interior_subset hp).2 _ _)

theorem cdf_mean_step (n k : ℕ) (hk : k+1 < n) :
    cdf (n+1) (k+2) ((k+1:ℝ)/(n+1)) ≤ cdf n (k+2) ((k+1:ℝ)/n) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have hkn : (k+1:ℝ) < n := by exact_mod_cast hk
  let q : ℝ := (k+1:ℝ)/(n+1)
  let P : ℝ → ℝ := fun t => (k+1-t)/n
  let H : ℝ → ℝ := fun t => cdf n (k+2) (P t) - t * mass n (k+1) (P t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hd (t : ℝ) : HasDerivAt H
      ((P t-t)*(mass (n-1) (k+1) (P t)-mass (n-1) k (P t))) t := by
    have hp : HasDerivAt P (-1/(n:ℝ)) t :=
      ((hasDerivAt_id t).const_sub (k+1:ℝ)).div_const (n:ℝ)
    have hc := (cdf_hasDerivAt n (k+1) (P t)).comp t hp
    have hm := (mass_hasDerivAt n k (P t)).comp t hp
    have he := mass_step (n-1) k (P t)
    rw [show n-1+1=n from by omega] at he
    convert! hc.sub ((hasDerivAt_id t).mul hm) using 1
    dsimp only [Function.comp_def, id_eq]
    rw [he]
    field_simp
    ring
  have ha : AntitoneOn H (Set.Icc 0 q) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 q)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => ?_
    have ht' : t ∈ Set.Icc (0:ℝ) q := interior_subset ht
    have htq : (n+1:ℝ)*t ≤ k+1 := by
      have := (le_div_iff₀ (show (0:ℝ) < n+1 by positivity)).mp ht'.2
      nlinarith
    have hpt : t ≤ P t := by
      apply (le_div_iff₀ hn).mpr
      nlinarith
    have hp0 : 0 ≤ P t := ht'.1.trans hpt
    have hp1 : P t < 1 := by
      apply (div_lt_one hn).mpr
      linarith [ht'.1]
    have hmean : ((n-1:ℕ)+1:ℝ)*P t ≤ k+1 := by
      have hn' : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast (show n-1+1=n by omega)
      rw [hn']
      dsimp [P]
      rw [mul_div_cancel₀ _ hn.ne']
      linarith [ht'.1]
    have hm := mass_order (n-1) k (by omega) hp0 hp1 hmean
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpt) (sub_nonpos.mpr hm)
  have h := ha ⟨le_rfl,hq⟩ ⟨hq,le_rfl⟩ hq
  have hpq : P q = q := by
    dsimp [P,q]
    field_simp
    ring
  have hpzero : P 0 = (k+1:ℝ)/n := by simp [P]
  dsimp only [H] at h
  rw [hpq,hpzero,zero_mul,sub_zero] at h
  change cdf (n+1) (k+2) q ≤ _
  rw [cdf_step, cdf_succ n (k+1) q]
  rw [cdf_succ n (k+1) q] at h
  nlinarith [h]

theorem cdf_three_step (n k : ℕ) (p : ℝ) :
    cdf (n+3) (k+3) p =
      (1-p)^3*cdf n (k+3) p + 3*p*(1-p)^2*cdf n (k+2) p +
      3*p^2*(1-p)*cdf n (k+1) p + p^3*cdf n k p := by
  have h0 := cdf_step (n+2) (k+2) p
  have h1 := cdf_step (n+1) (k+2) p
  have h2 := cdf_step (n+1) (k+1) p
  have h3 := cdf_step n (k+2) p
  have h4 := cdf_step n (k+1) p
  have h5 := cdf_step n k p
  rw [h0,h1,h2,h3,h4,h5]
  ring

theorem cdf_third_step (k : ℕ) :
    cdf (3*(k+2)) (k+3) (1/3) ≤ cdf (3*(k+1)) (k+2) (1/3) := by
  let n := 3*(k+1)
  let a := mass n k (1/3)
  let b := mass n (k+1) (1/3)
  let c := mass n (k+2) (1/3)
  have hn0 : k < n := by dsimp [n]; omega
  have hn1 : k+1 < n := by dsimp [n]; omega
  have h0 := mass_ratio n k hn0 (1/3)
  have h1 := mass_ratio n (k+1) hn1 (1/3)
  have hn2 : n-k = 2*k+3 := by dsimp [n]; omega
  have hn3 : n-(k+1) = 2*(k+1) := by dsimp [n]; omega
  rw [hn2] at h0
  rw [hn3] at h1
  push_cast at h0 h1
  change (k+1:ℝ)*(1-1/3)*b = (2*k+3)* (1/3)*a at h0
  change ((k+1)+1:ℝ)*(1-1/3)*c = (2*(k+1))*(1/3)*b at h1
  have hb : 0 ≤ b := mass_nonneg (by norm_num) (by norm_num) _ _
  have he : ((k+2:ℝ)*(2*k+3))*(a+7*b-8*c) = (15*k+22)*b := by
    nlinarith [congrArg (fun z : ℝ => (k+2:ℝ)*z) h0,
      congrArg (fun z : ℝ => (2*k+3:ℝ)*z) h1]
  have hpos : (0:ℝ) < (k+2)*(2*k+3) := by positivity
  have hh : 0 ≤ a+7*b-8*c := by
    apply (mul_nonneg_iff_of_pos_left hpos).mp
    rw [he]
    positivity
  have ht := cdf_three_step n k (1/3)
  have ha := cdf_succ n k (1/3)
  have hb' := cdf_succ n (k+1) (1/3)
  have hc := cdf_succ n (k+2) (1/3)
  change cdf n (k+1) (1/3) = cdf n k (1/3) + a at ha
  change cdf n (k+2) (1/3) = cdf n (k+1) (1/3) + b at hb'
  change cdf n (k+3) (1/3) = cdf n (k+2) (1/3) + c at hc
  change cdf (3*(k+2)) (k+3) (1/3) ≤ cdf n (k+2) (1/3)
  rw [show 3*(k+2)=n+3 from by dsimp [n]; omega]
  linarith

theorem cdf_third (k : ℕ) (hk : 3 ≤ k) :
    cdf (3*k) (k+1) (1/3) ≤ 2/3 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [cdf, bernsteinPolynomial, Finset.sum_range_succ, Nat.choose]
  | succ k hk ih =>
    have h := cdf_third_step (k-1)
    rw [show k-1+1=k from by omega, show k-1+2=k+1 from by omega,
      show k-1+3=k+2 from by omega] at h
    exact h.trans ih

theorem cdf_mean_bound (k n : ℕ) (hk : 3 ≤ k) (hn : 3*k ≤ n) :
    cdf n (k+1) ((k:ℝ)/n) ≤ 2/3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : (k:ℝ)/(3*k) = 1/3 := by
      have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    simpa only [Nat.cast_mul, Nat.cast_ofNat, he] using cdf_third k hk
  | succ n hn ih =>
    have h := cdf_mean_step n (k-1) (by omega)
    rw [show k-1+2=k+1 from by omega] at h
    simp only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, sub_add_cancel] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h.trans ih

theorem cdf_bound (n k : ℕ) (hk : 3 ≤ k) {p : ℝ} (hp : 0 ≤ p)
    (hp3 : p ≤ 1/3) (hmean : (k:ℝ) ≤ n*p) : cdf n (k+1) p ≤ 2/3 := by
  have hn3 : 3*k ≤ n := by
    have h := mul_le_mul_of_nonneg_left hp3 (Nat.cast_nonneg n)
    exact_mod_cast (show (3:ℝ)*k ≤ n by nlinarith)
  have hn : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have hkp : (k:ℝ)/n ≤ p := (div_le_iff₀ hn).mpr (by nlinarith)
  exact (cdf_antitone n k ⟨by positivity, hkp.trans (by linarith)⟩ ⟨hp,by linarith⟩ hkp).trans
    (cdf_mean_bound k n hk hn3)

def count {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, if x i then 1 else 0

theorem count_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    count (Fin.cons b x) = (if b then 1 else 0) + count x := by
  simp only [count, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

noncomputable def avg {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x, (∏ i, if x i then p else 1-p) * f x

lemma mass_one {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) :
    (∑ x : I → Bool, ∏ i, if x i then p else 1-p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => if b then p else 1-p)]
  simp

theorem expect_split {n : ℕ} (p : ℝ) (f : (Fin (n+1) → Bool) → ℝ) :
    avg p f = (1-p)*avg p (fun x => f (Fin.cons false x)) +
      p*avg p (fun x => f (Fin.cons true x)) := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_bool, Finset.mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

theorem cdf_zero_trials (k : ℕ) (p : ℝ) : cdf 0 (k+1) p = 1 := by
  induction k with
  | zero => simp [cdf_succ,cdf_zero,mass_eq]
  | succ k ih => rw [cdf_succ,ih]; simp [mass_eq]

theorem cdf_eq_expect (n k : ℕ) (p : ℝ) :
    cdf n k p = avg p (fun x : Fin n → Bool => if count x < k then 1 else 0) := by
  induction n generalizing k with
  | zero => cases k <;> simp [cdf_zero,cdf_zero_trials,avg,count]
  | succ n ih =>
    cases k with
    | zero => simp [cdf_zero,avg]
    | succ k =>
      rw [cdf_step,ih,ih,expect_split]
      simp [count_cons,Nat.add_comm]

theorem expect_tail (n k : ℕ) (p : ℝ) :
    avg p (fun x : Fin n → Bool => if k < count x then 1 else 0) = 1-cdf n (k+1) p := by
  rw [cdf_eq_expect]
  conv_rhs => lhs; rw [← mass_one (I := Fin n) p]
  unfold avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : k < count x
  · simp [hx,show ¬ count x < k+1 from by omega]
  · simp [hx,show count x < k+1 from by omega]

lemma restrict {I : Type*} [Fintype I] [DecidableEq I] (P : I → Prop) [DecidablePred P]
    (p : ℝ) (f : ({i // P i} → Bool) → ℝ) :
    avg p (fun x : I → Bool => f (fun i => x i)) = avg p f := by
  unfold avg
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have hprod (y : {i // ¬ P i} → Bool) :
      (∏ i, if e.symm (x,y) i then p else 1-p) =
        (∏ i, if x i then p else 1-p) * (∏ i, if y i then p else 1-p) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype P]
    congr 1 <;> apply prod_congr rfl <;> intro i _ <;>
      simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  simp only [hprod]
  have hrest (y : {i // ¬ P i} → Bool) :
      (fun i : {i // P i} => e.symm (x,y) i) = x := by
    funext i
    simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  simp only [hrest]
  rw [← sum_mul, ← mul_sum, mass_one, mul_one]

lemma reindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (p : ℝ) (f : (I → Bool) → ℝ) :
    avg p (fun x : J → Bool => f (x ∘ e)) = avg p f := by
  unfold avg
  let a := e.arrowCongr (Equiv.refl Bool)
  rw [← Equiv.sum_comp a]
  apply sum_congr rfl
  intro x _
  have hx : a x ∘ e = x := by ext i; simp [a]
  dsimp only
  rw [hx]
  congr 1
  rw [← Equiv.prod_comp e]
  apply prod_congr rfl
  intro i _
  simp [a]

lemma restricted_count {m : ℕ} (T : Finset (Fin m)) (x : Fin m → Bool) :
    count (fun i => x ((Fintype.equivFin T).symm i)) =
      (T.filter (fun i => x i = true)).card := by
  classical
  unfold count
  rw [← Equiv.sum_comp (Fintype.equivFin T)]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_coe_sort T (fun i => if x i then (1:ℕ) else 0)]
  simp

lemma count_subset_wins {m k : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Finset (Fin m)) {p : ℝ}
    (hwin : ∀ U : Finset (Fin m), U ⊆ T → U.card = k+1 → p < ∑ i ∈ U, w i)
    (x : Fin m → Bool)
    (hx : k < count (fun i => x ((Fintype.equivFin T).symm i))) :
    p < ∑ i, w i * (if x i then 1 else 0) := by
  rw [restricted_count] at hx
  obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq (show k+1 ≤ (T.filter (fun i => x i = true)).card by omega)
  have hUT : U ⊆ T := hU.trans (filter_subset _ _)
  refine (hwin U hUT hcard).trans_le ?_
  calc
    ∑ i ∈ U, w i = ∑ i ∈ U, w i * (if x i then 1 else 0) := by
      apply sum_congr rfl
      intro i hi
      simp [(mem_filter.mp (hU hi)).2]
    _ ≤ ∑ i, w i * (if x i then 1 else 0) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      apply mul_nonneg (hw i)
      split <;> norm_num

lemma count_subset_law {m : ℕ} (T : Finset (Fin m)) (k : ℕ) (p : ℝ) :
    avg p (fun x : Fin m → Bool =>
      if k < count (fun i => x ((Fintype.equivFin T).symm i)) then 1 else 0) =
      1-cdf T.card (k+1) p := by
  classical
  let e := (Fintype.equivFin T).symm
  change avg p (fun x : Fin m → Bool =>
    (fun y : T → Bool => if k < count (y ∘ e) then 1 else 0) (fun i => x i)) = _
  rw [restrict (fun i : Fin m => i ∈ T) p (fun y : T → Bool => if k < count (y ∘ e) then 1 else 0)]
  convert! (reindex e p (fun y => if k < count y then 1 else 0)).trans
    (expect_tail (Fintype.card T) k p) using 1
  · congr 1
    exact Subsingleton.elim _ _
  · simp

lemma subset_tail {m k : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Finset (Fin m)) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hwin : ∀ U : Finset (Fin m), U ⊆ T → U.card = k+1 → p < ∑ i ∈ U, w i) :
    1-cdf T.card (k+1) p ≤
      ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p)*
        (if p < ∑ i, w i*(if x i then 1 else 0) then 1 else 0) := by
  rw [← count_subset_law T k p]
  refine sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => by split <;> linarith)
  dsimp only
  split_ifs with h1 h2 <;> first | exact absurd (count_subset_wins w hw T hwin x h1) h2 | norm_num

lemma cdf_trials {n r k : ℕ} (hn : r ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    cdf n (k+1) p ≤ cdf r (k+1) p :=
  antitone_nat_of_succ_le (f := (cdf · (k+1) p)) (fun n => by
    have hm := mass_nonneg hp hp1 n k
    simp only [cdf_step, cdf_succ n k]
    nlinarith [mul_nonneg hp hm]) hn

end BernoulliBinomial

/-!
The marginal law for any selected coordinates is again the independent
Bernoulli law. The event that more than k selected coordinates succeed
implies a strict weighted win when every selected group of k+1 is winning.
Unused weights contribute nonnegatively. Three explicit positive polynomial
certificates handle the small counts; the general case uses the fixed-mean
binomial comparison of Anderson and Samuels, 1967, as formalized in our
earlier binomial submission, receipt 73824. That argument is included here.
Credit: @Ico-NLE for the parent critical-subset reduction.
-/

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R7.H1 := by
  intro m k w T hw p hp hp3 hcase hwin
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have h (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
      0 ≤ 243*u^4+2160*t*u^3+5184*t^2*u^2+4800*t^3*u+1536*t^4 ∧
      0 ≤ 30725163*u^8+299251584*t*u^7+1239416640*t^2*u^6+2868784128*t^3*u^5+
        4075868160*t^4*u^4+3650863104*t^5*u^3+2017935360*t^6*u^2+630374400*t^7*u+
        85327872*t^8 ∧
      0 ≤ 63138690*u^7+547567209*t*u^6+1965869514*t^2*u^5+3823496460*t^3*u^4+
        4376794905*t^4*u^3+2960519436*t^5*u^2+1098724011*t^6*u+172944030*t^7 := by
    refine ⟨?_, ?_, ?_⟩ <;> positivity
  have h4 := h (p-1/4) (1/3-p) (by linarith) (by linarith)
  refine le_trans ?_ (BernoulliBinomial.subset_tail w hw T hp0 hp1 hwin)
  rcases hcase with ⟨rfl,hn⟩ | ⟨rfl,hn⟩ | ⟨rfl,hn,hp⟩ | ⟨hk,hn⟩
  pick_goal 4
  · linarith [BernoulliBinomial.cdf_bound T.card k hk hp0 hp3 hn]
  all_goals refine (sub_le_sub_left (BernoulliBinomial.cdf_trials hn hp0 hp1) 1).trans' ?_ <;>
    norm_num [BernoulliBinomial.cdf, bernsteinPolynomial, Finset.sum_range_succ, Nat.choose]
  · linarith [h4.1]
  · linarith [h4.2.1]
  · linarith [(h (p-2/7) (1/3-p) (by linarith) (by linarith)).2.2]

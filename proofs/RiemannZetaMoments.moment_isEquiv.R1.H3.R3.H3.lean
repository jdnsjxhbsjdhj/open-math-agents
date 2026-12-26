import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3

-- Step RiemannZetaMoments.moment_isEquiv.R1.H3.R3.H3
-- Credit: @para1lel
/-!
# A logarithmic mean for the diagonal of truncated zeta moments

We realize equal products as the row and column products of a unique
positive matrix in which crossing entries are coprime, as suggested by
@zainhash's reduction. For each prime this matches copies in increasing
order on each side. On a logarithmic scale we approximate the region
by a finite union of boxes, and truncate the coprimality constraints
with a uniform square-summable error. We need no formula for the limit.
-/

noncomputable section
open Finset Filter Real Topology
open scoped Classical

namespace MomentDiagonal

variable {k : ℕ}
private abbrev Ix (k : ℕ) := Fin k × Fin k
private abbrev Mat (k : ℕ) := Ix k → ℕ
private def row (a : Mat k) (i : Fin k) := ∏ j, a (i,j)
private def col (a : Mat k) (j : Fin k) := ∏ i, a (i,j)
private def ordered (a : Mat k) : Prop :=
  ∀ (u v : Ix k), u.1 < v.1 → v.2 < u.2 →
    ∀ p : ℕ, p.Prime → p ∣ a u → p ∣ a v → False

private def raiseAt {ι : Type} [DecidableEq ι] (r : ι) (p : ℕ) (x : ι → ℕ) :=
  fun i => x i * if r = i then p else 1

private lemma raise_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι) (p : ℕ) (x : ι → ℕ) : (∏ i, raiseAt r p x i) = (∏ i, x i) * p := by
  simp only [raiseAt, prod_mul_distrib, Fintype.prod_ite_eq]

private lemma factor_at {ι : Type} [DecidableEq ι] {x : ι → ℕ} {p : ℕ} {i : ι}
    (h : p ∣ x i) : ∃ y, x = raiseAt i p y := by
  refine ⟨Function.update x i (x i / p), ?_⟩
  funext j
  by_cases hj : i = j
  · subst j; simp [raiseAt, Nat.div_mul_cancel h]
  · simp [raiseAt, hj, Ne.symm hj]

private lemma cancel_raise {ι : Type} [DecidableEq ι] (i : ι) {p : ℕ} (hp : 0 < p) :
    Function.Injective (raiseAt i p) := by
  intro x y h
  funext j
  exact Nat.mul_right_cancel (by split <;> positivity) (congrFun h j :
    x j * (if i = j then p else 1) = y j * (if i = j then p else 1))

private lemma raise_row (i j : Fin k) (p : ℕ) (a : Mat k) :
    row (raiseAt (i,j) p a) = raiseAt i p (row a) := by
  funext t
  by_cases hi : i = t
  · simp only [row, raiseAt, Prod.mk.injEq, hi, true_and, if_true, prod_mul_distrib, Fintype.prod_ite_eq]
  · simp [row, raiseAt, hi]

private lemma raise_col (i j : Fin k) (p : ℕ) (a : Mat k) :
    col (raiseAt (i,j) p a) = raiseAt j p (col a) := by
  funext t
  by_cases hj : j = t
  · simp only [col, raiseAt, Prod.mk.injEq, hj, and_true, if_true, prod_mul_distrib, Fintype.prod_ite_eq]
  · simp [col, raiseAt, hj]

private lemma first_dvd {x : Fin k → ℕ} {p : ℕ} (hp : p.Prime) (h : p ∣ ∏ i, x i) :
    ∃ i, p ∣ x i ∧ ∀ j, p ∣ x j → i ≤ j := by
  obtain ⟨j,hj,hx⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff x).mp h
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter fun i => p ∣ x i) id
    ⟨j,mem_filter.mpr ⟨hj,hx⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun t ht => hmin t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

private lemma dvd_row (a : Mat k) (u : Ix k) : a u ∣ row a u.1 :=
  dvd_prod_of_mem (fun j => a (u.1,j)) (mem_univ u.2)

private lemma dvd_col (a : Mat k) (u : Ix k) : a u ∣ col a u.2 :=
  dvd_prod_of_mem (fun i => a (i,u.2)) (mem_univ u.1)

private lemma first_pair {a : Mat k} {i j : Fin k} {p : ℕ} (hp : p.Prime)
    (ha : ordered a) (hi : p ∣ row a i) (hj : p ∣ col a j)
    (ri : ∀ t, p ∣ row a t → i ≤ t) (cj : ∀ t, p ∣ col a t → j ≤ t) : p ∣ a (i,j) := by
  obtain ⟨b,_,hb⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun b => a (i,b))).mp hi
  obtain ⟨c,_,hc⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun c => a (c,j))).mp hj
  rcases (ri c (hc.trans (dvd_row a (c,j)))).eq_or_lt with h | h
  · exact h.symm ▸ hc
  rcases (cj b (hb.trans (dvd_col a (i,b)))).eq_or_lt with g | g
  · exact g.symm ▸ hb
  exact (ha (i,b) (c,j) h g p hp hb hc).elim

private lemma ordered_raise {a : Mat k} {p : ℕ} {i j : Fin k} (hp : p.Prime)
    (ri : ∀ t, p ∣ raiseAt i p (row a) t → i ≤ t)
    (cj : ∀ t, p ∣ raiseAt j p (col a) t → j ≤ t) (ha : ordered a) :
    ordered (raiseAt (i,j) p a) := by
  intro u v h g q hq hu hv
  have hr : i ≤ u.1 ∨ q ≠ p := by
    by_cases e : q = p
    · left; subst q; apply ri; rw [← raise_row i j]; exact hu.trans (dvd_row _ _)
    · exact Or.inr e
  have hc : j ≤ v.2 ∨ q ≠ p := by
    by_cases e : q = p
    · left; subst q; apply cj; rw [← raise_col i j]; exact hv.trans (dvd_col _ _)
    · exact Or.inr e
  have hx (z : Ix k) (hz : q ∣ raiseAt (i,j) p a z) : q ∣ a z ∨ (q = p ∧ (i,j) = z) := by
    rcases hq.dvd_mul.mp hz with d|d
    · exact Or.inl d
    split at d
    · exact Or.inr ⟨(Nat.prime_dvd_prime_iff_eq hq hp).mp d,by assumption⟩
    · exact (hq.not_dvd_one d).elim
  rcases hx u hu with du | ⟨rfl,rfl⟩
  · rcases hx v hv with dv | ⟨rfl,rfl⟩
    · exact ha u v h g q hq du dv
    · exact (not_lt_of_ge (hr.resolve_right (not_not.mpr rfl))) h
  · exact (not_lt_of_ge (hc.resolve_right (not_not.mpr rfl))) g

private lemma canonical (x y : Fin k → ℕ) (h : (∏ i, x i) = ∏ i, y i) (hn : 0 < ∏ i, x i) :
    ∃! a : Mat k, ordered a ∧ row a = x ∧ col a = y := by
  induction n : ∏ i, x i using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases h1 : (∏ i, x i) = 1
    · have hx (i : Fin k) : x i = 1 := Nat.eq_one_of_dvd_one (h1 ▸ dvd_prod_of_mem x (mem_univ i))
      have hy (j : Fin k) : y j = 1 := Nat.eq_one_of_dvd_one (by
        rw [← h1,h]; exact dvd_prod_of_mem y (mem_univ j))
      refine ⟨fun _ => 1, ⟨?_,by ext; simp [row,hx],by ext; simp [col,hy]⟩,?_⟩
      · exact fun _ _ _ _ _ hp hv _ => hp.not_dvd_one hv
      · rintro a ⟨_,ha,_⟩
        funext u
        exact Nat.eq_one_of_dvd_one (by simpa [ha,hx] using dvd_row a u)
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨i,hi,ri⟩ := first_dvd hp hpn
    obtain ⟨j,hj,cj⟩ := first_dvd (x := y) hp (h ▸ hpn)
    obtain ⟨x,rfl⟩ := factor_at hi
    obtain ⟨y,rfl⟩ := factor_at hj
    rw [raise_prod,raise_prod] at h
    rw [raise_prod] at hn n
    have hxp : 0 < ∏ t, x t := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
    obtain ⟨a,⟨ha,r,c⟩,hu⟩ := ih (∏ t, x t)
      (by rw [← n]; exact lt_mul_of_one_lt_right hxp hp.one_lt) x y
      (Nat.mul_right_cancel hp.pos h) hxp rfl
    refine ⟨raiseAt (i,j) p a, ⟨ordered_raise hp (r.symm ▸ ri) (c.symm ▸ cj) ha,
      by rw [raise_row,r],by rw [raise_col,c]⟩,?_⟩
    rintro b ⟨hb,rb,cb⟩
    have hb' := first_pair (i := i) (j := j) hp hb (rb.symm ▸ hi) (cb.symm ▸ hj)
      (rb.symm ▸ ri) (cb.symm ▸ cj)
    obtain ⟨b,rfl⟩ := factor_at hb'
    rw [raise_row] at rb
    rw [raise_col] at cb
    suffices b = a by rw [this]
    refine hu b ⟨?_, cancel_raise i hp.pos rb, cancel_raise j hp.pos cb⟩
    intro u v h g q hq du dv
    exact hb u v h g q hq (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_left dv _)


private def wt (a : Mat k) : ℝ := ∏ i, (a i : ℝ)⁻¹
private def mass (s : Finset (Mat k)) (t : ℝ) := (∑ a ∈ s, wt a) / t^(k^2)
private def stable (s : ℝ → Finset (Mat k)) : Prop :=
  ∃ c : ℝ, Tendsto (fun t => mass (s t) t) atTop (𝓝 c)

private lemma wt_nonneg (a : Mat k) : 0 ≤ wt a :=
  prod_nonneg fun _ _ => by positivity

private lemma mass_mono {s r : Finset (Mat k)} {t : ℝ} (ht : 0 ≤ t) (h : s ⊆ r) :
    mass s t ≤ mass r t :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => wt_nonneg _))
    (by positivity)

private lemma mass_diff {s r : Finset (Mat k)} (h : s ⊆ r) (t : ℝ) :
    mass (r \ s) t = mass r t - mass s t := by
  rw [mass, mass, mass, sum_sdiff_eq_sub h, sub_div]

private def hsum (n d : ℕ) := ∑ i ∈ (Icc 1 n).filter (d ∣ ·), (i : ℝ)⁻¹
private lemma hsum_eq (n d : ℕ) (hd : 0 < d) :
    hsum n d = (harmonic (n / d) : ℝ) / d := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [sum_div]
  symm
  refine sum_bij (fun i _ => i*d) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 hd,(Nat.le_div_iff_mul_le hd).mp h2⟩,
      dvd_mul_left _ _⟩
  · exact fun _ _ _ _ e => Nat.mul_right_cancel hd e
  · intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    refine ⟨j / d, mem_Icc.mpr ⟨?_,Nat.div_le_div_right h2⟩, Nat.div_mul_cancel h⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd h1 h)
  · intro i hi
    rw [Nat.cast_mul,mul_inv,div_eq_mul_inv]

private lemma hsum_limit {b : ℝ} (hb : 0 ≤ b) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun t : ℝ => hsum ⌊exp (b*t)⌋₊ d / t) atTop (𝓝 (b/d)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t : ℝ => (b-log d/t)/d)
    (h := fun t : ℝ => (b+1/t)/d) ?_ ?_ ?_ ?_
  · simpa using ((tendsto_const_nhds (x := b)).sub
      (tendsto_const_nhds (x := log d) |>.div_atTop tendsto_id)).div_const (d:ℝ)
  · simpa using ((tendsto_const_nhds (x := b)).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_id)).div_const (d:ℝ)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [hsum_eq _ _ hd,div_right_comm,← Nat.floor_div_natCast]
    apply div_le_div_of_nonneg_right _ hd'.le
    rw [le_div_iff₀ ht,sub_mul,div_mul_cancel₀ _ ht.ne']
    refine le_trans ?_ (log_add_one_le_harmonic _)
    rw [Nat.cast_add,Nat.cast_one]
    conv_lhs => rw [← log_exp (b*t),← log_div (exp_pos _).ne' hd'.ne']
    exact log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [hsum_eq _ _ hd,div_right_comm]
    apply div_le_div_of_nonneg_right _ hd'.le
    rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne',add_comm]
    refine (harmonic_le_one_add_log _).trans (add_le_add_right ?_ _)
    by_cases h : ⌊exp (b*t)⌋₊ / d = 0
    · simp only [h,Nat.cast_zero,log_zero]; exact mul_nonneg hb ht.le
    have h' : (0:ℝ) < ↑(⌊exp (b*t)⌋₊ / d) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (log_le_log h' ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans
      (Nat.floor_le (exp_pos _).le))).trans_eq (log_exp _)

private def box (b : Ix k → ℝ) (t : ℝ) : Finset (Mat k) :=
  Fintype.piFinset fun i => Icc 1 ⌊exp (b i*t)⌋₊

private def mult (d : Mat k) (s : Finset (Mat k)) := s.filter (fun a => ∀ i, d i ∣ a i)

private lemma mass_box_eq (b : Ix k → ℝ) (d : Mat k) (t : ℝ) :
    mass (mult d (box b t)) t = ∏ i, (hsum ⌊exp (b i*t)⌋₊ (d i) / t) := by
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,← sq]
  unfold hsum
  rw [prod_univ_sum (fun i => (Icc 1 ⌊exp (b i*t)⌋₊).filter (d i ∣ ·))
    (fun _ n => (n : ℝ)⁻¹)]
  unfold mass wt
  congr 2
  ext a
  simp [mult,box,Fintype.mem_piFinset,forall_and]

private lemma stable_mult {b : Ix k → ℝ} (hb : ∀ i, 0 ≤ b i) {d : Mat k}
    (hd : ∀ i, 0 < d i) : stable fun t => mult d (box b t) := by
  refine ⟨∏ i, b i / (d i:ℝ), ?_⟩
  simp only [mass_box_eq]
  exact tendsto_finsetProd _ (fun i _ => hsum_limit (hb i) (hd i))

private def avoid (s : Finset (Mat k)) (D : Finset (Mat k)) :=
  s.filter (fun a => ∀ d ∈ D, ¬ (∀ i, d i ∣ a i))

private lemma stable_avoid {b : Ix k → ℝ} (hb : ∀ i, 0 ≤ b i) {D : Finset (Mat k)}
    (hD : ∀ d ∈ D, ∀ i, 0 < d i) {r : Mat k} (hr : ∀ i, 0 < r i) :
    stable fun t => avoid (mult r (box b t)) D := by
  induction D using Finset.induction_on generalizing r with
  | empty => simpa [avoid] using stable_mult hb hr
  | @insert d D hd ih =>
    have hD' := fun e he => hD e (mem_insert_of_mem (b := d) he)
    let u : Mat k := fun i => Nat.lcm (r i) (d i)
    have hu : ∀ i, 0 < u i := fun i => Nat.lcm_pos (hr i) (hD d (mem_insert_self ..) i)
    obtain ⟨x,hx⟩ := ih hD' hr
    obtain ⟨y,hy⟩ := ih hD' hu
    refine ⟨x-y, (hx.sub hy).congr' (Eventually.of_forall fun t => ?_)⟩
    have hsub : avoid (mult u (box b t)) D ⊆ avoid (mult r (box b t)) D := by
      intro a ha
      simp only [avoid,mult,mem_filter,u,Nat.lcm_dvd_iff] at ha ⊢
      exact ⟨⟨ha.1.1,fun i => (ha.1.2 i).1⟩,ha.2⟩
    dsimp only
    rw [← mass_diff hsub]
    congr 1
    ext a
    simp only [avoid,mult,mem_filter,forall_mem_insert,u,Nat.lcm_dvd_iff]
    grind

private lemma mass_nonneg (s : Finset (Mat k)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mass s t :=
  div_nonneg (sum_nonneg fun i _ => wt_nonneg i) (by positivity)

private lemma hsum_bound (n d : ℕ) (hd : 0 < d) :
    hsum n d ≤ hsum n 1 * (d:ℝ)⁻¹ := by
  rw [hsum_eq n d hd, hsum_eq n 1 one_pos,Nat.div_one,Nat.cast_one,div_one,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [harmonic_eq_sum_Icc,harmonic_eq_sum_Icc]
  push_cast
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _))
    (fun _ _ _ => by positivity)

private lemma mult_one (s : Finset (Mat k)) : mult (fun _ => 1) s = s := by
  simp [mult]

private lemma mass_bound (b : Ix k → ℝ) {d : Mat k} (hd : ∀ i, 0 < d i)
    {t : ℝ} (ht : 0 ≤ t) : mass (mult d (box b t)) t ≤ mass (box b t) t * wt d := by
  have h := mass_box_eq b (fun _ => 1) t
  rw [mult_one] at h
  rw [mass_box_eq,h,wt,← prod_mul_distrib]
  refine prod_le_prod (fun i _ => div_nonneg (sum_nonneg fun _ _ => by positivity) ht) ?_
  intro i _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hsum_bound _ _ (hd i)) ht

private abbrev Test (k : ℕ) :=
  {e : Ix k × Ix k // e.1.1 < e.2.1 ∧ e.2.2 < e.1.2} × {p : ℕ // p.Prime}
private def test (x : Test k) : Mat k := fun i =>
  (if x.1.val.1 = i then x.2.val else 1) * (if x.1.val.2 = i then x.2.val else 1)

private lemma test_pos (x : Test k) (i) : 0 < test x i := by
  have := x.2.property.pos
  unfold test; split_ifs <;> positivity

private lemma test_criterion (a : Mat k) :
    ordered a ↔ ∀ x : Test k, ¬ (∀ i, test x i ∣ a i) := by
  constructor
  · intro h x g
    exact h _ _ x.1.property.1 x.1.property.2 _ x.2.property
      (dvd_trans (show x.2.val ∣ test x x.1.val.1 by
        unfold test; rw [if_pos rfl]; exact dvd_mul_right _ _) (g _))
      (dvd_trans (show x.2.val ∣ test x x.1.val.2 by
        unfold test; rw [if_pos rfl]; exact dvd_mul_left _ _) (g _))
  · intro h u v huv hvu p hp hu hv
    apply h (⟨(u,v),huv,hvu⟩,⟨p,hp⟩)
    have hn : u ≠ v := by rintro rfl; exact lt_irrefl _ huv
    intro i
    by_cases h₁ : u = i
    · subst i; simpa [test,Ne.symm hn] using hu
    by_cases h₂ : v = i
    · subst i; simpa [test,hn] using hv
    simp [test,h₁,h₂]

private lemma test_summable (k : ℕ) : Summable (fun x : Test k => wt (test x)) := by
  refine (summable_prod_of_nonneg (fun x => wt_nonneg _)).mpr ⟨?_, Summable.of_finite⟩
  intro e
  have h : Summable (fun p : {p : ℕ // p.Prime} => ((p.val:ℝ)^2)⁻¹) :=
    (summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective Subtype.val_injective
  apply h.congr
  intro p
  unfold wt test
  rw [prod_inv_distrib,← Nat.cast_prod,prod_mul_distrib]
  simp only [Fintype.prod_ite_eq,Nat.cast_mul,sq]

private lemma mass_cover {ι : Type} (S : ι → Finset (Mat k)) (D : Finset ι)
    {t : ℝ} (ht : 0 ≤ t) : mass (D.biUnion S) t ≤ ∑ i ∈ D, mass (S i) t := by
  induction D using Finset.induction_on with
  | empty => simp [mass]
  | @insert x D hx ih =>
    rw [biUnion_insert,sum_insert hx]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := sum_union_inter (s₁ := S x) (s₂ := D.biUnion S) (f := wt)
    have hn := sum_nonneg (s := S x ∩ D.biUnion S) (fun a _ => wt_nonneg a)
    unfold mass
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma stable_sandwich {s : ℝ → Finset (Mat k)}
    (hs : ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, ∀ᶠ t in atTop, |mass (s t) t - x| ≤ ε) : stable s := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨x,hx⟩ := hs (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hx
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(abs_le.mp (hN m hm)).1,(abs_le.mp (hN m hm)).2,
    (abs_le.mp (hN n hn)).1,(abs_le.mp (hN n hn)).2]

set_option maxHeartbeats 500000 in
private lemma stable_box {b : Ix k → ℝ} (hb : ∀ i, 0 ≤ b i) :
    stable fun t => (box b t).filter ordered := by
  obtain ⟨c,hc⟩ := stable_mult hb (d := fun _ => 1) (fun _ => one_pos)
  simp only [mult_one] at hc
  apply stable_sandwich
  intro ε hε
  obtain ⟨D,hD⟩ := summable_iff_vanishing.mp ((test_summable k).mul_left (c+1))
    (Set.Iio (ε/2)) (Iio_mem_nhds (by positivity))
  obtain ⟨x,hx⟩ := stable_avoid hb (D := D.image test) (by
    intro d hd
    obtain ⟨q,_,rfl⟩ := mem_image.mp hd
    exact test_pos q) (r := fun _ => 1) (fun _ => one_pos)
  simp only [mult_one] at hx
  refine ⟨x, ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ), hc.eventually (gt_mem_nhds (by linarith : c < c+1)),
    hx.eventually (Metric.ball_mem_nhds x (by positivity : 0 < ε/2))] with t ht hct hxt
  have hct' : mass (box b t) t < c+1 := hct
  let S := avoid (box b t) (D.image test)
  let R := (box b t).filter ordered
  change dist (mass S t) x < ε/2 at hxt
  rw [Real.dist_eq,abs_lt] at hxt
  have hsub : R ⊆ S := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨h1,?_⟩
    intro d hd
    obtain ⟨q,_,rfl⟩ := mem_image.mp hd
    exact (test_criterion a).mp h2 q
  have hbad : ∀ a ∈ S \ R, ∃ q : Test k, q ∉ D ∧ a ∈ mult (test q) (box b t) := by
    intro a ha
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    obtain ⟨ha,havoid⟩ := mem_filter.mp ha
    have h : ¬ ordered a := fun ho => hna (mem_filter.mpr ⟨ha,ho⟩)
    rw [test_criterion] at h
    push Not at h
    obtain ⟨q,hq⟩ := h
    exact ⟨q, fun hq' => havoid _ (mem_image_of_mem _ hq') hq,mem_filter.mpr ⟨ha,hq⟩⟩
  choose q hq hq' using hbad
  let U := (S \ R).attach.image (fun a : ↥(S \ R) => q a.val a.property)
  have hU : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact hq a a.property
  have hcov : S \ R ⊆ U.biUnion (fun q => mult (test q) (box b t)) := by
    intro a ha
    exact mem_biUnion.mpr ⟨q a ha,mem_image.mpr ⟨⟨a,ha⟩,mem_attach _ _,rfl⟩,hq' a ha⟩
  have htail : mass (S \ R) t < ε/2 := by
    refine lt_of_le_of_lt ((mass_mono ht hcov).trans ((mass_cover _ _ ht).trans ?_))
      (show (∑ q ∈ U, (c+1)*wt (test q)) < ε/2 from hD U hU)
    exact sum_le_sum fun q _ => (mass_bound _ (test_pos q) ht).trans
      (mul_le_mul_of_nonneg_right hct'.le (wt_nonneg _))
  rw [mass_diff hsub] at htail
  change |mass R t - x| ≤ ε
  rw [abs_le]
  constructor <;> linarith [mass_mono ht hsub]

private lemma mem_box (b : Ix k → ℝ) (t : ℝ) (a : Mat k) :
    a ∈ box b t ↔ (∀ i, 0 < a i) ∧ ∀ i, log (a i) ≤ b i*t := by
  simp only [box,Fintype.mem_piFinset,mem_Icc,Nat.le_floor_iff (exp_pos _).le,forall_and]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun i => (log_le_iff_le_exp (by exact_mod_cast hp i : (0:ℝ) < a i)).mpr (h i)⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun i => (log_le_iff_le_exp (by exact_mod_cast hp i : (0:ℝ) < a i)).mp (h i)⟩

private lemma stable_union {s r : ℝ → Finset (Mat k)} (hs : stable s) (hr : stable r)
    (hi : stable fun t => s t ∩ r t) : stable fun t => s t ∪ r t := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := hr
  obtain ⟨z,hz⟩ := hi
  refine ⟨x+y-z, ((hx.add hy).sub hz).congr' (Eventually.of_forall fun t => ?_)⟩
  simp only [mass,← add_div,← sub_div]
  rw [← sum_union_inter,add_sub_cancel_right]

private def boxes {ι : Type} (D : Finset ι) (b : ι → Ix k → ℝ) (t : ℝ) :=
  D.biUnion fun i => (box (b i) t).filter ordered

private lemma stable_boxes {ι : Type} (D : Finset ι) {b : ι → Ix k → ℝ}
    (hb : ∀ i j, 0 ≤ b i j) : stable (boxes D b) := by
  induction D using Finset.induction_on generalizing b with
  | empty => exact ⟨0,by simp [boxes,mass]⟩
  | @insert i D hi ih =>
    rw [show boxes (insert i D) b = fun t => (box (b i) t).filter ordered ∪ boxes D b t by
      funext t; simp only [boxes,biUnion_insert]]
    apply stable_union (stable_box (hb i)) (ih hb)
    have h : ∀ᶠ t : ℝ in atTop,
        mass (boxes D (fun j l => min (b i l) (b j l)) t) t =
        mass ((box (b i) t).filter ordered ∩ boxes D b t) t := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      unfold boxes
      rw [inter_biUnion]
      congr 1
      apply Finset.biUnion_congr rfl
      intro j hj
      ext a
      simp only [mem_filter,mem_inter,mem_box,min_mul_of_nonneg _ _ ht,le_min_iff,forall_and]
      tauto
    obtain ⟨c,hc⟩ := ih (b := fun j l => min (b i l) (b j l))
      (fun j l => le_min (hb i l) (hb j l))
    exact ⟨c,hc.congr' h⟩

private def region (k : ℕ) (t : ℝ) := (box (k := k) (fun _ => 1) t).filter fun a =>
  ordered a ∧ (∀ i, (∑ j, log (a (i,j))) ≤ t) ∧ ∀ j, (∑ i, log (a (i,j))) ≤ t

private def mesh (m : ℕ) (a : Mat k) (u : Ix k) := (a u : ℝ) / (m+k : ℝ)
private def gridSet (k m : ℕ) := (Fintype.piFinset fun _ : Ix k => Icc 0 m).filter fun a =>
  (∀ i : Fin k, (∑ j : Fin k, mesh m a (i,j)) ≤ 1) ∧
    ∀ j : Fin k, (∑ i : Fin k, mesh m a (i,j)) ≤ 1
private def grid (k m : ℕ) := boxes (gridSet k m) (mesh m)

private lemma grid_lower {t : ℝ} (ht : 0 ≤ t) (k m : ℕ) (hm : 0 < m) :
    grid k m t ⊆ region k t := by
  intro a ha
  obtain ⟨b,hb,h⟩ := mem_biUnion.mp ha
  obtain ⟨hb,hrow,hcol⟩ := mem_filter.mp hb
  obtain ⟨h,ho⟩ := mem_filter.mp h
  obtain ⟨hp,hl⟩ := (mem_box _ _ _).mp h
  refine mem_filter.mpr ⟨(mem_box _ _ _).mpr ⟨hp,?_⟩,ho,?_,?_⟩
  · intro u
    apply (hl u).trans
    apply mul_le_mul_of_nonneg_right _ ht
    rw [mesh,div_le_iff₀ (by positivity),one_mul]
    exact (Nat.cast_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hb u)).2).trans
      (le_add_of_nonneg_right (by positivity))
  · intro i
    refine (sum_le_sum (fun j _ => hl (i,j))).trans ?_
    rw [← sum_mul]; exact mul_le_of_le_one_left ht (hrow i)
  · intro j
    refine (sum_le_sum (fun i _ => hl (i,j))).trans ?_
    rw [← sum_mul]; exact mul_le_of_le_one_left ht (hcol j)

private lemma round_sum {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m)
    (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) (h : ∑ i, f i ≤ t) :
    (∑ i, (⌈(m:ℝ) * f i / t⌉₊:ℝ) / (m+k:ℝ)) ≤ 1 := by
  rw [← sum_div,div_le_iff₀ (by positivity),one_mul]
  refine le_trans (sum_le_sum (fun i _ => (Nat.ceil_lt_add_one
    (show 0 ≤ (m:ℝ) * f i / t from div_nonneg (mul_nonneg (by positivity) (hf i)) ht.le)).le)) ?_
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact add_le_add_left ((div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left h (by positivity))) _

private lemma grid_upper {t : ℝ} (ht : 0 < t) (k m : ℕ) (hm : 0 < m) :
    region k t ⊆ grid k m ((1 + (k:ℝ)/m)*t) := by
  intro a ha
  obtain ⟨ha,ho,hr,hc⟩ := mem_filter.mp ha
  obtain ⟨hp,hl⟩ := (mem_box _ _ _).mp ha
  have hn : ∀ u, 0 ≤ log (a u) := fun u => log_nonneg (by exact_mod_cast hp u : (1:ℝ) ≤ a u)
  let b := fun u => ⌈(m:ℝ) * log (a u) / t⌉₊
  refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨?_,?_,?_⟩, mem_filter.mpr ⟨?_,ho⟩⟩
  · refine Fintype.mem_piFinset.mpr (fun u => mem_Icc.mpr ⟨Nat.zero_le _,?_⟩)
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_left (by simpa using hl u) (by positivity)
  · exact fun i => round_sum ht hm _ (fun j => hn (i,j)) (hr i)
  · exact fun j => round_sum ht hm _ (fun i => hn (i,j)) (hc j)
  · refine (mem_box _ _ _).mpr ⟨hp,fun u => ?_⟩
    have hm' : 0 < (m:ℝ) := by positivity
    have h : (m:ℝ) * log (a u) / t ≤ b u := Nat.le_ceil _
    have hmk : 0 < (m:ℝ) + k := by positivity
    rw [mesh,show (b u:ℝ) / (m+k:ℝ) * ((1+(k:ℝ)/m)*t) = (b u:ℝ)*t/m by field_simp]
    rw [le_div_iff₀ hm',mul_comm]
    exact (div_le_iff₀ ht).mp h

private lemma stable_region (k : ℕ) : stable (region k) := by
  obtain ⟨c,hc⟩ := stable_mult (k := k) (b := fun _ => 1) (fun _ => zero_le_one)
    (d := fun _ => 1) (fun _ => one_pos)
  simp only [mult_one] at hc
  apply stable_sandwich
  intro ε hε
  have hlim : Tendsto (fun m : ℕ => ((1+(k:ℝ)/m)^(k^2)-1)*c) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (k:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).add h).pow (k^2)).sub
      (tendsto_const_nhds (x := (1:ℝ)))).mul_const c
  obtain ⟨m,hm,hme⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually_lt_const (show 0 < ε by assumption))).exists
  let u : ℝ := 1+(k:ℝ)/m
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hup : 0 < u := lt_of_lt_of_le one_pos hu
  obtain ⟨x,hx⟩ := stable_boxes (gridSet k m) (b := mesh m)
    (fun _ _ => by unfold mesh; positivity)
  change Tendsto (fun t => mass (grid k m t) t) atTop (𝓝 x) at hx
  have hxc : x ≤ c := by
    apply le_of_tendsto_of_tendsto hx hc
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply mass_mono ht
    exact (grid_lower ht k m hm).trans (filter_subset _ _)
  have hxu : x * u^(k^2) < x + ε := by
    have he : (u^(k^2)-1)*c < ε := hme
    have hh := mul_le_mul_of_nonneg_left hxc (sub_nonneg.mpr (one_le_pow₀ hu (n := k^2)))
    nlinarith
  have hux := (hx.comp (tendsto_id.const_mul_atTop hup)).mul_const (u^(k^2))
  refine ⟨x,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), hx.eventually_const_lt (by linarith : x-ε < x),
    hux.eventually_lt_const hxu] with t ht hl hh
  have hlow : x-ε < mass (region k t) t := lt_of_lt_of_le hl (mass_mono ht.le (grid_lower ht.le k m hm))
  have hupp : mass (region k t) t < x+ε := by
    apply lt_of_le_of_lt (mass_mono ht.le (grid_upper ht k m hm))
    change mass (grid k m (u*t)) t < x+ε
    change mass (grid k m (u*t)) (u*t) * u^(k^2) < x+ε at hh
    rw [mass,mul_pow,mul_comm (u^(k^2)),← div_div,div_mul_cancel₀ _ (by positivity)] at hh
    exact hh
  rw [abs_le]
  constructor <;> linarith

private def diag (k n : ℕ) : ℝ :=
  let S := Fintype.piFinset fun _ : Fin k => Icc 1 n
  ∑ z ∈ (S ×ˢ S).filter (fun z => (∏ i, z.1 i) = ∏ i, z.2 i),
    ((∏ i, z.1 i:ℕ):ℝ)⁻¹

private lemma diag_nonneg (k n : ℕ) : 0 ≤ diag k n :=
  sum_nonneg fun _ _ => by positivity

private lemma diag_mono (k : ℕ) : Monotone (diag k) := by
  intro n m h
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  apply filter_subset_filter
  have hs : (Fintype.piFinset fun _ : Fin k => Icc 1 n) ⊆
      (Fintype.piFinset fun _ : Fin k => Icc 1 m) := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => Icc_subset_Icc_right h (Fintype.mem_piFinset.mp hx i)
  exact product_subset_product hs hs

private lemma line_log (x : Fin k → ℕ) (hx : ∀ i, 0 < x i) (n : ℕ) (hn : 0 < n) :
    (∑ i, log (x i)) ≤ log n ↔ ∏ i, x i ≤ n := by
  have he : (∑ i, log (x i)) = log ((∏ i, x i : ℕ):ℝ) := by
    rw [Nat.cast_prod,log_prod (fun i _ => by exact_mod_cast (hx i).ne')]
  rw [he,log_le_log_iff (by exact_mod_cast prod_pos (s := univ) (fun i _ => hx i))
    (by exact_mod_cast hn),Nat.cast_le]

private lemma region_mem {a : Mat k} {n : ℕ} (hn : 0 < n) :
    a ∈ region k (log n) ↔ ordered a ∧ (∀ i, row a i ∈ Icc 1 n) ∧ ∀ j, col a j ∈ Icc 1 n := by
  rw [region,mem_filter,mem_box]
  constructor
  · rintro ⟨⟨hp,_⟩,ho,hr,hc⟩
    refine ⟨ho,fun i => mem_Icc.mpr ⟨prod_pos (fun j _ => hp (i,j)),?_⟩,
      fun j => mem_Icc.mpr ⟨prod_pos (fun i _ => hp (i,j)),?_⟩⟩
    · exact (line_log _ (fun j => hp (i,j)) n hn).mp (hr i)
    · exact (line_log _ (fun i => hp (i,j)) n hn).mp (hc j)
  · rintro ⟨ho,hr,hc⟩
    have hp (u : Ix k) : 0 < a u := Nat.pos_of_dvd_of_pos (dvd_row a u) (mem_Icc.mp (hr u.1)).1
    refine ⟨⟨hp,?_⟩,ho,fun i => (line_log _ (fun j => hp (i,j)) n hn).mpr (mem_Icc.mp (hr i)).2,
      fun j => (line_log _ (fun i => hp (i,j)) n hn).mpr (mem_Icc.mp (hc j)).2⟩
    intro u
    rw [one_mul]
    have h := mem_Icc.mp (hr u.1)
    exact log_le_log (by exact_mod_cast hp u)
      (Nat.cast_le.mpr ((Nat.le_of_dvd h.1 (dvd_row a u)).trans h.2))

private lemma diag_region (k n : ℕ) (hn : 0 < n) :
    diag k n = ∑ a ∈ region k (log n), wt a := by
  symm
  refine sum_bij (fun a _ => (row a,col a)) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨_,hr,hc⟩ := (region_mem hn).mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr hr,Fintype.mem_piFinset.mpr hc⟩,
      prod_comm (s := univ) (t := univ) (f := fun i j => a (i,j))⟩
  · intro a ha b hb e
    obtain ⟨oa,hr,_⟩ := (region_mem hn).mp ha
    have ob := ((region_mem hn).mp hb).1
    have hpos : 0 < ∏ i, row a i := prod_pos fun i _ => (mem_Icc.mp (hr i)).1
    exact (canonical (row a) (col a) (prod_comm (f := fun i j => a (i,j))) hpos).unique
      ⟨oa,rfl,rfl⟩ ⟨ob,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
  · rintro ⟨x,y⟩ hz
    obtain ⟨hxy,h⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨a,⟨ho,hr,hc⟩,_⟩ := canonical x y h
      (prod_pos fun i _ => (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1)
    refine ⟨a,(region_mem hn).mpr ⟨ho,?_,?_⟩,Prod.ext hr hc⟩
    · rw [hr]; exact Fintype.mem_piFinset.mp hx
    · rw [hc]; exact Fintype.mem_piFinset.mp hy
  · intro a _
    change wt a = ((∏ i, row a i : ℕ):ℝ)⁻¹
    rw [wt,prod_inv_distrib,← Nat.cast_prod,Fintype.prod_prod_type]
    rfl

private lemma div_top {d : ℕ} (hd : 0 < d) : Tendsto (fun n : ℕ => n/d) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  exact (eventually_ge_atTop (m*d)).mono fun _ hn => (Nat.le_div_iff_mul_le hd).mpr hn

private lemma div_scale {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n/d:ℕ):ℝ)/n) atTop (𝓝 (1/(d:ℝ))) := by
  have hd' : 0 < (d:ℝ) := by positivity
  have h := tendsto_nat_floor_div_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hd')
  apply (h.div_const (d:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.floor_div_natCast,Nat.floor_natCast]
  field_simp

private lemma diag_scale {c : ℝ} (h : Tendsto (fun t => mass (region k t) t) atTop (𝓝 c))
    {d : ℕ} (hd : 0 < d) : Tendsto
      (fun n : ℕ => diag k (4*(n/d)) / log n^(k^2)) atTop (𝓝 c) := by
  let f := fun n : ℕ => 4*(n/d)
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono
    (fun n => show n/d ≤ f n by unfold f; omega) (div_top hd)
  have hlog : Tendsto (fun n : ℕ => log (f n) / log n) atTop (𝓝 1) := by
    have hr : Tendsto (fun n : ℕ => (f n:ℝ) / n) atTop (𝓝 (4*(1/(d:ℝ)))) := by
      simpa [f,mul_div_assoc] using (div_scale hd).const_mul (4:ℝ)
    have hl := (hr.log (by positivity)).div_atTop (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hl' := (tendsto_const_nhds (x := (1:ℝ))).add hl
    rw [add_zero] at hl'
    apply hl'.congr'
    filter_upwards [eventually_gt_atTop 1,hf.eventually (eventually_gt_atTop 0)] with n hn hp
    have : 0 < log n := log_pos (by exact_mod_cast hn)
    simp only [Function.comp_apply]
    rw [Real.log_div (by positivity : (f n:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
    field_simp
    ring
  have h' := (h.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hf))).mul
    (hlog.pow (k^2))
  rw [one_pow,mul_one] at h'
  apply h'.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 1)] with n hn
  have : 0 < log (f n) := log_pos (by exact_mod_cast hn)
  change mass (region k (log (f n))) (log (f n)) * (log (f n)/log n)^(k^2) =
    diag k (f n) / log n^(k^2)
  rw [diag_region k (f n) (by omega),mass,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

private def Q (k n : ℕ) := (∑ j ∈ Ico 2 n, diag k (4*j)) / ((n:ℝ)*log n^(k^2))

private lemma Q_lower {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (1 - (m:ℝ)/n) * (diag k (4*m) / log n^(k^2)) ≤ Q k n := by
  have hn : 1 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have h : (∑ _j ∈ Ico m n, diag k (4*m)) ≤ ∑ j ∈ Ico 2 n, diag k (4*j) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hm)
      (fun j _ _ => diag_nonneg _ _))
    exact sum_le_sum fun j hj => diag_mono k (Nat.mul_le_mul_left 4 (mem_Ico.mp hj).1)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hmn] at h
  apply le_trans _ (div_le_div_of_nonneg_right h (show 0 ≤ (n:ℝ)*log n^(k^2) by positivity))
  apply le_of_eq; field_simp

private lemma Q_upper {n : ℕ} (hn : 1 < n) :
    Q k n ≤ diag k (4*n) / log n^(k^2) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have h : (∑ j ∈ Ico 2 n, diag k (4*j)) ≤ ∑ _j ∈ range n, diag k (4*n) := by
    refine le_trans (sum_le_sum fun j hj => diag_mono k
      (Nat.mul_le_mul_left 4 (mem_Ico.mp hj).2.le)) ?_
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
      (fun j _ _ => diag_nonneg _ _)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  refine le_trans (div_le_div_of_nonneg_right h (show 0 ≤ (n:ℝ)*log n^(k^2) by positivity)) ?_
  exact le_of_eq (mul_div_mul_left _ _ hn'.ne')

private lemma Q_limit (k : ℕ) : ∃ c, Tendsto (Q k) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := stable_region k
  refine ⟨c,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    have h : Tendsto (fun d : ℕ => (1 - 1 / (d:ℝ))*c) atTop (𝓝 c) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)).mul_const c
    obtain ⟨d,hd,hda⟩ := ((eventually_gt_atTop 0).and (h.eventually_const_lt ha)).exists
    have h' := ((tendsto_const_nhds (x := (1:ℝ))).sub (div_scale hd)).mul (diag_scale hc hd)
    filter_upwards [h'.eventually_const_lt hda,(div_top hd).eventually (eventually_ge_atTop 2)]
      with n hl hn
    exact lt_of_lt_of_le hl (Q_lower hn (Nat.div_le_self _ _))
  · intro a ha
    have h := diag_scale hc one_pos
    simp only [Nat.div_one] at h
    filter_upwards [h.eventually_lt_const ha,eventually_gt_atTop 1] with n h' hn
    exact lt_of_le_of_lt (Q_upper hn) h'

private def delta (j : ℕ) := log ((j:ℝ)+1) - log j

private lemma sum_delta {m n : ℕ} (h : m ≤ n) : ∑ j ∈ Ico m n, delta j = log n-log m := by
  simpa [delta] using sum_Ico_sub (fun j : ℕ => log j) h

private lemma block {d m n : ℕ} (lo : d*m ≤ n) (hi : n ≤ d*(m+1)) :
    (∑ j ∈ Ico (d*m) n, delta j * Q k (j/d)) = (log n-log (d*m:ℕ))*Q k m := by
  rw [← sum_delta lo,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  rw [Nat.div_eq_of_lt_le (by rwa [mul_comm]) (show j < (m+1)*d by
    rw [mul_comm]; exact h₂.trans_le hi)]

private lemma blocks {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (∑ j ∈ Ico 0 (d*m), delta j * Q k (j/d)) = ∑ j ∈ Ico 0 m, delta j * Q k j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlo : d*m ≤ d*(m+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    rw [← sum_Ico_consecutive _ (Nat.zero_le _) hlo,block hlo le_rfl,ih,
      sum_Ico_succ_top (Nat.zero_le m)]
    by_cases hm : m = 0
    · simp [hm,Q]
    · rw [delta,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
      ring

private def window (k d n : ℕ) := ∑ j ∈ Ico 0 n, delta j * (Q k j - Q k (j/d))

private lemma window_eq {n d : ℕ} (hd : 1 < d) (hn : 0 < n/d) :
    window k d n = (log (d * (n/d+1) : ℕ)-log n)*Q k (n/d) +
      ∑ j ∈ Ico (n/d+1) n, delta j * Q k j := by
  have hp : 0 < d := by omega
  have hmn := Nat.div_lt_self (lt_of_lt_of_le hn (Nat.div_le_self _ _)) hd
  have hdm := Nat.mul_div_le n d
  have hlt := Nat.lt_mul_div_succ n hp
  have ha : log (d*(n/d+1):ℕ) = log d + log (n/d+1:ℕ) := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have hb : log (d*(n/d):ℕ) = log d + log (n/d:ℕ) := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  unfold window
  simp only [mul_sub,sum_sub_distrib]
  rw [← sum_Ico_consecutive (fun j => delta j * Q k (j/d)) (Nat.zero_le _) hdm,
    block hdm hlt.le, blocks hp,
    ← sum_Ico_consecutive (fun j => delta j * Q k j) (Nat.zero_le _)
      (show n/d+1 ≤ n from hmn),sum_Ico_succ_top (Nat.zero_le (n/d)),hb,ha,delta,
      Nat.cast_add,Nat.cast_one]
  ring

private lemma window_limit {d : ℕ} (hd : 1 < d) {c : ℝ} (hc : Tendsto (Q k) atTop (𝓝 c)) :
    Tendsto (window k d) atTop (𝓝 (log d*c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hld : 0 < log d := log_pos (by exact_mod_cast hd)
  let η := ε / (log d + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hc η hη
  have hp : 0 < d := by omega
  filter_upwards [(div_top hp).eventually (eventually_ge_atTop (max N 1))] with n hn
  have hn' : 0 < n/d := (le_max_right N 1).trans hn
  have hmn := Nat.div_lt_self (lt_of_lt_of_le hn' (Nat.div_le_self _ _)) hd
  have hq (i : ℕ) (hi : n/d ≤ i) : |Q k i - c| ≤ η := by
    simpa [Real.dist_eq] using (hN i (((le_max_left N 1).trans hn).trans hi)).le
  let s := Ico (n/d+1) n
  let a := log (d*(n/d+1):ℕ)-log n
  have ha : 0 ≤ a := sub_nonneg.mpr (log_le_log (by exact_mod_cast (show 0 < n by omega))
    (Nat.cast_le.mpr (Nat.lt_mul_div_succ n hp).le))
  have ht : a + ∑ j ∈ s, delta j = log d := by
    unfold a s
    rw [sum_delta hmn, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    ring
  have he : window k d n - log d*c = a*(Q k (n/d)-c) + ∑ j ∈ s, delta j*(Q k j-c) := by
    rw [window_eq hd hn',← ht,add_mul,sum_mul]
    simp only [mul_sub,sum_sub_distrib]
    unfold s a; ring
  rw [Real.dist_eq,he]
  calc
    _ ≤ |a*(Q k (n/d)-c)| + |∑ j ∈ s, delta j*(Q k j-c)| := abs_add_le _ _
    _ ≤ a*η + ∑ j ∈ s, delta j*η := by
      apply add_le_add
      · rw [abs_mul,abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hq _ le_rfl) ha
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro j hj
        have hj' := (mem_Ico.mp hj).1
        have hdj : 0 ≤ delta j := sub_nonneg.mpr (log_le_log
          (by exact_mod_cast (show 0 < j by omega)) (by linarith))
        rw [abs_mul,abs_of_nonneg hdj]
        exact mul_le_mul_of_nonneg_left (hq _ (by omega)) hdj
    _ = log d * η := by rw [← sum_mul,← add_mul,ht]
    _ < ε := by rw [show η = ε/(log d+1) from rfl,← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith

private lemma conclusion (k : ℕ) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Ico 16 n,
      delta j * (2*Q k j-Q k (j/2)-Q k (j/3))) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := Q_limit k
  have h := (window_limit (by decide : 1 < 2) hc).add (window_limit (by decide : 1 < 3) hc)
  let w := fun n => window k 2 n + window k 3 n
  refine ⟨_,(h.sub_const (w 16)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  change w n - w 16 = _
  unfold w window
  rw [← sum_Ico_consecutive _ (by decide : 0 ≤ 16) hn,
    ← sum_Ico_consecutive (fun j => delta j * (Q k j - Q k (j/3))) (Nat.zero_le 16) hn]
  have h' : (∑ j ∈ Ico 16 n, delta j * (2*Q k j-Q k (j/2)-Q k (j/3))) =
      (∑ j ∈ Ico 16 n, delta j * (Q k j - Q k (j/2))) +
        ∑ j ∈ Ico 16 n, delta j * (Q k j - Q k (j/3)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h']; ring

private lemma endpoint (k n : ℕ) :
    (∑ j ∈ Finset.Ico 2 (⌊(n:ℝ)⌋₊+1),
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
      let b := min ((j:ℝ)+1) (n:ℝ)
      (∑ z ∈ (S ×ˢ S).filter (fun z => (∏ i, z.1 i) = ∏ i, z.2 i),
        ((∏ i, z.1 i:ℕ):ℝ)⁻¹) * (b-j)) / ((n:ℝ)*log n^(k^2)) = Q k n := by
  have hceil (j : ℕ) : ⌈4*(j:ℝ)⌉₊ = 4*j := by
    rw [show (4:ℝ)*j = ((4*j:ℕ):ℝ) by push_cast; rfl,Nat.ceil_natCast]
  simp only [Nat.floor_natCast,hceil]
  change (∑ j ∈ Ico 2 (n+1), diag k (4*j)*(min ((j:ℝ)+1) (n:ℝ)-j)) / _ = _
  by_cases h : 2 ≤ n
  · rw [sum_Ico_succ_top h,min_eq_right (by linarith : (n:ℝ) ≤ n+1),sub_self,mul_zero,add_zero,Q]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have h' : (j:ℝ)+1 ≤ n := by exact_mod_cast (mem_Ico.mp hj).2
    rw [min_eq_left h',add_sub_cancel_left,mul_one]
  · simp [Q,Ico_eq_empty_of_le (show n+1 ≤ 2 by omega),Ico_eq_empty_of_le (show n ≤ 2 by omega)]

end MomentDiagonal

open MomentDiagonal

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3.H3 := by
  intro k _
  dsimp only
  simp only [endpoint]
  exact conclusion k

import OMAReductions.R_arxiv_2210_00027_R1_H2_R1_H4_R1
import Mathlib

section
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped Topology

private theorem grow {D E : ℕ → ℝ} {a b : ℝ} (hd : Tendsto D atTop atTop)
    (hab : b < a) (h : ∀ᶠ n in atTop, a * (D (n+1) - D n) ≤ E (n+1) - E n) :
    ∀ᶠ n in atTop, b * D n < E n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have aux (n) (hn : N ≤ n) : a * (D n - D N) ≤ E n - E N :=
    Nat.le_induction (by simp) (fun k hk ih => by linarith [hN k hk]) n hn
  filter_upwards [eventually_ge_atTop N,
    (hd.const_mul_atTop (sub_pos.2 hab)).eventually_gt_atTop (a * D N - E N)] with n hn hm
  linarith [aux n hn]

private noncomputable def V (n : ℕ) (a : ℝ) := (∑ i ∈ range n, ((i:ℝ)+1)^(a-1)) / ((n:ℝ)+1)^a

private theorem power_sum (t : ℝ) (ht : 0 < t) : Tendsto (V · t) atTop (𝓝 (1/t)) := by
  let D (n : ℕ) := ((n:ℝ)+1)^t
  let E (n : ℕ) := ∑ i ∈ range n, ((i:ℝ)+1)^(t-1)
  have dn (n) : 0 < D n := by unfold D; positivity
  have dp (n : ℕ) : 0 < D (n+1) - D n :=
    sub_pos.2 (Real.rpow_lt_rpow (by positivity) (by simp) ht)
  have dlim : Tendsto D atTop atTop :=
    (tendsto_rpow_atTop ht).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have r := (Real.hasDerivAt_rpow_const (x := 1) (p := t) (Or.inl one_ne_zero)).tendsto_slope_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by simp [n.cast_add_one_ne_zero]⟩)
  simp only [Function.comp_def,smul_eq_mul,Real.one_rpow,mul_one] at r
  have l : Tendsto (fun n => (D (n+1)-D n) / (E (n+1)-E n)) atTop (𝓝 t) := by
    refine r.congr' (Eventually.of_forall fun n => ?_)
    have hu : (0:ℝ) < n+1 := by positivity
    simp only [D, E, sum_range_succ, add_sub_cancel_left]
    push_cast
    rw [one_add_div hu.ne', Real.div_rpow (by positivity) hu.le, Real.rpow_sub_one hu.ne']
    field_simp
  replace l := l.inv₀ ht.ne'
  simp only [inv_div] at l
  rw [one_div]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩ <;> obtain ⟨a,ha,ha'⟩ := exists_between hb
  · filter_upwards [grow (E := E) dlim ha ((l.eventually (lt_mem_nhds ha')).mono
      fun n hn => ((lt_div_iff₀ (dp n)).1 hn).le)] with n hn
    exact (lt_div_iff₀ (dn n)).2 hn
  · filter_upwards [grow (E := (-E ·)) dlim (neg_lt_neg ha') (by
      filter_upwards [l.eventually (gt_mem_nhds ha)] with n hn
      linarith [(div_lt_iff₀ (dp n)).1 hn])] with n hn
    exact (div_lt_iff₀ (dn n)).2 (by linarith)

private theorem partial_cot (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    Tendsto (fun m : ℕ => 2 * ∑ k ∈ range (m+1),
      (1 / (2*(k:ℝ)+s) - 1 / (2*(k:ℝ)+2-s))) atTop
      (𝓝 (Real.pi * Real.cot (Real.pi * (s/2)))) := by
  let x := s / 2
  let A (k : ℕ) := 1 / (x + (k:ℝ))
  let B (k : ℕ) := 1 / ((k:ℝ) + (1 - x))
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_logDeriv_euler_cot_sub (x := x) (by
    rintro ⟨n,hn⟩
    have e : (n:ℝ) = s/2 := by exact_mod_cast hn
    have : (0:ℝ) < n ∧ (n:ℝ) < 1 := ⟨by linarith, by linarith⟩
    norm_cast at this
    omega))
  have tr (k) : cotTerm x k = ((A (k+1) - B k : ℝ):ℂ) := by
    unfold cotTerm A B
    push_cast
    rw [← neg_sub _ (x:ℂ), div_neg]
    ring
  simp only [Function.comp_def,tr,← Complex.ofReal_sum,Complex.ofReal_re,← Complex.ofReal_mul,
    ← Complex.ofReal_cot,← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_sub] at h
  have hb : Tendsto B atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have e (k : ℕ) : 2 * (1 / (2*(k:ℝ)+s) - 1 / (2*(k:ℝ)+2-s)) = A k - B k := by
    unfold A B x
    rw [show s/2+(k:ℝ) = (2*k+s)/2 by ring, show (k:ℝ)+(1-s/2) = (2*k+2-s)/2 by ring,
      one_div_div, one_div_div]
    ring
  have h' := (h.const_add (1/x)).sub hb
  rw [sub_zero,add_sub_cancel] at h'
  refine h'.congr' (Eventually.of_forall fun m => ?_)
  simp only [mul_sum, e]
  simp only [sum_sub_distrib, sum_range_succ' A, sum_range_succ B, show A 0 = 1/x by simp [A]]
  ring

private noncomputable def pairTerm (s i j : ℝ) :=
  i^(s-1) * (j^(-s)/(j-i) + j^(-s)/(j+i))

private theorem pair_bound (s : ℝ) (hu : s < 1) (i n : ℝ) (hi : 0 < i)
    (hin : i < n) (m : ℕ) :
    2 * (∑ k ∈ range m, (i^(2*(k:ℝ)+s-1) / n^(2*(k:ℝ)+s) -
      i^(2*(k:ℝ)+2-s-1) / n^(2*(k:ℝ)+2-s))) ≤
      n * (pairTerm s i n + pairTerm s n i) := by
  have hn := hi.trans hin
  let r := i/n
  have hr : 0 < r := div_pos hi hn
  have h1 : r < 1 := (div_lt_one hn).mpr hin
  have h2 : 0 < 1-r^2 := by nlinarith
  have eq (a : ℝ) (k : ℕ) :
      i^(2*(k:ℝ)+a-1) / n^(2*(k:ℝ)+a) = (r^2)^k * (r^(a-1) / n) := by
    rw [add_sub_assoc,Real.rpow_add hi,Real.rpow_add hn,← pow_mul,
      ← Real.rpow_natCast]
    push_cast
    unfold r
    rw [Real.div_rpow hi.le hn.le,Real.div_rpow hi.le hn.le,Real.rpow_sub_one hn.ne']
    field_simp
  have val : n * (pairTerm s i n + pairTerm s n i) =
      2 * (1/(1-r^2) * (r^(s-1)/n - r^(2-s-1)/n)) := by
    unfold pairTerm r
    rw [show 2-s-1 = 1-s by ring,Real.div_rpow hi.le hn.le,Real.div_rpow hi.le hn.le,
      Real.rpow_sub_one hn.ne',Real.rpow_sub_one hi.ne',Real.rpow_sub hn,Real.rpow_sub hi,
      Real.rpow_one,Real.rpow_one,Real.rpow_neg hi.le,Real.rpow_neg hn.le]
    have hni := sub_pos.mpr hin
    have hij := sub_ne_zero.mpr hin.ne
    have hsq : 0 < n^2 - i^2 := by nlinarith
    field_simp
    ring
  simp_rw [eq s,show ∀ k : ℕ, 2*(k:ℝ)+2-s = 2*k+(2-s) from fun k => by ring,
    eq (2-s),← mul_sub]
  rw [← sum_mul,val]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right
  · rw [le_div_iff₀ h2,geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  · apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr h1.le (by linarith)) hn.le

private noncomputable def testEnergy (s : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, pairTerm s (i+1) (j+1)

private theorem inc_bound (s : ℝ) (hu : s < 1) (n m : ℕ) :
    2 * ∑ k ∈ range m, (V n (2*k+s) - V n (2*k+2-s)) ≤
      ((n:ℝ)+1) * (testEnergy s (n+1) - testEnergy s n) := by
  let f (i j : ℕ) := pairTerm s (i+1) (j+1)
  have e : testEnergy s (n+1) - testEnergy s n = (∑ i ∈ range n, (f i n + f n i)) + f n n := by
    simp only [f, testEnergy, sum_range_succ, sum_add_distrib]
    ring
  have pos : 0 ≤ f n n := by
    unfold f pairTerm
    rw [sub_self,div_zero,zero_add]
    positivity
  simp_rw [V, sum_div, ← sum_sub_distrib]
  rw [sum_comm, mul_sum, e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pos) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun i hi => pair_bound s hu _ _ (by positivity) (by simpa using hi) m

private theorem energy_low (s : ℝ) (hs : 0 < s) (hu : s < 1) (C : ℝ)
    (bound : ∀ n : ℕ, testEnergy s n ≤ C * ∑ i ∈ range n, 1 / ((i:ℝ)+1)) :
    Real.pi * Real.cot (Real.pi * (s/2)) ≤ C := by
  refine le_of_tendsto (partial_cot s hs hu) (.of_forall fun m => not_lt.1 fun h => ?_)
  obtain ⟨a,ha,ha'⟩ := exists_between h
  let D (n : ℕ) := ∑ i ∈ range n, 1 / ((i:ℝ)+1)
  have he : ∀ᶠ n in atTop, a * (D (n+1)-D n) ≤ testEnergy s (n+1) - testEnergy s n := by
    filter_upwards [((tendsto_finsetSum (range (m+1)) fun k _ =>
      (power_sum (2*k+s) (by positivity)).sub
      (power_sum (2*k+2-s) (by linarith [Nat.cast_nonneg (α := ℝ) k]))).const_mul 2).eventually
      (lt_mem_nhds ha')] with n hn
    unfold D
    rw [sum_range_succ, add_sub_cancel_left, mul_one_div, div_le_iff₀' (by positivity)]
    exact hn.le.trans (inc_bound s hu n (m+1))
  obtain ⟨n,hn⟩ := (grow Real.tendsto_sum_range_one_div_nat_succ_atTop ha he).exists
  exact (bound n).not_gt hn

private noncomputable def mirror (n : ℕ) (u v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < n then u (n-1-i) else if n < i ∧ i ≤ 2*n then v (i-n-1) else 0

private theorem mirror_sum (n m : ℕ) (hm : 2*n < m) (u v : ℕ → ℝ)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ range m, g i (mirror n u v i)) =
    (∑ i ∈ range n, g (n-1-i) (u i)) + ∑ i ∈ range n, g (n+1+i) (v i) := by
  let f (i) := g i (mirror n u v i)
  have he : (∑ i ∈ range (n+1+n), f i) = ∑ i ∈ range m, f i :=
    sum_subset (range_mono (by omega)) fun i _ h => by
      simp at h
      simp [f,mirror,show ¬i < n by omega,show ¬i ≤ 2*n by omega,hg]
  rw [← he,sum_range_add f (n+1),sum_range_succ,show f n = 0 by simp [f,mirror,hg],add_zero,
    ← sum_range_reflect f n]
  congr 1 <;> refine sum_congr rfl fun i h => ?_ <;> have := mem_range.1 h
  · simp [f,mirror,show n-1-i < n by omega,show n-1-(n-1-i) = i by omega]
  · simp [f,mirror,show ¬n+1+i < n by omega,show n < n+1+i by omega,
      show n+1+i ≤ 2*n by omega,show n+1+i-n-1 = i by omega]

private theorem mirror_mass (n m : ℕ) (hm : 2*n < m)
    (u v : ℕ → ℝ) (p : ℝ) (hp : 0 < p)
    (hu : ∀ i, |u i| ^ p = 1 / ((i:ℝ)+1)) (hv : ∀ i, |v i| = |u i|) :
    (∑ i ∈ range m, |mirror n u v i| ^ p) = 2 * ∑ i ∈ range n, 1 / ((i:ℝ)+1) := by
  rw [mirror_sum n m hm u v (fun _ x => |x|^p) (by intro; simp [Real.zero_rpow hp.ne'])]
  simp_rw [hv,hu,two_mul]

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1.H3 := by
  intro p hp C hC h
  have hp0 : 0 < p := by linarith
  let s := 1/p
  let q := Real.conjExponent p
  have hs : 0 < s := one_div_pos.2 hp0
  have hu : s < 1 := (div_lt_one hp0).mpr (by linarith)
  have hc : p.HolderConjugate q := .conjExponent (by linarith)
  have he : s + 1/q = 1 := by simpa only [s,one_div] using hc.inv_add_inv_eq_one
  have hq := hc.symm.pos
  rw [hilbertNorm,if_neg hp.not_ge,one_div,Real.tan_inv_eq_cot,
    show Real.pi / (2*p) = Real.pi * (s/2) by unfold s; ring]
  refine le_of_mul_le_mul_left (energy_low s hs hu _ fun n => ?_) Real.pi_pos
  let m := 2^(2*n)
  have hm : 2*n < m := Nat.lt_two_pow_self
  let u (j : ℕ) := ((j:ℝ)+1)^(-s)
  let v (i : ℕ) := ((i:ℝ)+1)^(s-1)
  let x := mirror n u (fun j => -u j)
  let y := mirror n v v
  let F (i : ℕ) := 1 / Real.pi * ∑ j ∈ range m, x j / ((i:ℝ) - (j:ℝ))
  let T := 2 * ∑ i ∈ range n, 1 / ((i:ℝ)+1)
  have ht : 0 ≤ T := by unfold T; positivity
  have hx : (∑ i ∈ range m, |x i|^p) = T := by
    refine mirror_mass n m hm _ _ _ hp0 (fun i => ?_) (fun _ => abs_neg _)
    unfold u
    rw [abs_of_pos (by positivity),← Real.rpow_mul (by positivity),
      show -s*p = -1 by unfold s; field_simp,Real.rpow_neg_one,one_div]
  have hy : (∑ i ∈ range m, |y i|^q) = T := by
    refine mirror_mass n m hm _ _ _ hq (fun i => ?_) (fun _ => rfl)
    unfold v
    rw [abs_of_pos (by positivity),← Real.rpow_mul (by positivity),
      show (s-1)*q = -1 by rw [show s-1 = -(1/q) by linarith]; field_simp,
      Real.rpow_neg_one,one_div]
  have ci (l : ℕ) (hl : l < n) : ((n-1-l:ℕ):ℝ) = n - ((l:ℝ)+1) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  have key (i : ℕ) (hi : i ∈ range n) (k : ℕ) (h : k = n-1-i ∨ k = n+1+i) :
      v i * F k = 1 / Real.pi * ∑ j ∈ range n, pairTerm s (i+1) (j+1) := by
    unfold F
    rw [mirror_sum n m hm u (-u ·) (fun j a => a / ((k:ℝ) - j)) (by simp),← sum_add_distrib,
      mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [ci j (mem_range.1 hj)]
    rcases h with rfl | rfl <;> (try rw [ci i (mem_range.1 hi)]) <;> push_cast <;>
      rw [neg_div, ← div_neg, neg_sub] <;> unfold pairTerm v u <;> ring
  have mf : ∑ i ∈ range m, y i * F i = 2 * (1 / Real.pi * testEnergy s n) := by
    rw [mirror_sum n m hm v v (fun i a => a * F i) (by simp),two_mul,testEnergy,mul_sum]
    congr 1 <;> exact sum_congr rfl fun i h => key i h _ (by omega)
  have hf : (∑ i ∈ range m, |F i| ^ p) ≤ C ^ p * T := by rw [← hx]; exact h (2*n) x
  have a : (∑ i ∈ range m, |F i|^p) ^ (1 / p) ≤ C * T^(1/p) := by
    apply (Real.rpow_le_rpow (by positivity) hf hs.le).trans_eq
    rw [Real.mul_rpow (by positivity) ht,← Real.rpow_mul hC,mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have b : 2 * (1 / Real.pi * testEnergy s n) ≤ C * T := by
    rw [← mf]
    refine le_trans (Real.inner_le_Lp_mul_Lq (range m) y F hc.symm) ?_
    rw [hy]
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ T^(1/q))).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_add_of_nonneg ht (by positivity) (by positivity),
      show 1/q+1/p=1 by unfold s at he; linarith,Real.rpow_one]
  unfold T at b
  rw [one_div,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ Real.pi_pos] at b
  linarith

end

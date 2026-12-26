import OMAReductions.R_nikolov_rafailov_constant_powered_distance_sums_R1_H1_R1
import Mathlib
-- Credit: @longvvy

noncomputable section
open Finset ComplexConjugate Filter Topology


/- Following arXiv:2612.15239, §7. Along z exp(t) and z exp(it), the sum of
the two second derivatives is ‖z‖² times the Laplacian. We keep the first
and second derivatives at zero together to sum the modes. -/
private def Jet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ t, DifferentiableAt ℝ f t) ∧ deriv f 0 = a ∧ HasDerivAt (deriv f) b 0

private lemma jetAdd {f g : ℝ → ℝ} {a b c d : ℝ}
    (h : Jet f a b) (i : Jet g c d) :
    Jet (fun t => f t + g t) (a+c) (b+d) := by
  have e : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t :=
    funext fun t => ((h.1 t).hasDerivAt.add (i.1 t).hasDerivAt).deriv
  unfold Jet
  rw [e]
  exact ⟨fun t => (h.1 t).add (i.1 t), congrArg₂ (· + ·) h.2.1 i.2.1, h.2.2.add i.2.2⟩

private lemma jetExp (A B : ℂ) :
    Jet (fun t : ℝ => (A * Complex.exp (B * t)).re) (A*B).re (A*B^2).re := by
  have D (C : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => (C * Complex.exp (B*s)).re)
      (C*B * Complex.exp (B*t)).re t := by
    have H : HasDerivAt (fun s : ℂ => C * Complex.exp (B*s))
        (C*B * Complex.exp (B*t)) (t : ℂ) := by
      rw [show C*B * Complex.exp (B*t) = C * (Complex.exp (B*t) * (B*1)) by ring]
      exact (((hasDerivAt_id' (t : ℂ)).const_mul B).cexp.const_mul C)
    exact H.real_of_complex
  unfold Jet
  rw [show deriv (fun t : ℝ => (A * Complex.exp (B*t)).re) =
      fun t : ℝ => (A*B * Complex.exp (B*t)).re from funext fun t => (D A t).deriv]
  exact ⟨fun t => (D A t).differentiableAt, by simp, by simpa [sq, mul_assoc] using D (A*B) 0⟩

private lemma jetMin {f : ℝ → ℝ} {a b : ℝ} (h : Jet f a b) (i : IsLocalMin f 0) :
    a = 0 ∧ 0 ≤ b := by
  refine ⟨h.2.1.symm.trans i.deriv_eq_zero, ?_⟩
  by_contra! hb
  have j := isLocalMax_of_deriv_deriv_neg (h.2.2.deriv.trans_lt hb) i.deriv_eq_zero
    (h.1 0).continuousAt
  have e : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ x in 𝓝 0, f 0 ≤ f x from i,
      show ∀ᶠ x in 𝓝 0, f x ≤ f 0 from j] with x hx hy using le_antisymm hy hx
  have E := e.deriv.deriv.self_of_nhds
  simp [h.2.2.deriv] at E
  linarith

private def Good (m x : ℝ) (f g : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ a b c d : ℝ, Jet f a b ∧ Jet g c d ∧
    (1-x)*(b+d) + 4*m*x*a - 4*m^2*x*f 0 = v

private lemma goodSum {ι : Type} (s : Finset ι) {m x : ℝ}
    (f g : ι → ℝ → ℝ) (v : ι → ℝ)
    (h : ∀ i ∈ s, Good m x (f i) (g i) (v i)) :
    Good m x (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, g i t) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have j : Jet (fun _ => 0) 0 0 := by simp [Jet, hasDerivAt_const]
    simp only [sum_empty]
    exact ⟨0,0,0,0,j,j,by ring⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,c,d,H,J,E⟩ := h i (mem_insert_self ..)
    obtain ⟨p,q,r,u,K,L,F⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    exact ⟨_,_,_,_,jetAdd H K,jetAdd J L,by dsimp at *; linarith⟩


private def B (m k j : ℕ) : ℝ := ↑(m.choose j * m.choose (j+k))
private def P (n k : ℕ) (x : ℝ) := ∑ j ∈ range (n-k), B (n-1) k j * x^j
private def M (n k : ℕ) (C z : ℂ) := (C * z^k).re * P n k (‖z‖^2)
private def R (z : ℂ) (t : ℝ) := z * Complex.exp t
private def T (z : ℂ) (t : ℝ) := z * Complex.exp (Complex.I*t)

private lemma monoGood (m k j x : ℝ) (A : ℂ) :
    Good m x (fun t => (A * Complex.exp (((k+2*j : ℝ) : ℂ)*t)).re)
      (fun t => (A * Complex.exp (k*Complex.I*t)).re)
      (4*A.re*(j*(j+k)-x*(m-j)*(m-(j+k)))) := by
  refine ⟨_,_,_,_,jetExp .., jetExp .., ?_⟩
  simp [sq, Complex.mul_re, Complex.mul_im]
  ring

private lemma recB (m k j : ℕ) (hj : j+k ≤ m) :
    B m k (j+1) * (↑j+1) * (↑j+1+↑k) =
      B m k j * (↑m-↑j) * (↑m-(↑j+↑k)) := by
  have H (i : ℕ) (hi : i ≤ m) :
      (m.choose (i+1) : ℝ) * (↑i+1) = (m.choose i : ℝ)*(↑m-↑i) := by
    simpa [Nat.cast_sub hi] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m i)
  unfold B
  rw [show j+1+k = j+k+1 by omega]
  push_cast
  have e := H (j+k) hj
  push_cast at e
  rw [show (j : ℝ)+1+k = j+k+1 by ring]
  linear_combination (m.choose (j+k+1) : ℝ)*(j+k+1) * H j (by omega) +
    (m.choose j : ℝ)*(m-j) * e

-- For each frequency the differential equation telescopes in j.
private lemma modeGood (n k : ℕ) (hk : k < n) (C z : ℂ) :
    Good (n-1 : ℕ) (‖z‖^2) (fun t => M n k C (R z t)) (fun t => M n k C (T z t)) 0 := by
  let x := ‖z‖^2
  let m := n-1
  let A := fun j : ℕ => C*z^k * (↑(B m k j*x^j) : ℂ)
  let v := fun j : ℕ => 4*(A j).re*j*((j : ℝ)+k)
  have H := goodSum (range (n-k)) (m := (m : ℝ)) (x := x)
    (fun j (t : ℝ) => (A j * Complex.exp (((↑k+2*↑j : ℝ) : ℂ)*t)).re)
    (fun j (t : ℝ) => (A j * Complex.exp ((k : ℂ)*Complex.I*t)).re)
    (fun j => v j - v (j+1)) (by
      intro j hj
      have hj' := mem_range.mp hj
      convert! monoGood m k j x (A j) using 1
      unfold v A
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Nat.cast_add, Nat.cast_one, pow_succ]
      linear_combination -4 * (C.re*(z^k).re-C.im*(z^k).im) * x^j * x * recB m k j (by unfold m; omega))
  have V : v (n-k) = 0 := by
    simp [v,A,B,show n-k+k = n by omega,Nat.choose_eq_zero_of_lt (show m < n by unfold m; omega)]
  rw [sum_range_sub', V, show v 0 = 0 by simp [v], sub_zero] at H
  convert H using 1
  · funext t
    simp only [M,P,R,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have e : ((↑k+2*↑j : ℝ) : ℂ)*t = k*(t : ℂ) + j*(2*(t : ℂ)) := by push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, two_mul,
      Complex.exp_add, ← Complex.ofReal_exp]
    simp only [A,x,m,mul_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t), sq]
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · funext t
    simp only [M,P,T,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc (k : ℂ), Complex.exp_nat_mul, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
    unfold A x m
    rw [← mul_assoc C, mul_right_comm (C*z^k) (Complex.ofReal _), Complex.mul_re _ (Complex.ofReal _)]
    simp only [Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero]


private lemma posP {n k : ℕ} (h : k < n) (x : ℝ) (hx : 0 ≤ x) : 0 < P n k x := by
  unfold P B
  apply sum_pos' (fun i _ => by positivity)
  refine ⟨0,mem_range.mpr (by omega),?_⟩
  simpa using Nat.choose_pos (show k ≤ n-1 by omega)

-- Extend the squared geometric sum from the outer circle, including its zero mode.
private def K (n : ℕ) (a z : ℂ) :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    M n (i-j+(j-i)) ((a^(i-j+(j-i)))⁻¹ * ↑((P n (i-j+(j-i)) (‖a‖^2))⁻¹)) z

private lemma bd {n : ℕ} {a z : ℂ} (ha : a ≠ 0) (hz : ‖z‖ = ‖a‖) :
    K n a z = ‖∑ i ∈ range n, (z/a)^i‖^2 := by
  let u := z/a
  have hu : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖u‖ = 1 by
      rw [show u = z/a from rfl,norm_div,hz,div_self (norm_ne_zero_iff.mpr ha)]]
    simp
  have D (i j : ℕ) (h : j ≤ i) : u^i * conj (u^j) = u^(i-j) := by
    conv_lhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, map_pow, ← mul_pow, hu, one_pow,mul_one]
  have E (w : ℂ) : ‖w‖^2 = (w * conj w).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [E, map_sum, sum_mul_sum, Complex.re_sum]
  unfold K
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hi hj
  let k := i-j+(j-i)
  have p := (posP (show k < n by unfold k; omega) _ (sq_nonneg ‖a‖)).ne'
  have H : (u^i * conj (u^j)).re = (u^k).re := by
    rcases le_total j i with h|h
    · rw [D i j h,show k = i-j by unfold k; omega]
    · rw [show k = j-i by unfold k; omega, ← D j i h, ← Complex.conj_re (u^j * conj (u^i)),
        map_mul, starRingEnd_self_apply, mul_comm]
  change M n k _ z = (u^i * conj (u^j)).re
  rw [H]
  unfold M u
  rw [hz,div_pow,div_eq_inv_mul, mul_right_comm, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero,sub_zero,mul_assoc,inv_mul_cancel₀ p,mul_one]

private lemma goodK (n : ℕ) (a z : ℂ) :
    Good (n-1 : ℕ) (‖z‖^2) (fun t => K n a (R z t)) (fun t => K n a (T z t)) 0 := by
  unfold K
  have S {ι : Type} (s : Finset ι) (f g : ι → ℝ → ℝ)
      (h : ∀ i ∈ s, Good (n-1 : ℕ) (‖z‖^2) (f i) (g i) 0) :
      Good (n-1 : ℕ) (‖z‖^2) (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, g i t) 0 := by
    simpa only [sum_const_zero] using goodSum s f g (fun _ => 0) h
  apply S
  intro i hi
  apply S
  intro j hj
  apply modeGood
  simp only [mem_range] at hi hj
  omega


private lemma nonnegK {n : ℕ} (hn : 4 ≤ n) {a : ℂ} (ha : a ≠ 0) (ha1 : ‖a‖ ≤ 1)
    (w : ℂ) (hw : ‖w‖ ≤ ‖a‖) : 0 ≤ K n a w := by
  have hc : Continuous (K n a) := by
    unfold K M P
    fun_prop
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall (0 : ℂ) ‖a‖).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self (norm_nonneg _)⟩ hc.continuousOn
  apply le_trans _ (hmin (show w ∈ Metric.closedBall (0 : ℂ) ‖a‖ by simpa using hw))
  have hz' : ‖z‖ ≤ ‖a‖ := by simpa using hz
  rcases hz'.eq_or_lt with e|e
  · rw [bd ha e]; exact sq_nonneg _
  by_cases h : z = 0
  · subst z
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst i
      simp only [Nat.sub_self,zero_add,M,pow_zero,inv_one,one_mul,mul_one,Complex.ofReal_re]
      exact mul_nonneg (inv_nonneg.mpr (posP (by omega) _ (sq_nonneg _)).le)
        (posP (by omega) _ (sq_nonneg _)).le
    · simp [M,zero_pow (show i-j+(j-i) ≠ 0 by omega)]
  have L : IsLocalMin (K n a) z := hmin.isLocalMin
    (Metric.closedBall_mem_nhds_of_mem (by simpa using e))
  have mn (f : ℝ → ℂ) (cf : Continuous f) (ef : f 0 = z) :
      IsLocalMin (fun t => K n a (f t)) 0 := by
    have t : Tendsto f (𝓝 0) (𝓝 z) := ef ▸ cf.continuousAt (x := 0)
    change ∀ᶠ u in 𝓝 (0 : ℝ), K n a (f 0) ≤ K n a (f u)
    rw [ef]
    exact t.eventually L
  obtain ⟨p,q,r,s,J,H,E⟩ := goodK n a z
  obtain ⟨hp,hq⟩ := jetMin J (mn (R z) (by unfold R; fun_prop) (by simp [R]))
  obtain ⟨_,hs⟩ := jetMin H (mn (T z) (by unfold T; fun_prop) (by simp [T]))
  simp only [hp,show R z 0 = z by simp [R]] at E
  have hm : (0 : ℝ) < ↑(n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hz0 := norm_pos_iff.mpr h
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(↑(n-1 : ℕ) : ℝ)^2*‖z‖^2 by positivity)
  have hx : 0 ≤ 1-‖z‖^2 := by nlinarith
  linarith [mul_nonneg hx (add_nonneg hq hs)]


private lemma strictP {n : ℕ} (hn : 4 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    P n 0 x < P n 0 y := by
  unfold P B
  apply sum_lt_sum
  · exact fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h.le j) (by positivity)
  · refine ⟨1,mem_range.mpr (by omega),?_⟩
    simp only [pow_one, Nat.add_zero]
    exact mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr (Nat.mul_pos
      (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))))

private lemma total {n : ℕ} {W : Finset ℂ} (a : ℂ)
    (hf : ∀ k : ℕ, 1 ≤ k → k < n → ∑ z ∈ W, z^k * (P n k (‖z‖^2) : ℂ) = 0) :
    ∑ z ∈ W, K n a z = n * ∑ z ∈ W, P n 0 (‖z‖^2) / P n 0 (‖a‖^2) := by
  have Z (k : ℕ) (hk : 1 ≤ k) (h : k < n) (C : ℂ) :
      ∑ z ∈ W, M n k C z = 0 := by
    have e := congrArg Complex.re (congrArg (C * ·) (hf k hk h))
    simp only [mul_sum, ← mul_assoc, Complex.re_sum, mul_zero,Complex.zero_re] at e
    unfold M
    refine Eq.trans ?_ e
    refine sum_congr rfl fun z _ => ?_
    rw [Complex.mul_re _ (Complex.ofReal _), Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  unfold K
  rw [sum_comm]
  conv_rhs =>
    lhs
    rw [← card_range n]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sum_eq_single i]
  · simp only [Nat.sub_self,zero_add,M,pow_zero,inv_one,one_mul,mul_one,Complex.ofReal_re,
      div_eq_inv_mul]
  · intro j hj hji
    simp only [mem_range] at hi hj
    exact Z _ (by omega) (by omega) _
  · exact fun h => (h hi).elim

theorem OMA.solution : OMA.R_nikolov_rafailov_constant_powered_distance_sums_R1_H1_R1.H1 := by
  intro n hn _ W hc hd hf
  obtain ⟨a,ha,hmax⟩ := W.exists_max_image (fun z => ‖z‖) (card_pos.mp (by omega))
  have ha0 : a ≠ 0 := by
    intro e
    have H : W ⊆ {0} := by
      intro z hz
      have i := hmax z hz
      rw [e,norm_zero] at i
      exact mem_singleton.mpr (norm_le_zero_iff.mp i)
    have := card_le_card H
    rw [card_singleton] at this
    omega
  refine ⟨‖a‖,norm_pos_iff.mpr ha0,?_⟩
  have low := single_le_sum (f := K n a) (fun z hz =>
    nonnegK hn ha0 (hd a ha) z (hmax z hz)) ha
  rw [bd (z := a) ha0 rfl, div_self ha0, total (n := n) a hf] at low
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have H : (n : ℝ) ≤ ∑ z ∈ W, P n 0 (‖z‖^2) / P n 0 (‖a‖^2) := by
    apply le_of_mul_le_mul_left _ hn'
    simpa [sq] using low
  intro w hw
  by_contra h
  have pp := posP (show 0 < n by omega) _ (sq_nonneg ‖a‖)
  have lt (z : ℂ) (hza : ‖z‖ < ‖a‖) :
      P n 0 (‖z‖^2) / P n 0 (‖a‖^2) < 1 :=
    (div_lt_one pp).mpr (strictP hn (sq_nonneg _) (by nlinarith [norm_nonneg z]))
  apply (not_lt_of_ge H)
  calc
    _ < ∑ _z ∈ W, (1 : ℝ) := by
      apply sum_lt_sum
      · intro z hz
        rcases (hmax z hz).eq_or_lt with e|e
        · rw [e, div_self pp.ne']
        · exact (lt z e).le
      · exact ⟨w,hw,lt w (lt_of_le_of_ne (hmax w hw) h)⟩
    _ = n := by simp [hc]


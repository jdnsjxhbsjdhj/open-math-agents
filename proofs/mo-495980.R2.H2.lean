import OMAReductions.R_mo_495980_R2

-- Credit: @longvvy

open Filter OMA.S_mo_495980
open scoped Topology BigOperators
noncomputable section
namespace CM189

abbrev E := EisensteinPair

lemma om : omegaCM = ((-1 : ℂ) + (↑(Real.sqrt 3) : ℂ) * Complex.I) / 2 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 =
      ↑(Real.pi - Real.pi / 3) * Complex.I := by push_cast; ring
  unfold omegaCM
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

lemma om_sq : omegaCM ^ 2 = -1 - omegaCM := by
  have h : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [om]
  linear_combination (Complex.I ^ 2 / 4) * h + (3 / 4 : ℂ) * Complex.I_sq

lemma vadd (a b : E) : valueE (addE a b) = valueE a + valueE b := by
  simp only [valueE, addE, Int.cast_add]
  ring

lemma vmul (a b : E) : valueE (mulE a b) = valueE a * valueE b := by
  simp only [valueE, mulE, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination - (a.2 : ℂ) * b.2 * om_sq

lemma vz : valueE zeroE = 0 := by simp [zeroE, valueE]

def C := primaryCoefficient 7 4

lemma char_res (s : ℤ) : cubicChar 7 4 s = cubicChar 7 4 (s%7) := by
  have he : (s%7)^2%7 = s^2%7 := by rw [sq,sq,← Int.mul_emod]
  norm_num [cubicChar, he]

lemma char_neg (s : ℤ) : cubicChar 7 4 (-s) = cubicChar 7 4 s := by
  rw [char_res (-s), char_res s, show -s % 7 = (-(s%7))%7 by omega]
  have hl : 0 ≤ s%7 := by omega
  have hh : s%7 < 7 := by omega
  interval_cases s%7 <;> norm_num [cubicChar]

lemma char_two (s : ℤ) : cubicChar 7 4 (-2*s) = valueE (chiE 2) * cubicChar 7 4 s := by
  have cube : omegaCM ^ 3 = 1 := by linear_combination (omegaCM-1)*om_sq
  rw [char_res (-2*s), char_res s, show -2*s % 7 = (-2*(s%7))%7 by omega]
  have hl : 0 ≤ s%7 := by omega
  have hh : s%7 < 7 := by omega
  have he : valueE (chiE 2) = omegaCM^2 := by norm_num [chiE, valueE, om_sq]; ring
  rw [he]
  interval_cases s%7 <;> norm_num [cubicChar] <;> first | linear_combination -cube | linear_combination -omegaCM*cube

def D (v : E) : E := (-2*v.1,-2*v.2)
def U (v : E) : E := (v.1-3*v.2,3*v.1-2*v.2)

lemma CD (v : E) : C (D v) = -2 * valueE (chiE 2) * C v := by
  unfold C primaryCoefficient D
  dsimp only
  rw [show -2*v.1 + 4*(-2*v.2) = -2*(v.1+4*v.2) by ring, char_two]
  simp only [show (-2*v.1%3=1 ∧ -2*v.2%3=0) ↔ (v.1%3=1 ∧ v.2%3=0) by omega]
  split <;> push_cast <;> ring

lemma CU (v : E) : C (U v) = valueE (1,3) * C v := by
  have he : valueE (U v) = valueE (1,3) * valueE v := by
    rw [← vmul]; congr 1; ext <;> simp [U,mulE] <;> ring
  unfold C primaryCoefficient
  change (if _ then valueE (U v) * _ else _) = _ * (if _ then valueE v * _ else _)
  rw [he]
  unfold U
  dsimp only
  simp only [show (v.1-3*v.2)%3=1 ∧ (3*v.1-2*v.2)%3=0 ↔ v.1%3=1 ∧ v.2%3=0 by omega]
  rw [char_res (v.1-3*v.2+4*(3*v.1-2*v.2)),
    show (v.1-3*v.2+4*(3*v.1-2*v.2))%7 = (-(v.1+4*v.2))%7 by omega,
    ← char_res, char_neg]
  split <;> ring

lemma inD (v : E) (h : 2 ∣ normIndex v) : v ∈ Set.range D := by
  have h' : v.1%2=0 ∧ v.2%2=0 := by
    have e : (v.1 : ZMod 2)^2 - v.1*(v.2 : ZMod 2) + v.2^2 = 0 := by
      simpa only [normIndex, Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
    have aux : ∀ a b : ZMod 2, a^2-a*b+b^2=0 → a=0 ∧ b=0 := by decide
    obtain ⟨ha,hb⟩ := aux _ _ e
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
    omega
  exact ⟨(-(v.1/2),-(v.2/2)), by ext <;> simp only [D] <;> omega⟩

lemma out3 (v : E) (h : 3 ∣ normIndex v) : C v = 0 := by
  unfold C primaryCoefficient
  split
  · rename_i hv
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
    have ha : (v.1 : ZMod 3) = 1 := by
      rw [← sub_eq_zero, ← Int.cast_one (R := ZMod 3), ← Int.cast_sub,
        ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
    have hb : (v.2 : ZMod 3) = 0 := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
    simp [normIndex,ha,hb] at e
  · rfl

lemma inU (v : E) (h : 7 ∣ normIndex v) (hc : C v ≠ 0) : v ∈ Set.range U := by
  have ne : (v.1+4*v.2)%7 ≠ 0 := by
    intro he
    apply hc
    simp [C, primaryCoefficient, cubicChar, he]
  have hm : 7 ∣ (v.1+4*v.2)*(v.1+2*v.2) := by
    rw [show (v.1+4*v.2)*(v.1+2*v.2) = normIndex v + 7*(v.1*v.2+v.2^2) by unfold normIndex; ring]
    exact dvd_add h (dvd_mul_right _ _)
  have h' := ((show Prime (7:ℤ) by norm_num).dvd_or_dvd hm).resolve_left
    (fun ha => ne (Int.emod_eq_zero_of_dvd ha))
  exact ⟨((-2*v.1+3*v.2)/7,(-3*v.1+v.2)/7), by ext <;> simp only [U] <;> omega⟩

def K : ℂ := 2*Real.pi*Complex.I
def term (z : ℂ) (v : E) := C v * Complex.exp (K * (normIndex v : ℂ) * z) /
  (K * (normIndex v : ℂ))

lemma normC (v : E) : ‖C v‖ ≤ |(v.1:ℝ)| + |(v.2:ℝ)| := by
  have ho : ‖omegaCM‖ = 1 := by
    rw [omegaCM, Complex.norm_exp]
    norm_num [Complex.div_re, Complex.mul_re, Complex.mul_im]
  have hc (s : ℤ) : ‖cubicChar 7 4 s‖ ≤ 1 := by
    unfold cubicChar
    dsimp
    split_ifs <;> simp [ho]
  unfold C primaryCoefficient
  split
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hc _)).trans ?_
    refine (norm_add_le _ _).trans ?_
    simp [ho]
  · rw [norm_zero]; positivity

lemma quad (v : E) : (v.1:ℝ)^2 + (v.2:ℝ)^2 ≤ 2*(normIndex v : ℝ) := by
  simp only [normIndex, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
  nlinarith [sq_nonneg ((v.1:ℝ)-v.2)]

lemma majorant (t : ℝ) (ht : 0 < t) :
    Summable fun v : E => (|(v.1:ℝ)| + |(v.2:ℝ)|) *
      Real.exp (-Real.pi*t*((v.1:ℝ)^2+(v.2:ℝ)^2)) := by
  let f (n : ℤ) := Real.exp (-Real.pi * (t*(n:ℝ)^2))
  let g (n : ℤ) := |(n:ℝ)| * f n
  have hf : Summable f := by
    simpa [f] using summable_pow_mul_jacobiTheta₂_term_bound 0 ht 0
  have hg : Summable g := by
    simpa [g,f] using summable_pow_mul_jacobiTheta₂_term_bound 0 ht 1
  have pf : 0 ≤ f := fun n => (Real.exp_pos _).le
  have pg : 0 ≤ g := fun n => mul_nonneg (abs_nonneg _) (pf n)
  apply ((hg.mul_of_nonneg hf pg pf).add (hf.mul_of_nonneg hg pf pg)).congr
  intro v
  dsimp [g,f]
  rw [show -Real.pi*t*((v.1:ℝ)^2+(v.2:ℝ)^2) =
      -Real.pi*(t*(v.1:ℝ)^2) + -Real.pi*(t*(v.2:ℝ)^2) by ring, Real.exp_add]
  ring

lemma halfPlane (t : ℝ) : IsPreconnected {z : ℂ | t < z.im} :=
  (convex_halfSpace_gt (Complex.imCLM.isLinear) t).isPreconnected


lemma Kne : K ≠ 0 := by
  unfold K
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero


structure Weight where
  val : E → ℂ
  bounded : ∀ v : E, ‖val v‖ ≤ |(v.1:ℝ)| + |(v.2:ℝ)|
  vanish : ∀ v, normIndex v = 0 → val v = 0

namespace Weight
variable (u : Weight)
def term (z : ℂ) (v : E) := u.val v * Complex.exp (K * (normIndex v : ℂ) * z) /
  (K * (normIndex v : ℂ))


def prim (z : ℂ) := ∑' v, u.term z v
lemma term_sum {z : ℂ} (hz : 0 < z.im) : Summable (u.term z) := by
  apply (majorant _ hz).of_norm_bounded
  intro v
  by_cases h : normIndex v = 0
  · simp [term,h]; positivity
  have hn : 1 ≤ |(normIndex v : ℝ)| := by exact_mod_cast (show 1 ≤ |normIndex v| by have := abs_pos.mpr h; omega)
  have hk : 1 ≤ ‖K*(normIndex v : ℂ)‖ := by
    rw [norm_mul]
    apply one_le_mul_of_one_le_of_one_le
    · simp [K,abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
    · simpa using hn
  rw [term, norm_div, norm_mul, Complex.norm_exp]
  refine (div_le_self (by positivity) hk).trans (mul_le_mul (u.bounded v) ?_ (by positivity) (by positivity))
  apply Real.exp_le_exp.mpr
  simp [K, Complex.mul_re, Complex.mul_im]
  nlinarith [mul_le_mul_of_nonneg_left (quad v) (mul_pos Real.pi_pos hz).le]

def coeffTerm (z : ℂ) (v : E) := u.val v * Complex.exp (K * (normIndex v : ℂ) * z)
def theta (z : ℂ) := ∑' v : E, u.coeffTerm z v

lemma dterm (v : E) (z : ℂ) :
    HasDerivAt (fun w => u.term w v) (u.coeffTerm z v) z := by
  by_cases hn : normIndex v = 0
  · have hc := u.vanish v hn
    simp only [term,coeffTerm,hc,zero_mul,zero_div]
    exact hasDerivAt_const _ _
  have hne : K * (normIndex v:ℂ) ≠ 0 := mul_ne_zero Kne (by exact_mod_cast hn)
  convert! ((((hasDerivAt_id' z).const_mul (K * (normIndex v:ℂ))).cexp.const_mul
    (u.val v)).div_const (K * (normIndex v:ℂ))) using 1
  simp only [coeffTerm,mul_one]
  apply (eq_div_iff hne).mpr
  ring

lemma boundCoeff (v : E) (z : ℂ) (t : ℝ) (ht : 0 < t) (hz : t ≤ z.im) :
    ‖u.coeffTerm z v‖ ≤ (|(v.1:ℝ)| + |(v.2:ℝ)|) *
      Real.exp (-Real.pi*t*((v.1:ℝ)^2+(v.2:ℝ)^2)) := by
  rw [coeffTerm,norm_mul,Complex.norm_exp]
  refine mul_le_mul (u.bounded v) ?_ (by positivity) (by positivity)
  apply Real.exp_le_exp.mpr
  simp [K, Complex.mul_re, Complex.mul_im]
  have hq : 0 ≤ (normIndex v:ℝ) := by nlinarith [quad v,sq_nonneg (v.1:ℝ),sq_nonneg (v.2:ℝ)]
  nlinarith [mul_le_mul_of_nonneg_left (quad v) (mul_pos Real.pi_pos ht).le,
    mul_le_mul_of_nonneg_left hz (mul_nonneg Real.pi_pos.le hq)]

lemma prim_deriv (z : ℂ) (hz : 0 < z.im) : HasDerivAt (u.prim) (u.theta z) z := by
  have ht := half_pos hz
  have hm := half_lt_self hz
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun v z => u.term z v) (g' := fun v z => u.coeffTerm z v)
    (majorant _ ht) (isOpen_lt continuous_const Complex.continuous_im)
    (halfPlane _) (fun v w _ => u.dterm v w)
    (fun v w hw => u.boundCoeff v w _ ht (le_of_lt hw)) hm (u.term_sum hz) hm


lemma decay {z : ℝ → ℂ} (hz : Tendsto (fun t => (z t).im) atTop atTop) :
    Tendsto (fun t => u.prim (z t)) atTop (𝓝 0) := by
  have hs := majorant 1 one_pos
  suffices Tendsto (fun t => ∑' v, u.term (z t) v) atTop (𝓝 (∑' _ : E, (0:ℂ))) by
    rw [tsum_zero] at this
    exact this
  refine tendsto_tsum_of_dominated_convergence hs (fun v => ?_) ?_
  · by_cases h : normIndex v = 0
    · simp [term,h]
    have hp : 0 < (normIndex v:ℝ) := by
      have hn : (normIndex v:ℝ) ≠ 0 := by exact_mod_cast h
      exact lt_of_le_of_ne (by nlinarith [quad v,sq_nonneg (v.1:ℝ),sq_nonneg (v.2:ℝ)]) (Ne.symm hn)
    have he : Tendsto (fun t => Complex.exp (K * (normIndex v:ℂ) * z t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [Complex.norm_exp]
      apply Real.tendsto_exp_atBot.comp
      convert! hz.const_mul_atTop_of_neg (show -2*Real.pi*(normIndex v:ℝ) < 0 by
        have := Real.pi_pos; exact mul_neg_of_neg_of_pos (by linarith) hp) using 1
      funext t
      simp [K,Complex.mul_re,Complex.mul_im]
      <;> ring
    simpa [term] using (he.const_mul (u.val v)).div_const (K * (normIndex v:ℂ))
  · filter_upwards [hz.eventually (eventually_gt_atTop 1)] with t ht v
    by_cases h : normIndex v = 0
    · simp [term,h]; positivity
    have hn : 1 ≤ |(normIndex v : ℝ)| := by
      exact_mod_cast (show 1 ≤ |normIndex v| by have := abs_pos.mpr h; omega)
    have hk : 1 ≤ ‖K*(normIndex v : ℂ)‖ := by
      rw [norm_mul]
      apply one_le_mul_of_one_le_of_one_le
      · simp [K,abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three]
      · simpa using hn
    change ‖u.coeffTerm (z t) v / _‖ ≤ _
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hk).trans (u.boundCoeff v _ _ one_pos ht.le)

end Weight
def primaryWeight : Weight := ⟨C,normC,fun v h => out3 v (by simp [h])⟩

lemma term_sum {z : ℂ} (hz : 0 < z.im) : Summable (term z) := primaryWeight.term_sum hz
lemma orth (p : ℕ) (hp : 0 < p) (n : ℤ) :
    (∑ j ∈ Finset.range p, Complex.exp (K * n / p) ^ j) =
      if (p : ℤ) ∣ n then (p : ℂ) else 0 := by
  have h : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  by_cases hd : (p : ℤ) ∣ n
  · rw [if_pos hd]
    obtain ⟨m,rfl⟩ := hd
    have he : Complex.exp (K * ((↑p*m : ℤ) : ℂ) / p) = 1 := by
      apply Complex.exp_eq_one_iff.mpr
      refine ⟨m, ?_⟩
      push_cast
      unfold K
      field_simp
    rw [he]; simp
  · have he : Complex.exp (K * n / p) ≠ 1 := by
      rw [ne_eq,Complex.exp_eq_one_iff]
      rintro ⟨k,hk⟩
      apply hd
      refine ⟨k,Int.cast_injective (α := ℂ) ?_⟩
      push_cast
      apply mul_left_cancel₀ Kne
      rw [div_eq_iff h] at hk
      rw [hk]; unfold K; ring
    rw [if_neg hd,geom_sum_eq he, ← Complex.exp_nat_mul,
      show (p:ℂ)*(K*n/p) = (n:ℂ)*(2*Real.pi*Complex.I) by unfold K; field_simp,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

def trace (p : ℕ) (z : ℂ) (v : E) :=
  if (p:ℤ) ∣ normIndex v then (p:ℂ) * term (z / p) v else 0

lemma tr_eq (p : ℕ) (hp : 0 < p) (z : ℂ) (hz : 0 < z.im) :
    (∑ j ∈ Finset.range p, primitive 7 4 ((z+j)/p)) = ∑' v, trace p z v := by
  change (∑ j ∈ Finset.range p, ∑' v, term ((z+j)/p) v) = _
  have hs (j : ℕ) (_ : j ∈ Finset.range p) : Summable (term ((z+j)/p)) := by
    apply term_sum
    rw [← Complex.ofReal_natCast p, Complex.div_ofReal_im]
    simpa using (div_pos hz (show 0 < (p:ℝ) by positivity))
  rw [← Summable.tsum_finsetSum hs]
  apply tsum_congr
  intro v
  calc
    _ = ∑ j ∈ Finset.range p, Complex.exp (K * (normIndex v:ℂ) / p) ^ j * term (z/p) v := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Complex.exp_nat_mul, term,term,
        show K * (normIndex v:ℂ) * ((z+j)/p) =
          j*(K*(normIndex v:ℂ)/p)+K*(normIndex v:ℂ)*(z/p) by ring,
        Complex.exp_add]
      ring
    _ = _ := by rw [← Finset.sum_mul, orth p hp]; unfold trace; split <;> simp

lemma tr_support (p : ℕ) (z : ℂ) {v : E} (h : v ∈ Function.support (trace p z)) :
    (p : ℤ) ∣ normIndex v ∧ C v ≠ 0 := by
  change trace p z v ≠ 0 at h
  unfold trace term at h
  split at h
  · exact ⟨by assumption,fun e => h (by simp [e])⟩
  · contradiction

lemma t2 (z : ℂ) (hz : 0 < z.im) :
    (∑ j ∈ Finset.range 2, primitive 7 4 ((z+j)/2)) =
      -valueE (chiE 2) * primitive 7 4 (2*z) := by
  have hi : Function.Injective D := by
    intro v w he
    simp only [D,Prod.mk.injEq] at he
    ext <;> omega
  have hs : Function.support (trace 2 z) ⊆ Set.range D :=
    fun v h => inD v (tr_support 2 z h).1
  have eq := tr_eq 2 (by decide) z hz
  norm_num only [Nat.cast_ofNat] at eq
  rw [eq, ← hi.tsum_eq hs]
  change _ = _ * ∑' v, term (2*z) v
  rw [← tsum_mul_left]
  apply tsum_congr
  intro v
  have hn : normIndex (D v) = 4 * normIndex v := by unfold D normIndex; dsimp; ring
  unfold trace
  rw [if_pos (by rw [hn]; norm_num; omega),term,term,CD,hn]
  push_cast
  rw [show K * (4*(normIndex v:ℂ)) * (z/2) = K * (normIndex v:ℂ) * (2*z) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma u3 (z : ℂ) (hz : 0 < z.im) :
    (∑ j ∈ Finset.range 3, primitive 7 4 ((z+j)/3)) = 0 := by
  have eq := tr_eq 3 (by decide) z hz
  norm_num only [Nat.cast_ofNat] at eq
  rw [eq]
  suffices trace 3 z = fun _ => 0 by simp [this]
  funext v
  by_contra h
  obtain ⟨hd,hc⟩ := tr_support 3 z (v := v) h
  exact hc (out3 v hd)

lemma u7 (z : ℂ) (hz : 0 < z.im) :
    (∑ j ∈ Finset.range 7, primitive 7 4 ((z+j)/7)) =
      valueE (1,3) * primitive 7 4 z := by
  have hi : Function.Injective U := by
    intro v w he
    simp only [U,Prod.mk.injEq] at he
    ext <;> omega
  have hs : Function.support (trace 7 z) ⊆ Set.range U :=
    fun v h => inU v (tr_support 7 z h).1 (tr_support 7 z h).2
  have eq := tr_eq 7 (by decide) z hz
  norm_num only [Nat.cast_ofNat] at eq
  rw [eq, ← hi.tsum_eq hs]
  change _ = _ * ∑' v, term z v
  rw [← tsum_mul_left]
  apply tsum_congr
  intro v
  have hn : normIndex (U v) = 7 * normIndex v := by unfold U normIndex; dsimp; ring
  unfold trace
  rw [if_pos (by rw [hn]; norm_num),term,term,CU,hn]
  push_cast
  rw [show K * (7*(normIndex v:ℂ)) * (z/7) = K * (normIndex v:ℂ) * z by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

variable {P : ℚ → ℂ}

lemma translation (r : ℚ) (m : ℤ) (y : ℝ) :
    radial 7 4 (r + m) y = radial 7 4 r y := by
  unfold radial primitive
  apply tsum_congr
  intro v
  push_cast
  rw [show 2*(Real.pi:ℂ)*Complex.I*(normIndex v:ℂ)*(r+m+Complex.I*y) =
      2*(Real.pi:ℂ)*Complex.I*(normIndex v:ℂ)*(r+Complex.I*y) +
      ((normIndex v*m : ℤ):ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma periodicP (h : boundary P) (r : ℚ) (m : ℤ) : P (r+m) = P r := by
  have he : radial 7 4 (r+m) = radial 7 4 r := funext (translation r m)
  exact tendsto_nhds_unique (h _) (by rw [he]; exact h r)

def av (P : ℚ → ℂ) (p : ℕ) (r : ℚ) : ℂ := ∑ j ∈ Finset.range p, P ((r+j)/p)

lemma traceLimit (h : boundary P) (p : ℕ) (hp : 0 < p) (r : ℚ) :
    Tendsto (fun y : ℝ => ∑ j ∈ Finset.range p,
      primitive 7 4 (((r:ℂ)+Complex.I*y+j)/p)) (𝓝[>] 0) (𝓝 (av P p r)) := by
  apply tendsto_finsetSum
  intro j _
  have ht : Tendsto (fun y : ℝ => y/p) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)).div_const (p:ℝ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact div_pos (show 0 < y from hy) (by positivity)
  convert (h ((r+j)/p)).comp ht using 1
  funext y
  simp only [Function.comp_apply, radial, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
    Complex.ofReal_div, Complex.ofReal_natCast]
  congr 1
  ring

lemma at2 (h : boundary P) (r : ℚ) : av P 2 r = -valueE (chiE 2) * P (2*r) := by
  have ht : Tendsto (fun y : ℝ => 2*y) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)).const_mul 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_pos (by norm_num) (show 0 < y from hy)
  refine tendsto_nhds_unique (traceLimit h 2 (by decide) r)
    ((((h _).comp ht).const_mul _).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  simp only [Function.comp_apply,radial]
  push_cast
  rw [t2 _ (by simpa using hy),show 2*(r+Complex.I*(y:ℂ)) = 2*r+Complex.I*(2*y) by ring]

lemma at3 (h : boundary P) (r : ℚ) : av P 3 r = 0 := by
  refine tendsto_nhds_unique (traceLimit h 3 (by decide) r) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  push_cast
  rw [u3 _ (by simpa using hy)]

lemma at7 (h : boundary P) (r : ℚ) : av P 7 r = valueE (1,3) * P r := by
  refine tendsto_nhds_unique (traceLimit h 7 (by decide) r) (((h r).const_mul _).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  push_cast
  rw [u7 _ (by simpa using hy)]; rfl

abbrev Tab := Array E
abbrev Ix := Fin 288
def basis (i : Ix) : Tab := Array.ofFn fun j : Ix => if j=i then (1,0) else zeroE
def L (X : Ix → ℂ) (f : Tab → E) := ∑ i : Ix, valueE (f (basis i)) * X i
def S (X : Ix → ℂ) (c d : ℤ) := L X fun t => symbol t c d
def F (P : ℚ → ℂ) (a c : ℤ) := if c = 0 then (0:ℂ) else P ((a:ℚ)/c)
def Edges (P : ℚ → ℂ) (X : Ix → ℂ) : Prop :=
  ∀ a b c d : ℤ, a*d-b*c=1 → S X c d = F P a c - F P b d

variable {X : Ix → ℂ}

lemma scale (P : ℚ → ℂ) (a c m : ℤ) (h : m ≠ 0) : F P (m*a) (m*c) = F P a c := by
  simp only [F, mul_eq_zero, h,false_or, Int.cast_mul]
  rw [mul_div_mul_left _ _ (by exact_mod_cast h : (m:ℚ) ≠ 0)]

lemma flip (P : ℚ → ℂ) (a c : ℤ) : F P (-a) (-c) = F P a c := by simp [F]

lemma Ladd (X : Ix → ℂ) (f g : Tab → E) :
    L X (fun t => addE (f t) (g t)) = L X f + L X g := by
  simp only [L,vadd,add_mul,Finset.sum_add_distrib]

lemma Lzero (X : Ix → ℂ) : L X (fun _ => zeroE) = 0 := by simp [L,vz]

lemma Lsub (X : Ix → ℂ) (f g : Tab → E) :
    L X (fun t => subE (f t) (g t)) = L X f - L X g := by
  have hn (a : E) : valueE (negE a) = -valueE a := by simp [negE,valueE]; ring
  simp only [L,subE,vadd,hn,add_mul,neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    sub_eq_add_neg]

lemma Lmul (X : Ix → ℂ) (a : E) (f : Tab → E) :
    L X (fun t => mulE a (f t)) = valueE a * L X f := by
  simp only [L,vmul,mul_assoc,Finset.mul_sum]

lemma Lsum (X : Ix → ℂ) (f : ℕ → Tab → E) (l : List ℕ) :
    L X (fun t => (l.map fun j => f j t).foldr addE zeroE) =
      (l.map fun j => L X (f j)).sum := by
  induction l with
  | nil => simp [Lzero]
  | cons a l ih => simp only [List.map_cons,List.foldr_cons,Ladd,List.sum_cons,ih]

lemma manin (h : Edges P X) (a b c d : ℤ) (det : a*d-b*c=1) :
    S X c d + S X d (-c) = 0 ∧
    S X c d + S X d (-c-d) + S X (-c-d) c = 0 := by
  rw [h a b c d det,h b (-a) d (-c) (by linarith),
      h b (-a-b) d (-c-d) (by linarith),
      h (-a-b) a (-c-d) c (by linarith),flip]
  constructor <;> ring

lemma fuel_step (a d : ℤ) (hd : 0 < d) (hr : a%d ≠ 0) :
    Nat.log 2 (d%(a%d)).toNat < Nat.log 2 d.toNat := by
  have h1 := Int.emod_nonneg a hd.ne'
  have h2 := Int.emod_lt_of_pos a hd
  have h3 := Int.emod_nonneg d hr
  have h4 := Int.emod_lt_of_pos d (show 0 < a%d by omega)
  have ha : 1 ≤ d/(a%d) := (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  have hb := mul_le_mul_of_nonneg_left ha h1
  have hc := Int.emod_add_mul_ediv d (a%d)
  by_cases hm : d%(a%d) = 0
  · rw [hm]
    have h := Nat.log_mono_right (b := 2) (show 2 ≤ d.toNat by omega)
    exact lt_of_lt_of_le (by decide) h
  · have h := Nat.log_mono_right (b := 2) (show (d%(a%d)).toNat*2 ≤ d.toNat by omega)
    rw [Nat.log_mul_base (by decide) (by omega)] at h
    omega

lemma telescope (h : Edges P X) (fuel : ℕ) (a d u v p q s : ℤ) (hd : 0 < d)
    (hf : Nat.log 2 d.toNat + Nat.log 2 (a%d).toNat + 1 ≤ fuel)
    (det : s*(u*q-v*p) = 1) :
    L X (fun t => windAux t fuel a d p q s) =
      F P (a*v+d*u) (a*q+d*p) - F P v q := by
  induction fuel generalizing a d u v p q s with
  | zero => omega
  | succ n ih =>
    have hs : s ≠ 0 := by intro e; simp [e] at det
    let w := a/d*v+u
    let r := a/d*q+p
    have hw : w*(s*q)-s*v*r=1 := by unfold w r; linear_combination det
    simp only [windAux,if_neg hd.ne',Ladd]
    change S X r (s*q) + L X (fun t => windAux t n d (a%d) q r (-s)) = _
    rw [h w (s*v) r (s*q) hw,scale _ _ _ _ hs]
    have aux (x y : ℤ) : a*x+d*y = (a%d)*x + d*(a/d*x+y) := by
      linear_combination -x*(Int.emod_add_mul_ediv a d)
    rw [aux v u,aux q p]
    by_cases hz : a%d = 0
    · have h0 (t : Tab) : windAux t n d (a%d) q r (-s) = zeroE := by
        cases n <;> simp [windAux,hz]
      simp only [h0,Lzero]
      simp only [hz,zero_mul,zero_add,scale _ _ _ _ hd.ne',add_zero]
      rfl
    · have h' := fuel_step a d hd hz
      rw [ih d (a%d) v w q r (-s) (lt_of_le_of_ne (Int.emod_nonneg a hd.ne') (Ne.symm hz))
        (by omega) (by unfold w r; linear_combination det)]
      unfold w r
      ring

lemma winding (h : Edges P X) (r : ℚ) : P r = L X (fun t => wind t r) := by
  have hd : 0 < (r.den:ℤ) := by exact_mod_cast r.den_pos
  have hf := Nat.log_mono_right (b := 2)
    (show (r.num%(r.den:ℤ)).toNat ≤ r.den by have := Int.emod_lt_of_pos r.num hd; omega)
  unfold wind
  rw [Nat.log2_eq_log_two,telescope h _ _ _ 0 1 _ _ _ hd (by simp only [Int.toNat_natCast]; omega)
    (by decide)]
  simp [F,r.den_ne_zero,Rat.num_div_den]

lemma Lend (h : Edges P X) (a c : ℤ) :
    L X (fun t => endpoint t a c) = F P a c := by
  by_cases e : c = 0
  · simp [endpoint,e,F,Lzero]
  · simp only [endpoint,F,if_neg e,← winding h]

def shifted (P : ℚ → ℂ) (p : ℕ) (a c : ℤ) :=
  ∑ j ∈ Finset.range p, F P (a+j*c) (p*c)

lemma shifted_fin (P : ℚ → ℂ) (p : ℕ) (hp : 0 < p) (a c : ℤ) (hc : c ≠ 0) :
    shifted P p a c = av P p ((a:ℚ)/c) := by
  unfold shifted av
  apply Finset.sum_congr rfl
  intro j _
  rw [F,if_neg (mul_ne_zero (by omega) hc)]
  congr 1
  push_cast
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  field_simp

lemma sh2 (h : boundary P) (a c : ℤ) :
    shifted P 2 a c = -valueE (chiE 2) * F P (2*a) c := by
  by_cases hc : c = 0
  · simp [shifted,F,hc]
  rw [shifted_fin _ _ (by decide) _ _ hc,at2 h,F,if_neg hc]
  push_cast
  rw [mul_div_assoc]

lemma sh3 (h : boundary P) (a c : ℤ) : shifted P 3 a c = 0 := by
  by_cases hc : c = 0
  · simp [shifted,F,hc]
  rw [shifted_fin _ _ (by decide) _ _ hc,at3 h]

lemma sh7 (h : boundary P) (a c : ℤ) :
    shifted P 7 a c = valueE (1,3) * F P a c := by
  by_cases hc : c = 0
  · simp [shifted,F,hc]
  rw [shifted_fin _ _ (by decide) _ _ hc,at7 h,F,if_neg hc]

lemma Lfinite (h : Edges P X) (p : ℕ) (a b c d : ℤ) :
    L X (fun t => ((List.range p).map fun j =>
      subE (endpoint t (a+j*c) (p*c)) (endpoint t (b+j*d) (p*d))).foldr addE zeroE) =
      shifted P p a c - shifted P p b d := by
  have hm : (List.range p >>= fun j : ℕ => pure (j:ℤ)) =
      (List.range p).map (fun j : ℕ => (j:ℤ)) := bind_pure_comp (fun j : ℕ => (j:ℤ)) (List.range p)
  simp only [hm,List.map_map,Function.comp_def]
  rw [Lsum X (fun j t => subE (endpoint t (a+j*c) (p*c)) (endpoint t (b+j*d) (p*d))),
      ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [Lsub,Lend h,shifted,Finset.sum_sub_distrib]

lemma assemble (P : ℚ → ℂ) (X : Ix → ℂ) (hb : boundary P)
    (hi : invariant P) (he : Edges P X) : OMA.R_mo_495980_R2.H2 := by
  refine ⟨P,X,hb,hi,winding he,?_⟩
  intro a b c d det
  obtain ⟨h1,h2⟩ := manin he a b c d det
  refine ⟨h1,h2,fun _ => ?_,fun _ => ⟨?_,?_⟩⟩
  · change L X (fun t => heckeSum t 2 (a,b,c,d)) = 0
    simp only [heckeSum,if_true,Ladd,Lfinite he,Lmul,Lsub,Lend he,sh2 hb]
    push_cast
    ring
  · change L X (fun t => heckeSum t 3 (a,b,c,d)) = 0
    simp only [heckeSum,if_neg (by decide : (3:ℕ) ≠ 2),Lfinite he,sh3 hb,sub_self]
  · change L X (fun t => heckeSum t 7 (a,b,c,d)) = valueE (1,3) * S X c d
    simp only [heckeSum,if_neg (by decide : (7:ℕ) ≠ 2),Lfinite he,sh7 hb,he a b c d det,mul_sub]

def InvTable (q p : ℤ) (t : Array ℤ) : Prop :=
  ∀ z : Fin q.toNat, (z.val:ℤ)%p ≠ 0 → (z.val:ℤ)*t[z.val]! % q = 1

lemma table27 : InvTable 27 3 inverse27 := by unfold InvTable; decide +kernel
lemma table7 : InvTable 7 7 inverse7 := by unfold InvTable; decide +kernel

lemma transChart {q p : ℤ} (hq : 1 < q) (hd : p ∣ q) {t : Array ℤ} (ht : InvTable q p t)
    (a b : ℤ) (hb : b%p ≠ 0) :
    a ≡ ((a*t[(b%q).toNat]!)%q)*b [ZMOD q] := by
  have hu := Int.emod_nonneg b (show q ≠ 0 by omega)
  have hv := Int.emod_lt_of_pos b (show 0 < q by omega)
  have e : (b%q)*t[(b%q).toNat]! % q = 1 := by
    let z : Fin q.toNat := ⟨(b%q).toNat,by omega⟩
    have ez : (z.val:ℤ) = b%q := Int.toNat_of_nonneg hu
    simpa only [ez] using ht z (by rw [ez,Int.emod_emod_of_dvd _ hd]; exact hb)
  have hm : b*t[(b%q).toNat]! ≡ 1 [ZMOD q] := by
    apply ((Int.mod_modEq b q).symm.mul_right _).trans
    show _ % q = 1%q
    rw [e,Int.emod_eq_of_lt (by decide) hq]
  apply Int.ModEq.trans _ ((Int.mod_modEq _ q).symm.mul_right b)
  rw [show a*t[(b%q).toNat]!*b = a*(b*t[(b%q).toNat]!) by ring]
  simpa using hm.symm.mul_left a

def Chart (q p : ℤ) (i : ℕ) (c d : ℤ) : Prop :=
  ((i:ℤ) < q ∧ c ≡ i*d [ZMOD q]) ∨
  (q ≤ (i:ℤ) ∧ d ≡ ((i:ℤ)-q)*p*c [ZMOD q])

lemma chart {q p : ℤ} (hq : 1 < q) (hp : 0 < p) (hd : p ∣ q) {t : Array ℤ}
    (ht : InvTable q p t) (a b c d : ℤ) (det : a*d-b*c=1) (hp' : 1 < p) :
    Chart q p (localIndex q p t c d) c d := by
  unfold localIndex
  split
  · rename_i h
    have hq' : 0 < q := by omega
    left
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')]
    exact ⟨Int.emod_lt_of_pos _ hq',transChart hq hd ht _ _ h⟩
  · rename_i h
    push Not at h
    have hpd : p ∣ d := Int.dvd_of_emod_eq_zero h
    have hpc : c%p ≠ 0 := by
      intro he
      have hm := dvd_sub (dvd_mul_of_dvd_right hpd a)
        (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero he) b)
      rw [det] at hm
      exact (not_le_of_gt hp') (Int.le_of_dvd (by decide) hm)
    right
    let x := d*t[(c%q).toNat]! % q
    have hx : 0 ≤ x := Int.emod_nonneg _ (by omega)
    have hy : p ∣ x := (Int.mod_modEq _ q |>.of_dvd hd).dvd_iff.mpr (dvd_mul_of_dvd_left hpd _)
    have hh : 0 ≤ x/p := Int.ediv_nonneg hx hp.le
    change q ≤ (((q + x/p).toNat):ℤ) ∧ _
    rw [Int.toNat_of_nonneg (show 0 ≤ q+x/p by omega),add_sub_cancel_left,Int.ediv_mul_cancel hy]
    exact ⟨by omega,transChart hq hd ht _ _ hpc⟩

lemma cross {q p c d e f : ℤ} {i : ℕ}
    (h : Chart q p i c d) (k : Chart q p i e f) : c*f ≡ d*e [ZMOD q] := by
  rcases h with ⟨hl,ha⟩ | ⟨hl,ha⟩ <;> rcases k with ⟨hr,hb⟩ | ⟨hr,hb⟩
  · apply (ha.mul_right f).trans
    rw [show (i:ℤ)*d*f=d*(i*f) by ring]
    exact hb.symm.mul_left d
  · omega
  · omega
  · apply (hb.mul_left c).trans
    rw [show c*(((i:ℤ)-q)*p*e)=((i:ℤ)-q)*p*c*e by ring]
    exact ha.symm.mul_right e

def idx (c d : ℤ) := 8*localIndex 27 3 inverse27 c d + localIndex 7 7 inverse7 c d

lemma small7 (c d : ℤ) : localIndex 7 7 inverse7 c d < 8 := by
  unfold localIndex
  split <;> omega

lemma small (c d : ℤ) : idx c d < 288 := by
  have h := small7 c d
  unfold idx
  unfold localIndex at *
  split_ifs at * <;> omega

lemma same {a b c d A B C D : ℤ} (h : a*d-b*c=1) (k : A*D-B*C=1)
    (e : idx c d = idx C D) : 189 ∣ c*D-d*C := by
  unfold idx at e
  have l := small7 c d
  have r := small7 C D
  have f := chart (by decide) (by decide) (by decide) table7 a b c d h (by decide)
  have g := chart (by decide) (by decide) (by decide) table27 a b c d h (by decide)
  rw [show localIndex 7 7 inverse7 c d = localIndex 7 7 inverse7 C D by omega] at f
  rw [show localIndex 27 3 inverse27 c d = localIndex 27 3 inverse27 C D by omega] at g
  have hf := (cross f (chart (by decide) (by decide) (by decide) table7 A B C D k (by decide))).symm.dvd
  have hg := (cross g (chart (by decide) (by decide) (by decide) table27 A B C D k (by decide))).symm.dvd
  omega

def χ (s : ℤ) := valueE (chiE s)
def pick (c d : ℤ) := if d%7=0 then c else d

lemma χ_congr {a b : ℤ} (h : a ≡ b [ZMOD 7]) : χ a = χ b := by
  have h' : a%7=b%7 := h
  simp only [χ,chiE,h']

lemma χ_mul (a b : ℤ) : χ (a*b) = χ a * χ b := by
  have aux : ∀ x y : Fin 7, chiE ((x.val:ℤ)*y.val) =
      mulE (chiE x.val) (chiE y.val) := by decide +kernel
  let x : Fin 7 := ⟨(a%7).toNat, by omega⟩
  let y : Fin 7 := ⟨(b%7).toNat, by omega⟩
  have hx : a ≡ (x.val:ℤ) [ZMOD 7] := by show a%7 = _; dsimp [x]; omega
  have hy : b ≡ (y.val:ℤ) [ZMOD 7] := by show b%7 = _; dsimp [y]; omega
  rw [χ_congr (hx.mul hy),χ_congr hx,χ_congr hy]
  unfold χ
  rw [aux x y,vmul]

lemma χ_one : χ 1 = 1 := by norm_num [χ,chiE,valueE]

lemma χ_ne {a b c d : ℤ} (h : a*d-b*c=1) : χ (pick c d) ≠ 0 := by
  have hm : pick c d%7 ≠ 0 := by
    unfold pick
    split
    · rename_i e
      intro he
      have ht := dvd_sub (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero e) a)
        (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero he) b)
      omega
    · assumption
  generalize pick c d = s at *
  let x : Fin 7 := ⟨(s%7).toNat,by omega⟩
  have hv : s * inverse7[x.val]! ≡ 1 [ZMOD 7] := by
    have hx : s ≡ (x.val:ℤ) [ZMOD 7] := by show s%7 = _; dsimp [x]; omega
    apply (hx.mul_right _).trans
    exact table7 x (by dsimp [x]; omega)
  have he := χ_congr hv
  rw [χ_mul,χ_one] at he
  exact left_ne_zero_of_mul_eq_one he

lemma factor {a b c d e f m : ℤ} (h : a*d-b*c=1)
    (hc : c ≡ m*e [ZMOD 7]) (hd : d ≡ m*f [ZMOD 7]) :
    χ (pick c d) = χ m * χ (pick e f) := by
  have hm : ¬ 7 ∣ m := by
    intro he
    have ht := dvd_sub (dvd_mul_of_dvd_right (hd.dvd_iff.mpr (dvd_mul_of_dvd_left he _)) a)
      (dvd_mul_of_dvd_right (hc.dvd_iff.mpr (dvd_mul_of_dvd_left he _)) b)
    omega
  have hd' : d%7=0 ↔ f%7=0 := by
    rw [← Int.dvd_iff_emod_eq_zero,← Int.dvd_iff_emod_eq_zero,hd.dvd_iff]
    exact ⟨fun hh => ((show Prime (7:ℤ) by norm_num).dvd_or_dvd hh).resolve_left hm,
      fun hh => dvd_mul_of_dvd_right hh _⟩
  rw [← χ_mul]
  unfold pick
  simp only [hd']
  split
  · exact χ_congr hc
  · exact χ_congr hd

lemma eval_symbol (X : Ix → ℂ) (c d : ℤ) :
    S X c d = χ (pick c d) * X ⟨idx c d,small c d⟩ := by
  let j : Ix := ⟨idx c d,small c d⟩
  unfold S L
  rw [Finset.sum_eq_single j]
  · have he : valueE (1,0) = 1 := by simp [valueE]
    change valueE (mulE (chiE (pick c d)) ((basis j)[idx c d]?.getD zeroE)) * X j = _
    simp only [basis, Array.getElem?_ofFn,dif_pos (small c d),j,if_true, Option.getD_some,
      vmul,he,mul_one,χ]
  · intro i _ hi
    unfold j at hi
    change valueE (mulE (chiE (pick c d)) ((basis i)[idx c d]?.getD zeroE)) * X i = 0
    simp only [basis,Array.getElem?_ofFn,dif_pos (small c d),if_neg (Ne.symm hi),
      Option.getD_some,vmul,vz,mul_zero,zero_mul]
  · simp

/-- The two cusp values transform by the same additive period. -/
def Covariant (P : ℚ → ℂ) : Prop :=
  ∀ a b c d : ℤ, a*d-b*c=1 → 189 ∣ c →
  ∀ x y u v : ℤ, (x ≠ 0 ∨ y ≠ 0) → (u ≠ 0 ∨ v ≠ 0) →
    F P (a*x+b*y) (c*x+d*y) - F P (a*u+b*v) (c*u+d*v) =
    χ d * (F P x y - F P u v)

lemma parabolic (hb : boundary P) (h : Covariant P) : invariant P := by
  refine ⟨periodicP hb, ?_⟩
  intro r m hr
  have hd : (r.den:ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have he := h 1 0 (189*m) 1 (by ring) (dvd_mul_right _ _) r.num r.den 0 1
    (.inr hd) (.inr one_ne_zero)
  simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,χ_one] at he
  have de : ((189*m*r.num+(r.den:ℤ):ℤ):ℚ) = (1+189*m*r)*r.den := by
    push_cast
    have hn : (r.num:ℚ) = r*r.den := (div_eq_iff (by exact_mod_cast r.den_ne_zero)).mp r.num_div_den
    rw [hn]; ring
  have dn : 189*m*r.num+(r.den:ℤ) ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at de
    exact (mul_ne_zero hr (by exact_mod_cast r.den_ne_zero)) de.symm
  have eq := sub_left_inj.mp he
  rw [F,if_neg dn,de,F,if_neg hd,Int.cast_natCast,mul_comm (1+189*(m:ℚ)*r),
    ← div_div] at eq
  simpa only [Rat.num_div_den] using eq

def ratio (P : ℚ → ℂ) (a b c d : ℤ) :=
  (F P a c - F P b d) / χ (pick c d)

lemma ratio_eq (h : Covariant P) {a b c d A B C D : ℤ}
    (e : a*d-b*c=1) (f : A*D-B*C=1) (hi : idx c d = idx C D) :
    ratio P a b c d = ratio P A B C D := by
  let l := a*D-b*C
  let m := b*A-a*B
  let n := c*D-d*C
  let t := d*A-c*B
  have hdet : l*t-m*n=1 := by
    unfold l m n t
    linear_combination (A*D-B*C)*e + f
  have hn : 189 ∣ n := same e f hi
  have hA : l*A+m*C=a := by unfold l m; linear_combination a*f
  have hB : l*B+m*D=b := by unfold l m; linear_combination b*f
  have hC : n*A+t*C=c := by unfold n t; linear_combination c*f
  have hD : n*B+t*D=d := by unfold n t; linear_combination d*f
  have him := h l m n t hdet hn A C B D
    (by by_cases z : A = 0; · right; intro y; simp [z,y] at f
        exact Or.inl z)
    (by by_cases z : B = 0; · right; intro y; simp [z,y] at f
        exact Or.inl z)
  rw [hA,hB,hC,hD] at him
  have hn' : n ≡ 0 [ZMOD 7] := Int.modEq_zero_iff_dvd.mpr (dvd_trans (by decide) hn)
  have hc : c ≡ t*C [ZMOD 7] := by
    rw [← hC]
    simpa using (hn'.mul_right A).add_right (t*C)
  have hd : d ≡ t*D [ZMOD 7] := by
    rw [← hD]
    simpa using (hn'.mul_right B).add_right (t*D)
  unfold ratio
  apply (div_eq_div_iff (χ_ne e) (χ_ne f)).mpr
  rw [him,factor e hc hd]
  ring

lemma make_edges (h : Covariant P) : ∃ X, Edges P X := by
  let R (i : Ix) (z : ℂ) := ∃ a b c d : ℤ, a*d-b*c=1 ∧ idx c d=i.val ∧ z=ratio P a b c d
  have aux (i : Ix) : ∃ z, ∀ w, R i w → w=z := by
    by_cases hr : ∃ z, R i z
    · obtain ⟨z,a,b,c,d,e,k,rfl⟩ := hr
      refine ⟨ratio P a b c d,?_⟩
      rintro w ⟨A,B,C,D,f,j,rfl⟩
      exact ratio_eq h f e (j.trans k.symm)
    · exact ⟨0,fun w hw => (hr ⟨w,hw⟩).elim⟩
  choose X hx using aux
  refine ⟨X,?_⟩
  intro a b c d det
  have he := hx ⟨idx c d,small c d⟩ (ratio P a b c d) ⟨a,b,c,d,det,rfl,rfl⟩
  rw [eval_symbol, ← he,ratio,mul_div_cancel₀ _ (χ_ne det)]

lemma from_cusps (P : ℚ → ℂ) (hb : boundary P) (h : Covariant P) :
    OMA.R_mo_495980_R2.H2 := by
  obtain ⟨X,hX⟩ := make_edges h
  exact assemble P X hb (parabolic hb h) hX

def coeffTerm (z : ℂ) (v : E) := C v * Complex.exp (K * (normIndex v : ℂ) * z)
def theta (z : ℂ) := ∑' v : E, coeffTerm z v


lemma prim_deriv (z : ℂ) (hz : 0 < z.im) : HasDerivAt (primitive 7 4) (theta z) z :=
  primaryWeight.prim_deriv z hz
def frac (a b c d : ℤ) (z : ℂ) := (a*z+b)/(c*z+d)

lemma frac_im (a b c d : ℤ) (det : a*d-b*c=1) (z : ℂ) :
    (frac a b c d z).im = z.im / Complex.normSq (c*z+d) := by
  have he : (a:ℝ)*d-b*c=1 := by exact_mod_cast det
  rw [frac,Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.intCast_im,Complex.intCast_re]
  linear_combination z.im*he

lemma denom_ne (c d : ℤ) (h : c ≠ 0 ∨ d ≠ 0) (z : ℂ) (hz : 0 < z.im) :
    c*z+d ≠ 0 := by
  intro e
  have he := congrArg Complex.im e
  simp [Complex.mul_im,hz.ne'] at he
  simp [he] at e
  tauto

lemma frac_pos (a b c d : ℤ) (det : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    0 < (frac a b c d z).im := by
  rw [frac_im a b c d det]
  refine div_pos hz (Complex.normSq_pos.mpr (denom_ne _ _ ?_ _ hz))
  by_contra! h
  simp [h] at det

lemma frac_deriv (a b c d : ℤ) (det : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt (frac a b c d) (1 / (c*z+d)^2) z := by
  have hn : c*z+d ≠ 0 := by
    apply denom_ne _ _ _ _ hz
    by_contra! h
    simp [h] at det
  have he : (a:ℂ)*d-b*c=1 := by exact_mod_cast det
  convert! (((hasDerivAt_id' z).const_mul (a:ℂ)).add_const (b:ℂ)).div
    (((hasDerivAt_id' z).const_mul (c:ℂ)).add_const (d:ℂ)) hn using 1
  congr 1
  linear_combination -he

def Modular : Prop :=
  ∀ a b c d : ℤ, a*d-b*c=1 → 189 ∣ c →
  ∀ z : ℂ, 0 < z.im → theta (frac a b c d z) = χ d * (c*z+d)^2 * theta z

lemma diff_const (f : ℂ → ℂ) (hf : ∀ z : ℂ, 0 < z.im → HasDerivAt f 0 z) :
    ∃ k : ℂ, ∀ z : ℂ, 0 < z.im → f z = k :=
  ⟨f Complex.I,fun z hz =>
    (isOpen_lt continuous_const Complex.continuous_im).is_const_of_deriv_eq_zero
      (halfPlane 0) (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hf w hw).deriv) hz (by simp)⟩

lemma period (h : Modular) (a b c d : ℤ) (det : a*d-b*c=1) (hc : 189 ∣ c) :
    ∃ k : ℂ, ∀ z : ℂ, 0 < z.im →
      primitive 7 4 (frac a b c d z) - χ d * primitive 7 4 z = k := by
  apply diff_const
  intro z hz
  have hn : c*z+d ≠ 0 := by
    apply denom_ne _ _ _ _ hz
    by_contra! he
    simp [he] at det
  convert! ((prim_deriv _ (frac_pos _ _ _ _ det z hz)).comp z
    (frac_deriv _ _ _ _ det z hz)).sub ((prim_deriv z hz).const_mul (χ d)) using 1
  rw [h a b c d det hc z hz]
  field_simp
  <;> ring

def path (a b c d : ℤ) (t : ℝ) := frac a b c d (Complex.I*t)

lemma path_im (a b c d : ℤ) (t : ℝ) :
    (path a b c d t).im = ((a:ℝ)*d-b*c)*t/((d:ℝ)^2+(c*t)^2) := by
  rw [path,frac,Complex.div_im,← sub_div]
  simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  <;> ring

lemma path_pos (a b c d : ℤ) (det : 0 < a*d-b*c) (t : ℝ) (ht : 0 < t) :
    0 < (path a b c d t).im := by
  rw [path_im]
  apply div_pos (mul_pos (by exact_mod_cast det) ht)
  by_cases h : d = 0
  · have hc : c ≠ 0 := by intro e; simp [h,e] at det
    positivity
  · positivity

lemma path_comp (a b c d x y u v : ℤ) (det : 0 < x*v-u*y) (t : ℝ) (ht : 0 < t) :
    frac a b c d (path x u y v t) =
      path (a*x+b*y) (a*u+b*v) (c*x+d*y) (c*u+d*v) t := by
  have hn : y*(Complex.I*t)+v ≠ 0 := by
    apply denom_ne _ _ _ _ (by simpa using ht)
    by_contra! he
    simp [he] at det
  unfold path frac
  push_cast
  rw [← div_div_div_cancel_right₀ hn ((a*x+b*y)*(Complex.I*t)+(a*u+b*v))
      ((c*x+d*y)*(Complex.I*t)+(c*u+d*v))]
  congr 1 <;> rw [← mul_div_assoc,div_add' _ _ _ hn] <;> congr 1 <;> ring

def CuspLimits (P : ℚ → ℂ) : Prop :=
  ∀ a b c d : ℤ, 0 < a*d-b*c →
    Tendsto (fun t => primitive 7 4 (path a b c d t)) atTop (𝓝 (F P a c))

lemma boundary_of_limits {P : ℚ → ℂ} (h : CuspLimits P) : boundary P := by
  intro r
  have hd : 0 < (r.den:ℤ) := by exact_mod_cast r.den_pos
  have hl := h r.num (-(r.den:ℤ)) r.den 0 (by simpa using mul_pos hd hd)
  simp [F,r.den_ne_zero,Rat.num_div_den] at hl
  refine (hl.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  simp only [Function.comp_apply,radial,path,frac]
  congr 1
  have hh : (r.num:ℂ) = r*r.den := by
    have e := congrArg (fun q : ℚ => (q:ℂ)) r.num_div_den
    push_cast at e
    exact (div_eq_iff (by exact_mod_cast r.den_ne_zero)).mp e
  push_cast
  rw [hh]
  have hn : (r.den:ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hn' : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hi := Complex.I_ne_zero
  field_simp
  <;> linear_combination -((y:ℂ)*r.den)*Complex.I_sq

lemma covariant_of_limits {P : ℚ → ℂ} (h : Modular) (hl : CuspLimits P) :
    Covariant P := by
  intro a b c d det hc x y u v hxy huv
  obtain ⟨k,hk⟩ := period h a b c d det hc
  have e (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
      F P (a*x+b*y) (c*x+d*y) - χ d * F P x y = k := by
    have hp : 0 < x*x-(-y)*y := by
      rcases hxy with e | e <;> nlinarith [sq_pos_of_ne_zero e,sq_nonneg x,sq_nonneg y]
    have hh : 0 < (a*x+b*y)*(c*(-y)+d*x)-(a*(-y)+b*x)*(c*x+d*y) := by
      rw [show (a*x+b*y)*(c*(-y)+d*x)-(a*(-y)+b*x)*(c*x+d*y) =
        (a*d-b*c)*(x*x-(-y)*y) by ring,det,one_mul]
      exact hp
    refine tendsto_nhds_unique ((hl _ _ _ _ hh).sub ((hl _ _ _ _ hp).const_mul _))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← path_comp _ _ _ _ _ _ _ _ hp t ht, hk _ (path_pos _ _ _ _ hp t ht)]
  linear_combination e x y hxy - e u v huv

lemma decay {z : ℝ → ℂ} (hz : Tendsto (fun t => (z t).im) atTop atTop) :
    Tendsto (fun t => primitive 7 4 (z t)) atTop (𝓝 0) := primaryWeight.decay hz

open Complex (I exp)
def e (w : ℂ) := exp (K * w)

lemma e_add (x y : ℂ) : e (x+y) = e x * e y := by
  rw [e,e,e,mul_add,Complex.exp_add]

lemma e_int (a : ℤ) : e a = 1 := by
  rw [e,mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I a

lemma jac_sum (τ u A B C : ℂ) (ht : 0 < τ.im) :
    HasSum (fun n : ℤ => (A*n+B) * e (τ/2*n^2+u*n+C))
      (e C * (A/K*jacobiTheta₂' u τ + B*jacobiTheta₂ u τ)) := by
  have hh := (((hasSum_jacobiTheta₂'_term u ht).mul_left (A/K)).add
    ((hasSum_jacobiTheta₂_term u ht).mul_left B)).mul_left (e C)
  apply hh.congr_fun
  intro n
  dsimp only [jacobiTheta₂'_term]
  rw [e_add,show e (τ/2*(n:ℂ)^2+u*n) = jacobiTheta₂_term n u τ by
    unfold e K jacobiTheta₂_term; congr 1; ring]
  change _ = e C * (A/K * (K * n * _) + _)
  have h := Kne
  field_simp
  <;> ring

def rt (τ : ℂ) := (-I * τ) ^ (1/2:ℂ)

lemma poisson_line (τ a p w q : ℂ) (ht : 0 < τ.im) :
    (∑' n : ℤ, ((n:ℂ)+a+w) * e (τ/2*(n+a)^2+p*(n+a)+q)) =
    1/rt τ * ∑' k : ℤ, (((k:ℂ)-p)/τ+w) * e (-(k-p)^2/(2*τ)+a*k+q) := by
  let u := τ*a+p
  have hn : τ ≠ 0 := by intro h; simp [h] at ht
  have ht' : 0 < (-1/τ).im := by
    rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
    exact div_pos ht (Complex.normSq_pos.mpr hn)
  have hL := jac_sum τ u 1 (a+w) (τ/2*a^2+p*a+q) ht
  have hR := jac_sum (-1/τ) (u/τ) (1/τ) (w-p/τ) (q-p^2/(2*τ)) ht'
  have he : e (q-p^2/(2*τ)) =
      e (τ/2*a^2+p*a+q) * exp (-Real.pi*I*u^2/τ) := by
    unfold e K u
    rw [← Complex.exp_add]
    congr 1
    field_simp
    <;> ring
  have ha (n : ℤ) : ((n:ℂ)+a+w) * e (τ/2*(n+a)^2+p*(n+a)+q) =
      (1*n+(a+w)) * e (τ/2*n^2+u*n+(τ/2*a^2+p*a+q)) := by
    unfold u
    congr 1
    · ring
    · congr 1; ring
  have hb (k : ℤ) : (((k:ℂ)-p)/τ+w) * e (-(k-p)^2/(2*τ)+a*k+q) =
      (1/τ*k+(w-p/τ)) * e (-1/τ/2*k^2+u/τ*k+(q-p^2/(2*τ))) := by
    unfold u
    congr 1
    · ring
    · congr 1; field_simp; ring
  simp_rw [ha,hb]
  rw [hL.tsum_eq,hR.tsum_eq,jacobiTheta₂'_functional_equation u τ,
    jacobiTheta₂_functional_equation u τ,he]
  change _ = 1 / ((-I * τ) ^ (1/2:ℂ)) * _
  have hk := Kne
  generalize jacobiTheta₂' (u / τ) (-1 / τ) = j
  generalize jacobiTheta₂ (u / τ) (-1 / τ) = k
  unfold u K at *
  field_simp
  <;> ring

def R : ℂ := ↑(Real.sqrt 3)
def J : ℂ := R * I
def W (z : ℂ) := -1/(3*z)

lemma R2 : R^2 = 3 := by
  unfold R
  norm_cast
  exact Real.sq_sqrt (by norm_num)

lemma J2 : J^2 = -3 := by rw [J,mul_pow,R2,Complex.I_sq]; ring
lemma Jne : J ≠ 0 := by intro h; have := J2; norm_num [h] at this
lemma Rne : R ≠ 0 := by intro h; have := R2; norm_num [h] at this

lemma Wpos {z : ℂ} (h : 0 < z.im) : 0 < (W z).im := by
  have hn : z ≠ 0 := by intro e; simp [e] at h
  rw [W,neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos (by simpa [Complex.mul_im] using h)
    (Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) hn))

lemma rt_sq (z : ℂ) : rt (2*z)^2 = -I*(2*z) := by
  rw [rt,one_div,Complex.cpow_ofNat_inv_pow]

lemma rt_relation (z : ℂ) (h : 0 < z.im) : rt (2*W z) = 2 / (R * rt (2*z)) := by
  have hn : z ≠ 0 := by intro e; simp [e] at h
  have hp : 0 < (rt (2*z)).re := by
    rw [rt,one_div,Complex.cpow_inv_two_re]
    have he : 0 < (-I * (2*z)).re := by simp [Complex.mul_re,Complex.mul_im]; linarith
    exact Real.sqrt_pos_of_pos (half_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) he))
  have hs : 0 < (R * rt (2*z)).re := by
    simp [R, Complex.mul_re]
    positivity
  have ht : 0 < (2 / (R * rt (2*z))).re := by
    have hne : R * rt (2*z) ≠ 0 := by intro e; simp [e] at hs
    rw [Complex.div_re]
    simp
    exact div_pos (by positivity) (by simpa using Complex.normSq_pos.mpr hne)
  have he : -I * (2*W z) = (2 / (R * rt (2*z)))^2 := by
    rw [div_pow,mul_pow,R2,rt_sq,W]
    have hi := Complex.I_ne_zero
    field_simp
    <;> ring_nf
    <;> simp [Complex.I_sq]
  rw [rt,one_div,he,Complex.sq_cpow_two_inv ht]

def line (z a b p q : ℂ) (n m : ℤ) :=
  let y := (n:ℂ)+b
  let x := (m:ℂ)+a
  (x-y/2+J/2*y) * e (z*(x^2-x*y+y^2)+p*x+q*y)

def mix (z a b p q : ℂ) (n k : ℤ) :=
  let y := (n:ℂ)+b
  (((k:ℂ)-p)/(2*z)+J/2*y) *
    e (-(k-p)^2/(2*(2*z))+(a-y/2)*k+(3*z/4*y^2+(q+p/2)*y))

lemma line_sum (z a b p q : ℂ) (hz : 0 < z.im) (n : ℤ) :
    (∑' m, line z a b p q n m) = 1/rt (2*z) * ∑' k, mix z a b p q n k := by
  let y := (n:ℂ)+b
  have h : 0 < (2*z).im := by simp [Complex.mul_im]; linarith
  unfold mix
  dsimp only
  rw [← poisson_line (2*z) (a-y/2) p (J/2*y) (3*z/4*y^2+(q+p/2)*y) h]
  apply tsum_congr
  intro m
  dsimp [line,y]
  congr 1
  · ring
  · congr 1; ring

lemma e_real (x : ℝ) : ‖e x‖ = 1 := by
  rw [e,Complex.norm_exp]
  simp [K,Complex.mul_re,Complex.mul_im]

lemma sep_sum (τ u A B C : ℂ) (ht : 0 < τ.im) (s : ℂ) :
    Summable fun n : ℤ => (A*((n:ℂ)+s)+B)*e (τ/2*(n+s)^2+u*(n+s)+C) := by
  apply (jac_sum τ (u+τ*s) A (A*s+B) (τ/2*s^2+u*s+C) ht).summable.congr
  intro n
  congr 1
  · ring
  · congr 1; ring

lemma mix_sum (z a b p q : ℂ) (hz : 0 < z.im) :
    Summable (Function.uncurry (mix z a b p q)) := by
  let f (n : ℤ) := e (3*z/4*(n+b)^2+(q+p/2)*(n+b))
  let g (k : ℤ) := e (-((k:ℂ)-p)^2/(2*(2*z))+(a-b/2)*k)
  have hf (A B : ℂ) : Summable fun n : ℤ => (A*((n:ℂ)+b)+B)*f n := by
    apply (sep_sum (3*z/2) (q+p/2) A B 0 (by simp [Complex.div_im,Complex.mul_im]; positivity) b).congr
    intro n
    dsimp [f]
    congr 2
    ring
  have hg (A B : ℂ) : Summable fun k : ℤ => (A*((k:ℂ)-p)+B)*g k := by
    have hn : z ≠ 0 := by intro he; simp [he] at hz
    have ht : 0 < (-1/(2*z)).im := by
      rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
      exact div_pos (by simp [Complex.mul_im]; linarith)
        (Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) hn))
    apply (sep_sum (-1/(2*z)) (a-b/2) A B ((a-b/2)*p) ht (-p)).congr
    intro k
    dsimp [g]
    congr 1
    · ring
  have h1 : Summable f := by simpa using hf 0 1
  have h2 : Summable g := by simpa using hg 0 1
  have h3 := summable_mul_of_summable_norm h1.norm (hg (1/(2*z)) 0).norm
  have h4 := summable_mul_of_summable_norm (hf (J/2) 0).norm h2.norm
  apply (h3.add h4).norm.of_norm_bounded
  rintro ⟨n,k⟩
  dsimp [Function.uncurry,mix]
  have he : e (-((k:ℂ)-p)^2/(2*(2*z))+(a-(n+b)/2)*k+(3*z/4*(n+b)^2+(q+p/2)*(n+b))) =
      f n * g k * e (↑(-(n:ℝ)*k/2) : ℂ) := by
    unfold f g
    rw [← e_add,← e_add]
    push_cast
    congr 1
    ring
  rw [he, norm_mul, norm_mul, e_real, mul_one, ← norm_mul]
  apply le_of_eq
  congr 1
  ring

def A2 (z a b p q : ℂ) := ∑' n, ∑' m, line z a b p q n m

lemma mix_flip (z a b p q : ℂ) (hz : z ≠ 0) (n k : ℤ) :
    mix z a b p q n k =
      (e (a*p+b*q)/(J*z)) * mix (W z) q (-p) (-b) a k n := by
  have hw : W z ≠ 0 := by unfold W; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hz)
  dsimp only [mix]
  have h1 : ((k:ℂ)-p)/(2*z)+J/2*(n+b) =
      (((n:ℂ)- -b)/(2*W z)+J/2*(k+ -p))/(J*z) := by
    have := Jne
    unfold W
    field_simp
    <;> linear_combination z*(n+b)*J2
  rw [h1]
  have h2 : -((k:ℂ)-p)^2/(2*(2*z))+(a-(n+b)/2)*k+(3*z/4*(n+b)^2+(q+p/2)*(n+b)) =
      a*p+b*q + (-((n:ℂ)- -b)^2/(2*(2*W z))+(q-(k+ -p)/2)*n+
        (3*W z/4*(k+ -p)^2+(a+ -b/2)*(k+ -p))) := by
    unfold W
    field_simp
    <;> ring
  rw [h2,e_add]
  ring

lemma fricke (z a b p q : ℂ) (hz : 0 < z.im) :
    A2 z a b p q = e (a*p+b*q) / (3*z^2) * A2 (W z) q (-p) (-b) a := by
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  unfold A2
  simp_rw [line_sum _ _ _ _ _ hz, line_sum _ _ _ _ _ (Wpos hz)]
  rw [tsum_mul_left,tsum_mul_left,← (mix_sum z a b p q hz).tsum_comm]
  simp_rw [mix_flip _ _ _ _ _ hn, tsum_mul_left]
  rw [rt_relation z hz]
  have hr : rt (2*z) ≠ 0 := by
    intro he
    have h := rt_sq z
    rw [he] at h
    simp [Complex.I_ne_zero,hn] at h
  rw [← mul_assoc,← mul_assoc]
  congr 1
  have hs := rt_sq z
  have hi := Complex.I_ne_zero
  have hR := Rne
  have he : rt (2*z)^2 * J * R = 6*z := by
    rw [hs,J]
    linear_combination -(2*z*Complex.I^2)*R2 - 6*z*Complex.I_sq
  have := Jne
  field_simp
  <;> linear_combination -e (a*p+b*q)*he

def Q (a b : ℂ) := a^2-a*b+b^2

lemma addZ (z a b p q : ℂ) (n : ℤ) :
    A2 (z+n) a b p q =
      e (-n*Q a b) * A2 z a b (p+n*(2*a-b)) (q+n*(2*b-a)) := by
  unfold A2
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  dsimp only [line]
  rw [mul_left_comm,← e_add]
  congr 1
  rw [← one_mul (e _),← e_int (-n*(m^2-m*k+k^2)),← e_add]
  congr 1
  unfold Q
  push_cast
  ring

def B (z a b p q : ℂ) := e (-(a*p+b*q)/2) * A2 z a b p q

lemma B_add (z a b p q : ℂ) (n : ℤ) :
    B (z+n) a b p q =
      B z a b (p+n*(2*a-b)) (q+n*(2*b-a)) := by
  rw [B,B,addZ,← mul_assoc,← e_add]
  unfold Q
  congr 2
  ring

lemma B_W (z a b p q : ℂ) (hz : 0 < z.im) :
    B (W z) a b p q = 3*z^2 * B z q (-p) (-b) a := by
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have hw : W (W z) = z := by unfold W; field_simp
  rw [B,B,fricke _ _ _ _ _ (Wpos hz),hw,← mul_assoc, ← mul_div_assoc,← e_add]
  rw [show -(a*p+b*q)/2+(a*p+b*q) = -(q*(-b)+(-p)*a)/2 by ring]
  unfold W
  field_simp
  <;> ring

def lower (z : ℂ) (n : ℤ) := z/(3*n*z+1)

lemma B_lower (z a b p q : ℂ) (hz : 0 < z.im) (n : ℤ) :
    B (lower z n) a b p q =
      (3*n*z+1)^2 * B z (a+n*(2*p+q)) (b+n*(2*q+p)) p q := by
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have ht : 0 < (W z + ((-n:ℤ):ℂ)).im := by simpa using Wpos hz
  have hu : W z + ((-n:ℤ):ℂ) ≠ 0 := by intro e; rw [e] at ht; simp at ht
  have he : lower z n = W (W z + ((-n:ℤ):ℂ)) := by
    unfold lower W
    push_cast
    have hd : 3*(n:ℂ)*z+1 ≠ 0 := by
      intro e
      apply hu
      unfold W
      push_cast
      field_simp
      <;> linear_combination -e
    have hh : -1/(3*z) + -((n:ℂ)) ≠ 0 := by push_cast at hu; exact hu
    apply (div_eq_div_iff hd (mul_ne_zero (by norm_num) hh)).mpr
    field_simp
    <;> ring
  rw [he,B_W _ _ _ _ _ ht,B_add,B_W _ _ _ _ _ hz]
  push_cast
  rw [show a + -((n:ℂ)) * (2*(-p)-q) = a+n*(2*p+q) by ring,
    show -(-b + -((n:ℂ)) * (2*q- -p)) = b+n*(2*q+p) by ring,neg_neg,← mul_assoc]
  congr 1
  unfold W
  field_simp
  <;> ring

lemma near (x y : ℤ) (hy : y ≠ 0) :
    ∃ m : ℤ, 2*|(x-m*y)| ≤ |y| := by
  have hp : 0 < y.natAbs := by omega
  have hu := Int.bmod_le (x := x) hp
  have hl := Int.le_bmod (x := x) hp
  have hh := Int.bmod_add_bdiv x y.natAbs
  rw [Int.natCast_natAbs] at hu hl hh
  have he : 2*|x.bmod y.natAbs| ≤ |y| := by
    rcases le_total 0 (x.bmod y.natAbs) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h] at hh
    refine ⟨x.bdiv y.natAbs,?_⟩
    rw [show x-x.bdiv y.natAbs*y=x.bmod y.natAbs by linarith]
    exact he
  · rw [abs_of_nonpos h] at hh
    refine ⟨-x.bdiv y.natAbs,?_⟩
    rw [show x- -(x.bdiv y.natAbs)*y=x.bmod y.natAbs by linarith]
    exact he

lemma generate (P : ℤ → ℤ → ℤ → ℤ → Prop)
    (base : ∀ b, P 1 b 0 1)
    (up : ∀ a b k d m, a*d-3*k*b=1 → P a b k d → P (a+m*(3*k)) (b+m*d) k d)
    (lo : ∀ a b k d n, a*d-3*k*b=1 → P a b k d → P a b (k+n*a) (d+3*n*b))
    (a b k d : ℤ) (det : a*d-3*k*b=1) (ha : a%3=1) : P a b k d := by
  induction k using WellFounded.induction (measure (fun k : ℤ => k.natAbs)).wf
    generalizing a b d with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simp at det
      have he : a = 1 ∧ d = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one det with e|e
        · simp [e] at det; exact ⟨e,det⟩
        · omega
      rw [he.1,he.2]
      exact base b
    obtain ⟨m,hm⟩ := near a (3*k) (by omega)
    let x := a-m*(3*k)
    let y := b-m*d
    have hx : x%3 = 1 := by unfold x; rw [← mul_assoc,mul_comm m 3,mul_assoc]; omega
    have hd : x*d-3*k*y=1 := by unfold x y; linear_combination det
    obtain ⟨n,hn⟩ := near k x (by omega)
    have hlt : (k-n*x).natAbs < k.natAbs := by
      change 2*|x| ≤ |3*k| at hm
      rw [abs_mul] at hm
      rw [← Int.natCast_natAbs x] at hm hn
      rw [← Int.natCast_natAbs k] at hm
      rw [← Int.natCast_natAbs (k-n*x)] at hn
      rw [show |(3:ℤ)| = 3 by decide] at hm
      omega
    have det' : x*(d-3*n*y)-3*(k-n*x)*y = 1 := by linear_combination hd
    have h := lo _ _ _ _ n det' (ih (k-n*x) hlt x y _ det' hx)
    rw [sub_add_cancel,sub_add_cancel] at h
    have hh := up _ _ _ _ m hd h
    unfold x y at hh
    simpa only [sub_add_cancel] using hh

def Phi (z x y l r : ℂ) :=
  B z (l*x) (l*y) (r*(2*x-y)) (r*(2*y-x))

lemma phiT (z x y l r : ℂ) (m : ℤ) :
    Phi (z+m) x y l r = Phi z x y l (r+m*l) := by
  unfold Phi
  rw [B_add]
  congr 1 <;> ring

lemma phiU (z x y l r : ℂ) (hz : 0 < z.im) (m : ℤ) :
    Phi (lower z m) x y l r = (3*m*z+1)^2 * Phi z x y (l+3*m*r) r := by
  unfold Phi
  rw [B_lower _ _ _ _ _ hz]
  congr 2 <;> ring

def acts (a b k d : ℤ) : Prop :=
  ∀ z x y l r : ℂ, 0 < z.im →
    Phi (frac a b (3*k) d z) x y l r =
      ((3:ℂ)*k*z+d)^2 * Phi z x y (l*a+r*(3*k)) (l*b+r*d)

lemma acts_base (b : ℤ) : acts 1 b 0 1 := by
  intro z x y l r hz
  simp [frac,phiT,add_comm,mul_comm]

lemma acts_T (a b k d m : ℤ) (det : a*d-3*k*b=1) (h : acts a b k d) :
    acts (a+m*(3*k)) (b+m*d) k d := by
  intro z x y l r hz
  have hn : (3:ℂ)*k*z+d ≠ 0 := by
    have hu := denom_ne (3*k) d (by by_contra! he; rw [he.1,he.2] at det; simp at det) z hz
    push_cast at hu
    exact hu
  have he : frac (a+m*(3*k)) (b+m*d) (3*k) d z = frac a b (3*k) d z + m := by
    unfold frac
    push_cast
    rw [div_add' _ _ _ hn]
    congr 1; ring
  rw [he,phiT,h _ _ _ _ _ hz]
  push_cast
  congr 2 <;> ring

lemma acts_U (a b k d m : ℤ) (det : a*d-3*k*b=1) (h : acts a b k d) :
    acts a b (k+m*a) (d+3*m*b) := by
  intro z x y l r hz
  have hn : (3:ℂ)*k*z+d ≠ 0 := by
    have hu := denom_ne (3*k) d (by by_contra! he; rw [he.1,he.2] at det; simp at det) z hz
    push_cast at hu
    exact hu
  have hp := frac_pos a b (3*k) d (by linarith) z hz
  have he : frac a b (3*(k+m*a)) (d+3*m*b) z = lower (frac a b (3*k) d z) m := by
    unfold frac lower
    push_cast
    rw [← mul_div_assoc,div_add' _ _ _ hn,div_div_div_cancel_right₀ hn]
    congr 1; ring
  rw [he,phiU _ _ _ _ _ hp,h _ _ _ _ _ hz,← mul_assoc,← mul_pow]
  unfold frac
  push_cast
  rw [show (3*m*((a*z+b)/(3*k*z+d))+1)*(3*k*z+d) =
    3*(k+m*a)*z+(d+3*m*b) by rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn]; ring]
  congr 2 <;> ring

lemma acts_all (a b k d : ℤ) (det : a*d-3*k*b=1) (ha : a%3=1) : acts a b k d :=
  generate acts acts_base acts_T acts_U _ _ _ _ det ha

def raw (z : ℂ) (v : E) := valueE v * e ((normIndex v:ℂ)*z)
def cell (r : ℤ) (z : ℂ) (v : E) :=
  if v.1%3=1 ∧ v.2%3=0 ∧ (v.1+4*v.2)%7=r%7 then raw z v else 0
def layer (r : ℤ) (z : ℂ) := ∑' v, cell r z v

def shift (r : ℤ) (v : E) : E := (r-6*v.2+9*v.1, -9*v.2+3*v.1)

lemma shift_inj (r : ℤ) : Function.Injective (shift r) := by
  intro v w h
  simp only [shift,Prod.mk.injEq] at h
  ext <;> omega

lemma shift_mem (r : ℤ) (hr : r%3=1) (z : ℂ) (v : E) :
    cell r z (shift r v) = raw z (shift r v) := by
  unfold cell
  rw [if_pos (by simp only [shift]; omega)]

lemma shift_range (r : ℤ) (hr : r%3=1) (z : ℂ) :
    Function.support (cell r z) ⊆ Set.range (shift r) := by
  intro v hv
  change cell r z v ≠ 0 at hv
  unfold cell at hv
  split at hv
  · refine ⟨((3*(v.1-r)-2*v.2)/21, (v.1-r-3*v.2)/21),?_⟩
    ext <;> simp only [shift] <;> omega
  · contradiction

lemma cell_sum (r : ℤ) (z : ℂ) (hz : 0 < z.im) : Summable (cell r z) := by
  apply (majorant _ hz).of_norm_bounded
  intro v
  unfold cell
  split
  · have ho : ‖omegaCM‖ = 1 := by
      rw [omegaCM, Complex.norm_exp]
      norm_num [Complex.div_re,Complex.mul_re,Complex.mul_im]
    have hv : ‖valueE v‖ ≤ |(v.1:ℝ)| + |(v.2:ℝ)| := by
      refine (norm_add_le _ _).trans ?_
      simp [ho]
    rw [raw,e,norm_mul,Complex.norm_exp,← mul_assoc]
    refine mul_le_mul hv ?_ (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    simp [K,Complex.mul_re,Complex.mul_im]
    nlinarith [mul_le_mul_of_nonneg_left (quad v) (mul_pos Real.pi_pos hz).le]
  · rw [norm_zero]; positivity

def lambdaE : ℂ := -6-9*omegaCM

lemma raw_shift (z : ℂ) (r : ℤ) (v : E) :
    raw z (shift r v) = lambdaE * line (63*z) (r/21) (r/7) 0 0 v.1 v.2 := by
  dsimp only [raw,line]
  rw [← mul_assoc]
  congr 1
  · simp only [valueE,shift,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_neg,lambdaE]
    have he : J=1+2*omegaCM := by rw [om,J,R]; ring
    rw [he]
    linear_combination (9*(v.1+r/7))*om_sq
  · congr 1
    unfold normIndex shift
    dsimp
    push_cast
    ring

lemma layer_eq (r : ℤ) (hr : r%3=1) (z : ℂ) (hz : 0 < z.im) :
    layer r z = lambdaE * A2 (63*z) (r/21) (r/7) 0 0 := by
  have hs := (cell_sum r z hz).comp_injective (shift_inj r)
  unfold layer
  rw [← (shift_inj r).tsum_eq (shift_range r hr z)]
  change (∑' v, (cell r z ∘ shift r) v) = _
  rw [hs.tsum_prod]
  unfold A2
  simp only [Function.comp_apply,shift_mem r hr,raw_shift,tsum_mul_left]

lemma χ_char (s : ℤ) : χ s = cubicChar 7 4 s := by
  rw [χ_congr (Int.mod_modEq s 7).symm,char_res s]
  have hl : 0 ≤ s%7 := by omega
  have hh : s%7 < 7 := by omega
  interval_cases s%7 <;> norm_num [χ,chiE,valueE,cubicChar,zeroE,om_sq] <;> ring

def rep (s : Fin 7) : ℤ := 15*s.val+7

lemma theta_eq (z : ℂ) (hz : 0 < z.im) :
    theta z = ∑ s : Fin 7, χ (rep s) * layer (rep s) z := by
  unfold layer theta
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f := fun s v => χ (rep s) * cell (rep s) z v)
    (fun i _ => (cell_sum (rep i) z hz).mul_left _)]
  apply tsum_congr
  intro v
  let i : Fin 7 := ⟨((v.1+4*v.2)%7).toNat,by omega⟩
  have he : rep i ≡ v.1+4*v.2 [ZMOD 7] := by
    unfold rep Int.ModEq; dsimp [i]; omega
  rw [Finset.sum_eq_single i]
  · rw [χ_congr he,χ_char]
    have hh : (v.1+4*v.2)%7 = rep i%7 := he.symm
    simp only [coeffTerm,C,primaryCoefficient,cell,hh,and_true,raw,e,← mul_assoc]
    split <;> simp [valueE] <;> ring
  · intro j _ hji
    have hh : (v.1+4*v.2)%7 ≠ rep j%7 := by
      intro ha; apply hji; apply Fin.ext; unfold rep at ha; dsimp [i]; omega
    simp [cell,hh]
  · simp

lemma phi_layer (z : ℂ) (a b r : ℤ) :
    Phi z (r/21) (r/7) a (63*b) = A2 z (((a*r:ℤ):ℂ)/21) (((a*r:ℤ):ℂ)/7) 0 0 := by
  let x := (r:ℂ)/21
  let y := (r:ℂ)/7
  let p := (63:ℂ)*b*(2*x-y)
  let q := (63:ℂ)*b*(2*y-x)
  have he : -((a:ℂ)*x*p+a*y*q)/2 = ((-(a*b*r^2):ℤ):ℂ) := by
    unfold p q x y
    push_cast
    ring
  unfold Phi B
  rw [he,e_int,one_mul]
  push_cast
  rw [mul_div_assoc (a:ℂ) r 21,mul_div_assoc (a:ℂ) r 7]
  unfold A2
  apply tsum_congr
  intro n
  apply tsum_congr
  intro m
  dsimp only [line]
  congr 1
  have h : p*(m+a*x)+q*(n+a*y) = ((-3*b*r*m+15*b*r*n+2*a*b*r^2 : ℤ):ℂ) := by
    dsimp [p,q,x,y]
    push_cast
    ring
  change e (_ + p*(m+a*x)+q*(n+a*y)) = _
  rw [add_assoc,h,e_add,e_int]
  simp [x,y,mul_div_assoc]

lemma layer_transform (a b k d : ℤ) (hd : a*d-b*(189*k)=1) (ha : a%3=1)
    (z : ℂ) (hz : 0 < z.im) (r : ℤ) (hr : r%3=1) :
    layer r (frac a b (189*k) d z) =
      ((↑(189*k:ℤ):ℂ)*z+d)^2 * layer (a*r) z := by
  have hdet : a*d-3*k*(63*b)=1 := by linarith
  have hp : 0 < ((63:ℂ)*z).im := by simp [Complex.mul_im]; positivity
  have ht := acts_all a (63*b) k d hdet ha (63*z) (r/21) (r/7) 1 0 hp
  simp only [one_mul,zero_mul,add_zero,Int.cast_mul,Int.cast_ofNat] at ht
  rw [phi_layer] at ht
  have hu (w : ℂ) : Phi w (r/21) (r/7) 1 0 = A2 w (r/21) (r/7) 0 0 := by
    simp [Phi,B,e]
  have he : frac a (63*b) (3*k) d (63*z) = 63 * frac a b (189*k) d z := by
    unfold frac
    push_cast
    rw [← mul_div_assoc]
    congr 1 <;> ring
  rw [hu,he] at ht
  have har : (a*r)%3=1 := by rw [Int.mul_emod,ha,hr]; decide
  rw [layer_eq _ hr _ (frac_pos _ _ _ _ hd z hz),layer_eq _ har _ hz,ht]
  push_cast
  ring

lemma by_residue (z : ℂ) (hz : 0 < z.im) (a d : ℤ) (had : a*d ≡ 1 [ZMOD 7]) :
    (∑ i : Fin 7, χ (rep i) * layer (a*rep i) z) = χ d * theta z := by
  let f (i : Fin 7) : Fin 7 := ⟨(a*rep i%7).toNat,by omega⟩
  have hf (i : Fin 7) : rep (f i) ≡ a*rep i [ZMOD 7] := by
    unfold Int.ModEq
    simp only [f,rep]
    omega
  have hg (i : Fin 7) : d*rep (f i) ≡ rep i [ZMOD 7] := by
    apply ((hf i).mul_left d).trans
    rw [← mul_assoc,mul_comm d a]
    simpa using had.mul_right (rep i)
  have hi : Function.Injective f := by
    intro i j he
    have h := hg i
    rw [he] at h
    have hh := h.symm.trans (hg j)
    unfold Int.ModEq rep at hh
    apply Fin.ext
    omega
  rw [theta_eq z hz,Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩)]
  apply Finset.sum_congr rfl
  intro i _
  change _ = χ d * (χ (rep (f i)) * layer (rep (f i)) z)
  rw [← mul_assoc,← χ_mul,χ_congr (hg i)]
  have he : rep (f i)%7=a*rep i%7 := hf i
  simp only [layer,cell,he]

lemma transform (a b k d : ℤ) (hd : a*d-b*(189*k)=1) (ha : a%3=1)
    (z : ℂ) (hz : 0 < z.im) :
    theta (frac a b (189*k) d z) = χ d * ((↑(189*k:ℤ):ℂ)*z+d)^2 * theta z := by
  have he : a*d ≡ 1 [ZMOD 7] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show 1-a*d=7*(-27*b*k) by linarith]
    exact dvd_mul_right _ _
  rw [theta_eq _ (frac_pos _ _ _ _ hd z hz),mul_comm (χ d),mul_assoc,← by_residue z hz a d he,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [layer_transform a b k d hd ha z hz (rep i) (by unfold rep; omega)]
  ring

lemma modular : Modular := by
  intro a b c d det hc z hz
  obtain ⟨k,rfl⟩ := hc
  by_cases ha : a%3=1
  · exact transform a b k d det ha z hz
  have hn : (-a)%3=1 := by
    by_contra h
    have ht : 3 ∣ a := by omega
    have h3 := dvd_sub (dvd_mul_of_dvd_left ht d)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : (3:ℤ) ∣ 189) k) b)
    omega
  have ht := transform (-a) (-b) (-k) (-d) (by linarith) hn z hz
  have hχ : χ (-d) = χ d := by rw [χ_char,χ_char,char_neg]
  have he : frac (-a) (-b) (189*(-k)) (-d) z = frac a b (189*k) d z := by
    unfold frac
    push_cast
    simp only [mul_neg,neg_mul,← neg_add,neg_div_neg_eq]
  rw [he,hχ] at ht
  rw [ht]
  push_cast
  ring

def subgrid (a b : ℤ) (v : E) : E := (21*v.2+a,21*v.1+b)

def gridWeight (a b p q : ℤ) : Weight where
  val v := if v.1%21=a%21 ∧ v.2%21=b%21 then
    valueE v * e (((p*v.1+q*v.2:ℤ):ℂ)/441) else 0
  bounded v := by
    split
    · have he (r : ℤ) : ‖e ((r:ℂ)/441)‖ = 1 := by
        simpa using e_real ((r:ℝ)/441)
      have ho : ‖omegaCM‖ = 1 := by
        rw [omegaCM, Complex.norm_exp]
        norm_num [Complex.div_re,Complex.mul_re,Complex.mul_im]
      rw [norm_mul,he,mul_one]
      refine (norm_add_le _ _).trans ?_
      simp [ho]
    · simp; positivity
  vanish v h := by
    have hv := quad v
    rw [h,Int.cast_zero] at hv
    have h1 : (v.1:ℝ) = 0 := by nlinarith [sq_nonneg (v.2:ℝ)]
    have h2 : (v.2:ℝ) = 0 := by nlinarith [sq_nonneg (v.1:ℝ)]
    norm_cast at h1 h2
    simp [valueE,h1,h2]

lemma grid_line (a b p q : ℤ) (z : ℂ) (v : E) :
    (gridWeight a b p q).coeffTerm (z/441) (subgrid a b v) =
    21 * line z (a/21) (b/21) (p/21) (q/21) v.1 v.2 := by
  have hm : (subgrid a b v).1%21=a%21 ∧ (subgrid a b v).2%21=b%21 := by
    unfold subgrid; dsimp; omega
  simp only [Weight.coeffTerm,gridWeight,if_pos hm]
  rw [mul_assoc, mul_assoc K]
  change _ * (e _ * e _) = _
  rw [← e_add]
  dsimp only [line]
  rw [← mul_assoc]
  congr 1
  · unfold valueE subgrid
    dsimp
    push_cast
    rw [show J = 1+2*omegaCM by rw [J,R,om]; ring]
    ring
  · congr 1
    unfold normIndex subgrid
    dsimp
    push_cast
    ring

lemma grid_theta (a b p q : ℤ) (z : ℂ) (hz : 0 < z.im) :
    (gridWeight a b p q).theta (z/441) = 21 * A2 z (a/21) (b/21) (p/21) (q/21) := by
  let w := gridWeight a b p q
  have hi : Function.Injective (subgrid a b) := by
    intro v v' h
    simp only [subgrid,Prod.mk.injEq] at h
    ext <;> omega
  have hr : Function.support (w.coeffTerm (z/441)) ⊆ Set.range (subgrid a b) := by
    intro v hv
    change w.coeffTerm (z/441) v ≠ 0 at hv
    simp only [Weight.coeffTerm,w,gridWeight] at hv
    split at hv
    · exact ⟨((v.2-b)/21,(v.1-a)/21),by ext <;> simp only [subgrid] <;> omega⟩
    · simp at hv
  have ht : 0 < (z/441).im := by simp; positivity
  have hs : Summable (w.coeffTerm (z/441)) :=
    (majorant _ ht).of_norm_bounded (fun v => w.boundCoeff v _ _ ht le_rfl)
  rw [Weight.theta,← hi.tsum_eq hr]
  change (∑' v, (w.coeffTerm (z/441) ∘ subgrid a b) v) = _
  rw [(hs.comp_injective hi).tsum_prod]
  simp only [Function.comp_apply,w,grid_line,A2,tsum_mul_left]

def TopLim (f : ℂ → ℂ) (k : ℂ) : Prop :=
  ∀ z : ℝ → ℂ, Tendsto (fun t => (z t).im) atTop atTop →
    Tendsto (fun t => f (z t)) atTop (𝓝 k)

def Good (f : ℂ → ℂ) : Prop :=
  ∃ (A B' P Q : Fin 7 → ℤ) (u : Fin 7 → ℂ),
    ∀ z : ℂ, 0 < z.im → HasDerivAt f
      (∑ i : Fin 7, u i * B z (A i/21) (B' i/21) (P i/21) (Q i/21)) z

lemma basic (a b p q : ℤ) :
    ∃ g : ℂ → ℂ, TopLim g 0 ∧
      ∀ z : ℂ, 0 < z.im → HasDerivAt g (B z (a/21) (b/21) (p/21) (q/21)) z := by
  let w := gridWeight a b p q
  let c : ℂ := e (-((a:ℂ)/21*(p/21)+b/21*(q/21))/2)
  refine ⟨fun z => c*21*w.prim (z/441), ?_, ?_⟩
  · intro z hz
    have he : Tendsto (fun t => (z t/441).im) atTop atTop := by
      have e (x : ℂ) : (x/441).im=x.im*(441:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv,← Complex.div_ofReal_im]; push_cast; rfl
      simp_rw [e]
      exact hz.atTop_mul_const (by norm_num)
    simpa using (w.decay (z := fun t => z t/441) he).const_mul (c*21)
  · intro z hz
    have ht : 0 < (z/441).im := by simp; positivity
    convert! (((w.prim_deriv _ ht).comp z ((hasDerivAt_id' z).div_const (441:ℂ))).const_mul
      (c*21)) using 1
    dsimp only [w,c,B]
    rw [grid_theta _ _ _ _ z hz]
    ring

lemma good_limit {f : ℂ → ℂ} (h : Good f) : ∃ k, TopLim f k := by
  obtain ⟨a,b,p,q,u,hd⟩ := h
  choose g hg dg using fun i => basic (a i) (b i) (p i) (q i)
  let G := fun z => ∑ i : Fin 7, u i * g i z
  have hh : ∀ z : ℂ, 0 < z.im → HasDerivAt (fun t => f t-G t) 0 z := by
    intro z hz
    have he := (hd z hz).sub (HasDerivAt.fun_sum
      (u := Finset.univ) (A := fun i z => u i * g i z) (fun i _ => (dg i z hz).const_mul (u i)))
    rw [sub_self] at he
    exact he
  obtain ⟨k,hk⟩ := diff_const _ hh
  refine ⟨k,?_⟩
  intro z hz
  have he : Tendsto (fun t => G (z t)) atTop (𝓝 0) := by
    simpa [G] using tendsto_finsetSum Finset.univ
      (fun i _ => (hg i z hz).const_mul (u i))
  have ht := he.const_add k
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hz.eventually (eventually_gt_atTop 0)] with t ht'
  exact (eq_sub_iff_add_eq.mp (hk _ ht').symm)

lemma goodT {f : ℂ → ℂ} (h : Good f) (m : ℤ) : Good (fun z => f (z+m)) := by
  obtain ⟨a,b,p,q,u,hd⟩ := h
  refine ⟨a,b,fun i => p i+m*(2*a i-b i),fun i => q i+m*(2*b i-a i),u,?_⟩
  intro z hz
  have he := (hd (z+m) (by simpa)).comp z ((hasDerivAt_id' z).add_const (m:ℂ))
  rw [mul_one] at he
  convert! he using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [B_add]
  push_cast
  congr 2 <;> ring

lemma goodW {f : ℂ → ℂ} (h : Good f) : Good (fun z => f (W z)) := by
  obtain ⟨a,b,p,q,u,hd⟩ := h
  refine ⟨q,fun i => -p i,fun i => -b i,a,u,?_⟩
  intro z hz
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have hw : HasDerivAt W (1/(3*z^2)) z := by
    convert! (hasDerivAt_const z (-1:ℂ)).div ((hasDerivAt_id' z).const_mul 3)
      (mul_ne_zero (by norm_num) hn) using 1
    field_simp
    <;> ring
  convert! (hd _ (Wpos hz)).comp z hw using 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [B_W _ _ _ _ _ hz]
  push_cast
  simp only [neg_div]
  field_simp

def scaled (z : ℂ) := primitive 7 4 (z/63)

lemma good_scaled : Good scaled := by
  refine ⟨rep,fun i => 3*rep i,fun _ => 0,fun _ => 0,
    fun i => χ (rep i)*lambdaE/63,?_⟩
  intro z hz
  have ht : 0 < (z/63).im := by simp; positivity
  convert! (prim_deriv _ ht).comp z ((hasDerivAt_id' z).div_const (63:ℂ)) using 1
  rw [theta_eq _ ht,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [layer_eq _ (by unfold rep; omega) _ ht,mul_div_cancel₀ _ (by norm_num : (63:ℂ) ≠ 0)]
  simp [B,e,show (3:ℂ)*rep i/21=rep i/7 by ring]
  <;> ring

def Regular (f : ℂ → ℂ) (r : ℚ) : Prop :=
  ∃ k : ℂ, TopLim (fun z => f (r-1/z)) k

lemma regular_zero {f : ℂ → ℂ} (h : Good f) : Regular f 0 := by
  obtain ⟨k,hk⟩ := good_limit (goodW h)
  refine ⟨k,?_⟩
  intro z hz
  have e (x : ℂ) : (x/3).im=x.im*(3:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,← Complex.div_ofReal_im]; push_cast; rfl
  have ht : Tendsto (fun t => (z t/3).im) atTop atTop := by
    simp_rw [e]
    exact hz.atTop_mul_const (by norm_num)
  apply (hk (fun t => z t/3) ht).congr'
  filter_upwards with t
  rw [W,mul_div_cancel₀ _ (by norm_num : (3:ℂ) ≠ 0)]
  simp [neg_div]

lemma regular_T {f : ℂ → ℂ} (r : ℚ) (m : ℤ)
    (h : Regular (fun z => f (z+m)) r) : Regular f (r+m) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro z hz
  convert! hk z hz using 1
  funext t
  push_cast
  congr 1
  ring

lemma regular_W {f : ℂ → ℂ} (r : ℚ) (hr : r ≠ 0)
    (h : Regular (fun z => f (W z)) (-1/(3*r))) : Regular f r := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro z hz
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have hm : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  let u := fun t => (3:ℂ)*r^2*z t-3*r
  have hu (t : ℝ) : (u t).im=3*(r:ℝ)^2*(z t).im := by
    dsimp [u]
    simp [Complex.mul_im,Complex.mul_re,pow_two]
  have ht : Tendsto (fun t => (u t).im) atTop atTop := by
    simp_rw [hu]
    exact hz.const_mul_atTop (by positivity)
  apply (hk u ht).congr'
  filter_upwards [hz.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
    with t h1 h2
  have hzt : z t ≠ 0 := by intro e; simp [e] at h1
  have hut : u t ≠ 0 := by intro e; rw [e] at h2; simp at h2
  congr 1
  push_cast
  unfold W
  have hd : -1/(3*(r:ℂ))-1/u t ≠ 0 := by
    intro he
    field_simp at he
    unfold u at he
    have hne : (3:ℂ)*r^2*z t ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hzt
    apply hne
    linear_combination -he
  apply (div_eq_iff (mul_ne_zero (by norm_num) hd)).mpr
  field_simp
  unfold u
  ring

lemma regular_step {f : ℂ → ℂ} (a c m : ℤ) (hc : c ≠ 0)
    (h : Regular (fun z => f (z+m)) (((a-m*c:ℤ):ℚ)/c)) : Regular f ((a:ℚ)/c) := by
  have he : ((a-m*c:ℤ):ℚ)/c+m=(a:ℚ)/c := by
    push_cast
    have hh : (c:ℚ) ≠ 0 := by exact_mod_cast hc
    field_simp
    <;> ring
  exact he ▸ regular_T _ _ h

lemma regular_flip {f : ℂ → ℂ} (x c : ℤ) (hx : x ≠ 0) (hc : c ≠ 0)
    (h : Regular (fun z => f (W z)) (((-c:ℤ):ℚ)/((3*x:ℤ):ℚ))) :
    Regular f ((x:ℚ)/c) := by
  have hy : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hu : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  apply regular_W _ (div_ne_zero hu hy)
  rw [show -1/(3*((x:ℚ)/c)) = ((-c:ℤ):ℚ)/((3*x:ℤ):ℚ) by
    push_cast; field_simp]
  exact h

lemma regular_all (f : ℂ → ℂ) (h : Good f) (a c : ℤ) (hc : c ≠ 0) :
    Regular f ((a:ℚ)/c) := by
  induction c using WellFounded.induction (measure (fun c : ℤ => c.natAbs)).wf
      generalizing f a with
  | h c ih =>
    obtain ⟨m,hm⟩ := near a c hc
    let x := a-m*c
    apply regular_step a c m hc
    by_cases hx : x = 0
    · change Regular _ ((x:ℚ)/c)
      simpa [hx] using regular_zero (goodT h m)
    apply regular_flip x c hx hc
    have ht := goodW (goodT h m)
    obtain ⟨n,hn⟩ := near (-c) (3*x) (by omega)
    let y := -c-n*(3*x)
    apply regular_step (-c) (3*x) n (by omega)
    by_cases hy : y = 0
    · change Regular _ ((y:ℚ)/((3*x:ℤ):ℚ))
      simpa [hy] using regular_zero (goodT ht n)
    apply regular_flip y (3*x) hy (by omega)
    have hl : y.natAbs < c.natAbs := by
      change 2*|x| ≤ |c| at hm
      change 2*|y| ≤ |3*x| at hn
      rw [abs_mul,show |(3:ℤ)| = 3 by decide] at hn
      rw [← Int.natCast_natAbs x] at hm hn
      rw [← Int.natCast_natAbs c] at hm
      rw [← Int.natCast_natAbs y] at hn
      omega
    rw [show ((-(3*x):ℤ):ℚ)/((3*y:ℤ):ℚ) = ((-x:ℤ):ℚ)/y by
      push_cast; rw [show -((3:ℚ)*x)=3*(-x) by ring, mul_div_mul_left _ _ (by norm_num : (3:ℚ) ≠ 0)]]
    exact ih y hl _ (goodW (goodT ht n)) _ hy

lemma regular_primitive (r : ℚ) : Regular (primitive 7 4) r := by
  have h : Regular scaled (63*r) := by
    have hh := regular_all scaled good_scaled (63*r).num (63*r).den
      (by exact_mod_cast (63*r).den_ne_zero)
    rw [Int.cast_natCast,Rat.num_div_den] at hh
    exact hh
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro z hz
  have ht : Tendsto (fun t => (z t/63).im) atTop atTop := by
    have e (x : ℂ) : (x/63).im=x.im*(63:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv,← Complex.div_ofReal_im]; push_cast; rfl
    simp_rw [e]
    exact hz.atTop_mul_const (by norm_num)
  apply (hk _ ht).congr'
  filter_upwards with t
  unfold scaled
  congr 1
  push_cast
  rw [div_div_eq_mul_div]
  ring

lemma cusp_limits : ∃ P, CuspLimits P := by
  choose P hP using regular_primitive
  refine ⟨P,?_⟩
  intro a b c d hd
  by_cases hc : c = 0
  · rw [F,if_pos hc]
    apply decay
    have h : 0 < (a:ℝ)*d := by
      subst c
      simp at hd
      exact_mod_cast hd
    have hne : (d:ℝ) ≠ 0 := by intro e; simp [e] at h
    have ht := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop
      (div_pos h (sq_pos_of_ne_zero hne))
    simp only [path_im,hc,Int.cast_zero,zero_mul,mul_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,add_zero]
    convert! ht using 1
    funext t
    dsimp
    ring
  rw [F,if_neg hc]
  let u (t : ℝ) := (c:ℂ)*(c*(I*t)+d)/(a*d-b*c)
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have hd' : 0 < (a:ℝ)*d-b*c := by exact_mod_cast hd
  have hu : Tendsto (fun t => (u t).im) atTop atTop := by
    have he (t : ℝ) : (u t).im = (c:ℝ)^2/((a:ℝ)*d-b*c)*t := by
      unfold u
      rw [show (a:ℂ)*d-b*c = (((a:ℝ)*d-b*c:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_im]
      simp [Complex.mul_im,Complex.mul_re]
      ring
    simp_rw [he]
    exact tendsto_id.const_mul_atTop (div_pos (sq_pos_of_ne_zero hc') hd')
  apply (hP ((a:ℚ)/c) u hu).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  congr 1
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  have hh := denom_ne c d (.inl hc) (I*t) (by simpa)
  have hcc : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  unfold u path frac
  rw [div_div_eq_mul_div,one_mul,← div_div]
  apply (eq_div_iff hh).mpr
  rw [sub_mul,div_mul_cancel₀ _ hh]
  field_simp
  <;> ring

end CM189

theorem OMA.solution : OMA.R_mo_495980_R2.H2 := by
  obtain ⟨P,h⟩ := CM189.cusp_limits
  exact CM189.from_cusps P (CM189.boundary_of_limits h)
    (CM189.covariant_of_limits CM189.modular h)

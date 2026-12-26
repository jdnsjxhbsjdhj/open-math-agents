import OMAStatements.S_mo_395047

/-!
Source: https://mathoverflow.net/questions/395047
Credit: @Cameron-Lyons (Codex)

Take d = -17/4. Compare polynomial local equations at the vertices
and the open sides of the exceptional triangle. The residual unit
on each punctured line is a Laurent monomial. Its leading coefficients
at the two ends agree after removing coordinate powers. Transport
around the triangle forces (-2)^m = 1 for a Cartier multiple of
the line, which rules out all m > 0.
-/

namespace OMA.S_mo_395047
noncomputable section
open Polynomial Filter Topology
open scoped Classical

variable {G f : Form} {a b c m : ℕ} {U V W : Fraction}

lemma punctured : ∀ᶠ x in 𝓝[≠] (0:ℂ), x ≠ 0 := self_mem_nhdsWithin

lemma near_eq {p q : ℂ → ℂ} (hp : ContinuousAt p 0) (hq : ContinuousAt q 0)
    (h : p =ᶠ[𝓝[≠] (0:ℂ)] q) : p 0 = q 0 :=
  tendsto_nhds_unique_of_eventuallyEq hp.continuousWithinAt hq.continuousWithinAt h

lemma monomial_of_nonvanishing (p : ℂ[X]) (hp : ∀ x : ℂ, x ≠ 0 → eval x p ≠ 0) :
    ∃ (d : ℂ) (n : ℕ), d ≠ 0 ∧ ∀ x, eval x p = d * x^n := by
  have hn : p ≠ 0 := fun he => hp 1 one_ne_zero (by simp [he])
  refine ⟨_,p.roots.card,leadingCoeff_ne_zero.2 hn,fun x => ?_⟩
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, Multiset.eq_replicate_of_mem
    fun x hx => of_not_not fun h => hp x h (isRoot_of_mem_roots hx)]
  simp

def axis (p : Poly) : ℂ[X] :=
  MvPolynomial.eval₂Hom C ![X,0,0] p

lemma eval_axis (p : Poly) (s : ℂ) : eval s (axis p) = val p s 0 0 := by
  induction p using MvPolynomial.induction_on with
  | mul_X p i => fin_cases i <;> simp_all [axis,val]
  | _ => simp_all [axis,val]

lemma cval {p : Poly} {g : ℂ → Fin 3 → ℂ} (hg : ContinuousAt g 0) :
    ContinuousAt (fun x => MvPolynomial.eval (g x) p) 0 :=
  (MvPolynomial.continuous_eval p).continuousAt.comp hg

/-- Multipliers of powers are determined at the origin, independently
of the unknown orders of the powers. -/
lemma leading_compare {p q : ℂ → ℂ} (hp : ContinuousAt p 0) (hq : ContinuousAt q 0)
    (hp0 : p 0 ≠ 0) (hq0 : q 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^a * p z = z^b * q z) : p 0 = q 0 := by
  wlog h : a ≤ b generalizing a b p q
  · exact (this hq hp hq0 hp0 (he.mono fun _ => Eq.symm) (by omega)).symm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : p 0 = 0^l * q 0 := near_eq (q:=fun z => z^l * q z) hp (by fun_prop) (by
    filter_upwards [punctured,he] with z hz h'
    apply mul_left_cancel₀ (pow_ne_zero a hz)
    rw [h']
    ring)
  cases l
  · simpa using e
  · simp [e] at hp0

def standard (G : Form) : Prop :=
  G 1 0 0 = 1 ∧ Continuous (fun z => G 1 z 0) ∧ ∀ z, Continuous (fun v => G 1 z v)

/-- Approach (s,0,0) by points of the surface off the exceptional divisor. -/
lemma approach {s : ℂ} (hG : standard G) (hs : s ≠ 0) (hg : G 1 s 0 ≠ 0)
    (p q : ℂ → ℂ → ℂ)
    (c : ∀ t : ℂ → ℂ, ContinuousAt t 0 →
      ContinuousAt (fun v => p v (t v)) 0 ∧ ContinuousAt (fun v => q v (t v)) 0)
    (h : ∀ v t, t ≠ 0 → strict G s v t = 0 → p v t = q v t) : p 0 0 = q 0 0 := by
  have hc := (hG.2.2 s).continuousAt (x := 0)
  obtain ⟨c1,c2⟩ := c (fun v => -(s*v) / G 1 s v) (ContinuousAt.div (by fun_prop) hc hg)
  simpa using near_eq c1 c2 (by
    filter_upwards [punctured,(hc.eventually_ne hg).filter_mono nhdsWithin_le_nhds] with v hv hg'
    exact h _ _ (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hs hv)) hg')
      (by rw [strict,div_mul_cancel₀ _ hg',add_neg_cancel]))

lemma standard.generic (hG : standard G) : ∀ᶠ s in 𝓝[≠] (0:ℂ), G 1 s 0 ≠ 0 :=
  (hG.2.1.continuousAt.eventually_ne (by simp [hG.1])).filter_mono nhdsWithin_le_nhds

lemma edgeAt.overlap (hG : standard G) (hU : edgeAt G f b m U)
    (hV : edgeAt G f b m V) :
    axis U.N * axis V.D = axis U.D * axis V.N := by
  refine eq_of_infinite_eval_eq _ _ (frequently_cofinite_iff_infinite.1
    ((Eventually.frequently ?_).filter_mono (nhdsNE_le_cofinite 0)))
  filter_upwards [punctured,hG.generic,
    eventually_ne_nhdsWithin (by norm_num : (0:ℂ) ≠ 2)] with s hs hg hs'
  simp only [eval_mul,eval_axis]
  exact approach hG hs hg (fun v t => val U.N s v t * val V.D s v t)
    (fun v t => val U.D s v t * val V.N s v t)
    (fun t ht => ⟨(cval (by fun_prop)).mul (cval (by fun_prop)),
      (cval (by fun_prop)).mul (cval (by fun_prop))⟩)
    fun v t ht he => mul_left_cancel₀ (mul_ne_zero (pow_ne_zero b ht)
      (pow_ne_zero m (sub_ne_zero.2 hs'))) (by
        linear_combination val U.D s v t * hV _ _ _ he - val V.D s v t * hU _ _ _ he)

lemma away (p : Poly) (hp : axis p ≠ 0)
    {g : ℂ → ℂ} (hg : Function.Injective g) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), val p (g z) 0 0 ≠ 0 :=
  nhdsNE_le_cofinite 0 (mem_cofinite.2 (((finite_setOfPred_isRoot hp).preimage hg.injOn).subset
    fun z hz => by simpa [eval_axis] using hz))

lemma edge.units (hG : standard G) (h : edge G f b m) :
    ∃ (U : Fraction) (d : ℂ) (l r : ℕ), d ≠ 0 ∧ edgeAt G f b m U ∧ axis U.D ≠ 0 ∧
    ∀ x : ℂ, x ≠ 0 → val U.N x 0 0 * x^r = val U.D x 0 0 * (d * x^l) := by
  obtain ⟨U,hu,he⟩ := h 1 one_ne_zero
  have hb : axis U.D ≠ 0 := fun hz => hu.2 (by rw [← eval_axis,hz,eval_zero])
  obtain ⟨P,Q,hA,hB,hg⟩ := extract_gcd (axis U.N) (axis U.D)
  obtain ⟨u,v,huv⟩ := (gcd_isUnit_iff_isRelPrime.1 hg).isCoprime
  generalize gcd (axis U.N) (axis U.D) = J at hA hB
  have hu (x : ℂ) (hx : x ≠ 0) : eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
    obtain ⟨V,hw,he'⟩ := h x hx
    have ee := he.overlap hG he'
    rw [hA,hB,mul_assoc,mul_assoc] at ee
    have ee := congrArg (eval x) (mul_left_cancel₀ (fun h0 => hb (by rw [hB,h0,zero_mul])) ee)
    have huv := congrArg (eval x) huv
    simp only [eval_add,eval_mul,eval_one,eval_axis] at ee huv
    constructor <;> intro h0 <;> simp [h0,hw.1,hw.2] at ee <;> simp [h0,ee] at huv
  obtain ⟨p,l,hp,hpl⟩ := monomial_of_nonvanishing P fun x hx => (hu x hx).1
  obtain ⟨q,r,hq,hqr⟩ := monomial_of_nonvanishing Q fun x hx => (hu x hx).2
  refine ⟨U,p/q,l,r,div_ne_zero hp hq,he,hb,fun x _ => ?_⟩
  rw [← eval_axis,← eval_axis,hA,hB,eval_mul,eval_mul,hpl,hqr]
  field_simp

def coherent (G : Form) : Prop :=
  standard G ∧ G 0 1 0 = 1 ∧ Continuous (fun z => G z 1 0) ∧
  ∀ s v : ℂ, s ≠ 0 → G 1 s v = s^4 * G s⁻¹ 1 (v/s)

lemma compare_far (hG : coherent G) (hv : node (rotate G) (rotate f) b c V)
    (he : edgeAt G f b m U) {s : ℂ} (hs : s ≠ 0) (hg : G 1 s 0 ≠ 0) :
    s^(2*b+c) * (s-2)^m * val U.N s 0 0 * val V.D 0 s⁻¹ 0 =
    (-G 1 s 0)^b * val V.N 0 s⁻¹ 0 * val U.D s 0 0 := by
  simpa using approach hG.1 hs hg
    (fun v t => s^(2*b+c) * (s-2)^m * val U.N s v t * val V.D (v/s) s⁻¹ (t*s))
    (fun v t => (-G 1 s v)^b * val V.N (v/s) s⁻¹ (t*s) * val U.D s v t)
    (fun t ht => ⟨(continuousAt_const.mul (cval (by fun_prop))).mul (cval (by fun_prop)),
      (((hG.1.2.2 s).continuousAt.neg.pow b).mul (cval (by fun_prop))).mul (cval (by fun_prop))⟩)
    fun v t ht hs' => by
      have hr : strict (rotate G) (v/s) s⁻¹ (t*s) = 0 := by
        rw [strict,hG.2.2.2 s v hs] at hs'
        apply mul_left_cancel₀ (pow_ne_zero 3 hs)
        simp only [strict,rotate,mul_zero]
        field_simp
        ring_nf at hs' ⊢
        exact hs'
      have hnv := hv.2 _ _ _ hr
      simp only [rotate,mul_inv_cancel_right₀ hs,show t*s*(v/s) = t*v by field_simp] at hnv
      apply mul_left_cancel₀ (pow_ne_zero b ht)
      calc
        _ = s^(2*b+c) * (t^b * (s-2)^m * val U.N s v t) * val V.D (v/s) s⁻¹ (t*s) := by ring
        _ = s^(2*b+c) * (f t (t*s) (t*v) * val V.D (v/s) s⁻¹ (t*s)) * val U.D s v t := by
          rw [← he s v t hs'];ring
        _ = (s*v)^b * val V.N (v/s) s⁻¹ (t*s) * val U.D s v t := by
          rw [hnv,pow_add,pow_mul,div_pow,inv_pow,mul_pow,← pow_mul,mul_comm 2,pow_mul]
          field_simp
        _ = _ := by
          rw [← (mul_neg _ _).trans (neg_eq_of_add_eq_zero_left hs'),mul_pow];ring

lemma coherent.inverse_generic (hG : coherent G) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ), G 1 w⁻¹ 0 ≠ 0 := by
  filter_upwards [punctured,(hG.2.2.1.continuousAt.eventually_ne
    (by simp [hG.2.1] : G 0 1 0 ≠ 0)).filter_mono nhdsWithin_le_nhds] with w hw hh
  rw [hG.2.2.2 w⁻¹ 0 (inv_ne_zero hw),inv_inv,zero_div]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw)) hh

lemma invert_equality {l r : ℕ} {d n u v w : ℂ} (hw : w ≠ 0)
    (he : w⁻¹^(2*b+c) * (w⁻¹-2)^m * (d * (w⁻¹)^l) * v =
      (-((w⁻¹)^4 * n))^b * u * (w⁻¹)^r) :
    w^(4*b+r) * ((1-2*w)^m * d * v) = w^(2*b+c+m+l) * ((-n)^b * u) := by
  rw [show w⁻¹-2 = (1-2*w)/w by field_simp,
    show -((w⁻¹)^4 * n) = w⁻¹^4 * (-n) by ring,mul_pow,← pow_mul] at he
  simp only [inv_pow,div_pow,pow_add] at he ⊢
  field_simp at he
  convert he using 1 <;> ring

def Fraction.res (U : Fraction) : ℂ := val U.N 0 0 0 / val U.D 0 0 0

lemma transport (hG : coherent G)
    (hv : node G f a b V) (he : edge G f b m)
    (hw : node (rotate G) (rotate f) b c W) :
    V.res = (-2:ℂ)^m * W.res := by
  obtain ⟨U,d,l,r,hd,hU,hD,hu⟩ := he.units hG.1
  have hn : (-2:ℂ)^m * d * val V.D 0 0 0 = (-1:ℂ)^b * val V.N 0 0 0 := by
    simpa [hG.1.1] using leading_compare (a:=b+l) (b:=a+r)
      (p:=fun z => (z-2)^m * d * val V.D z 0 0) (q:=fun z => (-G 1 z 0)^b * val V.N z 0 0)
      (ContinuousAt.mul (by fun_prop) (cval (by fun_prop)))
      ((hG.1.2.1.continuousAt.neg.pow b).mul (cval (by fun_prop)))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd) hv.1.2)
      (mul_ne_zero (pow_ne_zero _ (by simp [hG.1.1])) hv.1.1) (by
        filter_upwards [punctured,hG.1.generic,away _ hD Function.injective_id] with s hs hg hz
        rw [id] at hz
        apply mul_left_cancel₀ hz
        linear_combination s^r * approach hG.1 hs hg
          (fun v t => s^b * (s-2)^m * val U.N s v t * val V.D s v t)
          (fun v t => s^a * (-G 1 s v)^b * val V.N s v t * val U.D s v t)
          (fun t ht => ⟨(continuousAt_const.mul (cval (by fun_prop))).mul (cval (by fun_prop)),
            ((continuousAt_const.mul ((hG.1.2.2 s).continuousAt.neg.pow b)).mul
              (cval (by fun_prop))).mul (cval (by fun_prop))⟩)
          (fun v t ht hs' => mul_left_cancel₀ (pow_ne_zero b ht) (by
            linear_combination s^b * val U.D s v t * hv.2 s v t hs' -
              s^b * val V.D s v t * hU s v t hs' - s^a * val V.N s v t * val U.D s v t *
                congrArg (·^b) ((mul_neg _ _).trans (neg_eq_of_add_eq_zero_left hs')))) -
          s^b * (s-2)^m * val V.D s 0 0 * hu s hs)
  have hf : d * val W.D 0 0 0 = (-1:ℂ)^b * val W.N 0 0 0 := by
    simpa [hG.2.1] using leading_compare (a:=4*b+r) (b:=2*b+c+m+l)
      (p:=fun z => (1-2*z)^m * d * val W.D 0 z 0) (q:=fun z => (-G z 1 0)^b * val W.N 0 z 0)
      (ContinuousAt.mul (by fun_prop) (cval (by fun_prop)))
      ((hG.2.2.1.continuousAt.neg.pow b).mul (cval (by fun_prop)))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd) hw.1.2)
      (mul_ne_zero (pow_ne_zero _ (by simp [hG.2.1])) hw.1.1) (by
        filter_upwards [punctured,hG.inverse_generic,away _ hD inv_injective] with w hw' hg hz
        have hs := inv_ne_zero hw'
        have h := compare_far hG hw hU hs hg
        rw [hG.2.2.2 w⁻¹ 0 hs,inv_inv,zero_div] at h
        apply invert_equality hw'
        apply mul_left_cancel₀ hz
        linear_combination (w⁻¹)^r * h - (w⁻¹)^(2*b+c) * (w⁻¹-2)^m * val W.D 0 w 0 * hu _ hs)
  apply mul_left_cancel₀ (pow_ne_zero b (by norm_num : (-1:ℂ) ≠ 0))
  unfold Fraction.res
  rw [← mul_div_assoc,← hn,mul_div_cancel_right₀ _ hv.1.2,mul_left_comm,
    ← mul_div_assoc,← hf,mul_div_cancel_right₀ _ hw.1.2]

lemma obstruction (h₁ : coherent G) (h₂ : coherent (rotate G))
    (h₃ : coherent (rotate (rotate G))) (hm : 0 < m) :
    ¬ cartierMultiple G m := by
  rintro ⟨p,a,b,c,U,V,W,u,e,v,e',w,e''⟩
  have := transport h₁ u e v
  rw [transport h₂ v e' w,transport h₃ w e'' u,pow_zero,one_mul,one_mul] at this
  have hn := congrArg norm ((mul_eq_right₀ (div_ne_zero u.1.1 u.1.2)).1 this.symm)
  rw [norm_pow,norm_neg,Complex.norm_ofNat,norm_one] at hn
  exact (one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hm.ne').ne hn.symm

lemma exceptional : ellipticTriangle := by
  have k : ∀ i, canonical i = 1 := by decide
  refine ⟨by decide,fun D hD => ?_,fun D hd hn ha i => ?_,by decide,fun D _ => ?_⟩
  · by_contra! h
    exact hD (funext fun i => by
      fin_cases i <;> simp [meet,Fin.sum_univ_three] at h ⊢ <;>
        nlinarith [sq_nonneg (D 0),sq_nonneg (D 1),sq_nonneg (D 2),sq_nonneg (D 0-D 1),
          sq_nonneg (D 1-D 2),sq_nonneg (D 0-D 2)])
  · obtain ⟨j,hj⟩ := Function.ne_iff.1 hd
    have := Finset.sum_pos' (fun j _ => hn j) ⟨j,Finset.mem_univ _,(hn j).lt_of_ne hj.symm⟩
    have h := ha i
    unfold meet at h
    change 1 ≤ D i
    omega
  · simp only [k,meet,Fin.sum_univ_three]
    linarith [Int.le_self_sq (D 0),Int.le_self_sq (D 1),Int.le_self_sq (D 2),
      sq_nonneg (D 0-D 1),sq_nonneg (D 1-D 2),sq_nonneg (D 0-D 2)]

lemma chart_test
    (h : ∀ u v t, equation G t (t*u) (t*v) = t^3 * strict G u v t)
    (hg : G 1 0 0 = 1) : triangleChart G := by
  refine ⟨h,fun _ _ _ => by simp [Matrix.det_fin_three];ring,by simp [strict,mul_eq_zero],
    by simp [hg],?_⟩
  rintro u v ⟨-,hu,hv,ht⟩
  simp [strict] at hu hv
  subst hu hv
  simp [strict,hg] at ht

lemma isolated (d x y z : ℂ) :
    singular (equation (quartic d)) x y z ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  simp (disch:=fun_prop) [singular,equation,quartic,deriv_fun_pow]
  refine ⟨fun ⟨h,hx,hy,hz⟩ => ?_,by rintro ⟨rfl,rfl,rfl⟩; simp⟩
  obtain rfl := eq_zero_of_pow_eq_zero
    (by linear_combination (2*z*hz - 4*h + x*hx + y*hy)/4 : z^4 = 0)
  exact ⟨eq_zero_of_pow_eq_zero (by linear_combination (x*hx - 2*d*x*y*hz)/4 : x^4 = 0),
    eq_zero_of_pow_eq_zero (by linear_combination (y*hy - 2*d*x*y*hz)/4 : y^4 = 0),rfl⟩

theorem exhibit :
    ∃ d : ℂ, exampleAtOrigin d := by
  refine ⟨-(17/4),isolated _,chart_test ?_ ?_,chart_test ?_ ?_,chart_test ?_ ?_,exceptional,
    fun _ => ?_,fun _ _ => ?_,fun _ => obstruction ?_ ?_ ?_⟩
  all_goals first
    | intros; simp only [equation,rotate,quartic,strict]; ring1
    | refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> intros <;> simp only [rotate,quartic] <;>
        first | fun_prop | ring1 | field_simp

end
end OMA.S_mo_395047

theorem OMA.solution : type_of% @OMA.S_mo_395047.main := by
  exact OMA.S_mo_395047.exhibit

import OMAStatements.S_mse_5149777_exponential_entropy
import Mathlib

-- Credit: @Masquer for the original interpolation argument and uniform evaluation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/367333
-- The binary correction comes from Dang Dang's November 3 addition.
-- Source: https://math.stackexchange.com/questions/5149777

namespace EntropyEstimate
open Real Finset Function OMA.S_mse_5149777_exponential_entropy
noncomputable section

def G (x : ℝ) :=
  log 2 - log (2 - x ^ 2) - ((1 + x) * log (1 + x) + (1 - x) * log (1 - x)) / 2
    - (x ^ 4 - x ^ 6) / 24

def D (x : ℝ) :=
  2 * x / (2 - x ^ 2) - (log (1 + x) - log (1 - x)) / 2 - (4*x^3 - 6*x^5)/24

def P (t : ℝ) := 24 - 50*t + 27*t^2 - 5*t^3

def E (x : ℝ) := x^4 * P (x^2) / (4 * (2 - x^2)^2 * (1 - x^2))

theorem derivatives (x : ℝ) (l : 0 ≤ x) (h : x < 1) :
    HasDerivAt G (D x) x ∧ HasDerivAt D (E x) x := by
  have a : 0 < 1 + x := by linarith
  have b : 0 < 1 - x := by linarith
  have c : 0 < 2 - x^2 := by nlinarith
  have i := hasDerivAt_id' x
  have u := i.const_add 1
  have v := i.const_sub 1
  have r := (hasDerivAt_pow 2 x).const_sub 2
  have s := u.log a.ne'
  have t := v.log b.ne'
  constructor
  · have g : HasDerivAt G _ x :=
      (((r.log c.ne').const_sub (log 2)).sub (((u.mul s).add (v.mul t)).div_const 2)).sub
        (((hasDerivAt_pow 4 x).sub (hasDerivAt_pow 6 x)).div_const 24)
    refine g.congr_deriv ?_
    unfold D
    norm_num
    field_simp
    ring
  · have d : HasDerivAt D _ x :=
      (((i.const_mul 2).div r c.ne').sub ((s.sub t).div_const 2)).sub
        ((((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_pow 5 x).const_mul 6)).div_const 24)
    refine d.congr_deriv ?_
    unfold E P
    rw [show 1 - x^2 = (1+x)*(1-x) by ring]
    norm_num
    field_simp
    ring

/-- Two applications of the mean value theorem would force the sign of G''
to go from nonpositive to nonnegative, whereas P strictly decreases. -/
theorem binary {z : ℝ} (l : 0 < z) (h : z < 1) : 0 < G z := by
  have cg : ContinuousOn G (Set.Icc 0 1) := by
    have cp : Continuous fun x : ℝ => (1+x) * log (1+x) :=
      continuous_mul_log.comp (continuous_const.add continuous_id)
    have cm : Continuous fun x : ℝ => (1-x) * log (1-x) :=
      continuous_mul_log.comp (continuous_const.sub continuous_id)
    have cl : ContinuousOn (fun x : ℝ => log (2-x^2)) (Set.Icc 0 1) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn.log
        fun x hx => by change 2 - x^2 ≠ 0; nlinarith [hx.1, hx.2]
    exact ((continuousOn_const.sub cl).sub ((cp.add cm).continuousOn.div_const 2)).sub
      (by fun_prop)
  have m {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :=
    exists_hasDerivAt_eq_slope G D hab (cg.mono (Set.Icc_subset_Icc ha hb))
      fun x hx => (derivatives x (ha.trans hx.1.le) (hx.2.trans_le hb)).1
  have m' {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) (hab : a < b) :=
    exists_hasDerivAt_eq_slope D E hab (fun x hx =>
      (derivatives x (ha.trans hx.1) (hx.2.trans_lt hb)).2.continuousAt.continuousWithinAt)
      fun x hx => (derivatives x (ha.trans hx.1.le) (hx.2.trans hb)).2
  by_contra! hz
  obtain ⟨x, ⟨x0, xz⟩, ex⟩ := m le_rfl h.le l
  obtain ⟨y, ⟨zy, y1⟩, ey⟩ := m l.le le_rfl h
  have dx : D x ≤ 0 := by
    rw [ex, show G 0 = 0 by norm_num [G], sub_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hz l.le
  have dy : 0 ≤ D y := by
    rw [ey, show G 1 = 0 by norm_num [G]]
    exact div_nonneg (by linarith) (by linarith)
  obtain ⟨a, ⟨a0, ax⟩, ea⟩ := m' le_rfl (xz.trans h) x0
  obtain ⟨b, ⟨xb, by'⟩, eb⟩ := m' x0.le y1 (xz.trans zy)
  have s : E a ≤ 0 := by
    rw [ea, show D 0 = 0 by norm_num [D], sub_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg dx x0.le
  have t : 0 ≤ E b := by
    rw [eb]
    exact div_nonneg (by linarith) (by linarith)
  have ab : a^2 < b^2 := by nlinarith
  have b1 : b^2 < 1 := by nlinarith
  have pa : P (a^2) ≤ 0 := by
    by_contra! hp
    have : 0 < 1 - a^2 := by linarith
    have : 0 < 2 - a^2 := by linarith
    exact s.not_gt (by unfold E; positivity)
  have pb : 0 ≤ P (b^2) := by
    by_contra! hp
    have : 0 < 1 - b^2 := by linarith
    have : 0 < 2 - b^2 := by linarith
    have : 0 < b := by linarith
    exact t.not_gt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hp)
      (by positivity))
  have pos : 0 < 50 - 27*(a^2+b^2) + 5*((a^2)^2+a^2*b^2+(b^2)^2) := by
    nlinarith [sq_nonneg (1-a^2), sq_nonneg (1-b^2), sq_nonneg (a*b)]
  unfold P at pa pb
  nlinarith only [pa,pb,mul_pos (sub_pos.mpr ab) pos]

/-- The correction for a pair of entries in the full simplex. -/
def loss (a b : ℝ) :=
  let z := (b-a)/(a+b)
  (a+b) * ((z^4 - z^6) / 24)

theorem scalar {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t)
    (hc : t * (a + b) ≤ 1) :
    0 < loss a b ∧
    1 + 4*a*b/(a+b)^2 * (exp (t * (a+b) * log 2) - 1) <
      exp (t * (-(a*log a) - b*log b + (a+b)*log (a+b) - loss a b)) := by
  let c := a+b
  let z := (b-a)/c
  have hc0 : 0 < c := by unfold c; linarith
  have hz : z*c = b-a := div_mul_cancel₀ _ hc0.ne'
  have l : 0 < z := div_pos (by linarith) hc0
  have h : z < 1 := (div_lt_one hc0).mpr (by unfold c; linarith)
  have hz2 : z^2 < 1 := by nlinarith
  have e : 0 < 2-z^2 := by linarith
  have m : 0 < 1-z := by linarith
  have p : 0 < 1+z := by linarith
  have ea : a = c*((1-z)/2) := by change z*(a+b) = b-a at hz; unfold c; linarith
  have eb : b = c*((1+z)/2) := by change z*(a+b) = b-a at hz; unfold c; linarith
  have la : log a = log c + (log (1-z) - log 2) := by
    rw [ea, log_mul hc0.ne' (by positivity), log_div m.ne' two_ne_zero]
  have lb : log b = log c + (log (1+z) - log 2) := by
    rw [eb, log_mul hc0.ne' (by positivity), log_div p.ne' two_ne_zero]
  refine ⟨mul_pos hc0 (div_pos ?_ (by norm_num)), ?_⟩
  · change 0 < z^4 - z^6
    rw [show z^4-z^6 = z^4*(1-z^2) by ring]
    exact mul_pos (by positivity) (by linarith)
  have g : -(a*log a) - b*log b + c*log c - loss a b =
      c * (G z + log (2-z^2)) := by
    change -(a*log a) - b*log b + c*log c - c*((z^4-z^6)/24) = _
    rw [la,lb,ea,eb]
    unfold G
    ring
  have v : 4*a*b/c^2 = 1-z^2 := by rw [ea,eb]; field_simp; ring
  have key := (concaveOn_rpow (mul_pos ht hc0).le hc).2
    (Set.mem_Ici.mpr (zero_le_one' ℝ)) (Set.mem_Ici.mpr (two_pos.le : (0 : ℝ) ≤ 2))
    (sq_nonneg z) (sub_nonneg.mpr hz2.le) (by ring)
  simp only [smul_eq_mul, one_rpow, mul_one] at key
  rw [show z^2+(1-z^2)*2 = 2-z^2 by ring, rpow_def_of_pos two_pos, rpow_def_of_pos e,
    mul_comm (log 2), mul_comm (log (2-z^2))] at key
  change 1 + 4*a*b/c^2 * (exp (t * c * log 2) - 1) <
      exp (t * (-(a*log a) - b*log b + c*log c - loss a b))
  rw [v, g]
  refine lt_of_le_of_lt (by linarith only [key] :
    1 + (1-z^2)*(exp (t*c*log 2)-1) ≤ exp (t*c*log (2-z^2))) ?_
  exact exp_lt_exp.mpr (by linarith only [mul_pos (mul_pos ht hc0) (binary l h)])

variable {n : ℕ}
abbrev put (p : Fin n → ℝ) (i j : Fin n) (x y : ℝ) := update (update p i x) j y

/-- Symmetric multi-affine functions have this form on any two coordinates. -/
def PairForm (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (p : Fin n → ℝ) (i j : Fin n), i ≠ j → ∃ A B C : ℝ, ∀ x y,
    F (put p i j x y) = A + B*(x+y) + C*(x*y)

theorem sum_put (g : ℝ → ℝ) (p : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) (x y : ℝ) :
    ∑ k, g (put p i j x y k) = ∑ k, g (p k) - g (p i) - g (p j) + g x + g y := by
  have upd (u : Fin n → ℝ) (k : Fin n) (v : ℝ) :
      ∑ a, g (update u k v a) = ∑ a, g (u a) - g (u k) + g v := by
    change ∑ a, (g ∘ update u k v) a = ∑ a, (g ∘ u) a - _ + _
    rw [comp_update, sum_update_of_mem (mem_univ k),
      ← add_sum_erase _ (g ∘ u) (mem_univ k), sdiff_singleton_eq_erase]
    simp [add_comm]
  unfold put
  rw [upd,upd,update_of_ne h.symm]
  ring

variable {F : (Fin n → ℝ) → ℝ} {t : ℝ} {p : Fin n → ℝ}

/-- Any bound valid throughout the simplex can be improved at an unequal pair. -/
theorem sharpen (hf : PairForm F) (ht : 0 < t) (ht1 : t ≤ 1) {r : ℝ}
    (hr : ∀ q ∈ stdSimplex ℝ (Fin n), F q + r ≤ exp (t * entropy q))
    (hp : p ∈ stdSimplex ℝ (Fin n)) {i j : Fin n} (hi : 0 < p i) (hij : p i < p j) :
    0 < loss (p i) (p j) ∧
    F p + r < exp (t * (entropy p - loss (p i) (p j))) := by
  have ne : i ≠ j := fun h => hij.ne (congrArg p h)
  let c := p i + p j
  have hc : 0 < c := by unfold c; linarith
  have hc1 : c ≤ 1 := by
    have H := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset (Fin n)))
      (fun l _ _ => hp.1 l)
    rwa [sum_pair ne, hp.2] at H
  have ok (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=c) :
      put p i j x y ∈ stdSimplex ℝ (Fin n) := by
    constructor
    · intro l
      simp only [put, update_apply]
      split_ifs
      · exact hy
      · exact hx
      · exact hp.1 _
    · have h := sum_put (fun z => z) p ne x y
      unfold c at hs
      rw [h, hp.2]
      linarith
  obtain ⟨hl, H⟩ := scalar hi hij ht (mul_le_one₀ ht1 hc.le hc1)
  let v := 4*p i*p j/c^2
  have hv : 0 ≤ v := by
    have := hi.trans hij
    unfold v
    positivity
  have hv' : 0 ≤ 1-v := sub_nonneg.mpr ((div_le_iff₀ (sq_pos_of_pos hc)).mpr
    (by unfold c; nlinarith [sq_nonneg (p i-p j)]))
  have vc : v*c^2 = 4*p i*p j := div_mul_cancel₀ _ (sq_pos_of_pos hc).ne'
  let u := put p i j c 0
  let w := put p i j (c/2) (c/2)
  obtain ⟨A,B,C,he⟩ := hf p i j ne
  have fp := he (p i) (p j)
  simp only [put, update_eq_self] at fp
  have mix : F p = (1-v)*F u + v*F w := by
    unfold u w
    rw [fp, he, he]
    change A + B*c + C*(p i*p j) = _
    linear_combination -C/4 * vc
  have ent (x y : ℝ) : entropy (put p i j x y) =
      entropy p + p i*log (p i) + p j*log (p j) - x*log x - y*log y := by
    unfold entropy
    rw [sum_put (fun a => a * log a) p ne]
    ring
  have ew : exp (t * entropy w) = exp (t * entropy u) * exp (t * c * log 2) := by
    unfold u w
    rw [ent,ent,log_div hc.ne' two_ne_zero,← exp_add]
    congr 1
    ring
  have hu := hr u (ok _ _ hc.le le_rfl (add_zero _))
  have hw := hr w (ok _ _ (by positivity) (by positivity) (by ring))
  refine ⟨hl, ?_⟩
  have e : exp (t * (entropy p - loss (p i) (p j))) =
      exp (t * entropy u) *
        exp (t * (-(p i*log (p i)) - p j*log (p j) + c*log c - loss (p i) (p j))) := by
    unfold u
    rw [ent, ← exp_add]
    congr 1
    ring
  rw [ew] at hw
  rw [e,mix]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left H (exp_pos (t * entropy u)))
  change (1-v) * F u + v * F w + r ≤ exp (t * entropy u) * (1+v*(exp (t*c*log 2)-1))
  linarith only [mul_le_mul_of_nonneg_left hu hv',mul_le_mul_of_nonneg_left hw hv]

def Uniform (p : Fin n → ℝ) : Prop := ∀ i j, 0 < p i → 0 < p j → p i = p j

/-- Checking uniform supports suffices for a continuous symmetric multi-affine
lower bound on exp(t H) with 0 < t ≤ 1. -/
theorem on_simplex (hf : PairForm F) (hF : Continuous F) (ht : 0 < t) (ht1 : t ≤ 1)
    (hu : ∀ q ∈ stdSimplex ℝ (Fin n), Uniform q → F q ≤ exp (t * entropy q))
    (hp : p ∈ stdSimplex ℝ (Fin n)) : F p ≤ exp (t * entropy p) := by
  have he : Continuous (fun q : Fin n → ℝ => entropy q) :=
    (continuous_finsetSum _ fun i _ => continuous_mul_log.comp (continuous_apply i)).neg
  let f := fun q => exp (t * entropy q) - F q
  have cf : Continuous f := (continuous_const.mul he).rexp.sub hF
  obtain ⟨m, hm, hmin⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn
    ⟨p,hp⟩ cf.continuousOn
  have hr : ∀ q ∈ stdSimplex ℝ (Fin n), F q + f m ≤ exp (t * entropy q) :=
    fun q hq => by linarith only [show f m ≤ exp (t * entropy q) - F q from hmin hq]
  have mono {i j} (hi : 0 < m i) (hij : m i < m j) : False := by
    obtain ⟨l,H⟩ := sharpen hf ht ht1 hr hm hi hij
    have E := exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_self (entropy m) l) ht)
    unfold f at H
    linarith
  have uni : Uniform m := fun i j hi hj =>
    le_antisymm (le_of_not_gt (mono hj)) (le_of_not_gt (mono hi))
  have h := hr p hp
  unfold f at h
  linarith only [h,hu m hm uni]

def poly (w : ℕ → ℝ) (p : Fin n → ℝ) := ∑ k ∈ Icc 1 n, w k * esymm p k

theorem form (w : ℕ → ℝ) : PairForm (poly (n := n) w) := by
  let f := poly (n := n) w
  have affine (q : Fin n → ℝ) (i : Fin n) (x : ℝ) :
      f (update q i x) = f (update q i 0) + x * (f (update q i 1) - f (update q i 0)) := by
    unfold f poly
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold esymm
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : i ∈ s
    · simp only [prod_update_of_mem h]; ring
    · simp [prod_update_of_notMem h]
  intro q i j hij
  have sym : f (put q j i 1 0) = f (put q j i 0 1) := by
    have e : put q j i 1 0 = (put q j i 0 1) ∘ Equiv.swap i j := by
      funext a
      by_cases hi : a = i
      · simp [hi,put,hij.symm]
      by_cases hj : a = j
      · simp [hj,put,hij.symm]
      simp [put,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [e]
    refine sum_congr rfl fun k _ => congrArg (w k * ·) ?_
    apply sum_equiv (Equiv.finsetCongr (Equiv.swap i j))
    · simp [mem_powersetCard]
    · simp [Equiv.finsetCongr_apply,prod_map]
  let g x y := f (put q j i x y)
  refine ⟨g 0 0, g 0 1 - g 0 0, g 1 1 - 2*g 0 1 + g 0 0, ?_⟩
  intro x y
  change f (put q i j x y) = _
  unfold g put at *
  rw [affine (update q i x) j y,update_comm hij x 0 q,update_comm hij x 1 q,
      affine (update q j 0) i x,affine (update q j 1) i x,sym]
  ring

/-- On an m-point uniform support all elementary symmetric functions and the entropy
depend only on m. -/
theorem evaluation (hp : p ∈ stdSimplex ℝ (Fin n)) (hu : Uniform p) :
    ∃ (m : ℕ) (x : ℝ), m ≤ n ∧ 0 < x ∧ m*x = 1 ∧ entropy p = -log x ∧
      ∀ k, esymm p k = (m.choose k : ℝ) * x^k := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, p j ≠ 0 by rw [hp.2]; norm_num)
  let S := univ.filter (fun j => p j ≠ 0)
  have he (j) (hj : j ∈ S) : p j = p i :=
    hu j i ((hp.1 j).lt_of_ne (mem_filter.mp hj).2.symm) ((hp.1 i).lt_of_ne hi.symm)
  have hz (j) (hj : j ∉ S) : p j = 0 := by simpa [S] using hj
  have hs : (S.card : ℝ)*p i = 1 := by
    rw [← hp.2, ← sum_subset (subset_univ S) (fun j _ hj => hz j hj),
      sum_congr rfl he, sum_const, nsmul_eq_mul]
  refine ⟨S.card,p i,by simpa using card_le_univ S,(hp.1 i).lt_of_ne hi.symm,hs,?_,?_⟩
  · unfold entropy
    rw [← sum_subset (subset_univ S) (fun j _ hj => by rw [hz j hj, zero_mul]),
      sum_congr rfl (fun j hj => by rw [he j hj] : ∀ j ∈ S, p j * log (p j) = p i * log (p i)),
      sum_const, nsmul_eq_mul, ← mul_assoc, hs, one_mul]
  intro k
  unfold esymm
  rw [← sum_subset (powersetCard_mono (subset_univ S))]
  · have eq (s) (hs : s ∈ powersetCard k S) : ∏ j ∈ s, p j = p i ^ k := by
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
      rw [prod_congr rfl (fun j hj => he j (sub hj)), prod_const, card]
    rw [sum_congr rfl eq, sum_const, card_powersetCard, nsmul_eq_mul]
  · intro s hs hns
    obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬s ⊆ S from fun sub =>
      hns (mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp hs).2⟩))
    exact prod_eq_zero hj (hz j hj')

/-- For any real coefficients giving equality on uniform distributions the exponential
entropy bound holds, with an explicit improvement at every unequal positive pair. -/
theorem weighted (w : ℕ → ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (test : ∀ (m : ℕ) (x : ℝ), m ≤ n → 0 < x → (m : ℝ)*x = 1 →
      ∑ k ∈ Icc 1 n, w k * ((m.choose k : ℝ) * x^k) = exp (t * -log x))
    (hp : p ∈ stdSimplex ℝ (Fin n)) :
    poly w p ≤ exp (t * entropy p) ∧
    (poly w p = exp (t * entropy p) ↔ Uniform p) ∧
    ∀ i j, 0 < p i → p i < p j →
      poly w p < exp (t * (entropy p - loss (p i) (p j))) := by
  have eq (q) (hq : q ∈ stdSimplex ℝ (Fin n)) (hu : Uniform q) :
      poly w q = exp (t * entropy q) := by
    obtain ⟨m,x,hm,hx,hs,he,hk⟩ := evaluation hq hu
    simp only [poly,hk,he]
    exact test m x hm hx hs
  have ct : Continuous (poly (n := n) w) := by unfold poly esymm; fun_prop
  have le (q) (hq : q ∈ stdSimplex ℝ (Fin n)) : poly w q ≤ exp (t * entropy q) :=
    on_simplex (form w) ct ht ht1 (fun _ h u => (eq _ h u).le) hq
  have strict {i j} (hi : 0 < p i) (hij : p i < p j) :
      poly w p < exp (t * (entropy p - loss (p i) (p j))) ∧
      poly w p < exp (t * entropy p) := by
    obtain ⟨hl, H⟩ := sharpen (form w) ht ht1 (r := 0)
      (fun q hq => by simpa using le q hq) hp hi hij
    rw [add_zero] at H
    exact ⟨H,H.trans (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_self _ hl) ht))⟩
  refine ⟨le p hp,⟨?_,eq p hp⟩,fun i j hi hj => (strict hi hj).1⟩
  intro h i j hi hj
  exact le_antisymm (le_of_not_gt fun H => (strict hj H).2.ne h)
    (le_of_not_gt fun H => (strict hi H).2.ne h)

-- Uniform telescoping calculation from @Masquer.
theorem choose_rec (m k : ℕ) :
    (m.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (m.choose k : ℝ) * ((m : ℝ) - k) := by
  rcases le_or_gt k m with h | h
  · have h1 := Nat.choose_succ_right_eq m k
    have h2 : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := Nat.cast_sub h
    rw [← h2]
    exact_mod_cast h1
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem tele (m : ℕ) (x : ℝ) (hx : (m : ℝ) * x = 1) (N : ℕ) :
    ∑ k ∈ Icc 1 N, (k : ℝ) * (k.factorial : ℝ) * ((m.choose k : ℝ) * x ^ k)
      = m * (1 - ((N + 1).factorial : ℝ) * (m.choose (N + 1) : ℝ) * x ^ (N + 1)) := by
  induction N with
  | zero =>
    rw [Icc_eq_empty (by norm_num), sum_empty]
    simp only [zero_add, Nat.factorial_one, Nat.choose_one_right, Nat.cast_one, pow_one, one_mul]
    rw [hx]
    ring
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ (N + 1), pow_succ x (N + 1)]
    have hrec := choose_rec m (N + 1)
    push_cast at hrec ⊢
    linear_combination ((m : ℝ) * ((N + 1).factorial : ℝ) * x ^ (N + 1) * x) * hrec
      + (((N + 1).factorial : ℝ) * (m.choose (N + 1) : ℝ) * x ^ (N + 1) * ((m : ℝ) - ((N : ℝ) + 1))) * hx

/-- If a < b are positive masses, the polynomial bound is strictly below
exp(H − (a+b) z⁴(1−z²)/24), where z=(b−a)/(b+a). -/
theorem quantitative (hp : p ∈ stdSimplex ℝ (Fin n)) :
    bound p ≤ exp (entropy p) ∧ (bound p = exp (entropy p) ↔ Uniform p) ∧
    ∀ i j, 0 < p i → p i < p j →
      bound p < exp (entropy p - loss (p i) (p j)) := by
  let w (k : ℕ) := (k : ℝ) * (k.factorial : ℝ)
  have ht (m : ℕ) (x : ℝ) (hm : m ≤ n) (hx : 0 < x) (h : (m : ℝ)*x = 1) :
      ∑ k ∈ Icc 1 n, w k * ((m.choose k : ℝ) * x^k) = exp (1 * -log x) := by
    unfold w
    rw [tele m x h n, Nat.choose_eq_zero_of_lt (by omega),one_mul,exp_neg,exp_log hx]
    simpa using eq_inv_of_mul_eq_one_left h
  simpa only [one_mul, poly, w, bound] using weighted w zero_lt_one le_rfl ht hp

end
end EntropyEstimate

theorem OMA.solution : type_of% @OMA.S_mse_5149777_exponential_entropy.main := by
  intro n p hp hs
  obtain ⟨le, eq, _⟩ := EntropyEstimate.quantitative (p := p) ⟨hp, hs⟩
  exact ⟨le, eq⟩

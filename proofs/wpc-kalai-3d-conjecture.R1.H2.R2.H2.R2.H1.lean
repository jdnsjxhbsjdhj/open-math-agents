import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R2

-- Step wpc-kalai-3d-conjecture.R1.H2.R2.H2.R2.H1
-- Credit: @sturdy4days
-- The statement is @AuraFamerCode's rank split in
-- https://github.com/lefttosolve2/open-math-agents/pull/299741
-- The single-row cyclic shift in https://github.com/lefttosolve2/open-math-agents/pull/261327
-- suggested looking for a short family of shifts indexed by planar directions.

/-!
# Ternary words for a plane of linear tests

Two homogeneous piecewise linear scores on the plane are interpolated
until a slope changes sign at a zero. The two adjacent linear expressions
give cyclic shifts of all the letters. At a tie, switch the coordinates
one by one. Interpolating a single coefficient then gives a word that
passes every test. The exceptional index, a choice between two rays, and
the original letter recover the input, giving a loss of at most 6n+1.
-/

namespace PlanarWords

open Finset
open scoped Classical

noncomputable section

private abbrev E := ℝ × ℝ

variable {I : Type} [Fintype I]

private def rot (u : E) : E := (-u.2, u.1)
private def ev (u v : E) : ℝ := u.1 * v.1 + u.2 * v.2

@[simp] private lemma ev_add (u v z : E) : ev u (v + z) = ev u v + ev u z := by
  simp [ev]; ring

@[simp] private lemma ev_smul (u v : E) (a : ℝ) : ev u (a • v) = a * ev u v := by
  simp [ev]; ring

@[simp] private lemma ev_neg (u v : E) : ev u (-v) = - ev u v := by
  simp [ev]; ring

@[simp] private lemma ev_zero (v : E) : ev v 0 = 0 := by simp [ev]

@[simp] private lemma zero_ev (v : E) : ev 0 v = 0 := by simp [ev]

@[simp] private lemma ev_rot (v : E) : ev v (rot v) = 0 := by simp [ev, rot]; ring

private lemma ev_pos {v : E} (hv : v ≠ 0) : 0 < ev v v := by
  have h : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! eq
    exact hv (Prod.ext eq.1 eq.2)
  unfold ev
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

private lemma rot_ne {v : E} (hv : v ≠ 0) : rot v ≠ 0 := by
  intro h
  apply hv
  exact Prod.ext (congrArg Prod.snd h) (neg_eq_zero.mp (congrArg Prod.fst h))

private lemma expand {v : E} (hv : v ≠ 0) (z : E) :
    ∃ a b : ℝ, z = a • v + b • rot v := by
  refine ⟨ev v z / ev v v, ev (rot v) z / ev v v, ?_⟩
  have h := (ev_pos hv).ne'
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    simp [ev, rot]
    ring

private lemma perp_line {v z : E} (hv : v ≠ 0) (hz : ev v z = 0) :
    ∃ b : ℝ, z = b • rot v := by
  obtain ⟨a,b,rfl⟩ := expand hv z
  simp at hz
  have ha := hz.resolve_right (ev_pos hv).ne'
  exact ⟨b, by simp [ha]⟩

private def decode (a : Fin 3) : ℝ := if a = 1 then 1 else if a = 2 then -1 else 0

variable (X : I → E) (w : I → Fin 3)

/- A is the absolute mass on fixed letters minus the mass on free
letters. B is the signed excess in one orientation. A is even and B is
superadditive. Both are positively homogeneous and B ≤ A. -/
private def A (h : E) : ℝ :=
  ∑ i, if w i = 0 then -|ev (X i) h| else |ev (X i) h|

private def B (h : E) : ℝ :=
  ∑ i, if w i = 0 then -|ev (X i) h| else -(decode (w i) * ev (X i) h)

private def D (t : ℝ) (h : E) : ℝ := (1-t) * A X w h + t * B X w h

private lemma B_le (h : E) : B X w h ≤ A X w h := by
  refine sum_le_sum fun i _ => ?_
  generalize w i = a
  fin_cases a <;> simp [decode, neg_le_abs, le_abs_self]

@[simp] private lemma A_neg (h : E) : A X w (-h) = A X w h := by simp [A]

private lemma B_add (h z : E) : B X w h + B X w z ≤ B X w (h + z) := by
  unfold B
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [ev_add]
  by_cases a : w i = 0
  · simp only [a, if_true]
    linarith only [abs_add_le (ev (X i) h) (ev (X i) z)]
  · simp only [a, if_false]
    exact le_of_eq (by ring)

private lemma A_mul (a : ℝ) (h : E) : A X w (a • h) = |a| * A X w h := by
  unfold A
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp [ev_smul, abs_mul, mul_ite]

private lemma B_mul {a : ℝ} (ha : 0 ≤ a) (h : E) : B X w (a • h) = a * B X w h := by
  unfold B
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [ev_smul, abs_mul, abs_of_nonneg ha, mul_ite, mul_neg]
  split <;> ring

private lemma D_mul {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (h : E) :
    D X w t (a • h) = a * D X w t h := by
  unfold D
  rw [A_mul, abs_of_nonneg ha, B_mul X w ha]
  ring

private lemma D_range {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h : E) :
    B X w h ≤ D X w t h ∧ D X w t h ≤ A X w h := by
  unfold D
  have ha := B_le X w h
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr ha)]
  · linarith only [mul_nonneg ht.1.le (sub_nonneg.mpr ha)]

private def signOf (x : ℝ) : Bool := decide (0 < x)
private def signVal (b : Bool) : ℝ := if b then 1 else -1

/- For a fixed sign pattern the interpolated score is linear. The
coefficient of each projected coordinate lies in [-1,1]. Its position
at either endpoint or in the interior encodes a cyclic shift. -/
private def coeff (t : ℝ) (s : Bool) (a : Fin 3) : ℝ :=
  if a = 0 then -signVal s else (1-t)*signVal s - t*decode a

private def form (t : ℝ) (σ : I → Bool) (h : E) : ℝ :=
  ∑ i, coeff t (σ i) (w i) * ev (X i) h

private lemma form_add (t : ℝ) (σ : I → Bool) (h z : E) :
    form X w t σ (h + z) = form X w t σ h + form X w t σ z := by
  simp [form, mul_add, sum_add_distrib]

private lemma form_mul (t : ℝ) (σ : I → Bool) (a : ℝ) (h : E) :
    form X w t σ (a • h) = a * form X w t σ h := by
  unfold form
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [ev_smul, mul_left_comm]

private def Fits (h : E) (σ : I → Bool) : Prop :=
  ∀ i, ev (X i) h ≠ 0 → σ i = signOf (ev (X i) h)

private lemma form_D {h : E} {σ : I → Bool} (fit : Fits X h σ) (t : ℝ) :
    form X w t σ h = D X w t h := by
  unfold D A B form
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have s : signVal (σ i) * ev (X i) h = |ev (X i) h| := by
    rcases lt_trichotomy (ev (X i) h) 0 with hi|hi|hi
    · simp [fit i hi.ne, signOf, signVal, hi.not_gt, abs_of_neg hi]
    · simp [hi]
    · simp [fit i hi.ne', signOf, signVal, hi, abs_of_pos hi]
  rw [← s]
  unfold coeff
  split <;> ring

/- Each nonzero vector defines a line through the origin. Keep one
representative for each ray of these lines. Parallel columns are allowed. -/
private def Spans : Prop := ∀ h : E, (∀ i, ev (X i) h = 0) → h = 0
private def Wall (h : E) : Prop := ∃ i, X i ≠ 0 ∧ ev (X i) h = 0

private def rays : Finset E :=
  ((univ : Finset (I × Bool)).image fun p =>
    if p.2 then rot (X p.1) else -rot (X p.1)).erase 0

private lemma of_ray {h : E} (hh : h ∈ rays X) : h ≠ 0 ∧ Wall X h := by
  obtain ⟨hn,hi⟩ := mem_erase.mp hh
  refine ⟨hn, ?_⟩
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp hi
  refine ⟨j,?_,?_⟩
  · intro hj
    apply hn
    cases b <;> simp [hj,rot]
  · cases b <;> simp

private lemma ray_rep {h : E} (hn : h ≠ 0) (hw : Wall X h) :
    ∃ r ∈ rays X, ∃ a : ℝ, 0 < a ∧ h = a • r := by
  obtain ⟨i,hi,hx⟩ := hw
  obtain ⟨b,rfl⟩ := perp_line hi hx
  rcases lt_trichotomy b 0 with hb|hb|hb
  · refine ⟨-rot (X i), mem_erase.mpr ⟨neg_ne_zero.mpr (rot_ne hi),
      mem_image.mpr ⟨(i,false),mem_univ _,rfl⟩⟩, -b, neg_pos.mpr hb, by simp⟩
  · simp [hb] at hn
  · refine ⟨rot (X i), mem_erase.mpr ⟨rot_ne hi,
      mem_image.mpr ⟨(i,true),mem_univ _,rfl⟩⟩, b, hb, rfl⟩

private lemma has_ray (sp : Spans X) : (rays X).Nonempty := by
  have h : ∃ i, X i ≠ 0 := by
    by_contra! h
    have := sp (1,0) (by simp [h])
    simp at this
  obtain ⟨i,hi⟩ := h
  exact ⟨rot (X i), mem_erase.mpr ⟨rot_ne hi,mem_image.mpr ⟨(i,true),mem_univ _,rfl⟩⟩⟩

private def nextSign (h y : E) (i : I) : Bool :=
  if ev (X i) h = 0 then signOf (ev (X i) y) else signOf (ev (X i) h)

omit [Fintype I] in
private lemma fits_next (h y : E) : Fits X h (nextSign X h y) :=
  fun i hi => by simp [nextSign, hi]

private lemma scaleSign {a : ℝ} (ha : 0 < a) (b : ℝ) :
    signOf (a * b) = signOf b := by
  simp [signOf, mul_pos_iff_of_pos_left ha]

private lemma same_sign {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 0 ≤ a*b) :
    signOf a = signOf b := by
  rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with k|k
  · simp [signOf,h.not_gt,k.not_gt]
  · exact (hab.not_gt (mul_neg_of_neg_of_pos h k)).elim
  · exact (hab.not_gt (mul_neg_of_pos_of_neg h k)).elim
  · simp [signOf,h,k]

/- Walk along y until the first coordinate reaches zero. A whole
group of coordinates may tie for the first crossing. -/
private lemma first_cross {h y : E} (cross : ∃ i, ev (X i) h * ev (X i) y < 0) :
    ∃ a : ℝ, 0 < a ∧ Wall X (h + a • y) ∧ Fits X (h + a • y) (nextSign X h y) := by
  let r := fun i => -ev (X i) h / ev (X i) y
  let J := univ.filter fun i => ev (X i) h * ev (X i) y < 0
  obtain ⟨j,hj⟩ := cross
  obtain ⟨i,hi,hl⟩ := exists_min_image J r ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have a := (mem_filter.mp hi).2
  have bi : ev (X i) y ≠ 0 := right_ne_zero_of_mul a.ne
  have rp : 0 < r i := by
    rcases mul_neg_iff.mp a with c|c
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos c.1) c.2
    · exact div_pos (neg_pos.mpr c.1) c.2
  refine ⟨r i,rp,⟨i, ?_,?_⟩,?_⟩
  · intro hx; simp [hx] at a
  · simp [r, div_mul_cancel₀ _ bi]
  · intro k hk
    simp only [ev_add,ev_smul] at hk ⊢
    unfold nextSign
    split
    next e => simp [e, scaleSign rp]
    next e =>
      apply same_sign e hk
      by_contra! hneg
      have hp : ev (X k) h * ev (X k) y < 0 := by
        by_contra! hn
        nlinarith only [hneg, mul_nonneg rp.le hn, sq_nonneg (ev (X k) h)]
      have b := hl k (mem_filter.mpr ⟨mem_univ _,hp⟩)
      rcases mul_neg_iff.mp hp with c|c
      · have bb := (le_div_iff_of_neg c.2).mp b
        exact (mul_nonneg c.1.le (by linarith only [bb] : 0 ≤ ev (X k) h + r i * ev (X k) y)).not_gt hneg
      · have bb := (le_div_iff₀ c.2).mp b
        exact (mul_nonneg_of_nonpos_of_nonpos c.1.le (by linarith only [bb] :
          ev (X k) h + r i * ev (X k) y ≤ 0)).not_gt hneg

/- Check a homogeneous linear inequality on the rays in a closed
half-plane. Its boundary is one of the arrangement lines. Take d = 0
for a global inequality. From a violating point, examine the two
directions parallel to the boundary until the first crossing. -/
private lemma bound_rays (sp : Spans X) {z d : E} (hz : z ∈ rays X) (dz : ev d z = 0)
    (c t : ℝ) (hr : ∀ r ∈ rays X, 0 ≤ ev d r → c * D X w t r ≤ 0) :
    ∀ h, 0 ≤ ev d h → c * D X w t h ≤ 0 := by
  have wall : ∀ h, Wall X h → 0 ≤ ev d h → c * D X w t h ≤ 0 := by
    intro h hw hh
    by_cases hn : h = 0
    · simp [hn,D,A,B]
    obtain ⟨r,ir,a,ha,rfl⟩ := ray_rep X hn hw
    rw [ev_smul] at hh
    have hr' := hr r ir ((mul_nonneg_iff_of_pos_left ha).mp hh)
    rw [D_mul X w ha.le, mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le hr'
  intro h hh
  by_contra! high
  have nw : ¬Wall X h := fun hw => high.not_ge (wall h hw hh)
  have strict (i : I) (hi : X i ≠ 0) : ev (X i) h ≠ 0 := fun e => nw ⟨i,hi,e⟩
  let σ := fun i => signOf (ev (X i) h)
  have H : form X w t σ h = D X w t h := form_D X w (fun _ _ => rfl) t
  have side (y : E) (wy : Wall X y) (dy : ev d y = 0) :
      c * form X w t σ y ≤ 0 ∧
      ((∃ i, ev (X i) h * ev (X i) y < 0) → c * form X w t σ y < 0) := by
    by_cases hit : ∃ i, ev (X i) h * ev (X i) y < 0
    · obtain ⟨b,hb,hw,hf⟩ := first_cross X hit
      have fits : Fits X (h + b • y) σ := by
        intro i hi
        have ne : X i ≠ 0 := fun e => by simp [e] at hi
        simpa [nextSign,strict i ne,σ] using hf i hi
      have val := wall _ hw (by simpa [dy] using hh)
      rw [← form_D X w fits, form_add, form_mul, H] at val
      have neg : c * form X w t σ y < 0 := by
        by_contra! hn
        nlinarith only [mul_nonneg hb.le hn,val,high]
      exact ⟨neg.le,fun _ => neg⟩
    · have fits : Fits X y σ := by
        intro i hi
        have ne : X i ≠ 0 := fun e => by simp [e] at hi
        exact same_sign (strict i ne) hi (not_lt.mp fun g => hit ⟨i,g⟩)
      rw [form_D X w fits]
      exact ⟨wall _ wy dy.ge, fun p => (hit p).elim⟩
  obtain ⟨nz,wz⟩ := of_ray X hz
  have l := side z wz dz
  have r := side (-z) (by obtain ⟨i,a,b⟩ := wz; exact ⟨i,a,by simp [b]⟩) (by simp [dz])
  have neg : form X w t σ (-z) = -form X w t σ z := by simp [form,sum_neg_distrib]
  have zero : c * form X w t σ z = 0 := by linarith only [l.1,r.1,congrArg (c * ·) neg]
  have ex : ∃ i, ev (X i) z ≠ 0 := by
    by_contra! hn
    exact nz (sp z hn)
  obtain ⟨i,hi⟩ := ex
  have ne : X i ≠ 0 := fun e => by simp [e] at hi
  rcases (mul_ne_zero (strict i ne) hi).lt_or_gt with hp|hp
  · exact zero.not_lt (l.2 ⟨i,hp⟩)
  · have bad := r.2 ⟨i,by simpa using hp⟩
    rw [neg,mul_neg,zero,neg_zero] at bad
    exact (lt_irrefl _) bad

open Filter Topology

/- Test an extremum along each ray starting at h. The choice of a
small enough step can depend on the direction. -/
private def Local (s t : ℝ) (h : E) : Prop :=
  ∀ y : E, ∀ᶠ a : ℝ in 𝓝[>] 0, s * D X w t (h + a • y) ≤ 0

private def Peak : Prop :=
  ∃ h : E, h ≠ 0 ∧ Wall X h ∧ ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
    D X w t h = 0 ∧ ∃ s : ℝ, s ≠ 0 ∧ Local X w s t h

private lemma eventually_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < x + a*y := by
  have h : ContinuousAt (fun a : ℝ => x + a*y) 0 := by fun_prop
  exact (h.continuousWithinAt (s := Set.Ioi 0)).eventually
    (eventually_gt_nhds (by simpa using hx : 0 < (fun a : ℝ => x + a*y) 0))

private lemma eventually_fit (h y : E) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Fits X (h + a • y) (nextSign X h y) := by
  unfold Fits
  refine eventually_all.mpr fun i => ?_
  rcases lt_trichotomy (ev (X i) h) 0 with e|e|e
  · filter_upwards [eventually_pos (neg_pos.mpr e) (-ev (X i) y)] with a ha
    have n : ¬ 0 < ev (X i) h + a * ev (X i) y := by linarith only [ha]
    simp [nextSign, e.ne,signOf,e.not_gt,n]
  · filter_upwards [self_mem_nhdsWithin] with a ha
    simp [nextSign,e,scaleSign (show 0 < a from ha)]
  · filter_upwards [eventually_pos e (ev (X i) y)] with a ha
    simp [nextSign,e.ne',signOf,e,ha]

private lemma slope {s t : ℝ} {h : E} (zero : D X w t h = 0)
    (loc : Local X w s t h) (y : E) :
    s * form X w t (nextSign X h y) y ≤ 0 := by
  obtain ⟨a,⟨ha,hf⟩,le⟩ := ((eventually_mem_nhdsWithin.and (eventually_fit X h y)).and (loc y)).exists
  rw [← form_D X w hf, form_add, form_mul, form_D X w (fits_next X h y), zero,
    zero_add,mul_left_comm] at le
  exact nonpos_of_mul_nonpos_right le (show 0 < a from ha)

private lemma from_ray {r : E} (hr : r ∈ rays X) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ze : D X w t r = 0) {s : ℝ} (hs : s ≠ 0) (loc : Local X w s t r) : Peak X w :=
  ⟨r,(of_ray X hr).1,(of_ray X hr).2,t,ht,ze,s,hs,loc⟩

private lemma global_zero (sp : Spans X) {h : E} (nh : h ≠ 0) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ze : D X w t h = 0)
    (un : ∀ x, D X w t x ≤ 0) : Peak X w := by
  have loc (x : E) : Local X w 1 t x := fun y =>
    Eventually.of_forall fun a => by simpa using un (x + a • y)
  by_cases hw : Wall X h
  · exact ⟨h,nh,hw,t,ht,ze,1,one_ne_zero,loc h⟩
  have neq (i : I) (hi : X i ≠ 0) : ev (X i) h ≠ 0 := fun e => hw ⟨i,hi,e⟩
  let σ := fun i => signOf (ev (X i) h)
  have sl (u : E) : form X w t σ u ≤ 0 := by
    have eq : form X w t σ u = form X w t (nextSign X h u) u := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : X i = 0
      · simp [hi]
      · simp [σ,nextSign,neq i hi]
    rw [eq]
    simpa using slope X w ze (loc h) u
  obtain ⟨z,hz⟩ := has_ray X sp
  have zero (y : E) (hy : Wall X y) (hit : ∃ i, ev (X i) h * ev (X i) y < 0) :
      Peak X w := by
    obtain ⟨b,hb,hk,hf⟩ := first_cross X hit
    have ne : h + b • y ≠ 0 := by
      intro e
      obtain ⟨i,hi,eq⟩ := hy
      have := congrArg (ev (X i)) e
      simp [eq,neq i hi] at this
    have fits : Fits X (h + b • y) σ := by
      intro i hi
      have xi : X i ≠ 0 := fun e => by simp [e] at hi
      simpa [nextSign,neq i xi,σ] using hf i hi
    refine ⟨_,ne,hk,t,ht,?_,1,one_ne_zero,loc _⟩
    have H : form X w t σ h = 0 := (form_D X w (fun _ _ => rfl) t).trans ze
    have N : form X w t σ (-y) = -form X w t σ y := by simp [form,sum_neg_distrib]
    have Y : form X w t σ y = 0 := by linarith only [N,sl y,sl (-y)]
    rw [← form_D X w fits, form_add, form_mul, H, Y, mul_zero,add_zero]
  obtain ⟨nz,wz⟩ := of_ray X hz
  have ex : ∃ i, ev (X i) z ≠ 0 := by
    by_contra! e
    exact nz (sp z e)
  obtain ⟨i,hi⟩ := ex
  have ne : X i ≠ 0 := fun e => by simp [e] at hi
  rcases (mul_ne_zero (neq i ne) hi).lt_or_gt with hp|hp
  · exact zero z wz ⟨i,hp⟩
  · exact zero (-z) (by obtain ⟨i,a,b⟩ := wz; exact ⟨i,a,by simp [b]⟩) ⟨i,by simpa using hp⟩

private def ratio (h : E) : ℝ := A X w h / (A X w h - B X w h)

private lemma ratio_info {h : E} (ha : 0 < A X w h) (hb : B X w h < 0) :
    ratio X w h ∈ Set.Ioo (0 : ℝ) 1 ∧ D X w (ratio X w h) h = 0 := by
  have hp : 0 < A X w h - B X w h := by linarith
  refine ⟨⟨div_pos ha hp, (div_lt_one hp).mpr (by linarith)⟩,?_⟩
  unfold D ratio
  have c := div_mul_cancel₀ (A X w h) hp.ne'
  linarith only [c]

private lemma D_anti {t a : ℝ} (le : t ≤ a) (h : E) : D X w a h ≤ D X w t h := by
  unfold D
  linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (B_le X w h))]

/- If A is positive on every ray, increase t to the first time
a ray reaches zero. This gives a minimum of zero. -/
private lemma positive_case (sp : Spans X) {u : E} (ub : B X w u < 0)
    (allA : ∀ r ∈ rays X, 0 < A X w r) : Peak X w := by
  obtain ⟨z,hz⟩ := has_ray X sp
  let S := (rays X).filter fun h => B X w h < 0
  have ne : S.Nonempty := by
    by_contra hn
    have hi := bound_rays X w sp hz (zero_ev z) (-1) 1 (by
      intro r hr _
      have hb : 0 ≤ B X w r := le_of_not_gt fun e => hn ⟨r,mem_filter.mpr ⟨hr,e⟩⟩
      simpa [D] using hb) u (zero_ev u).ge
    simp [D,ub.not_ge] at hi
  obtain ⟨r,hr,mn⟩ := exists_min_image S (ratio X w) ne
  obtain ⟨ir,br⟩ := mem_filter.mp hr
  obtain ⟨ht,zero⟩ := ratio_info X w (allA r ir) br
  have all := bound_rays X w sp hz (zero_ev z) (-1) (ratio X w r) (by
    intro q iq _
    rw [neg_one_mul,neg_nonpos]
    rcases lt_or_ge (B X w q) 0 with b|b
    · rw [← (ratio_info X w (allA q iq) b).2]
      exact D_anti X w (mn q (mem_filter.mpr ⟨iq,b⟩)) q
    · exact b.trans (D_range X w ht q).1)
  exact from_ray X w ir ht zero (neg_ne_zero.mpr one_ne_zero)
    (fun y => Eventually.of_forall fun a => all _ (zero_ev _).ge)

/- On a half-plane with nonpositive A on its boundary, look instead
at the last zero of a ray starting positive. This gives a maximum
unless a point on that side still has B nonnegative. -/
private lemma on_side (sp : Spans X) {d z x : E} (hz : z ∈ rays X)
    (dz : ev d z = 0) (hd : d ≠ 0) (az : A X w z ≤ 0)
    (ix : x ∈ rays X) (ax : 0 < A X w x) (dx : 0 < ev d x) (np : ¬ Peak X w) :
    ∃ r, 0 < ev d r ∧ 0 ≤ B X w r := by
  by_contra! bad
  let S := (rays X).filter fun r => 0 < ev d r ∧ 0 < A X w r
  obtain ⟨r,hr,mx⟩ := exists_max_image S (ratio X w) ⟨x,mem_filter.mpr ⟨ix,dx,ax⟩⟩
  obtain ⟨ir,dr,ar⟩ := mem_filter.mp hr
  obtain ⟨ht,zero⟩ := ratio_info X w ar (bad r dr)
  have all := bound_rays X w sp hz dz 1 (ratio X w r) (by
    intro q iq dq
    rw [one_mul]
    rcases le_or_gt (A X w q) 0 with a|a
    · exact (D_range X w ht q).2.trans a
    have p : 0 < ev d q := by
      apply lt_of_le_of_ne dq
      intro en
      obtain ⟨b,eb⟩ := perp_line hd en.symm
      obtain ⟨c,ec⟩ := perp_line hd dz
      have nz := (of_ray X hz).1
      have nc : c ≠ 0 := by intro eq; simp [eq] at ec; exact nz ec
      have e : q = (b/c) • z := by rw [eb,ec,smul_smul,div_mul_cancel₀ _ nc]
      rw [e,A_mul] at a
      exact a.not_ge (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) az)
    rw [← (ratio_info X w a (bad q p)).2]
    exact D_anti X w (mx q (mem_filter.mpr ⟨iq,p,a⟩)) q)
  apply np
  refine from_ray X w ir ht zero one_ne_zero fun y => ?_
  filter_upwards [eventually_pos dr (ev d y)] with b hb
  exact all _ (by simpa using hb.le)

private lemma along {d h y : E} (hd : d ≠ 0) (nh : h ≠ 0)
    (dh : ev d h = 0) (dy : ev d y = 0) : ∃ a : ℝ, y = a • h := by
  obtain ⟨c,ec⟩ := perp_line hd dh
  obtain ⟨b,eb⟩ := perp_line hd dy
  have nc : c ≠ 0 := by intro eq; simp [eq] at ec; exact nh ec
  exact ⟨b/c, by rw [eb,ec,smul_smul,div_mul_cancel₀ _ nc]⟩

private lemma enter {u d : E} (bu : 0 ≤ B X w u) (nu : B X w (-u) < 0)
    {l r : E} (dl : 0 < ev d l) (dr : ev d r < 0) (bl : 0 ≤ B X w l) (br : 0 ≤ B X w r) :
    ∃ h : E, h ≠ 0 ∧ ev d h = 0 ∧ 0 ≤ B X w h := by
  obtain ⟨y,by',ny,sg⟩ : ∃ y, 0 ≤ B X w y ∧ ev d y ≠ 0 ∧ 0 ≤ (-ev d u) / ev d y := by
    rcases le_total (ev d u) 0 with e|e
    · exact ⟨l,bl,dl.ne',div_nonneg (neg_nonneg.mpr e) dl.le⟩
    · exact ⟨r,br,dr.ne,div_nonneg_of_nonpos (neg_nonpos.mpr e) dr.le⟩
  let a := (-ev d u) / ev d y
  have ha : 0 ≤ B X w (a • y) := by rw [B_mul X w sg]; exact mul_nonneg sg by'
  refine ⟨u + a • y,?_,by simp [a,div_mul_cancel₀ _ ny],
    (add_nonneg bu ha).trans (B_add X w u (a • y))⟩
  intro e
  rw [eq_neg_of_add_eq_zero_right e] at ha
  exact nu.not_ge ha

/- A failing row and a suitable opposite-side point give a nonzero
boundary point with B nonnegative. At that point A and B must both
vanish. Superadditivity keeps B nonnegative in each direction locally. -/
private lemma cone {d z : E} (hz : z ∈ rays X) (dz : ev d z = 0)
    (hd : d ≠ 0) (az : A X w z ≤ 0) {u : E} (bu : 0 ≤ B X w u) (nu : B X w (-u) < 0)
    {l r : E} (dl : 0 < ev d l) (dr : ev d r < 0) (bl : 0 ≤ B X w l) (br : 0 ≤ B X w r) :
    Peak X w := by
  obtain ⟨h,nh,dh,bh⟩ := enter X w bu nu dl dr bl br
  obtain ⟨nz,i,xi,zi⟩ := of_ray X hz
  obtain ⟨b,e⟩ := along hd nz dz dh
  have ah : A X w h ≤ 0 := by
    rw [e,A_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) az
  have th : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have eq := D_range X w th h
  refine ⟨h,nh,⟨i,xi,by rw [e,ev_smul,zi,mul_zero]⟩,1/2,th,le_antisymm (eq.2.trans ah)
    (bh.trans eq.1),-1,neg_ne_zero.mpr one_ne_zero,?_⟩
  intro y
  obtain ⟨v,bv,nv,sg⟩ : ∃ v, 0 ≤ B X w v ∧ ev d v ≠ 0 ∧ 0 ≤ ev d y / ev d v := by
    rcases le_total 0 (ev d y) with g|g
    · exact ⟨l,bl,dl.ne',div_nonneg g dl.le⟩
    · exact ⟨r,br,dr.ne,div_nonneg_of_nonpos g dr.le⟩
  let m := ev d y / ev d v
  let k := m • v
  have bk : 0 ≤ B X w k := by
    unfold k
    rw [B_mul X w sg]
    exact mul_nonneg sg bv
  obtain ⟨q,hq⟩ := along hd nh dh (show ev d (y + -k) = 0 by simp [k,m,div_mul_cancel₀ _ nv])
  have yy : y = q • h + k := by rw [← hq,add_assoc,neg_add_cancel,add_zero]
  filter_upwards [eventually_pos one_pos q,self_mem_nhdsWithin] with a ha hp
  have ap : 0 < a := hp
  have te : h + a • y = (1 + a*q) • h + a • k := by
    rw [yy,smul_add,add_smul,one_smul,mul_smul,add_assoc]
  rw [neg_one_mul,neg_nonpos,te]
  apply le_trans _ (D_range X w th _).1
  apply le_trans _ (B_add X w _ _)
  rw [B_mul X w ha.le,B_mul X w ap.le]
  exact add_nonneg (mul_nonneg ha.le bh) (mul_nonneg ap.le bk)

private lemma find_peak (sp : Spans X) {u : E} (bu : 0 ≤ B X w u) (nu : B X w (-u) < 0) :
    Peak X w := by
  by_cases all : ∀ r ∈ rays X, 0 < A X w r
  · exact positive_case X w sp nu all
  push Not at all
  obtain ⟨z,hz,az⟩ := all
  by_cases non : ∀ r ∈ rays X, A X w r ≤ 0
  · have th : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have b := bound_rays X w sp hz (zero_ev z) 1 (1/2) (by
      intro r hr _
      rw [one_mul]
      exact (D_range X w th r).2.trans (non r hr))
    have un (x : E) : D X w (1/2) x ≤ 0 := by simpa using b x (zero_ev x).ge
    have nn : u ≠ 0 := by intro e; simp [e,B] at nu
    exact global_zero X w sp nn th (le_antisymm (un u) (bu.trans (D_range X w th u).1)) un
  push Not at non
  obtain ⟨x,hx,ax⟩ := non
  have nz := (of_ray X hz).1
  have hd := rot_ne nz
  have dz : ev (rot z) z = 0 := by simp [ev,rot]; ring
  have nx : ev (rot z) x ≠ 0 := by
    intro e
    obtain ⟨a,eq⟩ := along hd nz dz e
    rw [eq,A_mul] at ax
    exact ax.not_ge (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) az)
  obtain ⟨d,nd,dz',dx⟩ : ∃ d : E, d ≠ 0 ∧ ev d z = 0 ∧ 0 < ev d x := by
    rcases nx.lt_or_gt with e|e
    · refine ⟨-rot z,neg_ne_zero.mpr hd,?_,?_⟩
      · simp [ev,rot];ring
      · have h : ev (-rot z) x = -ev (rot z) x := by simp [ev];ring
        rw [h]
        exact neg_pos.mpr e
    · exact ⟨rot z,hd,dz,e⟩
  by_contra np
  obtain ⟨l,dl,bl⟩ := on_side X w sp hz dz' nd az hx ax dx np
  have sides (h : E) : ev (-d) h = -ev d h := by simp [ev]; ring
  have dz'' : ev (-d) z = 0 := by rw [sides,dz',neg_zero]
  have negx : -x ∈ rays X := by
    obtain ⟨nen,mem⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨neg_ne_zero.mpr nen,?_⟩
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨(j,!b),mem_univ _,by cases b <;> simp⟩
  obtain ⟨r,dr,br⟩ := on_side X w sp hz dz'' (neg_ne_zero.mpr nd) az negx
    (by simpa using ax) (by simpa [sides] using dx) np
  rw [sides,neg_pos] at dr
  exact np (cone X w hz dz' nd az bu nu dl dr bl br)

/- The signs on the two sides of a ray differ precisely at the active
tied coordinates. Flip them in the fixed index order. -/

private def pos (i : I) := ((Fintype.equivFin I) i).val

private lemma pos_inj : Function.Injective (pos (I := I)) :=
  fun _ _ h => (Fintype.equivFin I).injective (Fin.ext h)

private def sweep (h : E) (k : ℕ) (i : I) : Bool :=
  if pos i < k then nextSign X h (rot h) i else nextSign X h (-rot h) i

private lemma sweep_fit (h : E) (k : ℕ) : Fits X h (sweep X h k) :=
  fun i hi => by simp [sweep,nextSign,hi]

private lemma sweep_other (h : E) {i j : I} (e : j ≠ i) :
    sweep X h (pos i) j = sweep X h (pos i + 1) j := by
  have neq : pos j ≠ pos i := fun x => e (pos_inj x)
  unfold sweep
  split_ifs <;> first | rfl | omega

private lemma sweep_changed {h : E} {k : ℕ}
    (ch : sweep X h k ≠ sweep X h (k+1)) :
    ∃ i, pos i = k ∧ X i ≠ 0 ∧ ev (X i) h = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ch
  have p : pos i = k := by
    by_contra e
    apply hi
    unfold sweep
    split_ifs <;> first | rfl | omega
  refine ⟨i,p,?_,?_⟩
  · intro a
    simp [sweep,nextSign,a] at hi
  · by_contra n
    simp [sweep,nextSign,n] at hi

private lemma chain_zero (f : ℕ → ℝ) (n : ℕ) (ends : f 0 * f n ≤ 0)
    (steps : ∀ k, f k ≠ f (k+1) → 0 < f k * f (k+1)) : ∀ k, f k = 0 := by
  have aux (k : ℕ) : f k = f 0 ∨ 0 < f 0 * f k := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      by_cases e : f k = f (k+1)
      · rwa [← e]
      have a := steps k e
      right
      rcases ih with l|l
      · rwa [← l]
      · rcases mul_pos_iff.mp l with g|g <;> rcases mul_pos_iff.mp a with b|b
        · exact mul_pos g.1 b.2
        · exact (g.2.not_gt b.1).elim
        · exact (b.1.not_gt g.2).elim
        · exact mul_pos_of_neg_of_neg g.1 b.2
  have z : f 0 = 0 := by
    rcases aux n with l|l
    · rw [l] at ends
      nlinarith only [ends]
    · exact (ends.not_gt l).elim
  intro k
  simpa [z] using aux k

/- At the extremum the left and right slopes bracket zero. Some
single-coordinate switch also brackets zero, including flat segments. -/
private lemma bracket {h : E} (hw : Wall X h) {t : ℝ} (zero : D X w t h = 0)
    {s : ℝ} (ns : s ≠ 0) (loc : Local X w s t h) :
    ∃ i, X i ≠ 0 ∧ ev (X i) h = 0 ∧
      form X w t (sweep X h (pos i)) (rot h) *
        form X w t (sweep X h (pos i + 1)) (rot h) ≤ 0 := by
  let f := fun k => form X w t (sweep X h k) (rot h)
  have l : 0 ≤ s * f 0 := by
    have e : sweep X h 0 = nextSign X h (-rot h) := by funext i; simp [sweep]
    have g : form X w t (nextSign X h (-rot h)) (-rot h) = -(f 0) := by
      simp [f,e,form,sum_neg_distrib]
    have a := slope X w zero loc (-rot h)
    rwa [g,mul_neg,neg_nonpos] at a
  have r : s * f (Fintype.card I) ≤ 0 := by
    have e : sweep X h (Fintype.card I) = nextSign X h (rot h) := by
      funext i
      have p : pos i < Fintype.card I := ((Fintype.equivFin I) i).isLt
      simp [sweep,p]
    simpa [f,e] using slope X w zero loc (rot h)
  have ends : f 0 * f (Fintype.card I) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero ns)
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos l r]
  by_contra! bad
  have all := chain_zero f _ ends (by
    intro k ne
    have diff : sweep X h k ≠ sweep X h (k+1) := fun e =>
      ne (congrArg (fun τ => form X w t τ (rot h)) e)
    obtain ⟨i,rfl,ni,ei⟩ := sweep_changed X diff
    exact bad i ni ei)
  obtain ⟨i,ni,ei⟩ := hw
  have bp : 0 < f (pos i) * f (pos i+1) := bad i ni ei
  simp [all] at bp

private lemma mix_nums {l r : ℝ} (e : l * r ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a*l + b*r = 0 := by
  have aux (x y : ℝ) (u : x < 0) (v : 0 < y) :
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a*x + b*y = 0 := by
    have g : 0 < y-x := by linarith
    refine ⟨y/(y-x), (-x)/(y-x), (div_pos v g).le, (div_pos (neg_pos.mpr u) g).le, ?_, ?_⟩
    · rw [← add_div,div_eq_iff g.ne']
      ring
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
      ring
  by_cases lz : l = 0
  · exact ⟨1,0,zero_le_one,le_rfl,by simp,by simp [lz]⟩
  by_cases rz : r = 0
  · exact ⟨0,1,le_rfl,zero_le_one,by simp,by simp [rz]⟩
  rcases mul_neg_iff.mp (lt_of_le_of_ne e (mul_ne_zero lz rz)) with z|z
  · obtain ⟨a,b,ha,hb,h,he⟩ := aux r l z.2 z.1
    exact ⟨b,a,hb,ha,by rw [add_comm,h],by rw [add_comm,he]⟩
  · exact aux l r z.1 z.2

private def read (c : ℝ) : Fin 3 := if c = 1 then 1 else if c = -1 then 2 else 0

private def twist (s : Bool) (b : Fin 3) : Fin 3 := b + (if s then 2 else 1)

private lemma coeff_info {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (s : Bool) (b : Fin 3) :
    |coeff t s b| ≤ 1 ∧ read (coeff t s b) = twist s b := by
  obtain ⟨l,r⟩ := ht
  cases s <;> fin_cases b <;>
    simp [coeff,read,signVal,decode,abs_le,twist]
  all_goals try split_ifs
  all_goals first | exfalso; linarith | norm_num <;> constructor <;> linarith

private def signed (h : E) : ℝ := ∑ i, decode (w i) * ev (X i) h
private def slack (h : E) : ℝ := ∑ i, if w i = 0 then |ev (X i) h| else 0

private def Good : Prop := ∀ h : E, signed X w h = 0 ∨ |signed X w h| < slack X w h

private lemma B_eq (h : E) : B X w h = -signed X w h - slack X w h := by
  unfold B signed slack
  rw [← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases b : w i = 0 <;> simp [b,decode]

private lemma bad_peak (sp : Spans X) (bad : ¬ Good X w) : Peak X w := by
  unfold Good at bad
  push Not at bad
  obtain ⟨u,ns,hh⟩ := bad
  have neg : signed X w (-u) = -signed X w u := by simp [signed,sum_neg_distrib]
  have e : slack X w (-u) = slack X w u := by simp [slack]
  have nn : 0 ≤ slack X w u := sum_nonneg fun _ _ => by split <;> simp
  rcases ns.lt_or_gt with z|z
  · rw [abs_of_neg z] at hh
    apply find_peak X w sp (u:=u)
    · rw [B_eq]; linarith
    · rw [B_eq,neg,e]; linarith
  · rw [abs_of_pos z] at hh
    apply find_peak X w sp (u:=-u)
    · rw [B_eq,neg,e]; linarith
    · rw [neg_neg,B_eq]; linarith

private lemma err {v : ℝ} (hv : |v| ≤ 1) (x : ℝ) :
    let a := |(decode (read v) - v) * x|
    let b := if read v = 0 then |x| else 0
    a ≤ b ∧ (a ≠ 0 → a < b) := by
  by_cases p : v = 1
  · simp [p,read,decode]
  by_cases n : v = -1
  · have e : read (-1) = 2 := by norm_num [read]
    simp [n,e,decode]
  have e : read v = 0 := by simp [read,p,n]
  have q : |v| < 1 := abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hv).1 (Ne.symm n),
    lt_of_le_of_ne (abs_le.mp hv).2 p⟩
  have d : decode (read v) = 0 := by simp [e,decode]
  dsimp only
  rw [d,zero_sub,abs_mul,abs_neg,e,if_pos rfl]
  constructor
  · exact mul_le_of_le_one_left (abs_nonneg _) hv
  · intro ht
    have xp := (abs_nonneg x).lt_of_ne (Ne.symm (right_ne_zero_of_mul ht))
    exact mul_lt_of_lt_one_left xp q

/- Annihilate the plane with coefficients in [-1,1], then mark
exactly the two endpoints as fixed signs. If the signed sum is
nonzero, some free letter contributes a strict inequality. -/
private lemma solution (z : I → ℝ) (hz : ∀ i, |z i| ≤ 1)
    (row : ∀ h, ∑ i, z i * ev (X i) h = 0) : Good X (fun i => read (z i)) := by
  intro h
  let f := fun i => (decode (read (z i)) - z i) * ev (X i) h
  have eq : signed X (fun i => read (z i)) h = ∑ i, f i := by
    simp [signed,f,sub_mul,sum_sub_distrib,row]
  rw [eq]
  by_cases ze : ∑ i, f i = 0
  · exact Or.inl ze
  right
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (sum_lt_sum (fun i _ => (err (hz i) _).1) ?_)
  have ex : ∃ i, f i ≠ 0 := by
    by_contra! all
    simp [all] at ze
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,mem_univ _,(err (hz i) _).2 (abs_ne_zero.mpr hi)⟩

/- Interpolate the two neighboring coefficients at the pivot only.
The linear expression now vanishes on both h and its quarter-turn. -/
private lemma adjust (p : Peak X w) :
    ∃ (h : E) (i : I) (v : I → Fin 3), h ≠ 0 ∧ X i ≠ 0 ∧ ev (X i) h = 0 ∧
      Good X v ∧ ∀ j, j ≠ i → v j = twist (sweep X h (pos i) j) (w j) := by
  obtain ⟨h,nh,hw,t,ht,zero,s,ns,loc⟩ := p
  obtain ⟨i,xi,hi,br⟩ := bracket X w hw zero ns loc
  let l := sweep X h (pos i)
  let r := sweep X h (pos i + 1)
  obtain ⟨a,b,ha,hb,one,mx⟩ := mix_nums br
  let z := fun j => a * coeff t (l j) (w j) + b * coeff t (r j) (w j)
  have hz (j : I) : |z j| ≤ 1 := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,← one]
    exact add_le_add (mul_le_of_le_one_right ha (coeff_info ht _ _).1)
      (mul_le_of_le_one_right hb (coeff_info ht _ _).1)
  have row (g : E) : ∑ j, z j * ev (X j) g = 0 := by
    have eq : ∑ j, z j * ev (X j) g = a * form X w t l g + b * form X w t r g := by
      simp [form, z, mul_sum,add_mul, sum_add_distrib, mul_assoc]
    have f : form X w t l h = 0 := (form_D X w (sweep_fit X h _) t).trans zero
    have q : form X w t r h = 0 := (form_D X w (sweep_fit X h _) t).trans zero
    have m : a * form X w t l (rot h) + b * form X w t r (rot h) = 0 := mx
    obtain ⟨u,v,e⟩ := expand nh g
    rw [eq,e,form_add,form_add,form_mul,form_mul,form_mul,form_mul,f,q]
    linarith only [congrArg (v * ·) m]
  refine ⟨h,i,fun j => read (z j),nh,xi,hi,solution X z hz row,?_⟩
  intro j hj
  have e : r j = l j := (sweep_other X h hj).symm
  change read (a * coeff t (l j) (w j) + b * coeff t (r j) (w j)) = _
  rw [e,← add_mul,one,one_mul]
  exact (coeff_info ht _ _).2

private def atRay (i : I) (b : Bool) : E := if b then rot (X i) else -rot (X i)

omit [Fintype I] in
private lemma canon {h : E} {i : I} (nh : h ≠ 0) (xi : X i ≠ 0) (hi : ev (X i) h = 0) :
    ∃ b : Bool, ∃ c : ℝ, 0 < c ∧ h = c • atRay X i b := by
  obtain ⟨a,eq⟩ := perp_line xi hi
  rcases lt_trichotomy a 0 with e|e|e
  · exact ⟨false,-a,neg_pos.mpr e,by simp [atRay,eq]⟩
  · simp [e] at eq; exact (nh eq).elim
  · exact ⟨true,a,e,eq⟩

private lemma sweep_scale {a : ℝ} (ha : 0 < a) (h : E) (k : ℕ) :
    sweep X (a • h) k = sweep X h k := by
  have rr : rot (a • h) = a • rot h := by ext <;> simp [rot]
  funext i
  have ne (x : ℝ) : signOf (-(a*x)) = signOf (-x) := by rw [← mul_neg,scaleSign ha]
  simp [sweep,nextSign,rr,scaleSign ha,ha.ne',ne]

/- Recover the input from a good output. A changed word needs
one pivot, one of two rays, and its original pivot letter. An input
that already passes uses the empty option. -/
private abbrev Ticket (I : Type) := Option (I × Bool × Fin 3)

private def Tracks (v : I → Fin 3) (key : Ticket I) : Prop :=
  match key with
  | none => w = v
  | some (i,b,a) =>
      w i = a ∧ ∀ j, j ≠ i → v j = twist (sweep X (atRay X i b) (pos i) j) (w j)

private lemma tracks_unique {w' v : I → Fin 3} {key : Ticket I}
    (h : Tracks X w v key) (h' : Tracks X w' v key) : w = w' := by
  rcases key with _ | ⟨i,b,a⟩
  · exact Eq.trans h (Eq.symm h')
  · simp only [Tracks] at h h'
    funext j
    by_cases e : j = i
    · rw [e,h.1,h'.1]
    · have q := (h.2 j e).symm.trans (h'.2 j e)
      exact add_right_cancel q

private lemma tracks_exists (sp : Spans X) :
    ∃ p : {v : I → Fin 3 // Good X v} × Ticket I, Tracks X w p.1.val p.2 := by
  by_cases g : Good X w
  · exact ⟨(⟨w,g⟩,none),rfl⟩
  obtain ⟨h,i,v,nh,xi,hi,vh,e⟩ := adjust X w (bad_peak X w sp g)
  obtain ⟨b,a,ha,eq⟩ := canon X nh xi hi
  refine ⟨(⟨v,vh⟩,some (i,b,w i)),rfl,?_⟩
  rw [eq] at e
  simpa [sweep_scale X ha] using e

private lemma count_good (sp : Spans X) :
    3 ^ Fintype.card I ≤ Nat.card {v : I → Fin 3 // Good X v} * (6 * Fintype.card I + 1) := by
  choose f hf using fun u : I → Fin 3 => tracks_exists X u sp
  have inj : Function.Injective f := by
    intro u v e
    have a := hf u
    rw [e] at a
    exact tracks_unique X u a (hf v)
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at le
  have c : Fintype.card (Ticket I) = 6 * Fintype.card I + 1 := by
    simp [Ticket, Fintype.card_option]; ring
  rw [Nat.card_eq_fintype_card]
  rwa [c] at le

/- Return from the plane to the given family of rows. -/

open Module

variable [DecidableEq I]

private abbrev Row (I : Type) := Module.Dual ℝ (I → ℝ)

private lemma columns (g : Row I) (x : I → ℝ) :
    g x = ∑ i, x i * g (Pi.single i 1) := by
  conv => lhs; rw [← LinearMap.sum_single_apply (fun _ : I => ℝ) x,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 := by
    rw [← Pi.single_smul]
    simp
  rw [e,map_smul,smul_eq_mul]

variable {M : Submodule ℝ (Row I)} (b : Module.Basis (Fin 2) ℝ M)

private def vec (i : I) : E := ((b 0).val (Pi.single i 1), (b 1).val (Pi.single i 1))

private def combine (h : E) : M := h.1 • b 0 + h.2 • b 1

omit [Fintype I] in
private lemma combine_ev (h : E) (i : I) :
    (combine b h).val (Pi.single i 1) = ev (vec b i) h := by
  simp [combine,ev,vec,mul_comm]

private lemma vec_spans : Spans (vec b) := by
  intro h hh
  have e : combine b h = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rw [columns]
    simp [combine_ev,hh]
  have ee := congrArg b.repr e
  have g (i : Fin 2) := DFunLike.congr_fun ee i
  exact Prod.ext (by simpa [combine,Finsupp.single_apply] using g 0)
    (by simpa [combine,Finsupp.single_apply] using g 1)

private def tests (C : Finset (Row I)) : Set (I → Fin 3) :=
  {v | ∀ g ∈ C, g (fun i => decode (v i)) = 0 ∨
    |g (fun i => decode (v i))| < ∑ i, if v i = 0 then |g (Pi.single i 1)| else 0}

private lemma good_subset (C : Finset (Row I)) (hc : ∀ g ∈ C, g ∈ M) :
    {v | Good (vec b) v} ⊆ tests C := by
  intro v hv g hg
  let y : M := ⟨g,hc g hg⟩
  let h : E := (b.repr y 0,b.repr y 1)
  have e : combine b h = y := by simpa only [Fin.sum_univ_two,combine,h] using b.sum_repr y
  have same (i : I) : g (Pi.single i 1) = ev (vec b i) h := by
    rw [← combine_ev,e]
  rw [columns]
  simp only [same]
  exact hv h

private lemma bound (n m : ℕ) (hn : 2 ≤ n) (hh : 3 ^ n ≤ m * (6*n + 1)) :
    3 ^ (n-2) ≤ (n+1) * m := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 9)
  calc
    3 ^ (n-2) * 9 = 3 ^ n := by
      rw [show 9 = (3 : ℕ) ^ 2 by decide, ← pow_add, Nat.sub_add_cancel hn]
    _ ≤ m * (6*n + 1) := hh
    _ ≤ m * (9*(n+1)) := Nat.mul_le_mul_left m (by omega)
    _ = (n+1)*m*9 := by ring

include b in
private lemma plane_result (C : Finset (Row I)) (hc : ∀ g ∈ C, g ∈ M)
    (hn : 2 ≤ Fintype.card I) :
    3 ^ (Fintype.card I - 2) ≤ (Fintype.card I+1) * (tests C).ncard := by
  have hh := bound _ _ hn (count_good (vec b) (vec_spans b))
  have le := Set.ncard_le_ncard (good_subset b C hc)
  rw [← Nat.card_coe_set_eq] at le
  exact hh.trans (Nat.mul_le_mul_left _ le)

end
end PlanarWords

open PlanarWords

theorem OMA.solution : OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R2.H1 := by
  intro I inst dec M C hc _ hr hn _
  let _ : Module.Free ℝ M := Module.Free.of_divisionRing ℝ M
  let b := Module.finBasisOfFinrankEq ℝ M hr
  rw [hr] at hn ⊢
  exact plane_result b C hc (by omega)

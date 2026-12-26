import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1
import Mathlib

/- Chord lemmas adapted from DavidZag and OMA.FanCycleH2. -/
namespace OMA.CircumradiusHyperbola
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma sq_sum_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases h with h | h
  · exact h (sq_eq_zero_iff.mp ha)
  · exact h (sq_eq_zero_iff.mp hb)

lemma ne_sq_sum_ne_zero {u v : ℝ²} (h : u ≠ v) :
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≠ 0 := by
  apply sq_sum_ne_zero
  by_contra h0
  push Not at h0
  apply h
  exact ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      have H := congrArg (fun z : ℝ² => z 0) h
      have K := congrArg (fun z : ℝ² => z 0) k
      have H1 := congrArg (fun z : ℝ² => z 1) h
      have K1 := congrArg (fun z : ℝ² => z 1) k
      change p 0 + q 0 - a 0 = a 0 at H
      change p 0 + q 0 - b 0 = b 0 at K
      change p 1 + q 1 - a 1 = a 1 at H1
      change p 1 + q 1 - b 1 = b 1 at K1
      exact ext2 (by linarith) (by linarith)
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

lemma four_mem_ne_centers {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {p q x y o₁ o₂ : ℝ²} (c : ℝ)
    (hp : p ∈ X) (hq : q ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hc4 : ({p, q, x, y} : Finset ℝ²).card = 4)
    (h1 : ∀ z ∈ ({p, x, y} : Finset ℝ²), dist z o₁ = c)
    (h2 : ∀ z ∈ ({q, x, y} : Finset ℝ²), dist z o₂ = c) : o₁ ≠ o₂ := by
  intro e
  subst e
  apply hNF (↑({p, q, x, y} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc4]
  · refine ⟨o₁, c, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)

end OMA.CircumradiusHyperbola

/-! Circumradii in a scaled rectangular hyperbola frame. -/
namespace Erdos827Hyperbola
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Four times the squared radius in standard coordinates, input squared parameters. -/
noncomputable def value (a b c : ℝ) : ℝ := (1+a*b)*(1+b*c)*(1+c*a)/(a*b*c)
noncomputable def ox (a b c : ℝ) : ℝ := (a+b+c+1/(a*b*c))/2
noncomputable def oy (a b c : ℝ) : ℝ := (1/a+1/b+1/c+a*b*c)/2

lemma identity (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    4*((a-ox a b c)^2+(1/a-oy a b c)^2) = value (a^2) (b^2) (c^2) := by
  unfold ox oy value
  field_simp
  <;> ring

lemma rotate (a b c : ℝ) : value a b c = value b c a := by
  unfold value
  ring

/-- Allows translations, rotations, reflections and uniform scaling. -/
def Frame (f : ℝ → ℝ → ℝ²) (k : ℝ) : Prop :=
  ∀ a b c d, dist (f a b) (f c d)^2 = k*((a-c)^2+(b-d)^2)

noncomputable def pt (f : ℝ → ℝ → ℝ²) (t : ℝ) := f t (1/t)

theorem radius_formula {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {f : ℝ → ℝ → ℝ²} {k a b c r : ℝ} (frame : Frame f k)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (sub : {pt f a,pt f b,pt f c} ⊆ X) (three : ({pt f a,pt f b,pt f c} : Finset ℝ²).card = 3)
    (on : OnCircleOfRadius {pt f a,pt f b,pt f c} r) :
    4*r^2 = k*value (a^2) (b^2) (c^2) := by
  let o := f (ox a b c) (oy a b c)
  have aux (u v w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
      (ex : ox u v w = ox a b c) (ey : oy u v w = oy a b c)
      (ev : value (u^2) (v^2) (w^2) = value (a^2) (b^2) (c^2)) :
      4*(dist (pt f u) o)^2 = k*value (a^2) (b^2) (c^2) := by
    unfold pt o
    rw [frame,← ex,← ey,← ev,← identity u v w hu hv hw]
    ring
  have da := aux a b c ha hb hc rfl rfl rfl
  have db := aux b c a hb hc ha (by unfold ox; ring) (by unfold oy; ring) (rotate _ _ _).symm
  have dc := aux c a b hc ha hb (by unfold ox; ring) (by unfold oy; ring) (rotate _ _ _)
  have equ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : 4*u^2 = 4*v^2) : u = v := by
    nlinarith
  have own : OnCircleOfRadius {pt f a,pt f b,pt f c} (dist (pt f a) o) := by
    refine ⟨o,?_⟩
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · rfl
    · exact equ dist_nonneg dist_nonneg (db.trans da.symm)
    · exact equ dist_nonneg dist_nonneg (dc.trans da.symm)
  obtain ⟨col,track,_⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  have tr := track _ sub three
  rw [((tr _).mpr on).symm.trans ((tr _).mpr own)]
  exact da

/-- Shared-chord equalities factor into an antipodal case and a unit product case. -/
theorem shared {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eq : value a b c = value a b d) : c = d ∨ a*b*c*d = 1 := by
  have fac : (1+a*b)*(c-d)*(a*b*c*d-1) = 0 := by
    unfold value at eq
    field_simp at eq
    linear_combination (1+a*b)*eq
  rcases mul_eq_zero.mp fac with h|h
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity)))
  · exact Or.inr (sub_eq_zero.mp h)

lemma expand {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    value a b t = (1+a*b)*t + (a+b)*(1+1/(a*b)) + (1+1/(a*b))/t := by
  unfold value
  field_simp
  <;> ring

/-- Two distinct positive apex values force identical unordered base parameters. -/
theorem apex_unique {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (ac : a ≠ c) (ad : a ≠ d)
    (ex : value a b x = value c d x) (ey : value a b y = value c d y) : x = y := by
  by_contra ne
  rw [expand ha hb hx,expand hc hd hx] at ex
  rw [expand ha hb hy,expand hc hd hy] at ey
  have h : (x-y)*(a*b-c*d)*(a*b*c*d*x*y+1) = 0 := by
    field_simp at ex ey
    linear_combination y*ex - x*ey
  have prod : a*b = c*d := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_right (by positivity))).resolve_left (sub_ne_zero.mpr ne))
  rw [prod] at ex
  have equal : (a+b-c-d)*(1+1/(c*d)) = 0 := by linear_combination ex
  have sum := (mul_eq_zero.mp equal).resolve_right (by positivity)
  have fac : (a-c)*(a-d) = 0 := by linear_combination a*sum - prod
  exact mul_ne_zero (sub_ne_zero.mpr ac) (sub_ne_zero.mpr ad) fac


lemma swap (a b c : ℝ) : value a b c = value b a c := by
  unfold value
  ring

lemma increasing {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h : x < y)
    (prod : 1 < a*b*x*y) : value a b x < value a b y := by
  have hy := hx.trans h
  have dif : value a b y - value a b x = (1+a*b)*(y-x)*(a*b*x*y-1)/(a*b*x*y) := by
    unfold value
    field_simp
    <;> ring
  apply sub_pos.mp
  rw [dif]
  positivity

lemma incFirst {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h : x < y)
    (prod : 1 < a*b*x*y) : value x a b < value y a b := by
  rw [rotate x,rotate y]
  exact increasing ha hb hx h prod

lemma incMiddle {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (h : x < y)
    (prod : 1 < a*b*x*y) : value a x b < value a y b := by
  rw [swap a x,swap a y]
  exact incFirst ha hb hx h prod

lemma second {a b : ℝ} (ha : 0 < a) (ab : a < b) (pr : 1 ≤ a*b) : 1 < b := by
  by_contra! h
  have := mul_le_mul_of_nonneg_left h ha.le
  linarith

lemma fourProd {p q u v : ℝ} (pq : 1 ≤ p*q) (hu : 1 < u) (hv : 1 < v) :
    1 < p*q*u*v := by
  have h : 1 < p*q*u := lt_of_lt_of_le hu (by nlinarith [mul_nonneg (sub_nonneg.mpr pq) (show 0 ≤ u by linarith)])
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hv)]

noncomputable def ten (a b c d e : ℝ) : List ℝ :=
  [value a b c, value a b d, value a b e, value a c d, value a c e,
   value a d e, value b c d, value b c e, value b d e, value c d e]

lemma ordered {a b c d e : ℝ} (ha : 0 < a) (ab : a < b) (pr : 1 < a*b*c*d) (bc : b < c)
    (cd : c < d) (de : d < e)
    (h1 : value a b e ≠ value a c d) (h2 : value a b e ≠ value b c d)
    (h3 : value a c e ≠ value b c d) (h4 : value a d e ≠ value b c d)
    (h5 : value a d e ≠ value b c e) : (ten a b c d e).Nodup := by
  have hb := ha.trans ab
  have hc := hb.trans bc
  have hd := hc.trans cd
  have he := hd.trans de
  have pABCD := pr
  have pABCE : 1 < a*b*c*e := pr.trans_le (by gcongr)
  have pABDE : 1 < a*b*d*e := pABCE.trans_le (by gcongr)
  have pACDE : 1 < a*c*d*e := pABDE.trans_le (by gcongr)
  have pBCDE : 1 < b*c*d*e := pACDE.trans_le (by gcongr)
  have p1 := increasing ha hb hc cd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pABCD)
  have p2 := increasing ha hb hd de (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pABDE)
  have p3 := incMiddle ha hd hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pABCD)
  have p4 := incMiddle ha he hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pABCE)
  have p5 := increasing ha hc hd de (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pACDE)
  have p6 := incFirst hc hd ha ab (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pABCD)
  have p7 := incMiddle ha he hc cd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pACDE)
  have p8 := incFirst hc he ha ab (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pABCE)
  have p9 := increasing hb hc hd de (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pBCDE)
  have p10 := incFirst hd he ha ab (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pABDE)
  have p11 := incMiddle hb he hc cd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pBCDE)
  have p12 := incFirst hd he hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pBCDE)
  simp only [ten,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,
    not_or,and_true,not_false_eq_true]
  grind (splits := 100)


/-- Equal product favors the more spread base pair. -/
lemma spread {a b c d t : ℝ} (ha : 0 < a) (ab : a < b) (bc : b < c)
    (ht : 0 < t) (atp : 1 < a*t*c*d) (prod : b*c ≤ a*d) : value b c t < value a d t := by
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have cp : 0 < c := by linarith
  have tp : 0 < t := by linarith
  let z := b*c/a
  have az : a*z = b*c := by unfold z; field_simp
  have cz : c < z := by
    apply (lt_div_iff₀ ap).mpr
    nlinarith [mul_pos (sub_pos.mpr ab) cp]
  have zd : z ≤ d := (div_le_iff₀ ap).mpr (by linarith)
  have plus : b+c < a+z := by
    have h := mul_pos (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc))
    by_contra! no
    nlinarith [mul_nonneg ap.le (sub_nonneg.mpr no)]
  have strict : value b c t < value a z t := by
    rw [expand bp cp tp,expand ap (cp.trans cz) tp,az]
    have h := mul_lt_mul_of_pos_right plus (show 0 < 1+1/(b*c) by positivity)
    linarith
  rcases zd.eq_or_lt with eq|lt
  · rw [← eq]; exact strict
  · have dp := (cp.trans cz).trans lt
    have bigger : 1 < a*t*z*d := atp.trans_le (by gcongr)
    exact strict.trans (incMiddle ha ht (cp.trans cz) lt bigger)

/-- Convert the ordered scalar certificate to the original plane predicate. -/
theorem to_plane {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {f : ℝ → ℝ → ℝ²} {k : ℝ} (frame : Frame f k) (pos : 0 < k)
    {a b c d e : ℝ} (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (good : (ten a b c d e).Nodup)
    (realize : ∀ u ∈ ({a,b,c,d,e} : Finset ℝ), ∃ t : ℝ, t^2 = u ∧ pt f t ∈ X) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  classical
  let S : Finset ℝ := {a,b,c,d,e}
  choose t ht hm using realize
  let g (u : ℝ) := if h : u ∈ S then t u h else 0
  have sq {u : ℝ} (h : u ∈ S) : (g u)^2 = u := by simp only [g,dif_pos h]; exact ht u h
  let p (u : ℝ) := pt f (g u)
  let Y := S.image p
  have sub : Y ⊆ X := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    simp only [p,g,dif_pos hu]
    exact hm u hu
  have inj : Set.InjOn p S := by
    intro u hu v hv eq
    have h := frame (g u) (1/g u) (g v) (1/g v)
    change dist (p u) (p v)^2 = _ at h
    rw [eq,dist_self,zero_pow (by decide)] at h
    have zero := (mul_eq_zero.mp h.symm).resolve_left pos.ne'
    have same : g u = g v := by nlinarith [sq_nonneg (1/g u-1/g v)]
    exact (sq hu).symm.trans ((congrArg (fun z : ℝ => z^2) same).trans (sq hv))
  have nab : a ≠ b := by linarith
  have nac : a ≠ c := by linarith
  have nad : a ≠ d := by linarith
  have nae : a ≠ e := by linarith
  have nbc : b ≠ c := by linarith
  have nbd : b ≠ d := by linarith
  have nbe : b ≠ e := by linarith
  have ncd : c ≠ d := by linarith
  have nce : c ≠ e := by linarith
  have nde : d ≠ e := by linarith
  have five : Y.card = 5 := by
    rw [show Y = S.image p by rfl,card_image_iff.mpr inj]
    simp [S,nab,nac,nad,nae,nbc,nbd,nbe,ncd,nce,nde]
  have nz {u : ℝ} (h : u ∈ S) : g u ≠ 0 := by
    have hpos : 0 < u := by
      simp only [S,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> linarith
    intro eq
    have := sq h
    rw [eq] at this
    linarith
  obtain ⟨col,track,_⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  let color (U : Finset ℝ²) := 4*(col U)^2/k
  let W := Y.powersetCard 3
  have hit {u v w : ℝ} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : value u v w ∈ W.image color := by
    let U : Finset ℝ² := {p u,p v,p w}
    have uv' : p u ≠ p v := fun h => uv (inj hu hv h)
    have uw' : p u ≠ p w := fun h => uw (inj hu hw h)
    have vw' : p v ≠ p w := fun h => vw (inj hv hw h)
    have size : U.card = 3 := by simp [U,uv',uw',vw']
    have us : U ⊆ Y := insert_subset (mem_image_of_mem _ hu)
      (insert_subset (mem_image_of_mem _ hv) (singleton_subset_iff.mpr (mem_image_of_mem _ hw)))
    have on := (track U (us.trans sub) size (col U)).mp rfl
    have form := radius_formula gp frame (nz hu) (nz hv) (nz hw) (us.trans sub) size on
    rw [sq hu,sq hv,sq hw] at form
    refine mem_image.mpr ⟨U,mem_powersetCard.mpr ⟨us,size⟩,?_⟩
    exact (div_eq_iff pos.ne').mpr (form.trans (mul_comm _ _))
  have ma : a ∈ S := by simp [S]
  have mb : b ∈ S := by simp [S]
  have mc : c ∈ S := by simp [S]
  have md : d ∈ S := by simp [S]
  have me : e ∈ S := by simp [S]
  have contain : (ten a b c d e).toFinset ⊆ W.image color := by
    intro z h
    simp only [List.mem_toFinset,ten,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hit ma mb mc nab nac nbc
    · exact hit ma mb md nab nad nbd
    · exact hit ma mb me nab nae nbe
    · exact hit ma mc md nac nad ncd
    · exact hit ma mc me nac nae nce
    · exact hit ma md me nad nae nde
    · exact hit mb mc md nbc nbd ncd
    · exact hit mb mc me nbc nbe nce
    · exact hit mb md me nbd nbe nde
    · exact hit mc md me ncd nce nde
  have count := card_le_card contain
  rw [List.toFinset_card_of_nodup good] at count
  have total : W.card = 10 := by rw [show W = Y.powersetCard 3 by rfl,card_powersetCard,five]; decide
  have unique : Set.InjOn color W := card_image_iff.mp (le_antisymm card_image_le (by
    rw [total]
    exact count))
  refine ⟨Y,sub,five,?_⟩
  intro U us V vs un vn ne r hU hV
  apply ne
  apply unique (mem_powersetCard.mpr ⟨us,un⟩) (mem_powersetCard.mpr ⟨vs,vn⟩)
  unfold color
  rw [(track U (us.trans sub) un r).mpr hU,(track V (vs.trans sub) vn r).mpr hV]


lemma peel (S : Finset ℝ) (n : ℕ) (h : n+1 ≤ S.card) :
    ∃ a ∈ S, ∃ U ⊆ S, n ≤ U.card ∧ ∀ b ∈ U, a < b := by
  classical
  have ne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' ne
  have mem : a ∈ S := min'_mem S ne
  refine ⟨a,mem,S.erase a,erase_subset _ _,?_,?_⟩
  · rw [card_erase_of_mem mem]; omega
  · intro b hb
    exact lt_of_le_of_ne (min'_le S b (mem_of_mem_erase hb)) (mem_erase.mp hb).1.symm



lemma reverseLast (a b c : ℝ) : value a b c = value a c b := by
  unfold value
  ring

lemma crossing {a b c d x y : ℝ} (ha : 0 < a) (ab : a < b) (bc : b < c)
    (cd : c < d) (hx : 0 < x) (hy : 0 < y) (base : 1 < a*x*c*d)
    (eq : value a d x = value b c x) :
    (x < y → value a d y < value b c y) ∧ (y < x → value b c y < value a d y) := by
  have hb := ha.trans ab
  have hc := hb.trans bc
  have hd := hc.trans cd
  have prod : a*d < b*c := by
    by_contra! no
    exact (spread ha ab bc hx base no).ne eq.symm
  have dif : value b c y - value a d y = (y-x)*(b*c-a*d)*(1+1/(a*b*c*d*x*y)) := by
    calc
      _ = (value a d x - value b c x) - (value a d y - value b c y) := by rw [eq]; ring
      _ = _ := by unfold value; field_simp <;> ring
  have p : 0 < (b*c-a*d)*(1+1/(a*b*c*d*x*y)) := by positivity
  rw [mul_assoc] at dif
  constructor
  · intro h
    exact sub_pos.mp (dif.symm ▸ mul_pos (sub_pos.mpr h) p)
  · intro h
    exact sub_neg.mp (dif.symm ▸ mul_neg_of_neg_of_pos (sub_neg.mpr h) p)

lemma obstruction {a b c d e : ℝ} (ha : 0 < a) (ab : a < b) (bc : b < c)
    (cd : c < d) (de : d < e) (pr : 1 < a*b*c*d)
    (bad : ¬ (ten a b c d e).Nodup) :
    value a b e = value a c d ∨ value a b e = value b c d ∨
    value a c e = value b c d ∨ value a d e = value b c d ∨
    value a d e = value b c e := by
  have hh := ordered ha ab pr bc cd de
  tauto

set_option maxHeartbeats 30000000 in
theorem selection {a b c d e f g : ℝ} (ha : 0 < a) (ab : a < b)
    (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) (fg : f < g)
    (base : 1 < a*b*d*e) (S : Finset ℝ) (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (md : d ∈ S) (me : e ∈ S) (mf : f ∈ S) (mg : g ∈ S) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S,
      0 < u ∧ u < v ∧ v < w ∧ w < x ∧ x < y ∧ (ten u v w x y).Nodup := by
  by_contra no
  have hb := ha.trans ab
  have hc := hb.trans bc
  have hd := hc.trans cd
  have he := hd.trans de
  have hf := he.trans ef
  have hg := hf.trans fg
  have ac := ab.trans bc
  have ad := ac.trans cd
  have ae := ad.trans de
  have af := ae.trans ef
  have ag := af.trans fg
  have bd := bc.trans cd
  have be := bd.trans de
  have bf := be.trans ef
  have bg := bf.trans fg
  have ce := cd.trans de
  have cf := ce.trans ef
  have cg := cf.trans fg
  have df := de.trans ef
  have dg := df.trans fg
  have eg := ef.trans fg
  have pabde : 1 < a*b*d*e := base.trans_le (by gcongr)
  have pabdf : 1 < a*b*d*f := base.trans_le (by gcongr)
  have pabdg : 1 < a*b*d*g := base.trans_le (by gcongr)
  have pabef : 1 < a*b*e*f := base.trans_le (by gcongr)
  have pabeg : 1 < a*b*e*g := base.trans_le (by gcongr)
  have pabfg : 1 < a*b*f*g := base.trans_le (by gcongr)
  have pacde : 1 < a*c*d*e := base.trans_le (by gcongr)
  have pacdf : 1 < a*c*d*f := base.trans_le (by gcongr)
  have pacdg : 1 < a*c*d*g := base.trans_le (by gcongr)
  have pacef : 1 < a*c*e*f := base.trans_le (by gcongr)
  have paceg : 1 < a*c*e*g := base.trans_le (by gcongr)
  have pacfg : 1 < a*c*f*g := base.trans_le (by gcongr)
  have padef : 1 < a*d*e*f := base.trans_le (by gcongr)
  have padeg : 1 < a*d*e*g := base.trans_le (by gcongr)
  have padfg : 1 < a*d*f*g := base.trans_le (by gcongr)
  have paefg : 1 < a*e*f*g := base.trans_le (by gcongr)
  have pbcde : 1 < b*c*d*e := base.trans_le (by gcongr)
  have pbcdf : 1 < b*c*d*f := base.trans_le (by gcongr)
  have pbcdg : 1 < b*c*d*g := base.trans_le (by gcongr)
  have pbcef : 1 < b*c*e*f := base.trans_le (by gcongr)
  have pbceg : 1 < b*c*e*g := base.trans_le (by gcongr)
  have pbcfg : 1 < b*c*f*g := base.trans_le (by gcongr)
  have pbdef : 1 < b*d*e*f := base.trans_le (by gcongr)
  have pbdeg : 1 < b*d*e*g := base.trans_le (by gcongr)
  have pbdfg : 1 < b*d*f*g := base.trans_le (by gcongr)
  have pbefg : 1 < b*e*f*g := base.trans_le (by gcongr)
  have pcdef : 1 < c*d*e*f := base.trans_le (by gcongr)
  have pcdeg : 1 < c*d*e*g := base.trans_le (by gcongr)
  have pcdfg : 1 < c*d*f*g := base.trans_le (by gcongr)
  have pcefg : 1 < c*e*f*g := base.trans_le (by gcongr)
  have pdefg : 1 < d*e*f*g := base.trans_le (by gcongr)
  have qabdef := obstruction ha ab bd de ef pabde
    (fun good => no ⟨a,ma,b,mb,d,md,e,me,f,mf,ha,ab,bd,de,ef,good⟩)
  have qabdeg := obstruction ha ab bd de eg pabde
    (fun good => no ⟨a,ma,b,mb,d,md,e,me,g,mg,ha,ab,bd,de,eg,good⟩)
  have qabdfg := obstruction ha ab bd df fg pabdf
    (fun good => no ⟨a,ma,b,mb,d,md,f,mf,g,mg,ha,ab,bd,df,fg,good⟩)
  have qabefg := obstruction ha ab be ef fg pabef
    (fun good => no ⟨a,ma,b,mb,e,me,f,mf,g,mg,ha,ab,be,ef,fg,good⟩)
  have qacdef := obstruction ha ac cd de ef pacde
    (fun good => no ⟨a,ma,c,mc,d,md,e,me,f,mf,ha,ac,cd,de,ef,good⟩)
  have qacdeg := obstruction ha ac cd de eg pacde
    (fun good => no ⟨a,ma,c,mc,d,md,e,me,g,mg,ha,ac,cd,de,eg,good⟩)
  have qacdfg := obstruction ha ac cd df fg pacdf
    (fun good => no ⟨a,ma,c,mc,d,md,f,mf,g,mg,ha,ac,cd,df,fg,good⟩)
  have qacefg := obstruction ha ac ce ef fg pacef
    (fun good => no ⟨a,ma,c,mc,e,me,f,mf,g,mg,ha,ac,ce,ef,fg,good⟩)
  have qadefg := obstruction ha ad de ef fg padef
    (fun good => no ⟨a,ma,d,md,e,me,f,mf,g,mg,ha,ad,de,ef,fg,good⟩)
  have qbcdeg := obstruction hb bc cd de eg pbcde
    (fun good => no ⟨b,mb,c,mc,d,md,e,me,g,mg,hb,bc,cd,de,eg,good⟩)
  have qbcdfg := obstruction hb bc cd df fg pbcdf
    (fun good => no ⟨b,mb,c,mc,d,md,f,mf,g,mg,hb,bc,cd,df,fg,good⟩)
  have qbcefg := obstruction hb bc ce ef fg pbcef
    (fun good => no ⟨b,mb,c,mc,e,me,f,mf,g,mg,hb,bc,ce,ef,fg,good⟩)
  have qbdefg := obstruction hb bd de ef fg pbdef
    (fun good => no ⟨b,mb,d,md,e,me,f,mf,g,mg,hb,bd,de,ef,fg,good⟩)
  have mabfabg : value a b f < value a b g := by
    have h := increasing ha hb hf fg (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabfg)
    simpa only [swap,reverseLast] using h
  have mabfadf : value a b f < value a d f := by
    have h := increasing ha hf hb bd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabdf)
    simpa only [swap,reverseLast] using h
  have mabfaef : value a b f < value a e f := by
    have h := increasing ha hf hb be (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabef)
    simpa only [swap,reverseLast] using h
  have mabgadg : value a b g < value a d g := by
    have h := increasing ha hg hb bd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabdg)
    simpa only [swap,reverseLast] using h
  have mabgaeg : value a b g < value a e g := by
    have h := increasing ha hg hb be (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabeg)
    simpa only [swap,reverseLast] using h
  have mabgafg : value a b g < value a f g := by
    have h := increasing ha hg hb bf (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabfg)
    simpa only [swap,reverseLast] using h
  have mabgbdg : value a b g < value b d g := by
    have h := increasing hb hg ha ad (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabdg)
    simpa only [swap,reverseLast] using h
  have macfacg : value a c f < value a c g := by
    have h := increasing ha hc hf fg (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacfg)
    simpa only [swap,reverseLast] using h
  have macgadg : value a c g < value a d g := by
    have h := increasing ha hg hc cd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacdg)
    simpa only [swap,reverseLast] using h
  have madeadf : value a d e < value a d f := by
    have h := increasing ha hd he ef (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padef)
    simpa only [swap,reverseLast] using h
  have madeaef : value a d e < value a e f := by
    have h := increasing ha he hd df (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padef)
    simpa only [swap,reverseLast] using h
  have madebde : value a d e < value b d e := by
    have h := increasing hd he ha ab (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabde)
    simpa only [swap,reverseLast] using h
  have madecde : value a d e < value c d e := by
    have h := increasing hd he ha ac (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacde)
    simpa only [swap,reverseLast] using h
  have madfadg : value a d f < value a d g := by
    have h := increasing ha hd hf fg (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
    simpa only [swap,reverseLast] using h
  have madfaef : value a d f < value a e f := by
    have h := increasing ha hf hd de (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padef)
    simpa only [swap,reverseLast] using h
  have madfbdf : value a d f < value b d f := by
    have h := increasing hd hf ha ab (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabdf)
    simpa only [swap,reverseLast] using h
  have madfcdf : value a d f < value c d f := by
    have h := increasing hd hf ha ac (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacdf)
    simpa only [swap,reverseLast] using h
  have madgaeg : value a d g < value a e g := by
    have h := increasing ha hg hd de (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padeg)
    simpa only [swap,reverseLast] using h
  have madgafg : value a d g < value a f g := by
    have h := increasing ha hg hd df (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
    simpa only [swap,reverseLast] using h
  have maefaeg : value a e f < value a e g := by
    have h := increasing ha he hf fg (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
    simpa only [swap,reverseLast] using h
  have maefafg : value a e f < value a f g := by
    have h := increasing ha hf he eg (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
    simpa only [swap,reverseLast] using h
  have maefbef : value a e f < value b e f := by
    have h := increasing he hf ha ab (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabef)
    simpa only [swap,reverseLast] using h
  have maegafg : value a e g < value a f g := by
    have h := increasing ha hg he ef (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
    simpa only [swap,reverseLast] using h
  have maegbeg : value a e g < value b e g := by
    have h := increasing he hg ha ab (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabeg)
    simpa only [swap,reverseLast] using h
  have mafgbfg : value a f g < value b f g := by
    have h := increasing hf hg ha ab (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabfg)
    simpa only [swap,reverseLast] using h
  have mafgcfg : value a f g < value c f g := by
    have h := increasing hf hg ha ac (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacfg)
    simpa only [swap,reverseLast] using h
  have mbcfbcg : value b c f < value b c g := by
    have h := increasing hb hc hf fg (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcfg)
    simpa only [swap,reverseLast] using h
  have mbcgbfg : value b c g < value b f g := by
    have h := increasing hb hg hc cf (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcfg)
    simpa only [swap,reverseLast] using h
  have mbcgcdg : value b c g < value c d g := by
    have h := increasing hc hg hb bd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcdg)
    simpa only [swap,reverseLast] using h
  have mbdebdf : value b d e < value b d f := by
    have h := increasing hb hd he ef (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdef)
    simpa only [swap,reverseLast] using h
  have mbdecde : value b d e < value c d e := by
    have h := increasing hd he hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcde)
    simpa only [swap,reverseLast] using h
  have mbdfbdg : value b d f < value b d g := by
    have h := increasing hb hd hf fg (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdfg)
    simpa only [swap,reverseLast] using h
  have mbdfbef : value b d f < value b e f := by
    have h := increasing hb hf hd de (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdef)
    simpa only [swap,reverseLast] using h
  have mbdfcdf : value b d f < value c d f := by
    have h := increasing hd hf hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcdf)
    simpa only [swap,reverseLast] using h
  have mbdgbeg : value b d g < value b e g := by
    have h := increasing hb hg hd de (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdeg)
    simpa only [swap,reverseLast] using h
  have mbdgcdg : value b d g < value c d g := by
    have h := increasing hd hg hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcdg)
    simpa only [swap,reverseLast] using h
  have mbefcef : value b e f < value c e f := by
    have h := increasing he hf hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcef)
    simpa only [swap,reverseLast] using h
  have mbefdef : value b e f < value d e f := by
    have h := increasing he hf hb bd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdef)
    simpa only [swap,reverseLast] using h
  have mbegbfg : value b e g < value b f g := by
    have h := increasing hb hg he ef (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbefg)
    simpa only [swap,reverseLast] using h
  have mbegceg : value b e g < value c e g := by
    have h := increasing he hg hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbceg)
    simpa only [swap,reverseLast] using h
  have mbfgcfg : value b f g < value c f g := by
    have h := increasing hf hg hb bc (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcfg)
    simpa only [swap,reverseLast] using h
  have mcdecdf : value c d e < value c d f := by
    have h := increasing hc hd he ef (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pcdef)
    simpa only [swap,reverseLast] using h
  have mcdecef : value c d e < value c e f := by
    have h := increasing hc he hd df (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pcdef)
    simpa only [swap,reverseLast] using h
  have mcdfcef : value c d f < value c e f := by
    have h := increasing hc hf hd de (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pcdef)
    simpa only [swap,reverseLast] using h
  have mcdfdef : value c d f < value d e f := by
    have h := increasing hd hf hc ce (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pcdef)
    simpa only [swap,reverseLast] using h
  have mcefceg : value c e f < value c e g := by
    have h := increasing hc he hf fg (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pcefg)
    simpa only [swap,reverseLast] using h
  have mcefdef : value c e f < value d e f := by
    have h := increasing he hf hc cd (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pcdef)
    simpa only [swap,reverseLast] using h
  have cabdefac (eq : value a b f = value a d e) : value b c f < value c d e := by
    have h := crossing hb bd de ef ha hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabef)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ac
  have cabdegac (eq : value a b g = value a d e) : value b c g < value c d e := by
    have h := crossing hb bd de eg ha hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ac
  have cabdegbc (eq : value a b g = value b d e) : value a c g < value c d e := by
    have h := crossing ha ad de eg hb hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 bc
  have cadefgab (eq : value a d g = value a e f) : value b d g < value b e f := by
    have h := crossing hd de ef fg ha hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ab
  have cadefgac (eq : value a d g = value a e f) : value c d g < value c e f := by
    have h := crossing hd de ef fg ha hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ac
  have cbdefgba (eq : value b d g = value b e f) : value a e f < value a d g := by
    have h := crossing hd de ef fg hb ha
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ab
  have cbdefgdc (eq : value b d g = value d e f) : value c e f < value b c g := by
    have h := crossing hb be ef fg hd hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 cd
  have cbdefgec (eq : value b e g = value d e f) : value c d f < value b c g := by
    have h := crossing hb bd df fg he hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ce
  have cbcdegba (eq : value b c g = value b d e) : value a d e < value a c g := by
    have h := crossing hc cd de eg hb ha
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbceg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ab
  have cbcdegbf (eq : value b c g = value b d e) : value c f g < value d e f := by
    have h := crossing hc cd de eg hb hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbceg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 bf
  have cbcdegcf (eq : value b c g = value c d e) : value b f g < value d e f := by
    have h := crossing hb bd de eg hc hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbceg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 cf
  have cbcdegdf (eq : value b d g = value c d e) : value b f g < value c e f := by
    have h := crossing hb bc ce eg hd hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 df
  have cbcdegef (eq : value b e g = value c d e) : value b f g < value c d f := by
    have h := crossing hb bc cd dg he hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ef
  have cbdefgfc (eq : value b f g = value d e f) : value c d e < value b c g := by
    have h := crossing hb bd de eg hf hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 cf
  have cbcefgba (eq : value b c g = value b e f) : value a e f < value a c g := by
    have h := crossing hc ce ef fg hb ha
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ab
  have cbcefgca (eq : value b c g = value c e f) : value a e f < value a b g := by
    have h := crossing hb be ef fg hc ha
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ac
  have cbcefggd (eq : value b f g = value c e g) : value c d e < value b d f := by
    have h := crossing hb bc ce ef hg hd
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 dg
  have cacefgcb (eq : value a c g = value c e f) : value b e f < value a b g := by
    have h := crossing ha ae ef fg hc hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 bc
  have cacefged (eq : value a e g = value c e f) : value c d f < value a d g := by
    have h := crossing ha ac cf fg he hd
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 de
  have cacdegab (eq : value a c g = value a d e) : value b c g < value b d e := by
    have h := crossing hc cd de eg ha hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paceg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ab
  have cacdegaf (eq : value a c g = value a d e) : value c f g < value d e f := by
    have h := crossing hc cd de eg ha hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paceg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 af
  have cacdegcb (eq : value a c g = value c d e) : value b d e < value a b g := by
    have h := crossing ha ad de eg hc hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paceg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 bc
  have cacdegcf (eq : value a c g = value c d e) : value a f g < value d e f := by
    have h := crossing ha ad de eg hc hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paceg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 cf
  have cacdegdf (eq : value a d g = value c d e) : value a f g < value c e f := by
    have h := crossing ha ac ce eg hd hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 df
  have cacdegef (eq : value a e g = value c d e) : value a f g < value c d f := by
    have h := crossing ha ac cd dg he hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ef
  have cacdeggf (eq : value a e g = value c d g) : value c d f < value a e f := by
    have h := crossing ha ac cd de hg hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 fg
  have cacefggd (eq : value a f g = value c e g) : value c d e < value a d f := by
    have h := crossing ha ac ce ef hg hd
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 dg
  have cbdefggc (eq : value b f g = value d e g) : value c d e < value b c f := by
    have h := crossing hb bd de ef hg hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 cg
  have cadefgdb (eq : value a d g = value d e f) : value b e f < value a b g := by
    have h := crossing ha ae ef fg hd hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 bd
  have cadefgdc (eq : value a d g = value d e f) : value c e f < value a c g := by
    have h := crossing ha ae ef fg hd hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 cd
  have cadefgeb (eq : value a e g = value d e f) : value b d f < value a b g := by
    have h := crossing ha ad df fg he hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 be
  have cadefgec (eq : value a e g = value d e f) : value c d f < value a c g := by
    have h := crossing ha ad df fg he hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ce
  have cadefgfb (eq : value a f g = value d e f) : value b d e < value a b g := by
    have h := crossing ha ad de eg hf hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 bf
  have cadefgfc (eq : value a f g = value d e f) : value c d e < value a c g := by
    have h := crossing ha ad de eg hf hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 cf
  have cadefggb (eq : value a f g = value d e g) : value b d e < value a b f := by
    have h := crossing ha ad de ef hg hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 bg
  have cadefggc (eq : value a f g = value d e g) : value c d e < value a c f := by
    have h := crossing ha ad de ef hg hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 cg
  have cabdegdf (eq : value a d g = value b d e) : value a f g < value b e f := by
    have h := crossing ha ab be eg hd hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 df
  have cabefged (eq : value a e g = value b e f) : value b d f < value a d g := by
    have h := crossing ha ab bf fg he hd
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 de
  have cabefgfd (eq : value a f g = value b e f) : value b d e < value a d g := by
    have h := crossing ha ab be eg hf hd
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 df
  have cabefggd (eq : value a f g = value b e g) : value b d e < value a d f := by
    have h := crossing ha ab be ef hg hd
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using paefg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 dg
  have cabdegef (eq : value a e g = value b d e) : value a f g < value b d f := by
    have h := crossing ha ab bd dg he hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ef
  have cabdfgac (eq : value a b g = value a d f) : value b c g < value c d f := by
    have h := crossing hb bd df fg ha hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ac
  have cabdfgbc (eq : value a b g = value b d f) : value a c g < value c d f := by
    have h := crossing ha ad df fg hb hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 bc
  have cabdfgde (eq : value a d g = value b d f) : value a e g < value b e f := by
    have h := crossing ha ab bf fg hd he
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 de
  have cabdfgfe (eq : value a f g = value b d f) : value b d e < value a e g := by
    have h := crossing ha ab bd dg hf he
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ef
  have cabdfgge (eq : value a f g = value b d g) : value b d e < value a e f := by
    have h := crossing ha ab bd df hg he
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 eg
  have cabdeggf (eq : value a e g = value b d g) : value b d f < value a e f := by
    have h := crossing ha ab bd de hg hf
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padeg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 fg
  have cabdefbc (eq : value a b f = value b d e) : value a c f < value c d e := by
    have h := crossing ha ad de ef hb hc
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pabef)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 bc
  have cbcdfgba (eq : value b c g = value b d f) : value a d f < value a c g := by
    have h := crossing hc cd df fg hb ha
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ab
  have cacdfgab (eq : value a c g = value a d f) : value b c g < value b d f := by
    have h := crossing hc cd df fg ha hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 ab
  have cacdfgcb (eq : value a c g = value c d f) : value b d f < value a b g := by
    have h := crossing ha ad df fg hc hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 bc
  have cbcdfgca (eq : value b c g = value c d f) : value a d f < value a b g := by
    have h := crossing hb bd df fg hc ha
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbcfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 ac
  have cbcdfgde (eq : value b d g = value c d f) : value b e g < value c e f := by
    have h := crossing hb bc cf fg hd he
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pbdfg)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 de
  have cabdefdg (eq : value a d f = value b d e) : value a f g < value b e g := by
    have h := crossing ha ab be ef hd hg
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using padef)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.1 dg
  have cacdefcb (eq : value a c f = value c d e) : value b d e < value a b f := by
    have h := crossing ha ad de ef hc hb
      (by simpa only [mul_comm,mul_left_comm,mul_assoc] using pacef)
      (by simpa only [swap,reverseLast] using eq)
    simpa only [swap,reverseLast] using h.2 bc
  rcases qabdef with eabdef|eabdef|eabdef|eabdef|eabdef
  · rcases qabdeg with eabdeg|eabdeg|eabdeg|eabdeg|eabdeg
    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mabfabg eabdeg.le) eabdef.ge)
    · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
      · rcases qbdefg with ebdefg|ebdefg|ebdefg|ebdefg|ebdefg
        · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgba ebdefg) eadefg.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgdc ebdefg) mbcgcdg) (cadefgac eadefg))
        · rcases qbcdeg with ebcdeg|ebcdeg|ebcdeg|ebcdeg|ebcdeg
          · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cbcdegbf ebcdeg) ebdefg.ge) mbegbfg) mbfgcfg)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbcdegcf ebcdeg) ebdefg.ge) mbegbfg)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_trans (cbcdegdf ebcdeg) mcefdef) ebdefg.ge) mbegbfg)
          · exact lt_irrefl _ (lt_trans (lt_trans (cbcdegef ebcdeg) (cbdefgec ebdefg)) mbcgbfg)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_trans (cadefgac eadefg) mcefdef) ebdefg.ge) ebcdeg.le)
        · rcases qbcdeg with ebcdeg|ebcdeg|ebcdeg|ebcdeg|ebcdeg
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbcdegbf ebcdeg) ebdefg.ge) mbfgcfg)
          · exact lt_irrefl _ (lt_of_lt_of_le (cbcdegcf ebcdeg) ebdefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcdegdf ebcdeg) mcefdef) ebdefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcdegef ebcdeg) mcdfdef) ebdefg.ge)
          · rcases qbcefg with ebcefg|ebcefg|ebcefg|ebcefg|ebcefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcefgba ebcefg) macgadg) eadefg.le)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcefgca ebcefg) mabgadg) eadefg.le)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) ebcefg.ge) ebcdeg.le)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mcefdef ebdefg.ge) ebcefg.le)
            · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
              · exact lt_irrefl _ (lt_trans (lt_trans (cacefgcb eacefg) mabgbdg) (cadefgab eadefg))
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) maegbeg) ebcdeg.le)
              · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
                · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) ebdefg.ge) mbfgcfg)
                · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcb eacdeg) eabdeg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (cacdegdf eacdeg) eacefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfcef) eacefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le maegbeg ebcdeg.le) eacdeg.ge)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mafgbfg ebcefg.le) eacefg.ge)
        · exact lt_irrefl _ (lt_trans (cbdefggc ebdefg) (cabdefac eabdef))
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdc eadefg) (cabdegbc eabdeg)) mcdecef)
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefgec eadefg) (cabdegbc eabdeg)) mcdecdf)
      · exact lt_irrefl _ (lt_trans (cadefgfc eadefg) (cabdegbc eabdeg))
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefggc eadefg) macfacg) (cabdegbc eabdeg))
    · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mabgadg eadefg.le) eabefg.ge)
        · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdb eadefg) mabgafg) (cabdegdf eabdeg))
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_trans (cadefgeb eadefg) mabgadg) eabdeg.le) mbdebdf)
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cadefgfb eadefg) mabgadg) eabdeg.le)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefggb eadefg) eabdef.le) madebde)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabdegdf eabdeg) eabefg.ge) mabgafg)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabefged eabefg) eabdeg.le) mbdebdf)
      · exact lt_irrefl _ (lt_of_lt_of_le (cabefgfd eabefg) eabdeg.le)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabefggd eabefg) madfadg) eabdeg.le)
    · rcases qabdfg with eabdfg|eabdfg|eabdfg|eabdfg|eabdfg
      · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le madfaef eabefg.ge) eabdfg.le)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_trans (cabdegef eabdeg) mbdfbef) eabefg.ge) mabgafg)
        · exact lt_irrefl _ (lt_trans (lt_trans (cabefged eabefg) madgafg) (cabdegef eabdeg))
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabefgfd eabefg) madgaeg) eabdeg.le)
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_trans (cabefggd eabefg) madfadg) madgaeg) eabdeg.le)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabdegef eabdeg) eabdfg.ge) mabgafg)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabdegef eabdeg) eabdfg.ge) madgafg)
      · exact lt_irrefl _ (lt_of_lt_of_le (cabdfgfe eabdfg) eabdeg.le)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabdfgge eabdfg) maefaeg) eabdeg.le)
    · rcases qabdfg with eabdfg|eabdfg|eabdfg|eabdfg|eabdfg
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · rcases qbdefg with ebdefg|ebdefg|ebdefg|ebdefg|ebdefg
          · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgba ebdefg) eadefg.le)
          · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgdc ebdefg) mbcgcdg) (cadefgac eadefg))
          · exact lt_irrefl _ (lt_trans (cbdefgec ebdefg) (cabdfgac eabdfg))
          · rcases qbcdeg with ebcdeg|ebcdeg|ebcdeg|ebcdeg|ebcdeg
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbcdegbf ebcdeg) ebdefg.ge) mbfgcfg)
            · exact lt_irrefl _ (lt_of_lt_of_le (cbcdegcf ebcdeg) ebdefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcdegdf ebcdeg) mcefdef) ebdefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcdegef ebcdeg) mcdfdef) ebdefg.ge)
            · rcases qbcefg with ebcefg|ebcefg|ebcefg|ebcefg|ebcefg
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcefgba ebcefg) macgadg) eadefg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcefgca ebcefg) mabgadg) eadefg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) ebcefg.ge) ebcdeg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mcefdef ebdefg.ge) ebcefg.le)
              · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
                · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) ebdefg.ge) mbfgcfg)
                · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
                  · exact lt_irrefl _ (lt_trans (lt_trans (cacefgcb eacefg) mabgbdg) (cadefgab eadefg))
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) maegbeg) ebcdeg.le)
                  · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le madfaef eabefg.ge) eabdfg.le)
                    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) mabgbdg)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) eabdeg.le)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabefg.le) ebcdeg.le)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mafgbfg ebcefg.le) eacefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_trans (cbcefggd ebcefg) (cabdeggf eabdeg)) eadefg.ge) eacdeg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_trans (cbcefggd ebcefg) mbdfbdg) eabdeg.ge) eacdeg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
          · exact lt_irrefl _ (lt_trans (cbdefggc ebdefg) (cabdefac eabdef))
        · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgdb eadefg) eabdfg.le) madfaef) maefbef)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgeb eadefg) eabdfg.le) madfbdf)
        · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) eadefg.ge) mafgcfg)
          · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcf eacdeg) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegdf eacdeg) mcefdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefggb eadefg) eabdef.le) madebde)
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cabdeggf eabdeg) eabefg.ge) eabdfg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) mabgbdg)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) eabdeg.le)
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacefgcb eacefg) mabgafg) eabefg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabdeg.le) mbdgcdg)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le mcefceg eacefg.ge) eabefg.le) mbefcef)
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_trans (lt_trans (cacefgcb eacefg) mabgbdg) (cadefgab eadefg))
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabdeg.le) mbdgcdg)
            · rcases qbdefg with ebdefg|ebdefg|ebdefg|ebdefg|ebdefg
              · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgba ebdefg) eadefg.le)
              · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgdc ebdefg) mbcgcdg) (cadefgac eadefg))
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le mcefdef ebdefg.ge) eabefg.ge) eacefg.le)
              · rcases qbcdeg with ebcdeg|ebcdeg|ebcdeg|ebcdeg|ebcdeg
                · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbcdegbf ebcdeg) ebdefg.ge) mbfgcfg)
                · exact lt_irrefl _ (lt_of_lt_of_le (cbcdegcf ebcdeg) ebdefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcdegdf ebcdeg) mcefdef) ebdefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbcdegef ebcdeg) mcdfdef) ebdefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabefg.le) ebcdeg.le)
              · exact lt_irrefl _ (lt_trans (cbdefggc ebdefg) (cabdefac eabdef))
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbegceg eacefg.ge) eabefg.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdc eadefg) (cabdfgbc eabdfg)) mcdfcef)
        · exact lt_irrefl _ (lt_trans (cadefgec eadefg) (cabdfgbc eabdfg))
        · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) eadefg.ge) mafgcfg)
          · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcf eacdeg) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegdf eacdeg) mcefdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefggb eadefg) eabdef.le) madebde)
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cabdeggf eabdeg) eadefg.ge) eabdfg.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdb eadefg) mabgaeg) (cabdfgde eabdfg))
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cadefgeb eadefg) mabgadg) eabdfg.le)
        · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) eadefg.ge) mafgcfg)
          · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcf eacdeg) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegdf eacdeg) mcefdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefggb eadefg) eabdef.le) madebde)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabdeggf eabdeg) maefafg) eabdfg.le)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le maegafg eabdfg.le) eabdeg.ge)
  · rcases qabdeg with eabdeg|eabdeg|eabdeg|eabdeg|eabdeg
    · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le madebde eabdef.ge) mabfabg) eabdeg.le)
    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mabfabg eabdeg.le) eabdef.ge)
    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le madfadg eabdeg.le) eabdef.ge) mabfadf)
    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le maefaeg eabdeg.le) eabdef.ge) mabfaef)
    · rcases qabdfg with eabdfg|eabdfg|eabdfg|eabdfg|eabdfg
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le madfaef eabefg.ge) eabdfg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) mabgbdg)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) eabdeg.le)
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacefgcb eacefg) mabgafg) eabefg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabdeg.le) mbdgcdg)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le mcefceg eacefg.ge) eabefg.le) mbefcef)
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_trans (lt_trans (cacefgcb eacefg) mabgbdg) (cadefgab eadefg))
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabdeg.le) mbdgcdg)
            · rcases qbcdfg with ebcdfg|ebcdfg|ebcdfg|ebcdfg|ebcdfg
              · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegab eacdeg) mbdebdf) ebcdfg.ge)
                · rcases qacdfg with eacdfg|eacdfg|eacdfg|eacdfg|eacdfg
                  · exact lt_irrefl _ (lt_of_lt_of_le (cacdfgab eacdfg) ebcdfg.ge)
                  · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdfgcb eacdfg) eabdfg.le) madfbdf)
                  · rcases qbcdeg with ebcdeg|ebcdeg|ebcdeg|ebcdeg|ebcdeg
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdebdf ebcdfg.ge) ebcdeg.le)
                    · rcases qbdefg with ebdefg|ebdefg|ebdefg|ebdefg|ebdefg
                      · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgba ebdefg) eadefg.le)
                      · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgdc ebdefg) mbcgcdg) (cadefgac eadefg))
                      · exact lt_irrefl _ (lt_trans (cbdefgec ebdefg) (cabdfgac eabdfg))
                      · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgfc ebdefg) ebcdeg.le)
                      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbdefggc ebdefg) mbcfbcg) ebcdeg.le)
                    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbcdegdf ebcdeg) eacefg.ge) mafgbfg)
                    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_trans (cbcdegef ebcdeg) mcdfcef) eacefg.ge) mafgbfg)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabefg.le) ebcdeg.le)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mcdfcef eacefg.ge) eacdfg.le)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eacdfg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (cacdegdf eacdeg) eacefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfcef) eacefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (cbcdfgca ebcdfg) eabdfg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cbcdfgde ebcdfg) eacefg.ge) eabefg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le mcdfcef eacefg.ge) mafgbfg) ebcdfg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) mafgbfg) ebcdfg.le)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbegceg eacefg.ge) eabefg.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgdb eadefg) eabdfg.le) madfaef) maefbef)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgeb eadefg) eabdfg.le) madfbdf)
        · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) eadefg.ge) mafgcfg)
          · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcf eacdeg) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegdf eacdeg) mcefdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
        · exact lt_irrefl _ (lt_trans (cadefggc eadefg) (cabdefbc eabdef))
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cabdeggf eabdeg) eabefg.ge) eabdfg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) mabgbdg)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) eabdeg.le)
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacefgcb eacefg) mabgafg) eabefg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabdeg.le) mbdgcdg)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le mcefceg eacefg.ge) eabefg.le) mbefcef)
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_trans (lt_trans (cacefgcb eacefg) mabgbdg) (cadefgab eadefg))
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabdeg.le) mbdgcdg)
            · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
              · rcases qbcdeg with ebcdeg|ebcdeg|ebcdeg|ebcdeg|ebcdeg
                · exact lt_irrefl _ (lt_of_lt_of_le (cbcdegba ebcdeg) eacdeg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegab eacdeg) mbdecde) ebcdeg.ge)
                · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbcdegdf ebcdeg) eacefg.ge) mafgbfg)
                · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_trans (cbcdegef ebcdeg) mcdfcef) eacefg.ge) mafgbfg)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabefg.le) ebcdeg.le)
              · rcases qacdfg with eacdfg|eacdfg|eacdfg|eacdfg|eacdfg
                · rcases qbcdfg with ebcdfg|ebcdfg|ebcdfg|ebcdfg|ebcdfg
                  · exact lt_irrefl _ (lt_of_lt_of_le (cbcdfgba ebcdfg) eacdfg.le)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdfgab eacdfg) mbdfcdf) ebcdfg.ge)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cbcdfgde ebcdfg) eacefg.ge) eabefg.le)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le mcdfcef eacefg.ge) mafgbfg) ebcdfg.le)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) mafgbfg) ebcdfg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (cacdfgcb eacdfg) eabdfg.le)
                · rcases qbcdeg with ebcdeg|ebcdeg|ebcdeg|ebcdeg|ebcdeg
                  · rcases qbcdfg with ebcdfg|ebcdfg|ebcdfg|ebcdfg|ebcdfg
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdebdf ebcdfg.ge) ebcdeg.le)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_trans (cabefggd eabefg) madfcdf) ebcdfg.ge) ebcdeg.le)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cbcdfgde ebcdfg) eacefg.ge) eabefg.le)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le mcdfcef eacefg.ge) mafgbfg) ebcdfg.le)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) mafgbfg) ebcdfg.le)
                  · rcases qbdefg with ebdefg|ebdefg|ebdefg|ebdefg|ebdefg
                    · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgba ebdefg) eadefg.le)
                    · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgdc ebdefg) mbcgcdg) (cadefgac eadefg))
                    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbdefgec ebdefg) ebcdeg.le) mcdecdf)
                    · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgfc ebdefg) ebcdeg.le)
                    · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cbdefggc ebdefg) mbcfbcg) ebcdeg.le)
                  · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbcdegdf ebcdeg) eacefg.ge) mafgbfg)
                  · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_trans (cbcdegef ebcdeg) mcdfcef) eacefg.ge) mafgbfg)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabefg.le) ebcdeg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mcdfcef eacefg.ge) eacdfg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eacdfg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (cacdegdf eacdeg) eacefg.ge)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfcef) eacefg.ge)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbegceg eacefg.ge) eabefg.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdc eadefg) (cabdfgbc eabdfg)) mcdfcef)
        · exact lt_irrefl _ (lt_trans (cadefgec eadefg) (cabdfgbc eabdfg))
        · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) eadefg.ge) mafgcfg)
          · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcf eacdeg) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegdf eacdeg) mcefdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
        · exact lt_irrefl _ (lt_trans (cadefggc eadefg) (cabdefbc eabdef))
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cabdeggf eabdeg) eadefg.ge) eabdfg.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdb eadefg) mabgaeg) (cabdfgde eabdfg))
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cadefgeb eadefg) mabgadg) eabdfg.le)
        · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) eadefg.ge) mafgcfg)
          · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcf eacdeg) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegdf eacdeg) mcefdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfdef) eadefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
        · exact lt_irrefl _ (lt_trans (cadefggc eadefg) (cabdefbc eabdef))
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabdeggf eabdeg) maefafg) eabdfg.le)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le maegafg eabdfg.le) eabdeg.ge)
  · rcases qabdeg with eabdeg|eabdeg|eabdeg|eabdeg|eabdeg
    · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
      · rcases qbdefg with ebdefg|ebdefg|ebdefg|ebdefg|ebdefg
        · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgba ebdefg) eadefg.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgdc ebdefg) mbcgcdg) (cadefgac eadefg))
        · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgec ebdefg) (cabdegac eabdeg)) mcdecdf)
        · exact lt_irrefl _ (lt_trans (cbdefgfc ebdefg) (cabdegac eabdeg))
        · exact lt_irrefl _ (lt_trans (lt_trans (cbdefggc ebdefg) mbcfbcg) (cabdegac eabdeg))
      · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgdb eadefg) eabdeg.le) madeaef) maefbef)
      · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgeb eadefg) eabdeg.le) madeadf) madfbdf)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgfb eadefg) eabdeg.le) madebde)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cadefggb eadefg) mabfadf) eabdef.le)
    · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
      · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mabgadg eadefg.le) eabefg.ge)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) mabgbdg)
        · rcases qabdfg with eabdfg|eabdfg|eabdfg|eabdfg|eabdfg
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacefgcb eacefg) mabgaeg) eabefg.le)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
            · rcases qbcdfg with ebcdfg|ebcdfg|ebcdfg|ebcdfg|ebcdfg
              · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegab eacdeg) mbdebdf) ebcdfg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcb eacdeg) eabdeg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (cacdegdf eacdeg) eacefg.ge)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfcef) eacefg.ge)
                · rcases qacdfg with eacdfg|eacdfg|eacdfg|eacdfg|eacdfg
                  · exact lt_irrefl _ (lt_of_lt_of_le (cacdfgab eacdfg) ebcdfg.ge)
                  · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdfgcb eacdfg) eabdeg.le) mbdebdf)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cacdeggf eacdeg) eadefg.ge) eacdfg.le)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdeggf eacdeg) maefafg) eacdfg.le)
                  · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eacdfg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (cbcdfgca ebcdfg) eabdfg.le)
              · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cbcdfgde ebcdfg) eacefg.ge) (cabdefdg eabdef))
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le mcdfcef eacefg.ge) mafgbfg) ebcdfg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) mafgbfg) ebcdfg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacefggd eacefg) eabdef.le) mbdecde)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdebdf eabdfg.ge) eabdeg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (cabdfgde eabdfg) eabefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabefged eabefg) madgafg) eabdfg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) maegafg) eabdfg.le)
        · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacefgcb eacefg) mabgafg) eabefg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le mbefcef eacefg.ge) maegafg) eabefg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacefggd eacefg) eabdef.le) mbdecde)
        · exact lt_irrefl _ (lt_of_lt_of_le (cabefggd eabefg) eabdef.le)
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdc eadefg) (cabdegbc eabdeg)) mcdecef)
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefgec eadefg) (cabdegbc eabdeg)) mcdecdf)
      · exact lt_irrefl _ (lt_trans (cadefgfc eadefg) (cabdegbc eabdeg))
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefggc eadefg) macfacg) (cabdegbc eabdeg))
    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le madfadg eabdeg.le) eabdef.ge)
    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le maefaeg eabdeg.le) eabdef.ge) madfaef)
    · rcases qabdfg with eabdfg|eabdfg|eabdfg|eabdfg|eabdfg
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le madfaef eabefg.ge) eabdfg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) mabgbdg)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) eabdeg.le)
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacefgcb eacefg) mabgafg) eabefg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eabdeg.le) mbdgcdg)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacefggd eacefg) eabdef.le) mbdecde)
          · exact lt_irrefl _ (lt_of_lt_of_le (cabefggd eabefg) eabdef.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgdb eadefg) eabdfg.le) madfaef) maefbef)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgeb eadefg) eabdfg.le) madfbdf)
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgfb eadefg) eabdfg.le) eabdef.le)
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cadefggb eadefg) mabfadf) eabdef.le)
      · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cabdeggf eabdeg) eabefg.ge) eabdfg.le)
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdfbef eabefg.ge) eabdfg.le)
        · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) eabdeg.le)
          · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdc eadefg) (cabdfgbc eabdfg)) mcdfcef)
          · exact lt_irrefl _ (lt_trans (cadefgec eadefg) (cabdfgbc eabdfg))
          · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdegaf eacdeg) eadefg.ge) mafgcfg)
            · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcf eacdeg) eadefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegdf eacdeg) mcefdef) eadefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfdef) eadefg.ge)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgcdg eacdeg.ge) eabdeg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cadefggb eadefg) mabfadf) eabdef.le)
        · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
          · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdc eadefg) (cabdfgbc eabdfg)) mcdfcef)
            · exact lt_irrefl _ (lt_trans (cadefgec eadefg) (cabdfgbc eabdfg))
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefdef eadefg.ge) eabefg.le)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cadefggb eadefg) mabfadf) eabdef.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacefgcb eacefg) mabgafg) eabefg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le mbefcef eacefg.ge) maegafg) eabefg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacefggd eacefg) eabdef.le) mbdecde)
        · exact lt_irrefl _ (lt_of_lt_of_le (cabefggd eabefg) eabdef.le)
      · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cabdeggf eabdeg) eabefg.ge) mabgadg) eabdfg.le)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabdfgde eabdfg) eabefg.ge) mabgaeg)
        · exact lt_irrefl _ (lt_of_lt_of_le (cabefged eabefg) eabdfg.le)
        · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (cabdeggf eabdeg) eacefg.ge) macgadg) eabdfg.le)
          · exact lt_irrefl _ (lt_trans (lt_trans (cacefgcb eacefg) mabgaeg) (cabdfgde eabdfg))
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacefged eacefg) eabdfg.le) mbdfcdf)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacefggd eacefg) eabdef.le) mbdecde)
        · exact lt_irrefl _ (lt_of_lt_of_le (cabefggd eabefg) eabdef.le)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabdeggf eabdeg) maefafg) eabdfg.le)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le maegafg eabdfg.le) eabdeg.ge)
  · rcases qacdef with eacdef|eacdef|eacdef|eacdef|eacdef
    · rcases qabdeg with eabdeg|eabdeg|eabdeg|eabdeg|eabdeg
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le madeaef eabefg.ge) eabdeg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) mabgbdg)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cabefged eabefg) eadefg.le) eabdef.le) mbdebdf)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cabefgfd eabefg) eadefg.le) eabdef.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabefggd eabefg) madfaef) eabdef.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgdb eadefg) eabdeg.le) madeaef) maefbef)
        · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgeb eadefg) eabdeg.le) madeadf) madfbdf)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgfb eadefg) eabdeg.le) madebde)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefggc eadefg) eacdef.le) madecde)
      · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le mabgadg eadefg.le) eabdef.le) eabdeg.ge)
        · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdc eadefg) (cabdegbc eabdeg)) mcdecef)
        · exact lt_irrefl _ (lt_trans (lt_trans (cadefgec eadefg) (cabdegbc eabdeg)) mcdecdf)
        · exact lt_irrefl _ (lt_trans (cadefgfc eadefg) (cabdegbc eabdeg))
        · exact lt_irrefl _ (lt_trans (lt_trans (cadefggc eadefg) macfacg) (cabdegbc eabdeg))
      · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le mabgadg eabdeg.le) eabdef.ge) eabefg.ge)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabdegdf eabdeg) eabefg.ge) mabgafg)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabefged eabefg) eabdeg.le) mbdebdf)
        · exact lt_irrefl _ (lt_of_lt_of_le (cabefgfd eabefg) eabdeg.le)
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabefggd eabefg) madfadg) eabdeg.le)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le maefaeg eabdeg.le) eabdef.ge)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabdeggf eabdeg) eabdef.le) mbdebdf)
    · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdefcb eacdef) mabfaef) eabdef.le)
    · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le mbdecde eacdef.ge) madfaef) eabdef.le)
    · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdecde eacdef.ge) eabdef.le)
    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le mcdecdf eacdef.ge) eabdef.le) mbdecde)
  · rcases qabdeg with eabdeg|eabdeg|eabdeg|eabdeg|eabdeg
    · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
      · rcases qbdefg with ebdefg|ebdefg|ebdefg|ebdefg|ebdefg
        · exact lt_irrefl _ (lt_of_lt_of_le (cbdefgba ebdefg) eadefg.le)
        · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgdc ebdefg) mbcgcdg) (cadefgac eadefg))
        · exact lt_irrefl _ (lt_trans (lt_trans (cbdefgec ebdefg) (cabdegac eabdeg)) mcdecdf)
        · exact lt_irrefl _ (lt_trans (cbdefgfc ebdefg) (cabdegac eabdeg))
        · exact lt_irrefl _ (lt_trans (lt_trans (cbdefggc ebdefg) mbcfbcg) (cabdegac eabdeg))
      · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgdb eadefg) eabdeg.le) madeaef) maefbef)
      · exact lt_irrefl _ (lt_trans (lt_trans (lt_of_lt_of_le (cadefgeb eadefg) eabdeg.le) madeadf) madfbdf)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgfb eadefg) eabdeg.le) madebde)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_trans (cadefggb eadefg) mabfabg) eabdeg.le) madebde)
    · rcases qadefg with eadefg|eadefg|eadefg|eadefg|eadefg
      · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mabgadg eadefg.le) eabefg.ge)
        · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cadefgab eadefg) eabefg.ge) mabgbdg)
        · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cabefged eabefg) eadefg.le) eabdef.le)
        · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacefgcb eacefg) mabgafg) eabefg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le (cacefged eacefg) eadefg.le) eabdef.le) mbdfcdf)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbefcef eacefg.ge) eabefg.le)
          · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le mcefceg eacefg.ge) eabefg.le) mbefcef)
        · rcases qabdfg with eabdfg|eabdfg|eabdfg|eabdfg|eabdfg
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cabefggd eabefg) eabdfg.ge) eabdeg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdebdf eabdfg.ge) eabdeg.le)
          · rcases qacefg with eacefg|eacefg|eacefg|eacefg|eacefg
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le macgadg eadefg.le) eacefg.ge)
            · exact lt_irrefl _ (lt_trans (lt_trans (cacefgcb eacefg) mabgaeg) (cabdfgde eabdfg))
            · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacefged eacefg) eabdfg.le) mbdfcdf)
            · rcases qacdeg with eacdeg|eacdeg|eacdeg|eacdeg|eacdeg
              · rcases qacdfg with eacdfg|eacdfg|eacdfg|eacdfg|eacdfg
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le madeadf eacdfg.ge) eacdeg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdfgcb eacdfg) mabgadg) eabdfg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdfcdf eacdfg.ge) eabdfg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mcdfcef eacefg.ge) eacdfg.le)
                · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le (cadefgac eadefg) eacefg.ge) eacdfg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (cacdegcb eacdeg) eabdeg.le)
              · exact lt_irrefl _ (lt_of_lt_of_le (cacdegdf eacdeg) eacefg.ge)
              · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cacdegef eacdeg) mcdfcef) eacefg.ge)
              · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cacdeggf eacdeg) eabdef.le) mbdfcdf)
            · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbegceg eacefg.ge) eabefg.le)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le maefafg eabdfg.le) eabdef.ge)
          · exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le mbdgbeg eabefg.ge) eabdfg.le)
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefgdc eadefg) (cabdegbc eabdeg)) mcdecef)
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefgec eadefg) (cabdegbc eabdeg)) mcdecdf)
      · exact lt_irrefl _ (lt_trans (cadefgfc eadefg) (cabdegbc eabdeg))
      · exact lt_irrefl _ (lt_trans (lt_trans (cadefggc eadefg) macfacg) (cabdegbc eabdeg))
    · rcases qabefg with eabefg|eabefg|eabefg|eabefg|eabefg
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (lt_of_lt_of_le mbdebdf eabdef.ge) eabefg.ge) mabgadg) eabdeg.le)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabdegdf eabdeg) eabefg.ge) mabgafg)
      · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabefged eabefg) eabdeg.le) mbdebdf)
      · exact lt_irrefl _ (lt_of_lt_of_le (cabefgfd eabefg) eabdeg.le)
      · exact lt_irrefl _ (lt_of_lt_of_le (lt_trans (cabefggd eabefg) madfadg) eabdeg.le)
    · exact lt_irrefl _ (lt_trans (lt_of_lt_of_le (cabdegef eabdeg) eabdef.ge) maefafg)
    · exact lt_irrefl _ (lt_of_lt_of_le (cabdeggf eabdeg) eabdef.le)



theorem win {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {F : ℝ → ℝ → ℝ²} {k : ℝ} (frame : Frame F k) (pos : 0 < k)
    {S : Finset ℝ} (realize : ∀ u ∈ S, ∃ t : ℝ, t ≠ 0 ∧ t^2 = u ∧ pt F t ∈ X)
    {a b c d e f g : ℝ} (ha : 0 < a) (ab : a < b)
    (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) (fg : f < g)
    (base : 1 < a*b*d*e) (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (md : d ∈ S) (me : e ∈ S) (mf : f ∈ S) (mg : g ∈ S) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨u,mu,v,mv,w,mw,x,mx,y,my,hu,uv,vw,wx,xy,good⟩ :=
    selection ha ab bc cd de ef fg base S ma mb mc md me mf mg
  apply to_plane gp frame pos hu uv vw wx xy good
  intro i hi
  have sub : {u,v,w,x,y} ⊆ S := insert_subset mu (insert_subset mv
    (insert_subset mw (insert_subset mx (singleton_subset_iff.mpr my))))
  obtain ⟨t,_,sq,mem⟩ := realize i (sub hi)
  exact ⟨t,sq,mem⟩

theorem inverted {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {F : ℝ → ℝ → ℝ²} {k : ℝ} (frame : Frame F k) (pos : 0 < k)
    {S : Finset ℝ} (realize : ∀ u ∈ S, ∃ t : ℝ, t ≠ 0 ∧ t^2 = u ∧ pt F t ∈ X)
    {a b c d e f g : ℝ} (ha : 0 < a) (ab : a < b)
    (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) (fg : f < g)
    (base : c*d*f*g < 1) (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (md : d ∈ S) (me : e ∈ S) (mf : f ∈ S) (mg : g ∈ S) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let C := S.image (fun u => u⁻¹)
  let G := fun a b => F b a
  have swapFrame : Frame G k := by
    intro a b c d
    unfold G
    rw [frame,add_comm]
  have real' : ∀ u ∈ C, ∃ t : ℝ, t ≠ 0 ∧ t^2 = u ∧ pt G t ∈ X := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨t,nz,sq,mem⟩ := realize u hu
    exact ⟨t⁻¹,inv_ne_zero nz,by rw [inv_pow,sq],by simpa [pt,G,one_div] using mem⟩
  have hb := ha.trans ab
  have hc := hb.trans bc
  have hd := hc.trans cd
  have he := hd.trans de
  have hf := he.trans ef
  have hg := hf.trans fg
  have flip {u v : ℝ} (hu : 0 < u) (lt : u < v) : v⁻¹ < u⁻¹ := by
    simpa only [← one_div] using one_div_lt_one_div_of_lt hu lt
  have big : 1 < g⁻¹*f⁻¹*d⁻¹*c⁻¹ := by
    have eq : g⁻¹*f⁻¹*d⁻¹*c⁻¹ = (c*d*f*g)⁻¹ := by simp only [mul_inv_rev,mul_assoc]
    rw [eq,← one_div]
    apply (lt_div_iff₀ (by positivity)).mpr
    simpa using base
  have m {x} (h : x ∈ S) : x⁻¹ ∈ C := mem_image_of_mem _ h
  exact win gp swapFrame pos real' (inv_pos.mpr hg) (flip hf fg) (flip he ef) (flip hd de)
    (flip hc cd) (flip hb bc) (flip ha ab) big (m mg) (m mf) (m me) (m md) (m mc) (m mb) (m ma)

lemma unit_circle {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {F : ℝ → ℝ → ℝ²} {k : ℝ} (frame : Frame F k) (pos : 0 < k)
    {a b c d : ℝ} (ma : pt F a ∈ X) (mb : pt F b ∈ X) (mc : pt F c ∈ X) (md : pt F d ∈ X)
    (ab : a^2 < b^2) (bc : b^2 < c^2) (cd : c^2 < d^2) (unit : a*b*c*d=1) : False := by
  have ne {x y : ℝ} (lt : x^2 < y^2) : pt F x ≠ pt F y := by
    intro eq
    have h := frame x (1/x) y (1/y)
    change dist (pt F x) (pt F y)^2 = _ at h
    rw [eq,dist_self,zero_pow (by decide)] at h
    have z := (mul_eq_zero.mp h.symm).resolve_left pos.ne'
    have same : x=y := by nlinarith [sq_nonneg (1/x-1/y)]
    rw [same] at lt
    exact lt_irrefl _ lt
  let o := F ((a+b+c+d)/2) ((a*b*c+a*b*d+a*c*d+b*c*d)/2)
  have aux (u v w z : ℝ) (prod : u*v*w*z=1)
      (sum : u+v+w+z=a+b+c+d) (sum3 : u*v*w+u*v*z+u*w*z+v*w*z=a*b*c+a*b*d+a*c*d+b*c*d) :
      dist (pt F u) o = dist (pt F v) o := by
    have un : u ≠ 0 := by intro e; simp [e] at prod
    have vn : v ≠ 0 := by intro e; simp [e] at prod
    have ui : 1/u = v*w*z := (div_eq_iff un).mpr (by nlinarith only [prod])
    have vi : 1/v = u*w*z := (div_eq_iff vn).mpr (by nlinarith only [prod])
    have sq : dist (pt F u) o ^ 2 = dist (pt F v) o ^ 2 := by
      unfold pt o
      rw [frame,frame,ui,vi,← sum,← sum3]
      linear_combination k*(u-v)*(w+z)*prod
    nlinarith [dist_nonneg (x := pt F u) (y := o),dist_nonneg (x := pt F v) (y := o)]
  have ba := aux b a c d (by linear_combination unit) (by ring) (by ring)
  have ca := aux c a b d (by linear_combination unit) (by ring) (by ring)
  have da := aux d a b c (by linear_combination unit) (by ring) (by ring)
  have sz : ({pt F a,pt F b,pt F c,pt F d} : Finset ℝ²).card = 4 := by
    simp [ne ab,ne bc,ne cd,ne (ab.trans bc),ne (bc.trans cd),ne (ab.trans (bc.trans cd))]
  have different := OMA.CircumradiusHyperbola.four_mem_ne_centers gp.2 (dist (pt F a) o)
    ma mb mc md sz (o₁ := o) (o₂ := o) (by simp [ca,da]) (by simp [ba,ca,da])
  exact different rfl



lemma square_bound (P S : Finset ℝ) (h : ∀ t ∈ P, t^2 ∈ S) : P.card ≤ 2*S.card := by
  let A := S.image Real.sqrt
  let B := S.image fun x => -Real.sqrt x
  have incl : P ⊆ A ∪ B := by
    intro t ht
    by_cases hp : 0 ≤ t
    · exact mem_union_left _ (mem_image.mpr ⟨t^2,h t ht,Real.sqrt_sq hp⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨t^2,h t ht,by
        rw [Real.sqrt_sq_eq_abs,abs_of_nonpos (le_of_not_ge hp),neg_neg]⟩)
  have ca : A.card ≤ S.card := card_image_le
  have cb : B.card ≤ S.card := card_image_le
  have cap := (card_le_card incl).trans (card_union_le A B)
  omega

lemma unit_cap {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {F : ℝ → ℝ → ℝ²} {k : ℝ} (frame : Frame F k) (pos : 0 < k)
    (P : Finset ℝ) (on : ∀ t ∈ P, pt F t ∈ X)
    (S : Finset ℝ) (eq : S = P.image (fun t => t^2))
    {a b c d : ℝ} (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S) (md : d ∈ S)
    (ab : a < b) (bc : b < c) (cd : c < d) (unit : a*b*c*d = 1) :
    P.card + 2 ≤ 2*S.card := by
  have get {x} (h : x ∈ S) : ∃ t ∈ P, t^2=x := mem_image.mp (eq ▸ h)
  obtain ⟨u,mu,su⟩ := get ma
  obtain ⟨v,mv,sv⟩ := get mb
  obtain ⟨w,mw,sw⟩ := get mc
  obtain ⟨z,mz,sz⟩ := get md
  have neg {x y : ℝ} (mx : x ∈ P) (my : y ∈ P) (sx : x^2=a) (sy : y^2=b) :
      x*y*w*z = -1 := by
    have sq : (x*y*w*z)^2=1 := by rw [mul_pow,mul_pow,mul_pow,sx,sy,sw,sz,unit]
    have no : x*y*w*z ≠ 1 := unit_circle gp frame pos (on x mx) (on y my) (on w mw) (on z mz)
      (by rw [sx,sy]; exact ab) (by rw [sy,sw]; exact bc) (by rw [sw,sz]; exact cd)
    rcases (sq_eq_one_iff).mp sq with h|h
    · exact (no h).elim
    · exact h
  have old := neg mu mv su sv
  have unique1 {x} (h : x ∈ P) (e : x^2=a) : x=u := by
    have k := neg h mv e sv
    linear_combination x*old-u*k
  have unique2 {x} (h : x ∈ P) (e : x^2=b) : x=v := by
    have k := neg mu h su e
    linear_combination x*old-v*k
  have uv : u ≠ v := by intro e; rw [e,sv] at su; exact ab.ne su.symm
  have bound := square_bound ((P.erase u).erase v) ((S.erase a).erase b) (by
    intro x h
    obtain ⟨xv,h⟩ := mem_erase.mp h
    obtain ⟨xu,h⟩ := mem_erase.mp h
    have m : x^2 ∈ S := by rw [eq]; exact mem_image_of_mem _ h
    exact mem_erase.mpr ⟨fun e => xv (unique2 h e),mem_erase.mpr ⟨fun e => xu (unique1 h e),m⟩⟩)
  have bv := mem_erase.mpr ⟨uv.symm,mv⟩
  have ba := mem_erase.mpr ⟨ab.ne.symm,mb⟩
  have cs := card_pos.mpr (show (S.erase a).Nonempty from ⟨b,ba⟩)
  rw [card_erase_of_mem bv,card_erase_of_mem mu,card_erase_of_mem ba,card_erase_of_mem ma] at bound
  rw [card_erase_of_mem ma] at cs
  omega

theorem signed_selection {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {F : ℝ → ℝ → ℝ²} {k : ℝ} (frame : Frame F k) (pos : 0 < k)
    (P : Finset ℝ) (many : 17 ≤ P.card) (on : ∀ t ∈ P, t ≠ 0 ∧ pt F t ∈ X) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let S := P.image (fun t => t^2)
  have cap := square_bound P S (fun _ h => mem_image_of_mem _ h)
  have nine : 9 ≤ S.card := by omega
  have real' : ∀ u ∈ S, ∃ t : ℝ, t ≠ 0 ∧ t^2=u ∧ pt F t ∈ X := by
    intro u hu
    obtain ⟨t,ht,sq⟩ := mem_image.mp hu
    exact ⟨t,(on t ht).1,sq,(on t ht).2⟩
  have positive {u} (h : u ∈ S) : 0 < u := by
    obtain ⟨t,nz,sq,_⟩ := real' _ h
    exact sq ▸ sq_pos_of_ne_zero nz
  obtain ⟨a,ha,Ua,sa,na,la⟩ := peel S (S.card-1) (by omega)
  have ma : a ∈ S := ha
  have suba : Ua ⊆ S := sa
  obtain ⟨b,hb,Ub,sb,nb,lb⟩ := peel Ua (S.card-2) (by omega)
  have mb : b ∈ S := suba hb
  have subb : Ub ⊆ S := sb.trans suba
  have ab := la _ hb
  obtain ⟨c,hc,Uc,sc,nc,lc⟩ := peel Ub (S.card-3) (by omega)
  have mc : c ∈ S := subb hc
  have subc : Uc ⊆ S := sc.trans subb
  have bc := lb _ hc
  obtain ⟨d,hd,Ud,sd,nd,ld⟩ := peel Uc (S.card-4) (by omega)
  have md : d ∈ S := subc hd
  have subd : Ud ⊆ S := sd.trans subc
  have cd := lc _ hd
  obtain ⟨e,he,Ue,se,ne,le⟩ := peel Ud (S.card-5) (by omega)
  have me : e ∈ S := subd he
  have sube : Ue ⊆ S := se.trans subd
  have de := ld _ he
  obtain ⟨f,hf,Uf,sf,nf,lf⟩ := peel Ue (S.card-6) (by omega)
  have mf : f ∈ S := sube hf
  have subf : Uf ⊆ S := sf.trans sube
  have ef := le _ hf
  obtain ⟨g,hg,Ug,sg,ng,lg⟩ := peel Uf (S.card-7) (by omega)
  have mg : g ∈ S := subf hg
  have subg : Ug ⊆ S := sg.trans subf
  have fg := lf _ hg
  obtain ⟨h,hh,Uh,sh,nh,lh⟩ := peel Ug (S.card-8) (by omega)
  have mh : h ∈ S := subg hh
  have subh : Uh ⊆ S := sh.trans subg
  have gh := lg _ hh
  obtain ⟨i,iM,Ui,si,ni,li⟩ := peel Uh (S.card-9) (by omega)
  have mi : i ∈ S := subh iM
  have subi : Ui ⊆ S := si.trans subh
  have hi := lh _ iM
  rcases lt_trichotomy (c*d*f*g) 1 with lt|eq|gt
  · exact inverted gp frame pos real' (positive ma) ab bc cd de ef fg lt ma mb mc md me mf mg
  · have small := unit_cap gp frame pos P (fun t h => (on t h).2) S rfl mc md mf mg cd (de.trans ef) fg eq
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Ui.card by omega)
    have big : 1 < c*d*f*h := by
      rw [← eq]
      exact mul_lt_mul_of_pos_left gh (mul_pos (mul_pos (positive mc) (positive md)) (positive mf))
    exact win gp frame pos real' (positive mc) cd de ef (fg.trans gh) hi (li _ hj) big
      mc md me mf mh mi (subi hj)
  · exact win gp frame pos real' (positive mc) cd de ef fg gh hi gt mc md me mf mg mh mi

theorem population {X H : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sub : H ⊆ X) (large : 17 ≤ H.card)
    {F : ℝ → ℝ → ℝ²} {k : ℝ} (frame : Frame F k) (pos : 0 < k)
    (on : ∀ p ∈ H, ∃ t : ℝ, t ≠ 0 ∧ pt F t = p) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  classical
  choose t nz eq using on
  let v (p : ℝ²) := if h : p ∈ H then t p h else 0
  have tv {p : ℝ²} (h : p ∈ H) : v p = t p h := by simp [v,h]
  let P := H.image v
  have back {p} (h : p ∈ H) : pt F (v p) = p := by rw [tv h,eq]
  have size : P.card = H.card := card_image_iff.mpr (fun p h q k e =>
    (back h).symm.trans ((congrArg (pt F) e).trans (back k)))
  apply signed_selection gp frame pos P (by omega)
  intro u hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact ⟨by rw [tv hp]; exact nz p hp,by rw [back hp]; exact sub hp⟩

open OMA.CircumradiusHyperbola
lemma onto (u v : ℝ² → ℝ) {A : ℝ} (pos : 0 < A)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2=A*dist x y^2) :
    ∀ a b : ℝ, ∃ p, u p=a ∧ v p=b := by
  let z (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]
  let U (x y : ℝ) := u (z x y)-u (z 0 0)
  let V (x y : ℝ) := v (z x y)-v (z 0 0)
  have eq (x y s t : ℝ) : (U x y-U s t)^2+(V x y-V s t)^2=A*((x-s)^2+(y-t)^2) := by
    have h := iso (z x y) (z s t)
    rw [dist_sq] at h
    change _ = A*((x-s)^2+(y-t)^2) at h
    unfold U V
    linear_combination h
  have norm (x y : ℝ) : U x y ^ 2 + V x y ^ 2 = A*(x^2+y^2) := by
    simpa [U,V] using eq x y 0 0
  have dot (x y s t : ℝ) : U x y*U s t+V x y*V s t=A*(x*s+y*t) := by
    linear_combination (norm x y + norm s t - eq x y s t)/2
  let e := U 1 0
  let f := V 1 0
  let g := U 0 1
  let h := V 0 1
  have ef : e^2+f^2=A := by simpa [e,f] using norm 1 0
  have gh : g^2+h^2=A := by simpa [g,h] using norm 0 1
  have perp : e*g+f*h=0 := by simpa [e,f,g,h] using dot 1 0 0 1
  have det : e*h-f*g ≠ 0 := by
    have id : (e*h-f*g)^2=(e^2+f^2)*(g^2+h^2)-(e*g+f*h)^2 := by ring
    rw [ef,gh,perp] at id
    intro zero
    rw [zero] at id
    nlinarith
  intro a b
  let r := a-u (z 0 0)
  let t := b-v (z 0 0)
  let x := (e*r+f*t)/A
  let y := (g*r+h*t)/A
  have first : e*(U x y-r)+f*(V x y-t)=0 := by
    have i : e*U x y+f*V x y=A*x := by simpa [e,f] using dot 1 0 x y
    have j : A*x=e*r+f*t := by unfold x; field_simp
    linear_combination i+j
  have last : g*(U x y-r)+h*(V x y-t)=0 := by
    have i : g*U x y+h*V x y=A*y := by simpa [g,h] using dot 0 1 x y
    have j : A*y=g*r+h*t := by unfold y; field_simp
    linear_combination i+j
  have p : (e*h-f*g)*(U x y-r)=0 := by linear_combination h*first-f*last
  have q : (e*h-f*g)*(V x y-t)=0 := by linear_combination e*last-g*first
  have l := (mul_eq_zero.mp p).resolve_left det
  have k := (mul_eq_zero.mp q).resolve_left det
  unfold U r at l
  unfold V t at k
  exact ⟨z x y,by linarith,by linarith⟩

theorem from_coords {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sub : S ⊆ X) (big : 17 ≤ S.card) (u v : ℝ² → ℝ) {A : ℝ} (pos : 0 < A)
    (on : ∀ x ∈ S, u x*v x=1)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2=A*dist x y^2) :
    ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y := by
  choose F h k using onto u v pos iso
  have frame : Frame F (1/A) := by
    intro a b c d
    have e := iso (F a b) (F c d)
    rw [h,h,k,k] at e
    field_simp
    linarith only [e]
  apply population gp sub big frame (by positivity)
  intro p hp
  have e := on p hp
  have nz : u p ≠ 0 := by intro zero; simp [zero] at e
  have inv : 1/u p=v p := (div_eq_iff nz).mpr (by linarith)
  refine ⟨u p,nz,?_⟩
  unfold pt
  rw [inv]
  have i := iso (F (u p) (v p)) p
  rw [h,k,sub_self,sub_self] at i
  have sq : dist (F (u p) (v p)) p ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith only [i] : A*dist (F (u p) (v p)) p ^ 2=0)).resolve_left (ne_of_gt pos)
  exact dist_eq_zero.mp (by nlinarith only [sq])
end Erdos827Hyperbola

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1.H1 := @Erdos827Hyperbola.from_coords

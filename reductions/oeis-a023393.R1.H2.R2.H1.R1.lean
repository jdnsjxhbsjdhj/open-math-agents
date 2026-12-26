import OMAReductions.R_oeis_a023393_R1_H2_R2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

-- Credit: @science-prince (Dot, GPT-6.2 Sol max). Parent reduction separates the radius-six antipodal case.

namespace A023393Saturation
noncomputable section

/-- Squared separation at radial lengths a,b and unit-direction inner product z. -/
private def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z

private def pushed (R T a : ℝ) : ℝ := if T ≤ a then R else a

theorem D_swap (a b z : ℝ) : D a b z = D b a z := by
  unfold D
  ring

theorem pushing_ordered {R T a b z : ℝ}
    (hR : 2 < R) (hT : R - 4/R ≤ T)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ R) (hz : z ≤ 1)
    (hsep : 4 ≤ D a b z) : 4 ≤ D (pushed R T a) (pushed R T b) z := by
  have hRp : 0 < R := by linarith
  have hRne : R ≠ 0 := ne_of_gt hRp
  by_cases hBT : T ≤ b
  · have hAT : T ≤ a := hBT.trans hba
    simp only [pushed, if_pos hAT, if_pos hBT]
    let g : ℝ := 1-2/R^2
    have hg : g ≤ 1 := by
      have hh : 0 ≤ 2/R^2 := by positivity
      dsimp [g]
      linarith
    have inc : 0 ≤ R+a-2*g*b := by
      have hw := mul_nonneg (sub_nonneg.mpr hg) hb
      nlinarith only [ha,hba,hw]
    have step1 : D a b g ≤ D R b g := by
      have hw := mul_nonneg (sub_nonneg.mpr ha) inc
      unfold D
      nlinarith only [hw]
    have ident : D R b g-4 = (R-b)*(R-b-4/R) := by
      dsimp only [g,D]
      field_simp [hRne]
      ring
    have step2 : D R b g ≤ 4 := by
      have hx : 0 ≤ R-b := sub_nonneg.mpr (hba.trans ha)
      have hy : R-b-4/R ≤ 0 := by linarith only [hT,hBT]
      have hw := mul_nonpos_of_nonneg_of_nonpos hx hy
      linarith only [ident,hw]
    have hZ : z ≤ g := by
      by_contra! hn
      have h4R : (4 : ℝ)/R < R :=
        (div_lt_iff₀ hRp).mpr (by nlinarith only [hR,sq_nonneg (R-2)])
      have hbp : 0 < b := by linarith only [hT,hBT,h4R]
      have hap : 0 < a := hbp.trans_le hba
      have hw := mul_pos (mul_pos hap hbp) (sub_pos.mpr hn)
      have hlt : D a b z < D a b g := by unfold D; nlinarith only [hw]
      exact (not_lt_of_ge hsep) (hlt.trans_le (step1.trans step2))
    have eqg : D R R g = 4 := by
      dsimp only [g,D]
      field_simp [hRne]
      ring
    have hw := mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hZ)
    have hdiff : D R R g ≤ D R R z := by
      unfold D
      nlinarith only [hw]
    rw [← eqg]
    exact hdiff
  · by_cases hAT : T ≤ a
    · simp only [pushed, if_pos hAT, if_neg hBT]
      have inc : 0 ≤ R+a-2*z*b := by
        have hw := mul_nonneg (sub_nonneg.mpr hz) hb
        nlinarith only [ha,hba,hw]
      have hw := mul_nonneg (sub_nonneg.mpr ha) inc
      unfold D at *
      nlinarith only [hsep,hw]
    · simpa only [pushed, if_neg hAT, if_neg hBT] using hsep

/-- Moving all radii above a common threshold to R preserves separation 2. -/
theorem pushing_preserves_distance {R T a b z : ℝ}
    (hR : 2 < R) (hT : R - 4/R ≤ T)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ R) (hb : b ≤ R) (hz : z ≤ 1)
    (hsep : 4 ≤ D a b z) : 4 ≤ D (pushed R T a) (pushed R T b) z := by
  rcases le_total b a with h | h
  · exact pushing_ordered hR hT hb0 h ha hz hsep
  · rw [D_swap] at hsep ⊢
    exact pushing_ordered hR hT ha0 h hb hz hsep

private abbrev Pt := ℝ × ℝ
private def sq (x : Pt) : ℝ := x.1^2+x.2^2
private def dot (x y : Pt) : ℝ := x.1*y.1+x.2*y.2
private def diff (x y : Pt) : Pt := (x.1-y.1,x.2-y.2)
private def scale (a : ℝ) (x : Pt) : Pt := (a*x.1,a*x.2)
private def radius (x : Pt) : ℝ := Real.sqrt (sq x)
private def unit (x : Pt) : Pt := if radius x = 0 then (1,0) else scale (1/radius x) x
private def push (R T : ℝ) (x : Pt) : Pt := scale (pushed R T (radius x)) (unit x)

theorem sq_nonneg (x : Pt) : 0 ≤ sq x := by unfold sq; positivity

theorem radius_sq (x : Pt) : radius x ^ 2 = sq x := Real.sq_sqrt (sq_nonneg x)

theorem sq_scale (a : ℝ) (x : Pt) : sq (scale a x) = a^2 * sq x := by
  simp [sq,scale]
  ring

theorem unit_sq (x : Pt) : sq (unit x) = 1 := by
  by_cases h : radius x = 0
  · norm_num [unit,h,sq]
  · rw [unit, if_neg h, sq_scale, ← radius_sq]
    field_simp [h]

theorem normalized (x : Pt) : scale (radius x) (unit x) = x := by
  by_cases h : radius x = 0
  · have hs := radius_sq x
    rw [h,zero_pow (by decide)] at hs
    have hx : x.1 = 0 := by unfold sq at hs; nlinarith
    have hy : x.2 = 0 := by unfold sq at hs; nlinarith
    rw [unit, if_pos h, h]
    exact Prod.ext (by simpa [scale] using hx.symm) (by simpa [scale] using hy.symm)
  · rw [unit, if_neg h]
    apply Prod.ext
    · change radius x * (1/radius x * x.1) = x.1
      field_simp [h]
    · change radius x * (1/radius x * x.2) = x.2
      field_simp [h]

theorem sq_diff_D (a b : ℝ) (x y : Pt) (hx : sq x = 1) (hy : sq y = 1) :
    sq (diff (scale a x) (scale b y)) = D a b (dot x y) := by
  have hS : sq (diff (scale a x) (scale b y)) = a^2*sq x+b^2*sq y-2*a*b*dot x y := by
    simp [sq,diff,scale,dot]
    ring
  rw [hS,hx,hy]
  simp [D]

theorem unit_dot_le_one (x y : Pt) : dot (unit x) (unit y) ≤ 1 := by
  have h := sq_nonneg (diff (unit x) (unit y))
  have hh : sq (diff (unit x) (unit y)) =
      sq (unit x)+sq (unit y)-2*dot (unit x) (unit y) := by
    simp [sq,diff,dot]
    ring
  rw [hh,unit_sq,unit_sq] at h
  linarith only [h]

/-- Saturation of real planar centers is valid with arbitrary input symmetry. -/
theorem saturated_separation (R T : ℝ) (p q : Pt)
    (hR : 2 < R) (hT : R-4/R ≤ T)
    (hp : radius p ≤ R) (hq : radius q ≤ R) (hsep : 4 ≤ sq (diff p q)) :
    4 ≤ sq (diff (push R T p) (push R T q)) := by
  rw [push,push,sq_diff_D _ _ _ _ (unit_sq p) (unit_sq q)]
  apply pushing_preserves_distance hR hT (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hp hq
    (unit_dot_le_one p q)
  have h := sq_diff_D (radius p) (radius q) (unit p) (unit q) (unit_sq p) (unit_sq q)
  rw [normalized,normalized] at h
  exact h ▸ hsep

theorem saturated_stays_inside (R T : ℝ) (p : Pt)
    (hR : 0 ≤ R) (hp : radius p ≤ R) : sq (push R T p) ≤ R^2 := by
  unfold push
  rw [sq_scale,unit_sq,mul_one]
  by_cases h : T ≤ radius p
  · simp [pushed,h]
  · rw [pushed,if_neg h]
    have hr : 0 ≤ radius p := Real.sqrt_nonneg _
    have hd := mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hR hr)
    nlinarith only [hd]


private def neg (p : Pt) : Pt := (-p.1,-p.2)

theorem sq_neg (p : Pt) : sq (neg p) = sq p := by
  simp [sq,neg]

theorem radius_neg (p : Pt) : radius (neg p) = radius p := by
  rw [radius,radius,sq_neg]

theorem scale_neg (a : ℝ) (p : Pt) : scale a (neg p) = neg (scale a p) := by
  apply Prod.ext <;> simp [scale,neg]

theorem opposite_input_radius (p : Pt) (h : 4 ≤ sq (diff p (neg p))) : 1 ≤ radius p := by
  have hs : sq (diff p (neg p)) = 4 * sq p := by
    simp [sq,diff,neg]
    ring
  rw [hs,← radius_sq] at h
  have hr : 0 ≤ radius p := Real.sqrt_nonneg _
  by_contra! hlt
  have hh := mul_pos (sub_pos.mpr hlt) (show 0 < 1+radius p by linarith only [hr])
  nlinarith only [h,hh]

theorem unit_neg (p : Pt) (h : radius p ≠ 0) : unit (neg p) = neg (unit p) := by
  unfold unit
  rw [radius_neg,if_neg h,if_neg h,scale_neg]

theorem push_neg (R T : ℝ) (p : Pt) (h : radius p ≠ 0) :
    push R T (neg p) = neg (push R T p) := by
  unfold push
  rw [radius_neg,unit_neg _ h,scale_neg]

theorem normalized_pushed_radius (R T : ℝ) (p : Pt) (hR0 : 0 ≤ R) :
    radius (push R T p) = pushed R T (radius p) := by
  change Real.sqrt (sq (scale (pushed R T (radius p)) (unit p))) = pushed R T (radius p)
  rw [sq_scale,unit_sq,mul_one,Real.sqrt_sq_eq_abs]
  apply abs_of_nonneg
  by_cases h : T ≤ radius p
  · rwa [pushed,if_pos h]
  · rw [pushed,if_neg h]
    exact Real.sqrt_nonneg (sq p)



theorem radius_of_sq_bound (x : Pt) {R : ℝ} (hR : 0 ≤ R) (h : sq x ≤ R^2) :
    radius x ≤ R := by
  have hn : 0 ≤ radius x := Real.sqrt_nonneg _
  have hx := radius_sq x
  by_contra! hg
  have hprod := mul_pos (sub_pos.mpr hg)
    (show 0 < radius x + R by linarith only [hR,hg])
  nlinarith only [h,hx,hprod]

theorem unit_snd_nonneg (x : Pt) (h : 0 ≤ x.2) : 0 ≤ (unit x).2 := by
  by_cases hr : radius x = 0
  · simp [unit,hr]
  · rw [unit,if_neg hr]
    have hrad : 0 ≤ radius x := Real.sqrt_nonneg _
    change 0 ≤ (1/radius x)*x.2
    exact mul_nonneg (div_nonneg (by norm_num) hrad) h

theorem unit_in_interval (u : Pt) (hu : sq u = 1) : -1 ≤ u.1 ∧ u.1 ≤ 1 := by
  have hb : u.1^2 ≤ 1 := by unfold sq at hu; nlinarith only [hu, _root_.sq_nonneg u.2]
  constructor
  · by_contra! h
    have hp := mul_pos (show 0 < -(u.1+1) by linarith only [h])
      (show 0 < 1-u.1 by linarith only [h])
    nlinarith only [hp,hb]
  · by_contra! h
    have hp := mul_pos (show 0 < u.1-1 by linarith only [h])
      (show 0 < 1+u.1 by linarith only [h])
    nlinarith only [hp,hb]

private def argUpper (u : Pt) : ℝ := Real.arccos u.1

theorem upper_polar (u : Pt) (hu : sq u = 1) (hy : 0 ≤ u.2) :
    u = (Real.cos (argUpper u), Real.sin (argUpper u)) := by
  have hb := unit_in_interval u hu
  apply Prod.ext
  · exact (Real.cos_arccos hb.1 hb.2).symm
  · change u.2 = Real.sin (Real.arccos u.1)
    rw [Real.sin_arccos]
    have hs : 1-u.1^2 = u.2^2 := by unfold sq at hu; linarith only [hu]
    rw [hs,Real.sqrt_sq_eq_abs,abs_of_nonneg hy]

theorem dot_polar_eq (u v : Pt) (hu : sq u = 1) (hv : sq v = 1)
    (huy : 0 ≤ u.2) (hvy : 0 ≤ v.2) :
    dot u v = Real.cos (argUpper v - argUpper u) := by
  have eu := upper_polar u hu huy
  have ev := upper_polar v hv hvy
  have hu1 := congrArg Prod.fst eu
  have hu2 := congrArg Prod.snd eu
  have hv1 := congrArg Prod.fst ev
  have hv2 := congrArg Prod.snd ev
  simp only [dot,Real.cos_sub]
  rw [hu1,hu2,hv1,hv2]
  ring

theorem dot_neg_right (u v : Pt) : dot u (neg v) = -dot u v := by
  simp [dot,neg]
  ring

/-- Direct transformation of the H1 geometry into sorted-angle-ready projective coordinates. -/
theorem antipodal_to_polar {n : ℕ} (R T : ℝ) (p : Fin n → Bool → Pt)
    (hR : 2 < R) (hT : R-4/R ≤ T)
    (hrad : ∀ i b, sq (p i b) ≤ R^2)
    (hsep : ∀ i j b c, i ≠ j ∨ b ≠ c → 4 ≤ sq (diff (p i b) (p j c)))
    (hanti : ∀ i b, p i (!b) = neg (p i b)) :
    ∃ r θ : Fin n → ℝ,
      (∀ i, 1 ≤ r i ∧ r i ≤ R ∧ (r i < T ∨ r i = R)) ∧
      (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) ∧
      (∀ i j, i ≠ j →
        4 ≤ D (r i) (r j) (Real.cos (θ j - θ i)) ∧
        4 ≤ D (r i) (r j) (-Real.cos (θ j - θ i))) := by
  let b (i : Fin n) : Bool := if 0 ≤ (p i false).2 then false else true
  let x (i : Fin n) := p i (b i)
  let u (i : Fin n) := unit (x i)
  let r (i : Fin n) := pushed R T (radius (x i))
  let θ (i : Fin n) := argUpper (u i)
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hi (i : Fin n) : radius (x i) ≤ R := radius_of_sq_bound _ hR0 (hrad i (b i))
  have ho (i : Fin n) : 1 ≤ radius (x i) := by
    have hne : b i ≠ !b i := by cases b i <;> decide
    apply opposite_input_radius
    change 4 ≤ sq (diff (p i (b i)) (neg (p i (b i))))
    rw [← hanti i (b i)]
    exact hsep i i (b i) (!(b i)) (Or.inr hne)
  have hneg (i : Fin n) : radius (x i) ≠ 0 := by have hh := ho i; linarith only [hh]
  have hxY (i : Fin n) : 0 ≤ (x i).2 := by
    by_cases h : 0 ≤ (p i false).2
    · exact (show 0 ≤ (p i (b i)).2 by simpa only [b,if_pos h] using h)
    · change 0 ≤ (p i (b i)).2
      simp only [b, if_neg h]
      have hh : p i true = neg (p i false) := hanti i false
      rw [hh]
      exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))
  have huY (i : Fin n) : 0 ≤ (u i).2 := unit_snd_nonneg _ (hxY i)
  refine ⟨r,θ,?_,?_,?_⟩
  · intro i
    by_cases hu : T ≤ radius (x i)
    · have he : r i = R := if_pos hu
      rw [he]
      exact ⟨by linarith only [hR],le_rfl,Or.inr rfl⟩
    · have he : r i = radius (x i) := if_neg hu
      rw [he]
      exact ⟨ho i,hi i,Or.inl (lt_of_not_ge hu)⟩
  · intro i
    exact ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  · intro i j h
    have d0 := saturated_separation R T (x i) (x j) hR hT (hi i) (hi j)
      (hsep _ _ _ _ (Or.inl h))
    have hh : radius (neg (x j)) ≤ R := by rw [radius_neg]; exact hi j
    have hs : 4 ≤ sq (diff (x i) (neg (x j))) := by
      change 4 ≤ sq (diff (p i (b i)) (neg (p j (b j))))
      rw [← hanti j (b j)]
      exact hsep _ _ _ _ (Or.inl h)
    have d1 := saturated_separation R T (x i) (neg (x j)) hR hT (hi i) hh hs
    rw [push_neg _ _ _ (hneg j)] at d1
    have eDot : dot (u i) (u j) = Real.cos (θ j-θ i) :=
      dot_polar_eq _ _ (unit_sq _) (unit_sq _) (huY i) (huY j)
    refine ⟨?_,?_⟩
    · change 4 ≤ sq (diff (scale (r i) (u i)) (scale (r j) (u j))) at d0
      rwa [sq_diff_D _ _ _ _ (unit_sq _) (unit_sq _),eDot] at d0
    · change 4 ≤ sq (diff (scale (r i) (u i)) (neg (scale (r j) (u j)))) at d1
      rw [← scale_neg,sq_diff_D _ _ _ _ (unit_sq _) (by rw [sq_neg,unit_sq]),
        dot_neg_right,eDot] at d1
      exact d1



/-- If the radii lie in a box, D at a fixed cosine is bounded by its corner values. -/
theorem chord_box_strict (A B a b z : ℝ) (ha : A ≤ a ∧ a ≤ B) (hb : A ≤ b ∧ b ≤ B)
    (hAA : D A A z < 4) (hAB : D A B z < 4) (hBB : D B B z < 4) :
    D a b z < 4 := by
  have hx (x y : ℝ) (hxy : A ≤ x ∧ x ≤ B) (h0 : D A y z < 4) (h1 : D B y z < 4) :
      D x y z < 4 := by
    rcases eq_or_lt_of_le (hxy.1.trans hxy.2) with ah | ah
    · have hh : x = A := le_antisymm (hxy.2.trans_eq ah.symm) hxy.1
      rwa [hh]
    · let t := (x-A)/(B-A)
      have hp : 0 < B-A := sub_pos.mpr ah
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy.1) hp.le
      have ht1 : t ≤ 1 := (div_le_one₀ hp).mpr (by linarith only [hxy.2])
      have he : t*(B-A) = x-A := div_mul_cancel₀ _ hp.ne'
      have hq := mul_nonneg (sub_nonneg.mpr hxy.2) (sub_nonneg.mpr hxy.1)
      have hE : (1-t)*D A y z + t*D B y z = D x y z + (B-x)*(x-A) := by
        calc
          _ = D A y z + (t*(B-A))*(B+A-2*y*z) := by unfold D; ring
          _ = _ := by rw [he]; unfold D; ring
      have upper : (1-t)*D A y z+t*D B y z < 4 := by
        rcases eq_or_lt_of_le ht0 with hz | hz
        · simp [← hz,h0]
        · have h2 := mul_pos hz (sub_pos.mpr h1)
          have h3 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h0.le)
          nlinarith only [h2,h3]
      linarith only [upper,hE,hq]
  have hBA : D B A z < 4 := by rwa [D_swap]
  have hbA := hx b A hb hAA hBA
  have hbB := hx b B hb hAB hBB
  exact hx a b ha (by rwa [D_swap]) (by rwa [D_swap])

theorem cos_lt_chord_test {a b z γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : D a b γ < 4) (hs : 4 ≤ D a b z) : z < γ := by
  by_contra! hn
  have hw := mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hn)
  unfold D at *
  nlinarith only [hw,hd,hs]

/-- Two projective rays with a verified uniform chord bound cannot be close at either end. -/
theorem separated_on_band {A B δ γ a b x y : ℝ}
    (hA : 0 < A) (hδπ : δ ≤ Real.pi) (hγ : γ ≤ Real.cos δ)
    (hAA : D A A γ < 4) (hAB : D A B γ < 4) (hBB : D B B γ < 4)
    (ha : A ≤ a ∧ a ≤ B) (hb : A ≤ b ∧ b ≤ B)
    (hx : 0 ≤ x) (hy : y ≤ Real.pi) (hxy : x ≤ y)
    (hs : 4 ≤ D a b (Real.cos (y-x)) ∧ 4 ≤ D a b (-Real.cos (y-x))) :
    δ < y-x ∧ y-x < Real.pi-δ := by
  have cd := chord_box_strict A B a b γ ha hb hAA hAB hBB
  have c1 := (cos_lt_chord_test (hA.trans_le ha.1) (hA.trans_le hb.1) cd hs.1).trans_le hγ
  have c2 := (cos_lt_chord_test (hA.trans_le ha.1) (hA.trans_le hb.1) cd hs.2).trans_le hγ
  have bounds : 0 ≤ y-x ∧ y-x ≤ Real.pi := ⟨by linarith only [hxy],by linarith only [hx,hy]⟩
  constructor
  · by_contra! hn
    exact (not_le_of_gt c1) (Real.cos_le_cos_of_nonneg_of_le_pi bounds.1 hδπ hn)
  · by_contra! hn
    have hh : Real.pi-(y-x) ≤ δ := by linarith only [hn]
    have hθ0 : 0 ≤ Real.pi-(y-x) := by linarith only [bounds.2]
    have hh' := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hδπ hh
    rw [Real.cos_pi_sub] at hh'
    exact (not_le_of_gt c2) hh'

open scoped BigOperators

theorem cyclic_cap {ι : Type} [Fintype ι] (m : ℕ) (θ : ι → ℝ) (δ : ℝ)
    (hm : 2 ≤ m) (hd : 0 < δ) (hmd : Real.pi ≤ (m:ℝ)*δ)
    (hgap : ∀ i j, i≠j → θ i≤θ j → δ<θ j-θ i ∧ θ j-θ i<Real.pi-δ) :
    Fintype.card ι < m := by
  classical
  by_contra! hlarge
  have hinj : Function.Injective θ := by
    intro i j hij
    by_contra hn
    have hv := (hgap i j hn hij.le).1
    linarith only [hd,hij,hv]
  let S : Finset ℝ := Finset.univ.image θ
  have hcard : S.card = Fintype.card ι := by
    simp only [S,Finset.card_image_of_injective _ hinj,Finset.card_univ]
  let n := Fintype.card ι - 1
  have hn : n+1 = Fintype.card ι := by dsimp only [n]; omega
  have hn0 : 0 < n := by omega
  let f := S.orderEmbOfFin (hcard.trans hn.symm)
  have horder (i j : Fin (n+1)) (h : i<j) :
      δ < (f j : ℝ)-(f i : ℝ) ∧ (f j : ℝ)-(f i : ℝ) < Real.pi-δ := by
    have hg : f i < f j := f.strictMono h
    have hm1 := S.orderEmbOfFin_mem (hcard.trans hn.symm) i
    have hm2 := S.orderEmbOfFin_mem (hcard.trans hn.symm) j
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm1
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hm2
    change θ a = f i at ha
    change θ b = f j at hb
    have hab : a≠b := by
      rintro rfl
      exact (ne_of_lt hg) (ha.symm.trans hb)
    have hgab : θ a ≤ θ b := by rw [ha,hb]; exact hg.le
    have hh := hgap a b hab hgab
    simpa only [ha,hb] using hh
  let fzero := f ⟨0,by omega⟩
  have walk (j : ℕ) (hj : j ≤ n) :
      (j:ℝ)*δ ≤ f ⟨j,by omega⟩ - fzero := by
    induction j with
    | zero => simp [fzero]
    | succ j ih =>
      have hstep := (horder ⟨j,by omega⟩ ⟨j+1,by omega⟩ (by exact Fin.mk_lt_mk.mpr (by omega))).1
      have hr := ih (by omega)
      push_cast
      linarith only [hstep,hr]
  have hu := walk n le_rfl
  have hv := (horder ⟨0,by omega⟩ ⟨n,by omega⟩ (by exact Fin.mk_lt_mk.mpr hn0)).2
  change _ - fzero < _ at hv
  have hnm : (m : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast (show m≤n+1 by omega)
  have hw := mul_le_mul_of_nonneg_right hnm hd.le
  linarith only [hmd,hu,hv,hw]



theorem cos_pi_over_four_lo : (707/1000 : ℝ) ≤ Real.cos (Real.pi/4) := by
  rw [Real.cos_pi_div_four]
  have hs : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg (2:ℝ)
  by_contra! h
  have hp := mul_pos (show 0 < (707/500 : ℝ)-Real.sqrt 2 by linarith only [h])
    (show 0 < (707/500 : ℝ)+Real.sqrt 2 by linarith only [h0])
  nlinarith only [hp,hs]

theorem cos_pi_over_eight_lo : (923/1000 : ℝ) ≤ Real.cos (Real.pi/8) := by
  let c := Real.cos (Real.pi/8)
  change (923/1000 : ℝ) ≤ c
  have h0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
  have hh : Real.cos (Real.pi/4) = 2*c^2-1 := by
    have he : Real.pi/4 = 2*(Real.pi/8) := by ring
    rw [he,Real.cos_two_mul]
  have cmin := cos_pi_over_four_lo
  rw [hh] at cmin
  by_contra! h
  have hp := mul_pos (show 0 < (923/1000 : ℝ)-c by linarith only [h])
    (show 0 < (923/1000 : ℝ)+c by linarith only [h0])
  nlinarith only [hp,cmin]

theorem cos_pi_over_nine_lo : (93968/100000 : ℝ) ≤ Real.cos (Real.pi/9) := by
  let c := Real.cos (Real.pi/9)
  change (93968/100000 : ℝ) ≤ c
  have hcm : (1/2 : ℝ) ≤ c := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos])
  have ht : (1/2 : ℝ) = 4*c^3-3*c := by
    rw [← Real.cos_pi_div_three]
    have he : Real.pi/3 = 3*(Real.pi/9) := by ring
    rw [he,Real.cos_three_mul]
  by_contra! h
  have h0 : 0 ≤ c := by linarith only [hcm]
  let g : ℝ := 93968/100000
  have hg : c<g := h
  have hj : 0 < 4*(g^2+g*c+c^2)-3 := by
    have hz := mul_nonneg h0 (show 0≤c-(1/2 : ℝ) by linarith only [hcm])
    dsimp [g]
    nlinarith only [hcm,hz]
  have hp := mul_pos (sub_pos.mpr hg) hj
  have hval : 4*g^3-3*g < (1/2:ℝ) := by norm_num [g]
  have he : (g-c)*(4*(g^2+g*c+c^2)-3) = (4*g^3-3*g)-(4*c^3-3*c) := by ring
  rw [he,← ht,sub_pos] at hp
  exact (not_lt_of_gt hp) hval

theorem cap_of_radial_band {n : ℕ} (r θ : Fin n → ℝ) (S : Finset (Fin n)) (m : ℕ)
    (A B δ γ : ℝ) (hm : 2 ≤ m) (hA : 0 < A) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hmδ : Real.pi ≤ (m : ℝ)*δ) (hγ : γ ≤ Real.cos δ)
    (hAA : D A A γ < 4) (hAB : D A B γ < 4) (hBB : D B B γ < 4)
    (hr : ∀ i ∈ S, A ≤ r i ∧ r i ≤ B) (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤D (r i) (r j) (-Real.cos (θ j-θ i))) :
    S.card < m := by
  classical
  have hh : Fintype.card S < m := cyclic_cap m (fun i : S => θ i.val) δ hm hδ hmδ (by
    intro i j hij hmo
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    exact separated_on_band hA hδπ hγ hAA hAB hBB
      (hr _ i.property) (hr _ j.property) (hθ _).1 (hθ _).2 hmo (hD _ _ hne))
  simpa only [Fintype.card_coe] using hh

/-- Any projective realization of H1 needs three to seven boundary-saturated radii. -/
theorem projective_counts (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4≤D (r i) (r j) (-Real.cos (θ j-θ i))) :
    let S := Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))
    3 ≤ S.card ∧ S.card ≤ 7 := by
  classical
  let R : ℝ := 5013/1000
  let T : ℝ := 4216/1000
  let M : ℝ := 2576/1000
  let S := Finset.univ.filter (fun i => r i = R)
  change 3 ≤ S.card ∧ S.card ≤ 7
  let I := Finset.univ.filter (fun i => r i < T)
  let L := I.filter (fun i => r i ≤ M)
  let U := I.filter (fun i => ¬ r i ≤ M)
  have hs : S.card < 8 := by
    apply cap_of_radial_band r θ S 8 R R (Real.pi/8) (923/1000)
      (by decide) (by norm_num [R]) (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos]) (by exact (show Real.pi = (8:ℝ)*(Real.pi/8) by ring).le) cos_pi_over_eight_lo
      (by norm_num [R,D]) (by norm_num [R,D]) (by norm_num [R,D]) _ hθ hD
    intro i hi
    have he : r i = R := (Finset.mem_filter.mp hi).2
    simp [he]
  have hl : L.card < 4 := by
    apply cap_of_radial_band r θ L 4 1 M (Real.pi/4) (707/1000)
      (by decide) (by norm_num) (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos]) (by exact (show Real.pi = (4:ℝ)*(Real.pi/4) by ring).le) cos_pi_over_four_lo
      (by norm_num [D]) (by norm_num [M,D]) (by norm_num [M,D]) _ hθ hD
    intro i hi
    exact ⟨(hr i).1,(Finset.mem_filter.mp hi).2⟩
  have hu : U.card < 9 := by
    apply cap_of_radial_band r θ U 9 M T (Real.pi/9) (93968/100000)
      (by decide) (by norm_num [M]) (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos]) (by exact (show Real.pi = (9:ℝ)*(Real.pi/9) by ring).le) cos_pi_over_nine_lo
      (by norm_num [M,T,D]) (by norm_num [M,T,D]) (by norm_num [M,T,D]) _ hθ hD
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    exact ⟨(lt_of_not_ge h2).le,((Finset.mem_filter.mp h1).2).le⟩
  have hi : L.card + U.card = I.card := I.card_filter_add_card_filter_not (fun i => r i ≤ M)
  have hIS : Finset.univ.filter (fun i => ¬ r i = R) = I := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,I]
    constructor
    · intro hh
      exact ((hr i).2.2).resolve_right hh
    · intro h
      have hnTR : T < R := by norm_num [T,R]
      exact (ne_of_lt (h.trans hnTR))
  have hsum := (Finset.univ : Finset (Fin 14)).card_filter_add_card_filter_not (fun i => r i = R)
  change S.card + (Finset.univ.filter (fun i => ¬ r i = R)).card = _ at hsum
  rw [hIS] at hsum
  simp only [Finset.card_univ,Fintype.card_fin] at hsum
  omega



/-- The exact H1 witness, if one existed, would produce one of five radial strata. -/
theorem exact_H1_remaining_strata (p : Fin 14 → Bool → Pt)
    (hr : ∀ i b, sq (p i b) ≤ (5013/1000 : ℝ)^2)
    (hs : ∀ i j b c, i≠j ∨ b≠c → 4 ≤ sq (diff (p i b) (p j c)))
    (hp : ∀ i b, p i (!b) = neg (p i b)) :
    ∃ r θ : Fin 14 → ℝ,
      (∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
        (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ))) ∧
      (∀ i, 0≤θ i ∧ θ i≤Real.pi) ∧
      (∀ i j, i≠j →
        4≤D (r i) (r j) (Real.cos (θ j-θ i)) ∧
        4≤D (r i) (r j) (-Real.cos (θ j-θ i))) ∧
      let S := Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))
      3 ≤ S.card ∧ S.card ≤ 7 := by
  obtain ⟨r, θ, h₁, h₂, h₃⟩ := antipodal_to_polar (5013/1000) (4216/1000) p
    (by norm_num) (by norm_num) hr hs hp
  exact ⟨r,θ,h₁,h₂,h₃,projective_counts r θ h₁ h₂ h₃⟩


end
end A023393Saturation

/-! Four separate polar subproblems of the radius-6 antipodal leaf.
The push-to-boundary operation preserves both signed distance tests.
Projective angular packing limits the number of pushed pairs to 3–7. -/
namespace OMA.R_oeis_a023393_R1_H2_R2_H1_R1
noncomputable section

/-- `3 or 4` angular stratum(s) after boundary saturation. -/
def H1 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    (∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ))) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    let count := (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card
    (count = 3 ∨ count = 4) → False

/-- `5` angular stratum(s) after boundary saturation. -/
def H2 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    (∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ))) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    let count := (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card
    count = 5 → False

/-- `6` angular stratum(s) after boundary saturation. -/
def H3 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    (∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ))) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    let count := (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card
    count = 6 → False

/-- `7` angular stratum(s) after boundary saturation. -/
def H4 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    (∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ))) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    let count := (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card
    count = 7 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a023393_R1_H2_R2.H1 := by
  intro h34 h5 h6 h7
  rintro ⟨p, hp, hd, hs⟩
  obtain ⟨r, θ, hr, hθ, hD, hcnt⟩ :=
    A023393Saturation.exact_H1_remaining_strata p hp hd hs
  let c := (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card
  change 3 ≤ c ∧ c ≤ 7 at hcnt
  have hcase : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hcase with hc | hc | hc | hc | hc
  · exact h34 r θ hr hθ hD (Or.inl hc)
  · exact h34 r θ hr hθ hD (Or.inr hc)
  · exact h5 r θ hr hθ hD hc
  · exact h6 r θ hr hθ hD hc
  · exact h7 r θ hr hθ hD hc

end
end OMA.R_oeis_a023393_R1_H2_R2_H1_R1

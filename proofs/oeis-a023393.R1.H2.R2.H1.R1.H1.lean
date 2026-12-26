import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CaseThree

namespace A023393Saturation
noncomputable section

/-- Squared separation at radial lengths a,b and unit-direction inner product z. -/
def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z

def pushed (R T a : ℝ) : ℝ := if T ≤ a then R else a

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

abbrev Pt := ℝ × ℝ
def sq (x : Pt) : ℝ := x.1^2+x.2^2
def dot (x y : Pt) : ℝ := x.1*y.1+x.2*y.2
def diff (x y : Pt) : Pt := (x.1-y.1,x.2-y.2)
def scale (a : ℝ) (x : Pt) : Pt := (a*x.1,a*x.2)
def radius (x : Pt) : ℝ := Real.sqrt (sq x)
def unit (x : Pt) : Pt := if radius x = 0 then (1,0) else scale (1/radius x) x
def push (R T : ℝ) (x : Pt) : Pt := scale (pushed R T (radius x)) (unit x)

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


def neg (p : Pt) : Pt := (-p.1,-p.2)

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

def argUpper (u : Pt) : ℝ := Real.arccos u.1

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


namespace A023393AngleTick
noncomputable section

def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z
def gamma (k : ℕ) : ℝ := 1 - ((k:ℝ)*(3141592654/1000000000000000))^2/2

/-- If a ≤ b, then increasing only b does not reduce the squared chord at fixed cosine. -/
theorem increase_larger {a b H z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hH : b ≤ H) (hz : z ≤ 1) :
    D a b z ≤ D a H z := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hz)
  have ht : 0 ≤ H+b-2*a*z := by nlinarith only [hab,hH,h₁]
  have h₂ := mul_nonneg (sub_nonneg.mpr hH) ht
  unfold D
  nlinarith only [h₂]

/-- The squared chord is convex in the smaller radius at fixed larger radius and cosine. -/
theorem radial_endpoints {A B a H z : ℝ} (ha : A ≤ a ∧ a ≤ B)
    (h₀ : D A H z ≤ 4) (h₁ : D B H z ≤ 4) : D a H z ≤ 4 := by
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with h | h
  · have he : a = A := le_antisymm (ha.2.trans_eq h.symm) ha.1
    simpa only [he] using h₀
  · let t := (a-A)/(B-A)
    have hp : 0 < B-A := sub_pos.mpr h
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha.1) hp.le
    have ht₁ : t ≤ 1 := (div_le_one₀ hp).mpr (by linarith only [ha.2])
    have he : t*(B-A) = a-A := div_mul_cancel₀ _ hp.ne'
    have hq := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)
    have hE : (1-t)*D A H z + t*D B H z = D a H z + (B-a)*(a-A) := by
      calc
        _ = D A H z + (t*(B-A))*(B+A-2*H*z) := by unfold D; ring
        _ = _ := by rw [he]; unfold D; ring
    have ht := mul_nonneg ht₀ (sub_nonneg.mpr h₁)
    have hs := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h₀)
    nlinarith only [hE,hq,ht,hs]

theorem tick_cosine (k : ℕ) : gamma k ≤ Real.cos ((k:ℝ)*Real.pi/1000000) := by
  let x : ℝ := (k:ℝ)*(3141592654/1000000000000000)
  let d : ℝ := (k:ℝ)*Real.pi/1000000
  have hp : Real.pi < (3141592654/1000000000 : ℝ) := by
    have ha := Real.pi_lt_d20
    linarith only [ha]
  have hd : d ≤ x := by
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg hk (show 0 ≤ (3141592654/1000000000 : ℝ)-Real.pi by linarith only [hp])
    dsimp only [d,x]
    nlinarith only [hm]
  have hd0 : 0 ≤ d := by
    dsimp only [d]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hh := mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (hd0.trans hd) hd0)
  calc
    gamma k ≤ 1-d^2/2 := by change 1-x^2/2 ≤ _; nlinarith only [hh]
    _ ≤ _ := Real.one_sub_sq_div_two_le_cos

/-- A two-endpoint numerical certificate transfers to both circular gaps. -/
theorem ordered_box_gaps {A B H a b δ : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbH : b ≤ H) (haBox : A ≤ a ∧ a ≤ B)
    (hδ : 0 ≤ δ ∧ δ ≤ Real.pi) (hk : k ≤ 1000000)
    (h0 : D A H (gamma k) ≤ 4) (h1 : D B H (gamma k) ≤ 4)
    (hs : 4 ≤ D a b (Real.cos δ) ∧ 4 ≤ D a b (-Real.cos δ)) :
    (k:ℝ)*Real.pi/1000000 ≤ δ ∧ δ ≤ Real.pi-(k:ℝ)*Real.pi/1000000 := by
  let x := (k:ℝ)*Real.pi/1000000
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxπ : x ≤ Real.pi := by
    have hk' : (k:ℝ) ≤ 1000000 := by exact_mod_cast hk
    have hm := mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le
    dsimp only [x]
    nlinarith only [hm]
  have hg : gamma k ≤ 1 := by unfold gamma; nlinarith only [sq_nonneg ((k:ℝ)*(3141592654/1000000000000000))]
  have dh : D a b (gamma k) ≤ 4 := (increase_larger ha.le hab hbH hg).trans
    (radial_endpoints haBox h0 h1)
  have stop (z : ℝ) (hd : 4 ≤ D a b z) : z ≤ gamma k := by
    by_contra! hz
    have hb := ha.trans_le hab
    have he := mul_pos (mul_pos ha hb) (sub_pos.mpr hz)
    unfold D at hd dh
    nlinarith only [hd,dh,he]
  have f : gamma k ≤ Real.cos x := tick_cosine k
  change x ≤ δ ∧ δ ≤ Real.pi-x
  constructor
  · by_contra! h
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hxπ h
    exact (not_lt_of_ge ((stop _ hs.1).trans f)) hl
  · by_contra! h
    have hl : Real.pi-δ < x := by linarith only [h]
    have hnon : 0 ≤ Real.pi-δ := sub_nonneg.mpr hδ.2
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hnon hxπ hl
    rw [Real.cos_pi_sub] at hh
    exact (not_lt_of_ge ((stop _ hs.2).trans f)) hh

end
end A023393AngleTick



namespace A023393Assignment
noncomputable section
open scoped BigOperators

/-- An arbitrary finite list of angles can be sorted, with ties retained. -/
theorem sorted_enumeration {ι : Type} [Fintype ι] (θ : ι → ℝ) (m : ℕ)
    (hm : Fintype.card ι = m) :
    ∃ e : Fin m ≃ ι, Monotone (fun i => θ (e i)) := by
  classical
  let l := (Finset.univ : Finset ι).toList
  let le (i j : ι) := decide (θ i ≤ θ j)
  let s := l.mergeSort le
  have hs : s.Perm l := List.mergeSort_perm _ _
  have hn : s.length = m := hs.length_eq.trans
    ((Finset.length_toList _).trans (Finset.card_univ.trans hm))
  have hnd : s.Nodup := hs.nodup_iff.mpr (Finset.nodup_toList _)
  let f (i : Fin m) := s.get (Fin.cast hn.symm i)
  have hf : Function.Injective f := (List.nodup_iff_injective_get.mp hnd).comp (Fin.cast_injective hn.symm)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf,by simpa only [Fintype.card_fin] using hm.symm⟩
  refine ⟨Equiv.ofBijective f hb,?_⟩
  have htrans (a b c : ι) : le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact le_trans
  have htotal (a b : ι) : le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hsorted : s.Pairwise (fun i j => le i j) := List.pairwise_mergeSort htrans htotal l
  intro i j hji
  rcases Fin.eq_or_lt_of_le hji with h | h
  · exact h ▸ le_rfl
  · have hc : Fin.cast hn.symm i < Fin.cast hn.symm j := h
    have hj := hsorted.rel_get_of_lt hc
    exact of_decide_eq_true hj

/-- Certified assignment duals lower-bound every cyclic angle order, not just one chosen order. -/
theorem circular_assignment {n : ℕ} (θ : Fin (n+2) → ℝ) (C : ℝ)
    (u v : Fin (n+2) → ℝ)
    (hd : ∀ i j, i≠j → θ i ≤ θ j →
      u i+v j ≤ θ j-θ i ∧ u j+v i ≤ C-(θ j-θ i)) :
    (∑ i, u i) + (∑ i, v i) ≤ C := by
  classical
  obtain ⟨e,he⟩ := sorted_enumeration θ (n+2) (Fintype.card_fin _)
  let p := finRotate (n+2)
  let wrap (i : Fin (n+2)) := if i = Fin.last (n+1) then C else 0
  have hi (i : Fin (n+2)) :
      u (e i) + v (e (p i)) ≤ θ (e (p i)) - θ (e i) + wrap i := by
    by_cases hh : i = Fin.last (n+1)
    · have h0 : p i = 0 := by rw [hh]; exact finRotate_last
      have hz : (0 : Fin (n+2)) < i := by
        rw [hh]
        apply Fin.mk_lt_mk.mpr
        change 0 < n+1
        omega
      have hj := (hd (e 0) (e i) (fun hn => (ne_of_lt hz) (e.injective hn)) (he hz.le)).2
      rw [h0]
      simp only [wrap,if_pos hh]
      linarith only [hj]
    · have hz : i.val < n+1 := by
        by_contra! h
        apply hh
        apply Fin.ext
        change i.val = n+1
        have h' := i.isLt
        omega
      have h0 : p i = ⟨i.val+1,by omega⟩ := finRotate_of_lt hz
      have hn : i < p i := by rw [h0]; exact Fin.mk_lt_mk.mpr (by omega)
      have h := (hd (e i) (e (p i)) (fun hE => (ne_of_lt hn) (e.injective hE)) (he hn.le)).1
      simpa only [wrap,if_neg hh,add_zero] using h
  have hsum :
      (∑ i, (u (e i)+v (e (p i)))) ≤ (∑ i, (θ (e (p i))-θ (e i)+wrap i)) :=
    Finset.sum_le_sum (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_sub_distrib] at hsum
  have hu := e.sum_comp u
  have hv := (p.trans e).sum_comp v
  have hθ := Equiv.sum_comp p (fun i => θ (e i))
  have hw : ∑ i, wrap i = C := by simp [wrap]
  change (∑ i, u (e i))+(∑ i, v (e (p i))) ≤
    (∑ i, θ (e (p i)))-(∑ i, θ (e i))+(∑ i, wrap i) at hsum
  rw [hu] at hsum
  change (∑ i, v (e (p i))) = ∑ i, v i at hv
  rw [hv,hθ,hw] at hsum
  simpa using hsum

end
end A023393Assignment


namespace A023393M3
noncomputable section
open scoped BigOperators
open A023393AngleTick

def rad (k : ℕ) : ℝ := (k:ℝ)/1000

structure TickRow where
  a : ℕ
  b : ℕ
  k : ℕ

def TickRow.OK (e : TickRow) : Prop :=
  e.a ≤ e.b ∧ e.k ≤ 1000000 ∧
    e.k^2 * (3141592654:ℕ)^2 * (e.a*e.b) +
      (e.b-e.a)^2 * (1000000000000000:ℕ)^2 ≤
        (2000:ℕ)^2 * (1000000000000000:ℕ)^2

instance (e : TickRow) : Decidable e.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def tableOK (T : List TickRow) : Bool := T.all fun e => decide e.OK

def look (T : List TickRow) (a b : ℕ) : ℕ :=
  match T with
  | [] => 0
  | e :: es => if e.a = a ∧ e.b = b then e.k else look es a b

theorem look_found {T : List TickRow} {a b : ℕ} (hc : tableOK T = true) :
    look T a b = 0 ∨ (TickRow.mk a b (look T a b)).OK := by
  induction T with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    have hh : decide e.OK = true ∧ tableOK es = true := by
      simpa only [tableOK,List.all_cons,Bool.and_eq_true] using hc
    by_cases h : e.a = a ∧ e.b = b
    · rcases e with ⟨x,y,k⟩
      change x=a ∧ y=b at h
      rcases h with ⟨rfl,rfl⟩
      exact Or.inr (by simpa [look] using of_decide_eq_true hh.1)
    · simpa only [look,if_neg h] using ih hh.2

theorem row_to_chord {a b k : ℕ} (h : (TickRow.mk a b k).OK) :
    D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases h with ⟨hab,_,hh⟩
  have hr : (k:ℝ)^2 * (3141592654:ℝ)^2 * ((a:ℝ)*(b:ℝ)) +
      ((b:ℝ)-(a:ℝ))^2 * (1000000000000000:ℝ)^2 ≤
        (2000:ℝ)^2 * (1000000000000000:ℝ)^2 := by
    exact_mod_cast hh
  unfold D rad gamma
  nlinarith only [hr]

theorem gamma_antitone {i j : ℕ} (h : i ≤ j) : gamma j ≤ gamma i := by
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hj : (i:ℝ) ≤ j := by exact_mod_cast h
  have hm := mul_nonneg (sub_nonneg.mpr hj) (add_nonneg (hi.trans hj) hi)
  unfold gamma
  nlinarith only [hm]

theorem read_bound {T : List TickRow} {a b k : ℕ} (hT : tableOK T = true)
    (hk : 0 < k) (hle : k ≤ look T a b) :
    k ≤ 1000000 ∧ D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases look_found (a:=a) (b:=b) hT with h | h
  · omega
  · have hb := row_to_chord h
    have hs := gamma_antitone hle
    have h1 : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have h2 : 0 ≤ rad b := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hh := mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr hs)
    constructor
    · exact hle.trans h.2.1
    · unfold D at *
      nlinarith only [hb,hh]

structure Box where
  L : Fin 14 → ℕ
  H : Fin 14 → ℕ

def Box.Holds (b : Box) (r : Fin 14 → ℝ) : Prop :=
  ∀ i, rad (b.L i) ≤ r i ∧ r i ≤ rad (b.H i)

def goLeft (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨B.L,fun j => if j ≤ i then min (B.H j) p else B.H j⟩

def goRight (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨fun j => if i ≤ j then max (B.L j) p else B.L j,B.H⟩

theorem rad_mono : Monotone rad := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem rad_min (a b : ℕ) : rad (min a b) = min (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (rad_mono h)]
  · rw [min_eq_right h,min_eq_right (rad_mono h)]

theorem rad_max (a b : ℕ) : rad (max a b) = max (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (rad_mono h)]
  · rw [max_eq_left h,max_eq_left (rad_mono h)]

theorem left_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : r i ≤ rad p) : (goLeft B i p).Holds r := by
  intro j
  refine ⟨(h j).1,?_⟩
  by_cases hj : j ≤ i
  · change r j ≤ rad (if j ≤ i then min (B.H j) p else B.H j)
    rw [if_pos hj,rad_min]
    exact le_min (h j).2 ((hm hj).trans hp)
  · simpa only [goLeft,if_neg hj] using (h j).2

theorem right_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : rad p ≤ r i) : (goRight B i p).Holds r := by
  intro j
  refine ⟨?_,(h j).2⟩
  by_cases hj : i ≤ j
  · change rad (if i ≤ j then max (B.L j) p else B.L j) ≤ r j
    rw [if_pos hj,rad_max]
    exact max_le (h j).1 (hp.trans (hm hj))
  · simpa only [goRight,if_neg hj] using (h j).1

def rawW (T : List TickRow) (B : Box) (i j : Fin 14) : ℕ :=
  min (look T (B.L i) (B.H j)) (look T (min (B.H i) (B.H j)) (B.H j))

def w (T : List TickRow) (B : Box) (i j : Fin 14) : ℕ :=
  if i ≤ j then rawW T B i j else rawW T B j i

theorem rawW_valid {T : List TickRow} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi) (i j : Fin 14) (hij : i ≤ j)
    (hd : 4 ≤ D (r i) (r j) (Real.cos |θ j-θ i|) ∧
      4 ≤ D (r i) (r j) (-Real.cos |θ j-θ i|)) :
    (rawW T B i j : ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧
      |θ j-θ i|≤ Real.pi-(rawW T B i j : ℝ)*Real.pi/1000000 := by
  let k := rawW T B i j
  have hth : 0 ≤ |θ j-θ i| ∧ |θ j-θ i| ≤ Real.pi := by
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    have hi := hθ i
    have hj := hθ j
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  change (k:ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧ |θ j-θ i|≤ Real.pi-(k:ℝ)*Real.pi/1000000
  by_cases hk : k=0
  · simpa only [hk,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hth
  · have hpos := Nat.pos_of_ne_zero hk
    have hr0 := read_bound hT hpos (min_le_left _ _)
    have hr1 := read_bound hT hpos (min_le_right _ _)
    have hab := hm hij
    have hL := (hB i).1
    have hU : r i ≤ rad (min (B.H i) (B.H j)) := by
      rw [rad_min]
      exact le_min (hB i).2 (hab.trans (hB j).2)
    exact ordered_box_gaps (lt_of_lt_of_le (by norm_num) (hR i)) hab (hB j).2 ⟨hL,hU⟩
      hth hr0.1 hr0.2 hr1.2 hd

theorem absolute_cos_gap (x : ℝ) : Real.cos |x| = Real.cos x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg]

theorem D_swap (a b z : ℝ) : D a b z = D b a z := by unfold D; ring

theorem w_valid {T : List TickRow} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (i j : Fin 14) (hij : i≠j) (hijθ : θ i ≤ θ j) :
    (w T B i j : ℝ)*Real.pi/1000000 ≤ θ j-θ i ∧
      θ j-θ i≤ Real.pi-(w T B i j : ℝ)*Real.pi/1000000 := by
  have he : |θ j-θ i| = θ j-θ i := abs_of_nonneg (sub_nonneg.mpr hijθ)
  by_cases h : i ≤ j
  · have h' := rawW_valid hT hB hR hm hθ i j h (by rw [absolute_cos_gap]; exact hD i j hij)
    simpa only [w,if_pos h,he] using h'
  · have hji := (le_of_lt (lt_of_not_ge h))
    have h' := rawW_valid hT hB hR hm hθ j i hji (by rw [absolute_cos_gap]; exact hD j i hij.symm)
    rw [abs_sub_comm (θ i) (θ j),he] at h'
    simpa only [w,if_neg h] using h'


end
end A023393M3


namespace A023393M3
noncomputable section
open scoped BigOperators
open A023393AngleTick

def insideIndex {m : ℕ} (start : ℕ) (hb : start+m+2 ≤ 14) (i : Fin (m+2)) : Fin 14 :=
  ⟨start+i.val,by have hi := i.isLt; omega⟩

theorem insideIndex_inj {m start : ℕ} (h : start+m+2 ≤ 14) :
    Function.Injective (insideIndex start h) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg Fin.val he
  change start+i.val = start+j.val at hh
  omega

def uVal (U : List ℤ) {n : ℕ} (i : Fin n) : ℤ := U[i.val]?.getD 0

def zScale (z : ℤ) : ℝ := (z : ℝ)*(Real.pi/1000000)

theorem zScale_add (x y : ℤ) : zScale (x+y) = zScale x+zScale y := by
  unfold zScale
  push_cast
  ring

theorem scaled_sum {n : ℕ} (f : Fin n → ℤ) : (∑ i, zScale (f i)) = zScale (∑ i, f i) := by
  unfold zScale
  rw [← Finset.sum_mul, Int.cast_sum]

theorem assignment_no {T : List TickRow} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (start n : ℕ) (hidx : start+n+2 ≤ 14) (U V : List ℤ)
    (hW : ∀ i j : Fin (n+2), i≠j →
      uVal U i+uVal V j ≤ (w T B (insideIndex start hidx i) (insideIndex start hidx j) : ℤ))
    (hpos : (1000000:ℤ) < (∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)) :
    False := by
  let f := insideIndex start hidx
  have hf : Function.Injective f := insideIndex_inj hidx
  let W (i j : Fin (n+2)) := w T B (f i) (f j)
  have hsymm (i j : Fin (n+2)) (hij : i ≠ j) : W i j = W j i := by
    have hne := fun h => hij (hf h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [W,w,h.le,not_le.mpr h]
    · simp [W,w,h.le,not_le.mpr h]
  have hsc (i j : Fin (n+2)) (hij : i≠j) :
      zScale (uVal U i) + zScale (uVal V j) ≤ (W i j : ℝ)*Real.pi/1000000 := by
    rw [← zScale_add]
    have hh : (↑(uVal U i+uVal V j):ℝ) ≤ (W i j:ℝ) := by exact_mod_cast hW i j hij
    have hmp := mul_le_mul_of_nonneg_right hh
      (div_nonneg Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 1000000))
    unfold zScale
    calc
      _ ≤ (W i j:ℝ)*(Real.pi/1000000) := hmp
      _ = _ := by ring
  have hd := A023393Assignment.circular_assignment (fun i : Fin (n+2) => θ (f i)) Real.pi
    (fun i => zScale (uVal U i)) (fun i => zScale (uVal V i)) (by
      intro i j hij hmo
      have hne := fun h => hij (hf h)
      have hv := w_valid hT hB hR hm hθ hD (f i) (f j) hne hmo
      change (W i j:ℝ)*Real.pi/1000000 ≤ _ ∧ _ at hv
      refine ⟨(hsc i j hij).trans hv.1,?_⟩
      have hs := hsc j i hij.symm
      rw [hsymm j i hij.symm] at hs
      linarith only [hv.2,hs])
  rw [scaled_sum, scaled_sum, ← zScale_add] at hd
  have hr : (1000000:ℝ) < (↑((∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)):ℝ) :=
    by exact_mod_cast hpos
  have hh := mul_lt_mul_of_pos_right hr
    (div_pos Real.pi_pos (by norm_num : (0:ℝ) < 1000000))
  unfold zScale at hd
  linarith only [hd,hh]

theorem opposite_radial_no {B : Box} {r θ : Fin 14 → ℝ}
    (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hsmall : (B.H 0)^2 + (B.H 1)^2 < 4000000) :
    False := by
  have hg := hD 0 1 (by decide)
  have hc : ((B.H 0:ℝ)^2+(B.H 1:ℝ)^2) < (4000000:ℝ) := by exact_mod_cast hsmall
  have ha : 0 ≤ r 0 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 0)
  have hb : 0 ≤ r 1 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 1)
  have h0 := (hB 0).2
  have h1 := (hB 1).2
  have hh0 := mul_nonneg (sub_nonneg.mpr h0)
    (add_nonneg (ha.trans h0) ha)
  have hh1 := mul_nonneg (sub_nonneg.mpr h1)
    (add_nonneg (hb.trans h1) hb)
  have hsum := add_le_add hg.1 hg.2
  unfold D at hsum
  unfold rad at h0 h1 hh0 hh1
  nlinarith only [hh0,hh1,hc,hsum]

inductive Tree where
  | radial
  | assign (start n : ℕ) (u v : List ℤ)
  | split (index : Fin 14) (pivot : ℕ) (left right : Tree)

def check (T : List TickRow) (B : Box) : Tree → Bool
  | .radial => decide ((B.H 0)^2+(B.H 1)^2 < 4000000)
  | .assign start n u v =>
    if h : start+n+2 ≤ 14 then
      decide (∀ i j : Fin (n+2),
        i≠j → uVal u i+uVal v j ≤ (w T B (insideIndex start h i) (insideIndex start h j):ℤ)) &&
      decide ((1000000:ℤ) < (∑ i : Fin (n+2), uVal u i) + (∑ i : Fin (n+2), uVal v i))
    else false
  | .split i p l r => check T (goLeft B i p) l && check T (goRight B i p) r

theorem certificate_sound (T : List TickRow) (t : Tree) (hT : tableOK T = true)
    (r θ : Fin 14 → ℝ) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    ∀ B, B.Holds r → check T B t = true → False := by
  induction t with
  | radial =>
    intro B hB hC
    exact opposite_radial_no hB hR hD (of_decide_eq_true hC)
  | assign start n u v =>
    intro B hB hC
    by_cases h : start+n+2≤14
    · rw [check,dif_pos h,Bool.and_eq_true] at hC
      exact assignment_no hT hB hR hm hθ hD start n h u v
        (of_decide_eq_true hC.1) (of_decide_eq_true hC.2)
    · simp only [check,dif_neg h,Bool.false_eq_true] at hC
  | split i p l q hl hq =>
    intro B hB hC
    have hc' : check T (goLeft B i p) l = true ∧ check T (goRight B i p) q = true := by
      simpa only [check,Bool.and_eq_true] using hC
    rcases le_total (r i) (rad p) with h | h
    · exact hl _ (left_holds hB hm i p h) hc'.1
    · exact hq _ (right_holds hB hm i p h) hc'.2


end
end A023393M3


namespace A023393M3
noncomputable section
open A023393AngleTick

def table : List TickRow :=
  [⟨5013, 5013, 126993⟩,
   ⟨4216, 4216, 151000⟩,
   ⟨4216, 5013, 127007⟩,
   ⟨2607, 4216, 114054⟩,
   ⟨2607, 2607, 244196⟩,
   ⟨1000, 2607, 234719⟩,
   ⟨3399, 5013, 91077⟩,
   ⟨3399, 4216, 153500⟩,
   ⟨2607, 3399, 196379⟩,
   ⟨3399, 3399, 187296⟩,
   ⟨1815, 3399, 156482⟩,
   ⟨1815, 2607, 268740⟩,
   ⟨3795, 5013, 115768⟩,
   ⟨3795, 4216, 155590⟩,
   ⟨3003, 4216, 142254⟩,
   ⟨1815, 3003, 219367⟩,
   ⟨2607, 3003, 223021⟩,
   ⟨3003, 3003, 211994⟩,
   ⟨1815, 3795, 34218⟩,
   ⟨2607, 3795, 162821⟩,
   ⟨3399, 3795, 173745⟩,
   ⟨3795, 3795, 167752⟩,
   ⟨3003, 3795, 173164⟩,
   ⟨1815, 1815, 350754⟩,
   ⟨1419, 2607, 266272⟩,
   ⟨1419, 3399, 40892⟩,
   ⟨1419, 3003, 188283⟩,
   ⟨1419, 1419, 448639⟩,
   ⟨1000, 1815, 431529⟩,
   ⟨1419, 1815, 388835⟩,
   ⟨1000, 1419, 522567⟩,
   ⟨2211, 3003, 226865⟩,
   ⟨3993, 5013, 122396⟩,
   ⟨3993, 4216, 154192⟩,
   ⟨2211, 3993, 97273⟩,
   ⟨2607, 3993, 142251⟩,
   ⟨3003, 3993, 159741⟩,
   ⟨3993, 3993, 159433⟩,
   ⟨3795, 3993, 162736⟩,
   ⟨1000, 2211, 340733⟩,
   ⟨1419, 2211, 330031⟩,
   ⟨2211, 2211, 287932⟩,
   ⟨2211, 3795, 134177⟩,
   ⟨1221, 2607, 257246⟩,
   ⟨1221, 3003, 150939⟩,
   ⟨1221, 1419, 481273⟩,
   ⟨3399, 3993, 165007⟩,
   ⟨3003, 3399, 195318⟩,
   ⟨2211, 3399, 186817⟩,
   ⟨2211, 2607, 259914⟩,
   ⟨1815, 2211, 311503⟩]

theorem table_verified : tableOK table = true := by decide

def initialBox : Box :=
  ⟨fun i => if i.val < 11 then 1000 else 5013,
   fun i => if i.val < 11 then 4216 else 5013⟩

def bA : Box := initialBox

def bAl : Box := goLeft bA 10 2607

def tAl : Tree := .assign 0 12 [234719,234719,234719,234719,234719,234719,234719,234719,234719,234719,234719,0,0,0] [0,0,0,0,0,0,0,0,0,0,0,-234719,-234719,-234719]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tAl_ok : check table bAl tAl = true := by decide

def bAr : Box := goRight bA 10 2607

def bArl : Box := goLeft bAr 9 2607

def tArl : Tree := .assign 0 12 [234719,234719,234719,234719,234719,234719,234719,234719,234719,234719,0,0,0,0] [0,0,0,0,0,0,0,0,0,0,-234719,-234719,-234719,-234719]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArl_ok : check table bArl tArl = true := by decide

def bArr : Box := goRight bAr 9 2607

def bArrl : Box := goLeft bArr 8 2607

def tArrl : Tree := .assign 0 7 [234719,234719,234719,234719,234719,234719,234719,234719,234719] [0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrl_ok : check table bArrl tArrl = true := by decide

def bArrr : Box := goRight bArr 8 2607

def bArrrl : Box := goLeft bArrr 7 2607

def tArrrl : Tree := .assign 0 6 [234719,234719,234719,234719,234719,234719,234719,234719] [0,0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrl_ok : check table bArrrl tArrrl = true := by decide

def bArrrr : Box := goRight bArrr 7 2607

def bArrrrl : Box := goLeft bArrrr 6 2607

def tArrrrl : Tree := .assign 0 5 [234719,234719,234719,234719,234719,234719,234719] [0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrl_ok : check table bArrrrl tArrrrl = true := by decide

def bArrrrr : Box := goRight bArrrr 6 2607

def bArrrrrl : Box := goLeft bArrrrr 5 2607

def tArrrrrl : Tree := .assign 0 4 [234719,234719,234719,234719,234719,234719] [0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrl_ok : check table bArrrrrl tArrrrrl = true := by decide

def bArrrrrr : Box := goRight bArrrrr 5 2607

def bArrrrrrl : Box := goLeft bArrrrrr 4 2607

def tArrrrrrl : Tree := .assign 0 3 [234719,234719,234719,234719,234719] [0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrl_ok : check table bArrrrrrl tArrrrrrl = true := by decide

def bArrrrrrr : Box := goRight bArrrrrr 4 2607

def bArrrrrrrl : Box := goLeft bArrrrrrr 3 2607

def bArrrrrrrll : Box := goLeft bArrrrrrrl 10 3399

def tArrrrrrrll : Tree := .assign 4 5 [187296,187296,187296,187296,187296,187296,187296] [0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrll_ok : check table bArrrrrrrll tArrrrrrrll = true := by decide

def bArrrrrrrlr : Box := goRight bArrrrrrrl 10 3399

def bArrrrrrrlrl : Box := goLeft bArrrrrrrlr 9 3399

def tArrrrrrrlrl : Tree := .assign 4 5 [187296,187296,187296,187296,187296,187296,114054] [0,0,0,0,0,0,-73242]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrl_ok : check table bArrrrrrrlrl tArrrrrrrlrl = true := by decide

def bArrrrrrrlrr : Box := goRight bArrrrrrrlr 9 3399

def bArrrrrrrlrrl : Box := goLeft bArrrrrrrlrr 8 3399

def tArrrrrrrlrrl : Tree := .assign 4 5 [187296,187296,187296,187296,187296,114054,114054] [0,0,0,0,0,-73242,-73242]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrl_ok : check table bArrrrrrrlrrl tArrrrrrrlrrl = true := by decide

def bArrrrrrrlrrr : Box := goRight bArrrrrrrlrr 8 3399

def bArrrrrrrlrrrl : Box := goLeft bArrrrrrrlrrr 7 3399

def tArrrrrrrlrrrl : Tree := .split 3 1815 (.assign 0 2 [350754,350754,350754,350754] [0,0,0,0]) (.split 2 1815 (.assign 0 2 [350754,350754,350754,234719] [0,0,0,-116035]) (.assign 2 4 [156482,156482,187296,187296,187296,187296] [-30814,-30814,0,0,0,0]))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrl_ok : check table bArrrrrrrlrrrl tArrrrrrrlrrrl = true := by decide

def bArrrrrrrlrrrr : Box := goRight bArrrrrrrlrrr 7 3399

def bArrrrrrrlrrrrl : Box := goLeft bArrrrrrrlrrrr 6 3399

def bArrrrrrrlrrrrll : Box := goLeft bArrrrrrrlrrrrl 3 1815

def tArrrrrrrlrrrrll : Tree := .assign 0 2 [350754,350754,350754,350754] [0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrll_ok : check table bArrrrrrrlrrrrll tArrrrrrrlrrrrll = true := by decide

def bArrrrrrrlrrrrlr : Box := goRight bArrrrrrrlrrrrl 3 1815

def bArrrrrrrlrrrrlrl : Box := goLeft bArrrrrrrlrrrrlr 2 1815

def tArrrrrrrlrrrrlrl : Tree := .assign 0 2 [350754,350754,350754,234719] [0,0,0,-116035]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrl_ok : check table bArrrrrrrlrrrrlrl tArrrrrrrlrrrrlrl = true := by decide

def bArrrrrrrlrrrrlrr : Box := goRight bArrrrrrrlrrrrlr 2 1815

def bArrrrrrrlrrrrlrrl : Box := goLeft bArrrrrrrlrrrrlrr 1 1815

def bArrrrrrrlrrrrlrrll : Box := goLeft bArrrrrrrlrrrrlrrl 10 3795

def tArrrrrrrlrrrrlrrll : Tree := .assign 3 6 [34218,162821,162821,162821,162821,162821,162821,162821] [-128603,0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrll_ok : check table bArrrrrrrlrrrrlrrll tArrrrrrrlrrrrlrrll = true := by decide

def bArrrrrrrlrrrrlrrlr : Box := goRight bArrrrrrrlrrrrlrrl 10 3795

def bArrrrrrrlrrrrlrrlrl : Box := goLeft bArrrrrrrlrrrrlrrlr 9 3795

def tArrrrrrrlrrrrlrrlrl : Tree := .assign 4 5 [162821,162821,162821,167752,167752,167752,118985] [-4931,-4931,-4931,0,0,0,-48767]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrl_ok : check table bArrrrrrrlrrrrlrrlrl tArrrrrrrlrrrrlrrlrl = true := by decide

def bArrrrrrrlrrrrlrrlrr : Box := goRight bArrrrrrrlrrrrlrrlr 9 3795

def bArrrrrrrlrrrrlrrlrrl : Box := goLeft bArrrrrrrlrrrrlrrlrr 8 3795

def tArrrrrrrlrrrrlrrlrrl : Tree := .split 1 1419 (.split 6 3003 (.assign 2 3 [226740,226740,219367,219367,219367] [0,0,-7373,-7373,-7373]) (.split 5 3003 (.split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.assign 2 5 [183350,183350,211994,211994,195318,142678,142678] [-8501,-8501,0,0,-16676,-49173,-49173]))) (.assign 4 5 [150376,178576,178576,173164,173164,142254,142254] [-28200,0,0,-5412,-5412,-36322,-36322]))) (.assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrrl_ok : check table bArrrrrrrlrrrrlrrlrrl tArrrrrrrlrrrrlrrlrrl = true := by decide

def bArrrrrrrlrrrrlrrlrrr : Box := goRight bArrrrrrrlrrrrlrrlrr 8 3795

def bArrrrrrrlrrrrlrrlrrrl : Box := goLeft bArrrrrrrlrrrrlrrlrrr 7 3795

def tArrrrrrrlrrrrlrrlrrrl : Tree := .split 1 1419 (.split 6 3003 (.assign 2 3 [226740,226740,219367,219367,219367] [0,0,-7373,-7373,-7373]) (.split 5 3003 (.split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.assign 2 4 [203493,203493,211994,211994,186817,134177] [0,0,0,0,-16676,-69316]))) (.split 4 3003 (.split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.assign 2 4 [194839,194839,203340,195318,195318,142678] [-8501,-8501,0,-8022,-8022,-60662]))) (.assign 4 5 [173164,173164,173164,184410,153500,153500,153500] [-11246,-11246,-11246,0,-30910,-30910,-30910])))) (.assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrrrl_ok : check table bArrrrrrrlrrrrlrrlrrrl tArrrrrrrlrrrrlrrlrrrl = true := by decide

def bArrrrrrrlrrrrlrrlrrrr : Box := goRight bArrrrrrrlrrrrlrrlrrr 7 3795

def bArrrrrrrlrrrrlrrlrrrrl : Box := goLeft bArrrrrrrlrrrrlrrlrrrr 1 1419

def bArrrrrrrlrrrrlrrlrrrrll : Box := goLeft bArrrrrrrlrrrrlrrlrrrrl 6 3003

def tArrrrrrrlrrrrlrrlrrrrll : Tree := .assign 2 3 [226740,226740,219367,219367,219367] [0,0,-7373,-7373,-7373]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrrrrll_ok : check table bArrrrrrrlrrrrlrrlrrrrll tArrrrrrrlrrrrlrrlrrrrll = true := by decide

def bArrrrrrrlrrrrlrrlrrrrlr : Box := goRight bArrrrrrrlrrrrlrrlrrrrl 6 3003

def bArrrrrrrlrrrrlrrlrrrrlrl : Box := goLeft bArrrrrrrlrrrrlrrlrrrrlr 5 3003

def tArrrrrrrlrrrrlrrlrrrrlrl : Tree := .split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.assign 2 3 [234048,234048,223021,223021,186817] [0,0,-11027,-11027,-47231]))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrrrrlrl_ok : check table bArrrrrrrlrrrrlrrlrrrrlrl tArrrrrrrlrrrrlrrlrrrrlrl = true := by decide

def bArrrrrrrlrrrrlrrlrrrrlrr : Box := goRight bArrrrrrrlrrrrlrrlrrrrlr 5 3003

def bArrrrrrrlrrrrlrrlrrrrlrrl : Box := goLeft bArrrrrrrlrrrrlrrlrrrrlrr 4 3003

def bArrrrrrrlrrrrlrrlrrrrlrrll : Box := goLeft bArrrrrrrlrrrrlrrlrrrrlrrl 3 2211

def tArrrrrrrlrrrrlrrlrrrrlrrll : Tree := .assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrrrrlrrll_ok : check table bArrrrrrrlrrrrlrrlrrrrlrrll tArrrrrrrlrrrrlrrlrrrrlrrll = true := by decide

def bArrrrrrrlrrrrlrrlrrrrlrrlr : Box := goRight bArrrrrrrlrrrrlrrlrrrrlrrl 3 2211

def tArrrrrrrlrrrrlrrlrrrrlrrlr : Tree := .split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.split 10 3993 (.assign 2 7 [124828,124828,169806,187296,187296,159741,159741,159741,159741] [-62468,-62468,-17490,0,0,-27555,-27555,-27555,-27555]) (.split 9 3993 (.assign 2 6 [124828,124828,169806,187296,187296,142251,142251,142251] [-44978,-44978,0,0,0,-27555,-27555,-27555]) (.split 8 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357]))) (.split 7 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357]))) (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357])))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrrrrlrrlr_ok : check table bArrrrrrrlrrrrlrrlrrrrlrrlr tArrrrrrrlrrrrlrrlrrrrlrrlr = true := by decide

def tArrrrrrrlrrrrlrrlrrrrlrrl : Tree := .split 3 2211 tArrrrrrrlrrrrlrrlrrrrlrrll tArrrrrrrlrrrrlrrlrrrrlrrlr

theorem tArrrrrrrlrrrrlrrlrrrrlrrl_ok : check table bArrrrrrrlrrrrlrrlrrrrlrrl tArrrrrrrlrrrrlrrlrrrrlrrl = true := by
  rw [tArrrrrrrlrrrrlrrlrrrrlrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrlrrrrlrrll_ok,tArrrrrrrlrrrrlrrlrrrrlrrlr_ok⟩

def bArrrrrrrlrrrrlrrlrrrrlrrr : Box := goRight bArrrrrrrlrrrrlrrlrrrrlrr 4 3003

def tArrrrrrrlrrrrlrrlrrrrlrrr : Tree := .assign 4 5 [142254,142254,142254,151000,151000,151000,151000] [-8746,-8746,-8746,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrrrrlrrr_ok : check table bArrrrrrrlrrrrlrrlrrrrlrrr tArrrrrrrlrrrrlrrlrrrrlrrr = true := by decide

def tArrrrrrrlrrrrlrrlrrrrlrr : Tree := .split 4 3003 tArrrrrrrlrrrrlrrlrrrrlrrl tArrrrrrrlrrrrlrrlrrrrlrrr

theorem tArrrrrrrlrrrrlrrlrrrrlrr_ok : check table bArrrrrrrlrrrrlrrlrrrrlrr tArrrrrrrlrrrrlrrlrrrrlrr = true := by
  rw [tArrrrrrrlrrrrlrrlrrrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrlrrrrlrrl_ok,tArrrrrrrlrrrrlrrlrrrrlrrr_ok⟩

def tArrrrrrrlrrrrlrrlrrrrlr : Tree := .split 5 3003 tArrrrrrrlrrrrlrrlrrrrlrl tArrrrrrrlrrrrlrrlrrrrlrr

theorem tArrrrrrrlrrrrlrrlrrrrlr_ok : check table bArrrrrrrlrrrrlrrlrrrrlr tArrrrrrrlrrrrlrrlrrrrlr = true := by
  rw [tArrrrrrrlrrrrlrrlrrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrlrrrrlrl_ok,tArrrrrrrlrrrrlrrlrrrrlrr_ok⟩

def tArrrrrrrlrrrrlrrlrrrrl : Tree := .split 6 3003 tArrrrrrrlrrrrlrrlrrrrll tArrrrrrrlrrrrlrrlrrrrlr

theorem tArrrrrrrlrrrrlrrlrrrrl_ok : check table bArrrrrrrlrrrrlrrlrrrrl tArrrrrrrlrrrrlrrlrrrrl = true := by
  rw [tArrrrrrrlrrrrlrrlrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrlrrrrll_ok,tArrrrrrrlrrrrlrrlrrrrlr_ok⟩

def bArrrrrrrlrrrrlrrlrrrrr : Box := goRight bArrrrrrrlrrrrlrrlrrrr 1 1419

def tArrrrrrrlrrrrlrrlrrrrr : Tree := .assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrlrrrrr_ok : check table bArrrrrrrlrrrrlrrlrrrrr tArrrrrrrlrrrrlrrlrrrrr = true := by decide

def tArrrrrrrlrrrrlrrlrrrr : Tree := .split 1 1419 tArrrrrrrlrrrrlrrlrrrrl tArrrrrrrlrrrrlrrlrrrrr

theorem tArrrrrrrlrrrrlrrlrrrr_ok : check table bArrrrrrrlrrrrlrrlrrrr tArrrrrrrlrrrrlrrlrrrr = true := by
  rw [tArrrrrrrlrrrrlrrlrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrlrrrrl_ok,tArrrrrrrlrrrrlrrlrrrrr_ok⟩

def tArrrrrrrlrrrrlrrlrrr : Tree := .split 7 3795 tArrrrrrrlrrrrlrrlrrrl tArrrrrrrlrrrrlrrlrrrr

theorem tArrrrrrrlrrrrlrrlrrr_ok : check table bArrrrrrrlrrrrlrrlrrr tArrrrrrrlrrrrlrrlrrr = true := by
  rw [tArrrrrrrlrrrrlrrlrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrlrrrl_ok,tArrrrrrrlrrrrlrrlrrrr_ok⟩

def tArrrrrrrlrrrrlrrlrr : Tree := .split 8 3795 tArrrrrrrlrrrrlrrlrrl tArrrrrrrlrrrrlrrlrrr

theorem tArrrrrrrlrrrrlrrlrr_ok : check table bArrrrrrrlrrrrlrrlrr tArrrrrrrlrrrrlrrlrr = true := by
  rw [tArrrrrrrlrrrrlrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrlrrl_ok,tArrrrrrrlrrrrlrrlrrr_ok⟩

def tArrrrrrrlrrrrlrrlr : Tree := .split 9 3795 tArrrrrrrlrrrrlrrlrl tArrrrrrrlrrrrlrrlrr

theorem tArrrrrrrlrrrrlrrlr_ok : check table bArrrrrrrlrrrrlrrlr tArrrrrrrlrrrrlrrlr = true := by
  rw [tArrrrrrrlrrrrlrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrlrl_ok,tArrrrrrrlrrrrlrrlrr_ok⟩

def tArrrrrrrlrrrrlrrl : Tree := .split 10 3795 tArrrrrrrlrrrrlrrll tArrrrrrrlrrrrlrrlr

theorem tArrrrrrrlrrrrlrrl_ok : check table bArrrrrrrlrrrrlrrl tArrrrrrrlrrrrlrrl = true := by
  rw [tArrrrrrrlrrrrlrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrll_ok,tArrrrrrrlrrrrlrrlr_ok⟩

def bArrrrrrrlrrrrlrrr : Box := goRight bArrrrrrrlrrrrlrr 1 1815

def bArrrrrrrlrrrrlrrrl : Box := goLeft bArrrrrrrlrrrrlrrr 0 1815

def bArrrrrrrlrrrrlrrrll : Box := goLeft bArrrrrrrlrrrrlrrrl 10 3795

def tArrrrrrrlrrrrlrrrll : Tree := .assign 3 6 [34218,162821,162821,162821,162821,162821,162821,162821] [-128603,0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrrll_ok : check table bArrrrrrrlrrrrlrrrll tArrrrrrrlrrrrlrrrll = true := by decide

def bArrrrrrrlrrrrlrrrlr : Box := goRight bArrrrrrrlrrrrlrrrl 10 3795

def bArrrrrrrlrrrrlrrrlrl : Box := goLeft bArrrrrrrlrrrrlrrrlr 9 3795

def tArrrrrrrlrrrrlrrrlrl : Tree := .assign 4 5 [162821,162821,162821,167752,167752,167752,118985] [-4931,-4931,-4931,0,0,0,-48767]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrrlrl_ok : check table bArrrrrrrlrrrrlrrrlrl tArrrrrrrlrrrrlrrrlrl = true := by decide

def bArrrrrrrlrrrrlrrrlrr : Box := goRight bArrrrrrrlrrrrlrrrlr 9 3795

def bArrrrrrrlrrrrlrrrlrrl : Box := goLeft bArrrrrrrlrrrrlrrrlrr 8 3795

def tArrrrrrrlrrrrlrrrlrrl : Tree := .split 0 1419 (.split 6 3003 (.assign 1 5 [226740,226740,226740,219367,219367,219367,34218] [0,0,0,-7373,-7373,-7373,-192522]) (.split 5 3003 (.assign 1 5 [226740,226740,226740,219367,219367,156482,34218] [0,0,0,-7373,-7373,-70258,-192522]) (.assign 4 5 [150376,178576,178576,173164,173164,142254,142254] [-28200,0,0,-5412,-5412,-36322,-36322]))) (.assign 0 2 [288348,266272,266272,266272] [0,-22076,-22076,-22076])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrrlrrl_ok : check table bArrrrrrrlrrrrlrrrlrrl tArrrrrrrlrrrrlrrrlrrl = true := by decide

def bArrrrrrrlrrrrlrrrlrrr : Box := goRight bArrrrrrrlrrrrlrrrlrr 8 3795

def tArrrrrrrlrrrrlrrrlrrr : Tree := .split 7 3795 (.split 0 1419 (.split 6 3003 (.assign 1 5 [226740,226740,226740,219367,219367,219367,34218] [0,0,0,-7373,-7373,-7373,-192522]) (.split 5 3003 (.assign 1 5 [226740,226740,226740,219367,219367,156482,34218] [0,0,0,-7373,-7373,-70258,-192522]) (.split 4 3003 (.assign 1 4 [219367,219367,219367,219367,156482,156482] [0,0,0,0,-62885,-62885]) (.assign 4 5 [173164,173164,173164,184410,153500,153500,153500] [-11246,-11246,-11246,0,-30910,-30910,-30910])))) (.assign 0 2 [288348,266272,266272,266272] [0,-22076,-22076,-22076])) (.split 0 1419 (.split 6 3003 (.assign 1 4 [226740,226740,226740,219367,219367,219367] [0,0,0,-7373,-7373,-7373]) (.split 5 3003 (.assign 1 4 [226740,226740,226740,219367,219367,156482] [0,0,0,-7373,-7373,-70258]) (.split 4 3003 (.assign 1 4 [219367,219367,219367,219367,156482,156482] [0,0,0,0,-62885,-62885]) (.assign 4 5 [142254,142254,142254,151000,151000,151000,151000] [-8746,-8746,-8746,0,0,0,0])))) (.assign 0 2 [288348,266272,266272,266272] [0,-22076,-22076,-22076]))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrrlrrr_ok : check table bArrrrrrrlrrrrlrrrlrrr tArrrrrrrlrrrrlrrrlrrr = true := by decide

def tArrrrrrrlrrrrlrrrlrr : Tree := .split 8 3795 tArrrrrrrlrrrrlrrrlrrl tArrrrrrrlrrrrlrrrlrrr

theorem tArrrrrrrlrrrrlrrrlrr_ok : check table bArrrrrrrlrrrrlrrrlrr tArrrrrrrlrrrrlrrrlrr = true := by
  rw [tArrrrrrrlrrrrlrrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrrlrrl_ok,tArrrrrrrlrrrrlrrrlrrr_ok⟩

def tArrrrrrrlrrrrlrrrlr : Tree := .split 9 3795 tArrrrrrrlrrrrlrrrlrl tArrrrrrrlrrrrlrrrlrr

theorem tArrrrrrrlrrrrlrrrlr_ok : check table bArrrrrrrlrrrrlrrrlr tArrrrrrrlrrrrlrrrlr = true := by
  rw [tArrrrrrrlrrrrlrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrrlrl_ok,tArrrrrrrlrrrrlrrrlrr_ok⟩

def tArrrrrrrlrrrrlrrrl : Tree := .split 10 3795 tArrrrrrrlrrrrlrrrll tArrrrrrrlrrrrlrrrlr

theorem tArrrrrrrlrrrrlrrrl_ok : check table bArrrrrrrlrrrrlrrrl tArrrrrrrlrrrrlrrrl = true := by
  rw [tArrrrrrrlrrrrlrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrrll_ok,tArrrrrrrlrrrrlrrrlr_ok⟩

def bArrrrrrrlrrrrlrrrr : Box := goRight bArrrrrrrlrrrrlrrr 0 1815

def tArrrrrrrlrrrrlrrrr : Tree := .assign 0 5 [244196,244196,244196,244196,156482,156482,156482] [0,0,0,0,-87714,-87714,-87714]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrlrrrr_ok : check table bArrrrrrrlrrrrlrrrr tArrrrrrrlrrrrlrrrr = true := by decide

def tArrrrrrrlrrrrlrrr : Tree := .split 0 1815 tArrrrrrrlrrrrlrrrl tArrrrrrrlrrrrlrrrr

theorem tArrrrrrrlrrrrlrrr_ok : check table bArrrrrrrlrrrrlrrr tArrrrrrrlrrrrlrrr = true := by
  rw [tArrrrrrrlrrrrlrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrrl_ok,tArrrrrrrlrrrrlrrrr_ok⟩

def tArrrrrrrlrrrrlrr : Tree := .split 1 1815 tArrrrrrrlrrrrlrrl tArrrrrrrlrrrrlrrr

theorem tArrrrrrrlrrrrlrr_ok : check table bArrrrrrrlrrrrlrr tArrrrrrrlrrrrlrr = true := by
  rw [tArrrrrrrlrrrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrrl_ok,tArrrrrrrlrrrrlrrr_ok⟩

def tArrrrrrrlrrrrlr : Tree := .split 2 1815 tArrrrrrrlrrrrlrl tArrrrrrrlrrrrlrr

theorem tArrrrrrrlrrrrlr_ok : check table bArrrrrrrlrrrrlr tArrrrrrrlrrrrlr = true := by
  rw [tArrrrrrrlrrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrlrl_ok,tArrrrrrrlrrrrlrr_ok⟩

def tArrrrrrrlrrrrl : Tree := .split 3 1815 tArrrrrrrlrrrrll tArrrrrrrlrrrrlr

theorem tArrrrrrrlrrrrl_ok : check table bArrrrrrrlrrrrl tArrrrrrrlrrrrl = true := by
  rw [tArrrrrrrlrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrll_ok,tArrrrrrrlrrrrlr_ok⟩

def bArrrrrrrlrrrrr : Box := goRight bArrrrrrrlrrrr 6 3399

def bArrrrrrrlrrrrrl : Box := goLeft bArrrrrrrlrrrrr 5 3399

def bArrrrrrrlrrrrrll : Box := goLeft bArrrrrrrlrrrrrl 3 1815

def tArrrrrrrlrrrrrll : Tree := .assign 0 2 [350754,350754,350754,350754] [0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrll_ok : check table bArrrrrrrlrrrrrll tArrrrrrrlrrrrrll = true := by decide

def bArrrrrrrlrrrrrlr : Box := goRight bArrrrrrrlrrrrrl 3 1815

def bArrrrrrrlrrrrrlrl : Box := goLeft bArrrrrrrlrrrrrlr 2 1815

def tArrrrrrrlrrrrrlrl : Tree := .assign 0 2 [350754,350754,350754,234719] [0,0,0,-116035]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrl_ok : check table bArrrrrrrlrrrrrlrl tArrrrrrrlrrrrrlrl = true := by decide

def bArrrrrrrlrrrrrlrr : Box := goRight bArrrrrrrlrrrrrlr 2 1815

def bArrrrrrrlrrrrrlrrl : Box := goLeft bArrrrrrrlrrrrrlrr 1 1815

def bArrrrrrrlrrrrrlrrll : Box := goLeft bArrrrrrrlrrrrrlrrl 10 3795

def tArrrrrrrlrrrrrlrrll : Tree := .assign 3 6 [34218,162821,162821,167752,167752,167752,167752,167752] [-133534,-4931,-4931,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrll_ok : check table bArrrrrrrlrrrrrlrrll tArrrrrrrlrrrrrlrrll = true := by decide

def bArrrrrrrlrrrrrlrrlr : Box := goRight bArrrrrrrlrrrrrlrrl 10 3795

def bArrrrrrrlrrrrrlrrlrl : Box := goLeft bArrrrrrrlrrrrrlrrlr 9 3795

def tArrrrrrrlrrrrrlrrlrl : Tree := .assign 4 5 [162821,162821,167752,167752,167752,167752,118985] [-4931,-4931,0,0,0,0,-48767]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrl_ok : check table bArrrrrrrlrrrrrlrrlrl tArrrrrrrlrrrrrlrrlrl = true := by decide

def bArrrrrrrlrrrrrlrrlrr : Box := goRight bArrrrrrrlrrrrrlrrlr 9 3795

def bArrrrrrrlrrrrrlrrlrrl : Box := goLeft bArrrrrrrlrrrrrlrrlrr 8 3795

def tArrrrrrrlrrrrrlrrlrrl : Tree := .split 1 1419 (.split 5 3003 (.split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.assign 2 5 [183350,183350,211994,211994,162821,162821,162821] [-28644,-28644,0,0,-49173,-49173,-49173]))) (.assign 4 5 [128306,156506,167752,167752,167752,142254,142254] [-28200,0,0,0,0,-14252,-14252])) (.assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrl_ok : check table bArrrrrrrlrrrrrlrrlrrl tArrrrrrrlrrrrrlrrlrrl = true := by decide

def bArrrrrrrlrrrrrlrrlrrr : Box := goRight bArrrrrrrlrrrrrlrrlrr 8 3795

def bArrrrrrrlrrrrrlrrlrrrl : Box := goLeft bArrrrrrrlrrrrrlrrlrrr 7 3795

def bArrrrrrrlrrrrrlrrlrrrll : Box := goLeft bArrrrrrrlrrrrrlrrlrrrl 1 1419

def bArrrrrrrlrrrrrlrrlrrrlll : Box := goLeft bArrrrrrrlrrrrrlrrlrrrll 5 3003

def tArrrrrrrlrrrrrlrrlrrrlll : Tree := .split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.split 10 3993 (.assign 2 7 [117843,117843,162821,162821,167752,167752,147182,147182,147182] [-49909,-49909,-4931,-4931,0,0,-20570,-20570,-20570]) (.split 9 3993 (.assign 2 6 [117843,117843,162821,162821,162821,162821,125917,125917] [-28644,-28644,0,0,0,0,-20570,-20570]) (.split 8 3993 (.assign 2 5 [183350,183350,211994,211994,162821,162821,125917] [-28644,-28644,0,0,-49173,-49173,-86077]) (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 4 [172114,172114,244196,244196,150939,150939] [0,0,0,0,-21175,-21175])))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrlll_ok : check table bArrrrrrrlrrrrrlrrlrrrlll tArrrrrrrlrrrrrlrrlrrrlll = true := by decide

def bArrrrrrrlrrrrrlrrlrrrllr : Box := goRight bArrrrrrrlrrrrrlrrlrrrll 5 3003

def tArrrrrrrlrrrrrlrrlrrrllr : Tree := .split 4 3003 (.split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.split 10 3993 (.assign 2 7 [116108,116108,161086,178576,173164,173164,152594,152594,152594] [-55321,-55321,-10343,0,-5412,-5412,-18835,-18835,-18835]) (.split 9 3993 (.assign 2 6 [123255,123255,168233,178576,173164,173164,136260,136260] [-38987,-38987,-10343,0,-5412,-5412,-25982,-25982]) (.split 8 3993 (.assign 4 5 [128306,156506,167752,167752,162736,145249,145249] [-31195,-2995,0,0,-5016,-14252,-14252]) (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357])))))))) (.assign 4 5 [156506,156506,167752,167752,153500,153500,153500] [-11246,-11246,0,0,-14252,-14252,-14252])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrllr_ok : check table bArrrrrrrlrrrrrlrrlrrrllr tArrrrrrrlrrrrrlrrlrrrllr = true := by decide

def tArrrrrrrlrrrrrlrrlrrrll : Tree := .split 5 3003 tArrrrrrrlrrrrrlrrlrrrlll tArrrrrrrlrrrrrlrrlrrrllr

theorem tArrrrrrrlrrrrrlrrlrrrll_ok : check table bArrrrrrrlrrrrrlrrlrrrll tArrrrrrrlrrrrrlrrlrrrll = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrll,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrlll_ok,tArrrrrrrlrrrrrlrrlrrrllr_ok⟩

def bArrrrrrrlrrrrrlrrlrrrlr : Box := goRight bArrrrrrrlrrrrrlrrlrrrl 1 1419

def tArrrrrrrlrrrrrlrrlrrrlr : Tree := .assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrlr_ok : check table bArrrrrrrlrrrrrlrrlrrrlr tArrrrrrrlrrrrrlrrlrrrlr = true := by decide

def tArrrrrrrlrrrrrlrrlrrrl : Tree := .split 1 1419 tArrrrrrrlrrrrrlrrlrrrll tArrrrrrrlrrrrrlrrlrrrlr

theorem tArrrrrrrlrrrrrlrrlrrrl_ok : check table bArrrrrrrlrrrrrlrrlrrrl tArrrrrrrlrrrrrlrrlrrrl = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrll_ok,tArrrrrrrlrrrrrlrrlrrrlr_ok⟩

def bArrrrrrrlrrrrrlrrlrrrr : Box := goRight bArrrrrrrlrrrrrlrrlrrr 7 3795

def bArrrrrrrlrrrrrlrrlrrrrl : Box := goLeft bArrrrrrrlrrrrrlrrlrrrr 6 3795

def bArrrrrrrlrrrrrlrrlrrrrll : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrl 1 1419

def bArrrrrrrlrrrrrlrrlrrrrlll : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrll 5 3003

def bArrrrrrrlrrrrrlrrlrrrrllll : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrlll 3 2211

def tArrrrrrrlrrrrrlrrlrrrrllll : Tree := .assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrllll_ok : check table bArrrrrrrlrrrrrlrrlrrrrllll tArrrrrrrlrrrrrlrrlrrrrllll = true := by decide

def bArrrrrrrlrrrrrlrrlrrrrlllr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrlll 3 2211

def bArrrrrrrlrrrrrlrrlrrrrlllrl : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrlllr 2 2211

def tArrrrrrrlrrrrrlrrlrrrrlllrl : Tree := .assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrlllrl_ok : check table bArrrrrrrlrrrrrlrrlrrrrlllrl tArrrrrrrlrrrrrlrrlrrrrlllrl = true := by decide

def bArrrrrrrlrrrrrlrrlrrrrlllrr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrlllr 2 2211

def bArrrrrrrlrrrrrlrrlrrrrlllrrl : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrlllrr 10 3993

def tArrrrrrrlrrrrrlrrlrrrrlllrrl : Tree := .assign 2 7 [117843,117843,162821,162821,183306,162736,162736,162736,162736] [-65463,-65463,-20485,-20485,0,-20570,-20570,-20570,-20570]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrlllrrl_ok : check table bArrrrrrrlrrrrrlrrlrrrrlllrrl tArrrrrrrlrrrrrlrrlrrrrlllrrl = true := by decide

def bArrrrrrrlrrrrrlrrlrrrrlllrrr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrlllrr 10 3993

def tArrrrrrrlrrrrrlrrlrrrrlllrrr : Tree := .split 9 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 4 [172114,172114,244196,244196,150939,150939] [0,0,0,0,-21175,-21175]))) (.split 8 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 4 [172114,172114,244196,244196,150939,150939] [0,0,0,0,-21175,-21175]))) (.split 7 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 4 [172114,172114,244196,244196,150939,150939] [0,0,0,0,-21175,-21175]))) (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 4 [172114,172114,244196,244196,150939,150939] [0,0,0,0,-21175,-21175])))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrlllrrr_ok : check table bArrrrrrrlrrrrrlrrlrrrrlllrrr tArrrrrrrlrrrrrlrrlrrrrlllrrr = true := by decide

def tArrrrrrrlrrrrrlrrlrrrrlllrr : Tree := .split 10 3993 tArrrrrrrlrrrrrlrrlrrrrlllrrl tArrrrrrrlrrrrrlrrlrrrrlllrrr

theorem tArrrrrrrlrrrrrlrrlrrrrlllrr_ok : check table bArrrrrrrlrrrrrlrrlrrrrlllrr tArrrrrrrlrrrrrlrrlrrrrlllrr = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrlllrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrlllrrl_ok,tArrrrrrrlrrrrrlrrlrrrrlllrrr_ok⟩

def tArrrrrrrlrrrrrlrrlrrrrlllr : Tree := .split 2 2211 tArrrrrrrlrrrrrlrrlrrrrlllrl tArrrrrrrlrrrrrlrrlrrrrlllrr

theorem tArrrrrrrlrrrrrlrrlrrrrlllr_ok : check table bArrrrrrrlrrrrrlrrlrrrrlllr tArrrrrrrlrrrrrlrrlrrrrlllr = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrlllr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrlllrl_ok,tArrrrrrrlrrrrrlrrlrrrrlllrr_ok⟩

def tArrrrrrrlrrrrrlrrlrrrrlll : Tree := .split 3 2211 tArrrrrrrlrrrrrlrrlrrrrllll tArrrrrrrlrrrrrlrrlrrrrlllr

theorem tArrrrrrrlrrrrrlrrlrrrrlll_ok : check table bArrrrrrrlrrrrrlrrlrrrrlll tArrrrrrrlrrrrrlrrlrrrrlll = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrlll,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrllll_ok,tArrrrrrrlrrrrrlrrlrrrrlllr_ok⟩

def bArrrrrrrlrrrrrlrrlrrrrllr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrll 5 3003

def bArrrrrrrlrrrrrlrrlrrrrllrl : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrllr 4 3003

def bArrrrrrrlrrrrrlrrlrrrrllrll : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrllrl 3 2211

def tArrrrrrrlrrrrrlrrlrrrrllrll : Tree := .assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrllrll_ok : check table bArrrrrrrlrrrrrlrrlrrrrllrll tArrrrrrrlrrrrrlrrlrrrrllrll = true := by decide

def bArrrrrrrlrrrrrlrrlrrrrllrlr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrllrl 3 2211

def tArrrrrrrlrrrrrlrrlrrrrllrlr : Tree := .split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.split 10 3993 (.assign 2 7 [110696,110696,155674,173164,176159,162736,162736,162736,162736] [-65463,-65463,-20485,-2995,0,-13423,-13423,-13423,-13423]) (.split 9 3993 (.assign 2 6 [110696,110696,155674,173164,173164,152594,152594,152594] [-55321,-55321,-10343,0,0,-13423,-13423,-13423]) (.split 8 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357]))) (.split 7 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357]))) (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357])))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrllrlr_ok : check table bArrrrrrrlrrrrrlrrlrrrrllrlr tArrrrrrrlrrrrrlrrlrrrrllrlr = true := by decide

def tArrrrrrrlrrrrrlrrlrrrrllrl : Tree := .split 3 2211 tArrrrrrrlrrrrrlrrlrrrrllrll tArrrrrrrlrrrrrlrrlrrrrllrlr

theorem tArrrrrrrlrrrrrlrrlrrrrllrl_ok : check table bArrrrrrrlrrrrrlrrlrrrrllrl tArrrrrrrlrrrrrlrrlrrrrllrl = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrllrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrllrll_ok,tArrrrrrrlrrrrrlrrlrrrrllrlr_ok⟩

def bArrrrrrrlrrrrrlrrlrrrrllrr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrllr 4 3003

def tArrrrrrrlrrrrrlrrlrrrrllrr : Tree := .assign 4 5 [144754,144754,156000,153500,153500,153500,153500] [-11246,-11246,0,-2500,-2500,-2500,-2500]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrllrr_ok : check table bArrrrrrrlrrrrrlrrlrrrrllrr tArrrrrrrlrrrrrlrrlrrrrllrr = true := by decide

def tArrrrrrrlrrrrrlrrlrrrrllr : Tree := .split 4 3003 tArrrrrrrlrrrrrlrrlrrrrllrl tArrrrrrrlrrrrrlrrlrrrrllrr

theorem tArrrrrrrlrrrrrlrrlrrrrllr_ok : check table bArrrrrrrlrrrrrlrrlrrrrllr tArrrrrrrlrrrrrlrrlrrrrllr = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrllr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrllrl_ok,tArrrrrrrlrrrrrlrrlrrrrllrr_ok⟩

def tArrrrrrrlrrrrrlrrlrrrrll : Tree := .split 5 3003 tArrrrrrrlrrrrrlrrlrrrrlll tArrrrrrrlrrrrrlrrlrrrrllr

theorem tArrrrrrrlrrrrrlrrlrrrrll_ok : check table bArrrrrrrlrrrrrlrrlrrrrll tArrrrrrrlrrrrrlrrlrrrrll = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrll,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrlll_ok,tArrrrrrrlrrrrrlrrlrrrrllr_ok⟩

def bArrrrrrrlrrrrrlrrlrrrrlr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrl 1 1419

def tArrrrrrrlrrrrrlrrlrrrrlr : Tree := .assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrlr_ok : check table bArrrrrrrlrrrrrlrrlrrrrlr tArrrrrrrlrrrrrlrrlrrrrlr = true := by decide

def tArrrrrrrlrrrrrlrrlrrrrl : Tree := .split 1 1419 tArrrrrrrlrrrrrlrrlrrrrll tArrrrrrrlrrrrrlrrlrrrrlr

theorem tArrrrrrrlrrrrrlrrlrrrrl_ok : check table bArrrrrrrlrrrrrlrrlrrrrl tArrrrrrrlrrrrrlrrlrrrrl = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrll_ok,tArrrrrrrlrrrrrlrrlrrrrlr_ok⟩

def bArrrrrrrlrrrrrlrrlrrrrr : Box := goRight bArrrrrrrlrrrrrlrrlrrrr 6 3795

def bArrrrrrrlrrrrrlrrlrrrrrl : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrr 1 1419

def bArrrrrrrlrrrrrlrrlrrrrrll : Box := goLeft bArrrrrrrlrrrrrlrrlrrrrrl 5 3003

def tArrrrrrrlrrrrrlrrlrrrrrll : Tree := .split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.split 10 3993 (.assign 2 7 [97273,97273,142251,142251,159433,159433,159433,159433,159433] [-62160,-62160,-17182,-17182,0,0,0,0,0]) (.split 9 3993 (.assign 6 6 [154192,154192,154192,154192,154192,115768,115768,115768] [0,0,0,0,0,-38424,-38424,-38424]) (.split 8 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 4 [172114,172114,244196,244196,150939,150939] [0,0,0,0,-21175,-21175]))) (.assign 6 6 [144372,144372,151000,151000,151000,122396,122396,122396] [-6628,-6628,0,0,0,-28604,-28604,-28604])))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrrll_ok : check table bArrrrrrrlrrrrrlrrlrrrrrll tArrrrrrrlrrrrrlrrlrrrrrll = true := by decide

def bArrrrrrrlrrrrrlrrlrrrrrlr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrrl 5 3003

def tArrrrrrrlrrrrrlrrlrrrrrlr : Tree := .split 4 3003 (.split 3 2211 (.assign 0 2 [372130,372130,330031,330031] [0,0,-42099,-42099]) (.split 2 2211 (.assign 0 2 [330031,330031,330031,234719] [0,0,0,-95312]) (.split 10 3993 (.assign 2 7 [97581,97581,142559,160049,159741,159741,159741,159741,159741] [-62468,-62468,-17490,0,-308,-308,-308,-308,-308]) (.split 9 3993 (.assign 6 6 [154192,154192,154192,154192,154192,115768,115768,115768] [0,0,0,0,0,-38424,-38424,-38424]) (.split 8 3993 (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357]))) (.assign 6 6 [144372,144372,151000,151000,151000,122396,122396,122396] [-6628,-6628,0,0,0,-28604,-28604,-28604])))))) (.assign 4 5 [142254,142254,151000,151000,151000,151000,151000] [-8746,-8746,0,0,0,0,0])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrrlr_ok : check table bArrrrrrrlrrrrrlrrlrrrrrlr tArrrrrrrlrrrrrlrrlrrrrrlr = true := by decide

def tArrrrrrrlrrrrrlrrlrrrrrl : Tree := .split 5 3003 tArrrrrrrlrrrrrlrrlrrrrrll tArrrrrrrlrrrrrlrrlrrrrrlr

theorem tArrrrrrrlrrrrrlrrlrrrrrl_ok : check table bArrrrrrrlrrrrrlrrlrrrrrl tArrrrrrrlrrrrrlrrlrrrrrl = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrrll_ok,tArrrrrrrlrrrrrlrrlrrrrrlr_ok⟩

def bArrrrrrrlrrrrrlrrlrrrrrr : Box := goRight bArrrrrrrlrrrrrlrrlrrrrr 1 1419

def tArrrrrrrlrrrrrlrrlrrrrrr : Tree := .assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrlrrrrrr_ok : check table bArrrrrrrlrrrrrlrrlrrrrrr tArrrrrrrlrrrrrlrrlrrrrrr = true := by decide

def tArrrrrrrlrrrrrlrrlrrrrr : Tree := .split 1 1419 tArrrrrrrlrrrrrlrrlrrrrrl tArrrrrrrlrrrrrlrrlrrrrrr

theorem tArrrrrrrlrrrrrlrrlrrrrr_ok : check table bArrrrrrrlrrrrrlrrlrrrrr tArrrrrrrlrrrrrlrrlrrrrr = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrrl_ok,tArrrrrrrlrrrrrlrrlrrrrrr_ok⟩

def tArrrrrrrlrrrrrlrrlrrrr : Tree := .split 6 3795 tArrrrrrrlrrrrrlrrlrrrrl tArrrrrrrlrrrrrlrrlrrrrr

theorem tArrrrrrrlrrrrrlrrlrrrr_ok : check table bArrrrrrrlrrrrrlrrlrrrr tArrrrrrrlrrrrrlrrlrrrr = true := by
  rw [tArrrrrrrlrrrrrlrrlrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrrl_ok,tArrrrrrrlrrrrrlrrlrrrrr_ok⟩

def tArrrrrrrlrrrrrlrrlrrr : Tree := .split 7 3795 tArrrrrrrlrrrrrlrrlrrrl tArrrrrrrlrrrrrlrrlrrrr

theorem tArrrrrrrlrrrrrlrrlrrr_ok : check table bArrrrrrrlrrrrrlrrlrrr tArrrrrrrlrrrrrlrrlrrr = true := by
  rw [tArrrrrrrlrrrrrlrrlrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrrl_ok,tArrrrrrrlrrrrrlrrlrrrr_ok⟩

def tArrrrrrrlrrrrrlrrlrr : Tree := .split 8 3795 tArrrrrrrlrrrrrlrrlrrl tArrrrrrrlrrrrrlrrlrrr

theorem tArrrrrrrlrrrrrlrrlrr_ok : check table bArrrrrrrlrrrrrlrrlrr tArrrrrrrlrrrrrlrrlrr = true := by
  rw [tArrrrrrrlrrrrrlrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrrl_ok,tArrrrrrrlrrrrrlrrlrrr_ok⟩

def tArrrrrrrlrrrrrlrrlr : Tree := .split 9 3795 tArrrrrrrlrrrrrlrrlrl tArrrrrrrlrrrrrlrrlrr

theorem tArrrrrrrlrrrrrlrrlr_ok : check table bArrrrrrrlrrrrrlrrlr tArrrrrrrlrrrrrlrrlr = true := by
  rw [tArrrrrrrlrrrrrlrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrlrl_ok,tArrrrrrrlrrrrrlrrlrr_ok⟩

def tArrrrrrrlrrrrrlrrl : Tree := .split 10 3795 tArrrrrrrlrrrrrlrrll tArrrrrrrlrrrrrlrrlr

theorem tArrrrrrrlrrrrrlrrl_ok : check table bArrrrrrrlrrrrrlrrl tArrrrrrrlrrrrrlrrl = true := by
  rw [tArrrrrrrlrrrrrlrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrll_ok,tArrrrrrrlrrrrrlrrlr_ok⟩

def bArrrrrrrlrrrrrlrrr : Box := goRight bArrrrrrrlrrrrrlrr 1 1815

def bArrrrrrrlrrrrrlrrrl : Box := goLeft bArrrrrrrlrrrrrlrrr 0 1815

def bArrrrrrrlrrrrrlrrrll : Box := goLeft bArrrrrrrlrrrrrlrrrl 10 3795

def tArrrrrrrlrrrrrlrrrll : Tree := .assign 3 6 [34218,162821,162821,167752,167752,167752,167752,167752] [-133534,-4931,-4931,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrrll_ok : check table bArrrrrrrlrrrrrlrrrll tArrrrrrrlrrrrrlrrrll = true := by decide

def bArrrrrrrlrrrrrlrrrlr : Box := goRight bArrrrrrrlrrrrrlrrrl 10 3795

def bArrrrrrrlrrrrrlrrrlrl : Box := goLeft bArrrrrrrlrrrrrlrrrlr 9 3795

def tArrrrrrrlrrrrrlrrrlrl : Tree := .assign 4 5 [162821,162821,167752,167752,167752,167752,118985] [-4931,-4931,0,0,0,0,-48767]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrrlrl_ok : check table bArrrrrrrlrrrrrlrrrlrl tArrrrrrrlrrrrrlrrrlrl = true := by decide

def bArrrrrrrlrrrrrlrrrlrr : Box := goRight bArrrrrrrlrrrrrlrrrlr 9 3795

def bArrrrrrrlrrrrrlrrrlrrl : Box := goLeft bArrrrrrrlrrrrrlrrrlrr 8 3795

def tArrrrrrrlrrrrrlrrrlrrl : Tree := .split 0 1419 (.split 5 3003 (.assign 1 3 [244196,244196,244196,219367,219367] [0,0,0,-24829,-24829]) (.assign 4 5 [128306,156506,167752,167752,167752,142254,142254] [-28200,0,0,0,0,-14252,-14252])) (.assign 0 2 [288348,266272,266272,266272] [0,-22076,-22076,-22076])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrrlrrl_ok : check table bArrrrrrrlrrrrrlrrrlrrl tArrrrrrrlrrrrrlrrrlrrl = true := by decide

def bArrrrrrrlrrrrrlrrrlrrr : Box := goRight bArrrrrrrlrrrrrlrrrlrr 8 3795

def bArrrrrrrlrrrrrlrrrlrrrl : Box := goLeft bArrrrrrrlrrrrrlrrrlrrr 7 3795

def tArrrrrrrlrrrrrlrrrlrrrl : Tree := .split 0 1419 (.split 5 3003 (.assign 1 3 [244196,244196,244196,219367,219367] [0,0,0,-24829,-24829]) (.split 4 3003 (.split 3 2211 (.assign 1 3 [287932,287932,287932,219367,156482] [0,0,0,-68565,-131450]) (.split 2 2211 (.assign 1 3 [259914,259914,263568,223021,160136] [-3654,-3654,0,-40547,-103432]) (.assign 1 3 [213861,244196,244196,223021,160136] [-3654,0,0,-21175,-57379]))) (.assign 4 5 [156506,156506,167752,167752,153500,153500,153500] [-11246,-11246,0,0,-14252,-14252,-14252]))) (.assign 0 2 [288348,266272,266272,266272] [0,-22076,-22076,-22076])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrrlrrrl_ok : check table bArrrrrrrlrrrrrlrrrlrrrl tArrrrrrrlrrrrrlrrrlrrrl = true := by decide

def bArrrrrrrlrrrrrlrrrlrrrr : Box := goRight bArrrrrrrlrrrrrlrrrlrrr 7 3795

def tArrrrrrrlrrrrrlrrrlrrrr : Tree := .split 6 3795 (.split 0 1419 (.split 5 3003 (.assign 1 3 [244196,244196,244196,219367,219367] [0,0,0,-24829,-24829]) (.split 4 3003 (.split 3 2211 (.assign 1 3 [287932,287932,287932,219367,156482] [0,0,0,-68565,-131450]) (.split 2 2211 (.assign 1 3 [259914,259914,263568,223021,160136] [-3654,-3654,0,-40547,-103432]) (.assign 1 3 [213861,244196,244196,223021,160136] [-3654,0,0,-21175,-57379]))) (.assign 4 5 [144754,144754,156000,153500,153500,153500,153500] [-11246,-11246,0,-2500,-2500,-2500,-2500]))) (.assign 0 2 [288348,266272,266272,266272] [0,-22076,-22076,-22076])) (.split 0 1419 (.split 5 3003 (.assign 1 3 [244196,244196,244196,219367,219367] [0,0,0,-24829,-24829]) (.split 4 3003 (.split 3 2211 (.assign 1 3 [287932,287932,287932,219367,156482] [0,0,0,-68565,-131450]) (.split 2 2211 (.assign 1 3 [259914,259914,263568,223021,160136] [-3654,-3654,0,-40547,-103432]) (.assign 1 3 [213861,244196,244196,223021,160136] [-3654,0,0,-21175,-57379]))) (.assign 4 5 [142254,142254,151000,151000,151000,151000,151000] [-8746,-8746,0,0,0,0,0]))) (.assign 0 2 [288348,266272,266272,266272] [0,-22076,-22076,-22076]))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrrlrrrr_ok : check table bArrrrrrrlrrrrrlrrrlrrrr tArrrrrrrlrrrrrlrrrlrrrr = true := by decide

def tArrrrrrrlrrrrrlrrrlrrr : Tree := .split 7 3795 tArrrrrrrlrrrrrlrrrlrrrl tArrrrrrrlrrrrrlrrrlrrrr

theorem tArrrrrrrlrrrrrlrrrlrrr_ok : check table bArrrrrrrlrrrrrlrrrlrrr tArrrrrrrlrrrrrlrrrlrrr = true := by
  rw [tArrrrrrrlrrrrrlrrrlrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrrlrrrl_ok,tArrrrrrrlrrrrrlrrrlrrrr_ok⟩

def tArrrrrrrlrrrrrlrrrlrr : Tree := .split 8 3795 tArrrrrrrlrrrrrlrrrlrrl tArrrrrrrlrrrrrlrrrlrrr

theorem tArrrrrrrlrrrrrlrrrlrr_ok : check table bArrrrrrrlrrrrrlrrrlrr tArrrrrrrlrrrrrlrrrlrr = true := by
  rw [tArrrrrrrlrrrrrlrrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrrlrrl_ok,tArrrrrrrlrrrrrlrrrlrrr_ok⟩

def tArrrrrrrlrrrrrlrrrlr : Tree := .split 9 3795 tArrrrrrrlrrrrrlrrrlrl tArrrrrrrlrrrrrlrrrlrr

theorem tArrrrrrrlrrrrrlrrrlr_ok : check table bArrrrrrrlrrrrrlrrrlr tArrrrrrrlrrrrrlrrrlr = true := by
  rw [tArrrrrrrlrrrrrlrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrrlrl_ok,tArrrrrrrlrrrrrlrrrlrr_ok⟩

def tArrrrrrrlrrrrrlrrrl : Tree := .split 10 3795 tArrrrrrrlrrrrrlrrrll tArrrrrrrlrrrrrlrrrlr

theorem tArrrrrrrlrrrrrlrrrl_ok : check table bArrrrrrrlrrrrrlrrrl tArrrrrrrlrrrrrlrrrl = true := by
  rw [tArrrrrrrlrrrrrlrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrrll_ok,tArrrrrrrlrrrrrlrrrlr_ok⟩

def bArrrrrrrlrrrrrlrrrr : Box := goRight bArrrrrrrlrrrrrlrrr 0 1815

def tArrrrrrrlrrrrrlrrrr : Tree := .assign 0 4 [244196,244196,244196,244196,156482,156482] [0,0,0,0,-87714,-87714]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrlrrrr_ok : check table bArrrrrrrlrrrrrlrrrr tArrrrrrrlrrrrrlrrrr = true := by decide

def tArrrrrrrlrrrrrlrrr : Tree := .split 0 1815 tArrrrrrrlrrrrrlrrrl tArrrrrrrlrrrrrlrrrr

theorem tArrrrrrrlrrrrrlrrr_ok : check table bArrrrrrrlrrrrrlrrr tArrrrrrrlrrrrrlrrr = true := by
  rw [tArrrrrrrlrrrrrlrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrrl_ok,tArrrrrrrlrrrrrlrrrr_ok⟩

def tArrrrrrrlrrrrrlrr : Tree := .split 1 1815 tArrrrrrrlrrrrrlrrl tArrrrrrrlrrrrrlrrr

theorem tArrrrrrrlrrrrrlrr_ok : check table bArrrrrrrlrrrrrlrr tArrrrrrrlrrrrrlrr = true := by
  rw [tArrrrrrrlrrrrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrrl_ok,tArrrrrrrlrrrrrlrrr_ok⟩

def tArrrrrrrlrrrrrlr : Tree := .split 2 1815 tArrrrrrrlrrrrrlrl tArrrrrrrlrrrrrlrr

theorem tArrrrrrrlrrrrrlr_ok : check table bArrrrrrrlrrrrrlr tArrrrrrrlrrrrrlr = true := by
  rw [tArrrrrrrlrrrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrlrl_ok,tArrrrrrrlrrrrrlrr_ok⟩

def tArrrrrrrlrrrrrl : Tree := .split 3 1815 tArrrrrrrlrrrrrll tArrrrrrrlrrrrrlr

theorem tArrrrrrrlrrrrrl_ok : check table bArrrrrrrlrrrrrl tArrrrrrrlrrrrrl = true := by
  rw [tArrrrrrrlrrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrll_ok,tArrrrrrrlrrrrrlr_ok⟩

def bArrrrrrrlrrrrrr : Box := goRight bArrrrrrrlrrrrr 5 3399

def bArrrrrrrlrrrrrrl : Box := goLeft bArrrrrrrlrrrrrr 4 3399

def bArrrrrrrlrrrrrrll : Box := goLeft bArrrrrrrlrrrrrrl 3 1815

def tArrrrrrrlrrrrrrll : Tree := .assign 0 2 [350754,350754,350754,350754] [0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrrll_ok : check table bArrrrrrrlrrrrrrll tArrrrrrrlrrrrrrll = true := by decide

def bArrrrrrrlrrrrrrlr : Box := goRight bArrrrrrrlrrrrrrl 3 1815

def tArrrrrrrlrrrrrrlr : Tree := .split 2 1815 (.assign 0 2 [350754,350754,350754,234719] [0,0,0,-116035]) (.split 1 1815 (.split 10 3795 (.assign 5 7 [167752,167752,167752,167752,167752,167752,91077,91077,91077] [0,0,0,0,0,0,-76675,-76675,-76675]) (.split 9 3795 (.assign 5 7 [167752,167752,167752,167752,167752,153500,91077,91077,91077] [0,0,0,0,0,-14252,-76675,-76675,-76675]) (.split 8 3795 (.assign 5 7 [156000,156000,156000,156000,153500,153500,91077,91077,91077] [0,0,0,0,-2500,-2500,-64923,-64923,-64923]) (.split 7 3795 (.assign 4 5 [128306,167752,167752,167752,153500,153500,153500] [-39446,0,0,0,-14252,-14252,-14252]) (.assign 5 7 [126309,126309,151000,151000,151000,151000,115768,115768,115768] [-24691,-24691,0,0,0,0,-35232,-35232,-35232]))))) (.split 0 1815 (.split 10 3795 (.assign 5 7 [167752,167752,167752,167752,167752,167752,91077,91077,91077] [0,0,0,0,0,0,-76675,-76675,-76675]) (.split 9 3795 (.assign 5 7 [167752,167752,167752,167752,167752,153500,91077,91077,91077] [0,0,0,0,0,-14252,-76675,-76675,-76675]) (.split 8 3795 (.assign 5 7 [156000,156000,156000,156000,153500,153500,91077,91077,91077] [0,0,0,0,-2500,-2500,-64923,-64923,-64923]) (.split 7 3795 (.assign 4 5 [128306,167752,167752,167752,153500,153500,153500] [-39446,0,0,0,-14252,-14252,-14252]) (.assign 5 7 [126309,126309,151000,151000,151000,151000,115768,115768,115768] [-24691,-24691,0,0,0,0,-35232,-35232,-35232]))))) (.assign 0 3 [244196,244196,244196,244196,156482] [0,0,0,0,-87714])))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrrlr_ok : check table bArrrrrrrlrrrrrrlr tArrrrrrrlrrrrrrlr = true := by decide

def tArrrrrrrlrrrrrrl : Tree := .split 3 1815 tArrrrrrrlrrrrrrll tArrrrrrrlrrrrrrlr

theorem tArrrrrrrlrrrrrrl_ok : check table bArrrrrrrlrrrrrrl tArrrrrrrlrrrrrrl = true := by
  rw [tArrrrrrrlrrrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrrll_ok,tArrrrrrrlrrrrrrlr_ok⟩

def bArrrrrrrlrrrrrrr : Box := goRight bArrrrrrrlrrrrrr 4 3399

def tArrrrrrrlrrrrrrr : Tree := .assign 4 8 [151000,151000,151000,151000,151000,151000,151000,91077,91077,91077] [0,0,0,0,0,0,0,-59923,-59923,-59923]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrlrrrrrrr_ok : check table bArrrrrrrlrrrrrrr tArrrrrrrlrrrrrrr = true := by decide

def tArrrrrrrlrrrrrr : Tree := .split 4 3399 tArrrrrrrlrrrrrrl tArrrrrrrlrrrrrrr

theorem tArrrrrrrlrrrrrr_ok : check table bArrrrrrrlrrrrrr tArrrrrrrlrrrrrr = true := by
  rw [tArrrrrrrlrrrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrrl_ok,tArrrrrrrlrrrrrrr_ok⟩

def tArrrrrrrlrrrrr : Tree := .split 5 3399 tArrrrrrrlrrrrrl tArrrrrrrlrrrrrr

theorem tArrrrrrrlrrrrr_ok : check table bArrrrrrrlrrrrr tArrrrrrrlrrrrr = true := by
  rw [tArrrrrrrlrrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrrl_ok,tArrrrrrrlrrrrrr_ok⟩

def tArrrrrrrlrrrr : Tree := .split 6 3399 tArrrrrrrlrrrrl tArrrrrrrlrrrrr

theorem tArrrrrrrlrrrr_ok : check table bArrrrrrrlrrrr tArrrrrrrlrrrr = true := by
  rw [tArrrrrrrlrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrrl_ok,tArrrrrrrlrrrrr_ok⟩

def tArrrrrrrlrrr : Tree := .split 7 3399 tArrrrrrrlrrrl tArrrrrrrlrrrr

theorem tArrrrrrrlrrr_ok : check table bArrrrrrrlrrr tArrrrrrrlrrr = true := by
  rw [tArrrrrrrlrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrrl_ok,tArrrrrrrlrrrr_ok⟩

def tArrrrrrrlrr : Tree := .split 8 3399 tArrrrrrrlrrl tArrrrrrrlrrr

theorem tArrrrrrrlrr_ok : check table bArrrrrrrlrr tArrrrrrrlrr = true := by
  rw [tArrrrrrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrrl_ok,tArrrrrrrlrrr_ok⟩

def tArrrrrrrlr : Tree := .split 9 3399 tArrrrrrrlrl tArrrrrrrlrr

theorem tArrrrrrrlr_ok : check table bArrrrrrrlr tArrrrrrrlr = true := by
  rw [tArrrrrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrlrl_ok,tArrrrrrrlrr_ok⟩

def tArrrrrrrl : Tree := .split 10 3399 tArrrrrrrll tArrrrrrrlr

theorem tArrrrrrrl_ok : check table bArrrrrrrl tArrrrrrrl = true := by
  rw [tArrrrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrll_ok,tArrrrrrrlr_ok⟩

def bArrrrrrrr : Box := goRight bArrrrrrr 3 2607

def bArrrrrrrrl : Box := goLeft bArrrrrrrr 2 2607

def bArrrrrrrrll : Box := goLeft bArrrrrrrrl 10 3399

def tArrrrrrrrll : Tree := .assign 3 6 [187296,187296,187296,187296,187296,187296,187296,187296] [0,0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrll_ok : check table bArrrrrrrrll tArrrrrrrrll = true := by decide

def bArrrrrrrrlr : Box := goRight bArrrrrrrrl 10 3399

def bArrrrrrrrlrl : Box := goLeft bArrrrrrrrlr 9 3399

def tArrrrrrrrlrl : Tree := .assign 3 6 [187296,187296,187296,187296,187296,187296,187296,114054] [0,0,0,0,0,0,0,-73242]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrl_ok : check table bArrrrrrrrlrl tArrrrrrrrlrl = true := by decide

def bArrrrrrrrlrr : Box := goRight bArrrrrrrrlr 9 3399

def bArrrrrrrrlrrl : Box := goLeft bArrrrrrrrlrr 8 3399

def tArrrrrrrrlrrl : Tree := .assign 3 6 [187296,187296,187296,187296,187296,187296,114054,114054] [0,0,0,0,0,0,-73242,-73242]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrl_ok : check table bArrrrrrrrlrrl tArrrrrrrrlrrl = true := by decide

def bArrrrrrrrlrrr : Box := goRight bArrrrrrrrlrr 8 3399

def bArrrrrrrrlrrrl : Box := goLeft bArrrrrrrrlrrr 7 3399

def tArrrrrrrrlrrrl : Tree := .assign 3 6 [187296,187296,187296,187296,187296,114054,114054,114054] [0,0,0,0,0,-73242,-73242,-73242]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrl_ok : check table bArrrrrrrrlrrrl tArrrrrrrrlrrrl = true := by decide

def bArrrrrrrrlrrrr : Box := goRight bArrrrrrrrlrrr 7 3399

def bArrrrrrrrlrrrrl : Box := goLeft bArrrrrrrrlrrrr 6 3399

def bArrrrrrrrlrrrrll : Box := goLeft bArrrrrrrrlrrrrl 2 1815

def tArrrrrrrrlrrrrll : Tree := .assign 0 1 [350754,350754,350754] [0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrll_ok : check table bArrrrrrrrlrrrrll tArrrrrrrrlrrrrll = true := by decide

def bArrrrrrrrlrrrrlr : Box := goRight bArrrrrrrrlrrrrl 2 1815

def bArrrrrrrrlrrrrlrl : Box := goLeft bArrrrrrrrlrrrrlr 1 1815

def bArrrrrrrrlrrrrlrll : Box := goLeft bArrrrrrrrlrrrrlrl 10 3795

def tArrrrrrrrlrrrrlrll : Tree := .assign 2 7 [58693,187296,187296,187296,187296,162821,162821,162821,162821] [-128603,0,0,0,0,-24475,-24475,-24475,-24475]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrlrll_ok : check table bArrrrrrrrlrrrrlrll tArrrrrrrrlrrrrlrll = true := by decide

def bArrrrrrrrlrrrrlrlr : Box := goRight bArrrrrrrrlrrrrlrl 10 3795

def bArrrrrrrrlrrrrlrlrl : Box := goLeft bArrrrrrrrlrrrrlrlr 9 3795

def tArrrrrrrrlrrrrlrlrl : Tree := .assign 2 6 [58693,187296,187296,187296,187296,162821,162821,162821] [-128603,0,0,0,0,-24475,-24475,-24475]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrlrlrl_ok : check table bArrrrrrrrlrrrrlrlrl tArrrrrrrrlrrrrlrlrl = true := by decide

def bArrrrrrrrlrrrrlrlrr : Box := goRight bArrrrrrrrlrrrrlrlr 9 3795

def tArrrrrrrrlrrrrlrlrr : Tree := .split 8 3795 (.assign 3 6 [162821,162821,162821,162821,162821,162821,114054,114054] [0,0,0,0,0,0,-48767,-48767]) (.split 7 3795 (.assign 3 6 [162821,162821,162821,162821,162821,114054,114054,114054] [0,0,0,0,0,-48767,-48767,-48767]) (.split 1 1419 (.split 6 3003 (.assign 2 3 [226740,219367,219367,219367,219367] [0,-7373,-7373,-7373,-7373]) (.split 5 3003 (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.assign 2 3 [203493,211994,211994,211994,186817] [0,0,0,0,-16676])) (.assign 3 6 [114054,114054,142254,142254,142254,142254,142254,142254] [-28200,-28200,0,0,0,0,0,0]))) (.split 0 1419 (.split 6 3003 (.assign 1 4 [195656,226740,219367,219367,219367,219367] [-31084,0,-7373,-7373,-7373,-7373]) (.split 5 3003 (.assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]) (.assign 3 6 [114054,114054,142254,142254,142254,142254,142254,142254] [-28200,-28200,0,0,0,0,0,0]))) (.split 6 3003 (.assign 0 5 [195656,195656,226740,219367,219367,219367,219367] [-31084,-31084,0,-7373,-7373,-7373,-7373]) (.split 5 3003 (.assign 0 5 [195656,195656,226740,219367,219367,219367,71976] [-31084,-31084,0,-7373,-7373,-7373,-154764]) (.assign 3 6 [114054,114054,142254,142254,142254,142254,142254,142254] [-28200,-28200,0,0,0,0,0,0]))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrlrlrr_ok : check table bArrrrrrrrlrrrrlrlrr tArrrrrrrrlrrrrlrlrr = true := by decide

def tArrrrrrrrlrrrrlrlr : Tree := .split 9 3795 tArrrrrrrrlrrrrlrlrl tArrrrrrrrlrrrrlrlrr

theorem tArrrrrrrrlrrrrlrlr_ok : check table bArrrrrrrrlrrrrlrlr tArrrrrrrrlrrrrlrlr = true := by
  rw [tArrrrrrrrlrrrrlrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrlrlrl_ok,tArrrrrrrrlrrrrlrlrr_ok⟩

def tArrrrrrrrlrrrrlrl : Tree := .split 10 3795 tArrrrrrrrlrrrrlrll tArrrrrrrrlrrrrlrlr

theorem tArrrrrrrrlrrrrlrl_ok : check table bArrrrrrrrlrrrrlrl tArrrrrrrrlrrrrlrl = true := by
  rw [tArrrrrrrrlrrrrlrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrlrll_ok,tArrrrrrrrlrrrrlrlr_ok⟩

def bArrrrrrrrlrrrrlrr : Box := goRight bArrrrrrrrlrrrrlr 1 1815

def tArrrrrrrrlrrrrlrr : Tree := .assign 1 4 [156482,156482,187296,187296,187296,187296] [-30814,-30814,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrlrr_ok : check table bArrrrrrrrlrrrrlrr tArrrrrrrrlrrrrlrr = true := by decide

def tArrrrrrrrlrrrrlr : Tree := .split 1 1815 tArrrrrrrrlrrrrlrl tArrrrrrrrlrrrrlrr

theorem tArrrrrrrrlrrrrlr_ok : check table bArrrrrrrrlrrrrlr tArrrrrrrrlrrrrlr = true := by
  rw [tArrrrrrrrlrrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrlrl_ok,tArrrrrrrrlrrrrlrr_ok⟩

def tArrrrrrrrlrrrrl : Tree := .split 2 1815 tArrrrrrrrlrrrrll tArrrrrrrrlrrrrlr

theorem tArrrrrrrrlrrrrl_ok : check table bArrrrrrrrlrrrrl tArrrrrrrrlrrrrl = true := by
  rw [tArrrrrrrrlrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrll_ok,tArrrrrrrrlrrrrlr_ok⟩

def bArrrrrrrrlrrrrr : Box := goRight bArrrrrrrrlrrrr 6 3399

def bArrrrrrrrlrrrrrl : Box := goLeft bArrrrrrrrlrrrrr 5 3399

def bArrrrrrrrlrrrrrll : Box := goLeft bArrrrrrrrlrrrrrl 2 1815

def tArrrrrrrrlrrrrrll : Tree := .assign 0 1 [350754,350754,350754] [0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrll_ok : check table bArrrrrrrrlrrrrrll tArrrrrrrrlrrrrrll = true := by decide

def bArrrrrrrrlrrrrrlr : Box := goRight bArrrrrrrrlrrrrrl 2 1815

def bArrrrrrrrlrrrrrlrl : Box := goLeft bArrrrrrrrlrrrrrlr 1 1815

def bArrrrrrrrlrrrrrlrll : Box := goLeft bArrrrrrrrlrrrrrlrl 10 3795

def tArrrrrrrrlrrrrrlrll : Tree := .assign 2 7 [34218,162821,162821,162821,167752,167752,167752,167752,167752] [-133534,-4931,-4931,-4931,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrll_ok : check table bArrrrrrrrlrrrrrlrll tArrrrrrrrlrrrrrlrll = true := by decide

def bArrrrrrrrlrrrrrlrlr : Box := goRight bArrrrrrrrlrrrrrlrl 10 3795

def bArrrrrrrrlrrrrrlrlrl : Box := goLeft bArrrrrrrrlrrrrrlrlr 9 3795

def tArrrrrrrrlrrrrrlrlrl : Tree := .assign 2 6 [34218,162821,162821,162821,162821,162821,162821,162821] [-128603,0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrlrl_ok : check table bArrrrrrrrlrrrrrlrlrl tArrrrrrrrlrrrrrlrlrl = true := by decide

def bArrrrrrrrlrrrrrlrlrr : Box := goRight bArrrrrrrrlrrrrrlrlr 9 3795

def bArrrrrrrrlrrrrrlrlrrl : Box := goLeft bArrrrrrrrlrrrrrlrlrr 8 3795

def tArrrrrrrrlrrrrrlrlrrl : Tree := .assign 3 6 [162821,162821,162821,167752,167752,167752,118985,118985] [-4931,-4931,-4931,0,0,0,-48767,-48767]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrlrrl_ok : check table bArrrrrrrrlrrrrrlrlrrl tArrrrrrrrlrrrrrlrlrrl = true := by decide

def bArrrrrrrrlrrrrrlrlrrr : Box := goRight bArrrrrrrrlrrrrrlrlrr 8 3795

def bArrrrrrrrlrrrrrlrlrrrl : Box := goLeft bArrrrrrrrlrrrrrlrlrrr 7 3795

def tArrrrrrrrlrrrrrlrlrrrl : Tree := .assign 3 6 [128306,128306,128306,167752,167752,118985,118985,118985] [-4931,-4931,-4931,0,0,-14252,-14252,-14252]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrlrrrl_ok : check table bArrrrrrrrlrrrrrlrlrrrl tArrrrrrrrlrrrrrlrlrrrl = true := by decide

def bArrrrrrrrlrrrrrlrlrrrr : Box := goRight bArrrrrrrrlrrrrrlrlrrr 7 3795

def bArrrrrrrrlrrrrrlrlrrrrl : Box := goLeft bArrrrrrrrlrrrrrlrlrrrr 6 3795

def bArrrrrrrrlrrrrrlrlrrrrll : Box := goLeft bArrrrrrrrlrrrrrlrlrrrrl 1 1419

def tArrrrrrrrlrrrrrlrlrrrrll : Tree := .split 5 3003 (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 10 3993 (.assign 2 7 [117843,162821,162821,162821,183306,162736,162736,162736,162736] [-65463,-20485,-20485,-20485,0,-20570,-20570,-20570,-20570]) (.split 9 3993 (.assign 2 6 [117843,162821,162821,162821,162821,142251,142251,142251] [-44978,0,0,0,0,-20570,-20570,-20570]) (.split 8 3993 (.assign 3 6 [145554,145554,145554,166039,162736,162736,134539,134539] [-20485,-20485,-20485,0,-3303,-3303,-31500,-31500]) (.split 7 3993 (.assign 3 6 [123290,123290,123290,162736,162736,134539,134539,134539] [-20485,-20485,-20485,0,0,-9236,-9236,-9236]) (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.assign 0 4 [161966,161966,234048,223021,223021,223021] [-72082,-72082,0,-11027,-11027,-11027])))))))) (.assign 3 6 [116554,116554,144754,156000,153500,153500,153500,153500] [-39446,-39446,-11246,0,-2500,-2500,-2500,-2500])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrlrrrrll_ok : check table bArrrrrrrrlrrrrrlrlrrrrll tArrrrrrrrlrrrrrlrlrrrrll = true := by decide

def bArrrrrrrrlrrrrrlrlrrrrlr : Box := goRight bArrrrrrrrlrrrrrlrlrrrrl 1 1419

def tArrrrrrrrlrrrrrlrlrrrrlr : Tree := .split 0 1419 (.split 5 3003 (.assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]) (.assign 3 6 [116554,116554,144754,156000,153500,153500,153500,153500] [-39446,-39446,-11246,0,-2500,-2500,-2500,-2500])) (.split 5 3003 (.assign 0 4 [195656,195656,226740,219367,219367,219367] [-31084,-31084,0,-7373,-7373,-7373]) (.assign 3 6 [116554,116554,144754,156000,153500,153500,153500,153500] [-39446,-39446,-11246,0,-2500,-2500,-2500,-2500]))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrlrrrrlr_ok : check table bArrrrrrrrlrrrrrlrlrrrrlr tArrrrrrrrlrrrrrlrlrrrrlr = true := by decide

def tArrrrrrrrlrrrrrlrlrrrrl : Tree := .split 1 1419 tArrrrrrrrlrrrrrlrlrrrrll tArrrrrrrrlrrrrrlrlrrrrlr

theorem tArrrrrrrrlrrrrrlrlrrrrl_ok : check table bArrrrrrrrlrrrrrlrlrrrrl tArrrrrrrrlrrrrrlrlrrrrl = true := by
  rw [tArrrrrrrrlrrrrrlrlrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrlrlrrrrll_ok,tArrrrrrrrlrrrrrlrlrrrrlr_ok⟩

def bArrrrrrrrlrrrrrlrlrrrrr : Box := goRight bArrrrrrrrlrrrrrlrlrrrr 6 3795

def tArrrrrrrrlrrrrrlrlrrrrr : Tree := .split 1 1419 (.split 5 3003 (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 10 3993 (.assign 2 7 [97273,142251,142251,142251,159433,159433,159433,159433,159433] [-62160,-17182,-17182,-17182,0,0,0,0,0]) (.split 9 3993 (.assign 2 6 [97273,142251,142251,142251,142251,142251,142251,142251] [-44978,0,0,0,0,0,0,0]) (.split 8 3993 (.assign 3 6 [142251,142251,142251,159433,159433,159433,131236,131236] [-17182,-17182,-17182,0,0,0,-28197,-28197]) (.assign 6 6 [144372,144372,151000,151000,151000,122396,122396,122396] [-6628,-6628,0,0,0,-28604,-28604,-28604]))))) (.assign 3 6 [114054,114054,142254,151000,151000,151000,151000,151000] [-36946,-36946,-8746,0,0,0,0,0])) (.split 0 1419 (.split 5 3003 (.assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]) (.assign 3 6 [114054,114054,142254,151000,151000,151000,151000,151000] [-36946,-36946,-8746,0,0,0,0,0])) (.split 5 3003 (.assign 0 4 [195656,195656,226740,219367,219367,219367] [-31084,-31084,0,-7373,-7373,-7373]) (.assign 3 6 [114054,114054,142254,151000,151000,151000,151000,151000] [-36946,-36946,-8746,0,0,0,0,0])))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrlrrrrr_ok : check table bArrrrrrrrlrrrrrlrlrrrrr tArrrrrrrrlrrrrrlrlrrrrr = true := by decide

def tArrrrrrrrlrrrrrlrlrrrr : Tree := .split 6 3795 tArrrrrrrrlrrrrrlrlrrrrl tArrrrrrrrlrrrrrlrlrrrrr

theorem tArrrrrrrrlrrrrrlrlrrrr_ok : check table bArrrrrrrrlrrrrrlrlrrrr tArrrrrrrrlrrrrrlrlrrrr = true := by
  rw [tArrrrrrrrlrrrrrlrlrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrlrlrrrrl_ok,tArrrrrrrrlrrrrrlrlrrrrr_ok⟩

def tArrrrrrrrlrrrrrlrlrrr : Tree := .split 7 3795 tArrrrrrrrlrrrrrlrlrrrl tArrrrrrrrlrrrrrlrlrrrr

theorem tArrrrrrrrlrrrrrlrlrrr_ok : check table bArrrrrrrrlrrrrrlrlrrr tArrrrrrrrlrrrrrlrlrrr = true := by
  rw [tArrrrrrrrlrrrrrlrlrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrlrlrrrl_ok,tArrrrrrrrlrrrrrlrlrrrr_ok⟩

def tArrrrrrrrlrrrrrlrlrr : Tree := .split 8 3795 tArrrrrrrrlrrrrrlrlrrl tArrrrrrrrlrrrrrlrlrrr

theorem tArrrrrrrrlrrrrrlrlrr_ok : check table bArrrrrrrrlrrrrrlrlrr tArrrrrrrrlrrrrrlrlrr = true := by
  rw [tArrrrrrrrlrrrrrlrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrlrlrrl_ok,tArrrrrrrrlrrrrrlrlrrr_ok⟩

def tArrrrrrrrlrrrrrlrlr : Tree := .split 9 3795 tArrrrrrrrlrrrrrlrlrl tArrrrrrrrlrrrrrlrlrr

theorem tArrrrrrrrlrrrrrlrlr_ok : check table bArrrrrrrrlrrrrrlrlr tArrrrrrrrlrrrrrlrlr = true := by
  rw [tArrrrrrrrlrrrrrlrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrlrlrl_ok,tArrrrrrrrlrrrrrlrlrr_ok⟩

def tArrrrrrrrlrrrrrlrl : Tree := .split 10 3795 tArrrrrrrrlrrrrrlrll tArrrrrrrrlrrrrrlrlr

theorem tArrrrrrrrlrrrrrlrl_ok : check table bArrrrrrrrlrrrrrlrl tArrrrrrrrlrrrrrlrl = true := by
  rw [tArrrrrrrrlrrrrrlrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrlrll_ok,tArrrrrrrrlrrrrrlrlr_ok⟩

def bArrrrrrrrlrrrrrlrr : Box := goRight bArrrrrrrrlrrrrrlr 1 1815

def bArrrrrrrrlrrrrrlrrl : Box := goLeft bArrrrrrrrlrrrrrlrr 0 1815

def tArrrrrrrrlrrrrrlrrl : Tree := .split 10 3795 (.assign 1 8 [34218,34218,162821,162821,162821,162821,162821,162821,162821,162821] [-128603,-128603,0,0,0,0,0,0,0,0]) (.split 9 3795 (.assign 2 6 [34218,162821,162821,162821,162821,162821,162821,162821] [-128603,0,0,0,0,0,0,0]) (.split 8 3795 (.assign 3 6 [162821,162821,162821,167752,167752,167752,118985,118985] [-4931,-4931,-4931,0,0,0,-48767,-48767]) (.split 7 3795 (.assign 3 6 [128306,128306,128306,167752,167752,118985,118985,118985] [-4931,-4931,-4931,0,0,-14252,-14252,-14252]) (.split 6 3795 (.split 0 1419 (.split 5 3003 (.assign 1 3 [226740,226740,219367,219367,219367] [0,0,-7373,-7373,-7373]) (.assign 3 6 [116554,116554,144754,156000,153500,153500,153500,153500] [-39446,-39446,-11246,0,-2500,-2500,-2500,-2500])) (.split 5 3003 (.assign 0 4 [195656,226740,226740,219367,219367,219367] [-31084,0,0,-7373,-7373,-7373]) (.assign 3 6 [116554,116554,144754,156000,153500,153500,153500,153500] [-39446,-39446,-11246,0,-2500,-2500,-2500,-2500]))) (.split 0 1419 (.split 5 3003 (.assign 1 3 [226740,226740,219367,219367,219367] [0,0,-7373,-7373,-7373]) (.assign 3 6 [114054,114054,142254,151000,151000,151000,151000,151000] [-36946,-36946,-8746,0,0,0,0,0])) (.split 5 3003 (.assign 0 4 [195656,226740,226740,219367,219367,219367] [-31084,0,0,-7373,-7373,-7373]) (.assign 3 6 [114054,114054,142254,151000,151000,151000,151000,151000] [-36946,-36946,-8746,0,0,0,0,0])))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrrl_ok : check table bArrrrrrrrlrrrrrlrrl tArrrrrrrrlrrrrrlrrl = true := by decide

def bArrrrrrrrlrrrrrlrrr : Box := goRight bArrrrrrrrlrrrrrlrr 0 1815

def tArrrrrrrrlrrrrrlrrr : Tree := .split 10 3795 (.assign 0 9 [58693,58693,58693,187296,187296,187296,162821,162821,162821,162821,162821] [-128603,-128603,-128603,0,0,0,-24475,-24475,-24475,-24475,-24475]) (.split 9 3795 (.assign 2 6 [34218,162821,162821,162821,162821,162821,162821,162821] [-128603,0,0,0,0,0,0,0]) (.split 8 3795 (.assign 3 6 [162821,162821,162821,167752,167752,167752,118985,118985] [-4931,-4931,-4931,0,0,0,-48767,-48767]) (.split 7 3795 (.assign 3 6 [128306,128306,128306,167752,167752,118985,118985,118985] [-4931,-4931,-4931,0,0,-14252,-14252,-14252]) (.split 6 3795 (.split 5 3003 (.assign 0 5 [226740,226740,226740,219367,219367,219367,34218] [0,0,0,-7373,-7373,-7373,-192522]) (.assign 3 6 [116554,116554,144754,156000,153500,153500,153500,153500] [-39446,-39446,-11246,0,-2500,-2500,-2500,-2500])) (.split 5 3003 (.assign 0 4 [226740,226740,226740,219367,219367,219367] [0,0,0,-7373,-7373,-7373]) (.assign 3 6 [114054,114054,142254,151000,151000,151000,151000,151000] [-36946,-36946,-8746,0,0,0,0,0]))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrlrrr_ok : check table bArrrrrrrrlrrrrrlrrr tArrrrrrrrlrrrrrlrrr = true := by decide

def tArrrrrrrrlrrrrrlrr : Tree := .split 0 1815 tArrrrrrrrlrrrrrlrrl tArrrrrrrrlrrrrrlrrr

theorem tArrrrrrrrlrrrrrlrr_ok : check table bArrrrrrrrlrrrrrlrr tArrrrrrrrlrrrrrlrr = true := by
  rw [tArrrrrrrrlrrrrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrlrrl_ok,tArrrrrrrrlrrrrrlrrr_ok⟩

def tArrrrrrrrlrrrrrlr : Tree := .split 1 1815 tArrrrrrrrlrrrrrlrl tArrrrrrrrlrrrrrlrr

theorem tArrrrrrrrlrrrrrlr_ok : check table bArrrrrrrrlrrrrrlr tArrrrrrrrlrrrrrlr = true := by
  rw [tArrrrrrrrlrrrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrlrl_ok,tArrrrrrrrlrrrrrlrr_ok⟩

def tArrrrrrrrlrrrrrl : Tree := .split 2 1815 tArrrrrrrrlrrrrrll tArrrrrrrrlrrrrrlr

theorem tArrrrrrrrlrrrrrl_ok : check table bArrrrrrrrlrrrrrl tArrrrrrrrlrrrrrl = true := by
  rw [tArrrrrrrrlrrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrll_ok,tArrrrrrrrlrrrrrlr_ok⟩

def bArrrrrrrrlrrrrrr : Box := goRight bArrrrrrrrlrrrrr 5 3399

def tArrrrrrrrlrrrrrr : Tree := .assign 3 6 [114054,114054,151000,151000,151000,151000,151000,151000] [-36946,-36946,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrlrrrrrr_ok : check table bArrrrrrrrlrrrrrr tArrrrrrrrlrrrrrr = true := by decide

def tArrrrrrrrlrrrrr : Tree := .split 5 3399 tArrrrrrrrlrrrrrl tArrrrrrrrlrrrrrr

theorem tArrrrrrrrlrrrrr_ok : check table bArrrrrrrrlrrrrr tArrrrrrrrlrrrrr = true := by
  rw [tArrrrrrrrlrrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrrl_ok,tArrrrrrrrlrrrrrr_ok⟩

def tArrrrrrrrlrrrr : Tree := .split 6 3399 tArrrrrrrrlrrrrl tArrrrrrrrlrrrrr

theorem tArrrrrrrrlrrrr_ok : check table bArrrrrrrrlrrrr tArrrrrrrrlrrrr = true := by
  rw [tArrrrrrrrlrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrrl_ok,tArrrrrrrrlrrrrr_ok⟩

def tArrrrrrrrlrrr : Tree := .split 7 3399 tArrrrrrrrlrrrl tArrrrrrrrlrrrr

theorem tArrrrrrrrlrrr_ok : check table bArrrrrrrrlrrr tArrrrrrrrlrrr = true := by
  rw [tArrrrrrrrlrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrrl_ok,tArrrrrrrrlrrrr_ok⟩

def tArrrrrrrrlrr : Tree := .split 8 3399 tArrrrrrrrlrrl tArrrrrrrrlrrr

theorem tArrrrrrrrlrr_ok : check table bArrrrrrrrlrr tArrrrrrrrlrr = true := by
  rw [tArrrrrrrrlrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrrl_ok,tArrrrrrrrlrrr_ok⟩

def tArrrrrrrrlr : Tree := .split 9 3399 tArrrrrrrrlrl tArrrrrrrrlrr

theorem tArrrrrrrrlr_ok : check table bArrrrrrrrlr tArrrrrrrrlr = true := by
  rw [tArrrrrrrrlr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrlrl_ok,tArrrrrrrrlrr_ok⟩

def tArrrrrrrrl : Tree := .split 10 3399 tArrrrrrrrll tArrrrrrrrlr

theorem tArrrrrrrrl_ok : check table bArrrrrrrrl tArrrrrrrrl = true := by
  rw [tArrrrrrrrl,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrll_ok,tArrrrrrrrlr_ok⟩

def bArrrrrrrrr : Box := goRight bArrrrrrrr 2 2607

def tArrrrrrrrr : Tree := .assign 2 7 [114054,114054,114054,114054,114054,114054,114054,114054,114054] [0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem tArrrrrrrrr_ok : check table bArrrrrrrrr tArrrrrrrrr = true := by decide

def tArrrrrrrr : Tree := .split 2 2607 tArrrrrrrrl tArrrrrrrrr

theorem tArrrrrrrr_ok : check table bArrrrrrrr tArrrrrrrr = true := by
  rw [tArrrrrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrrl_ok,tArrrrrrrrr_ok⟩

def tArrrrrrr : Tree := .split 3 2607 tArrrrrrrl tArrrrrrrr

theorem tArrrrrrr_ok : check table bArrrrrrr tArrrrrrr = true := by
  rw [tArrrrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrrl_ok,tArrrrrrrr_ok⟩

def tArrrrrr : Tree := .split 4 2607 tArrrrrrl tArrrrrrr

theorem tArrrrrr_ok : check table bArrrrrr tArrrrrr = true := by
  rw [tArrrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrrl_ok,tArrrrrrr_ok⟩

def tArrrrr : Tree := .split 5 2607 tArrrrrl tArrrrrr

theorem tArrrrr_ok : check table bArrrrr tArrrrr = true := by
  rw [tArrrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrrl_ok,tArrrrrr_ok⟩

def tArrrr : Tree := .split 6 2607 tArrrrl tArrrrr

theorem tArrrr_ok : check table bArrrr tArrrr = true := by
  rw [tArrrr,check,Bool.and_eq_true]
  exact ⟨tArrrrl_ok,tArrrrr_ok⟩

def tArrr : Tree := .split 7 2607 tArrrl tArrrr

theorem tArrr_ok : check table bArrr tArrr = true := by
  rw [tArrr,check,Bool.and_eq_true]
  exact ⟨tArrrl_ok,tArrrr_ok⟩

def tArr : Tree := .split 8 2607 tArrl tArrr

theorem tArr_ok : check table bArr tArr = true := by
  rw [tArr,check,Bool.and_eq_true]
  exact ⟨tArrl_ok,tArrr_ok⟩

def tAr : Tree := .split 9 2607 tArl tArr

theorem tAr_ok : check table bAr tAr = true := by
  rw [tAr,check,Bool.and_eq_true]
  exact ⟨tArl_ok,tArr_ok⟩

def tA : Tree := .split 10 2607 tAl tAr

theorem tA_ok : check table bA tA = true := by
  rw [tA,check,Bool.and_eq_true]
  exact ⟨tAl_ok,tAr_ok⟩

def case3 : Tree := tA

theorem case3_verified : check table initialBox case3 = true := tA_ok

theorem no_sorted_case3 (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1≤r i) (hm : Monotone r) (hb : initialBox.Holds r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) : False :=
  certificate_sound table case3 table_verified r θ hr hm hθ hD initialBox hb case3_verified


end
end A023393M3


namespace A023393M3
noncomputable section
open A023393AngleTick

theorem lower_than_eleven : ∀ i : Fin 14,
    ¬ i ∈ ({11,12,13} : Finset (Fin 14)) → i.val < 11 := by decide

theorem high_if_terminal : ∀ i : Fin 14,
    i ∈ ({11,12,13} : Finset (Fin 14)) ↔ 11 ≤ i.val := by decide

theorem no_case_exactly_three
    (case3_verified : ∀ r θ : Fin 14 → ℝ,
      (∀ i, 1≤r i) → Monotone r → initialBox.Holds r →
      (∀ i, 0≤θ i ∧ θ i≤Real.pi) →
      (∀ i j, i≠j →
        4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
        4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) → False)
    (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 3) : False := by
  classical
  let R : ℝ := 5013/1000
  let Q : ℝ := 4216/1000
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration r 14 (Fintype.card_fin _)
  let rr (i : Fin 14) := r (e i)
  let tt (i : Fin 14) := θ (e i)
  let S := Finset.univ.filter (fun i => rr i = R)
  let S₀ := Finset.univ.filter (fun i => r i = R)
  let E : Finset (Fin 14) := {11,12,13}
  have hE : E.card = 3 := by decide
  have hmap : S.map e.toEmbedding = S₀ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hix⟩ := Finset.mem_map.mp hx
      have hEq : rr i = R := (Finset.mem_filter.mp hi).2
      change e i = x at hix
      rw [← hix]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq⟩
    · intro hx
      have hEq : r x = R := (Finset.mem_filter.mp hx).2
      refine Finset.mem_map.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change r (e (e.symm x)) = R
      simpa only [Equiv.apply_symm_apply] using hEq
  have hS : S.card = 3 := by
    rw [← Finset.card_map (f:=e.toEmbedding),hmap]
    exact hc
  have hSub : S ⊆ E := by
    intro i hi
    by_contra hh
    have hiL : i.val < 11 := lower_than_eleven i hh
    have hir : rr i = R := (Finset.mem_filter.mp hi).2
    have hu : insert i E ⊆ S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with hc | hE'
      · simpa only [hc] using hi
      · have hjL : 11 ≤ j.val := (high_if_terminal j).1 hE'
        have hjr : rr j = R := by
          refine le_antisymm (hr (e j)).2.1 ?_
          have hij : i ≤ j := le_of_lt (Fin.mk_lt_mk.mpr (hiL.trans_le hjL))
          exact hir.symm.trans_le (he hij)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjr⟩
    have h := Finset.card_le_card hu
    rw [Finset.card_insert_of_notMem hh,hE,hS] at h
    omega
  have hSE : S = E := Finset.eq_of_subset_of_card_le hSub (by rw [hE,hS])
  have hb : initialBox.Holds rr := by
    intro i
    by_cases h : i.val < 11
    · have hN : ¬ i ∈ E := fun hl => (not_le_of_gt h) ((high_if_terminal i).1 hl)
      have hnr : rr i ≠ R := fun heq =>
        hN (hSE ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩ : i ∈ S))
      have hv := ((hr (e i)).2.2).resolve_right hnr
      simp only [initialBox,if_pos h]
      exact ⟨by norm_num [rad]; exact (hr (e i)).1, hv.le⟩
    · have hiE : i ∈ E := (high_if_terminal i).2 (le_of_not_gt h)
      have hiS : i ∈ S := hSE.symm ▸ hiE
      have hEq : rr i = R := (Finset.mem_filter.mp hiS).2
      simp only [initialBox,if_neg h,hEq]
      exact ⟨le_rfl,le_rfl⟩
  exact case3_verified rr tt (fun i => (hr (e i)).1) he hb (fun i => hθ (e i))
    (fun i j hn => hD _ _ (fun hi => hn (e.injective hi)))


end
end A023393M3


namespace A023393M3

/-- The complete three-axis boundary stratum is empty, with no ordering assumption. -/
theorem no_case_exactly_three_unconditional (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ A023393AngleTick.D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ A023393AngleTick.D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 3) : False :=
  no_case_exactly_three no_sorted_case3 r θ hr hθ hD hc

/-- The exact H1 predicate remains open only in the 4–7 saturated-pair strata. -/
theorem exact_H1_after_m3 (p : Fin 14 → Bool → A023393Saturation.Pt)
    (hr : ∀ i b, A023393Saturation.sq (p i b) ≤ (5013/1000 : ℝ)^2)
    (hs : ∀ i j b c, i≠j ∨ b≠c →
      4 ≤ A023393Saturation.sq (A023393Saturation.diff (p i b) (p j c)))
    (hp : ∀ i b, p i (!b) = A023393Saturation.neg (p i b)) :
    ∃ r θ : Fin 14 → ℝ,
      (∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
        (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ))) ∧
      (∀ i, 0≤θ i ∧ θ i≤Real.pi) ∧
      (∀ i j, i≠j →
        4≤A023393AngleTick.D (r i) (r j) (Real.cos (θ j-θ i)) ∧
        4≤A023393AngleTick.D (r i) (r j) (-Real.cos (θ j-θ i))) ∧
      let S := Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))
      4 ≤ S.card ∧ S.card ≤ 7 := by
  obtain ⟨r, θ, h₁, h₂, h₃, h₄⟩ := A023393Saturation.exact_H1_remaining_strata p hr hs hp
  refine ⟨r,θ,h₁,h₂,h₃,?_⟩
  let S := Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))
  have hlo : 3 ≤ S.card := h₄.1
  have hne : S.card ≠ 3 := fun heq =>
    no_case_exactly_three_unconditional r θ h₁ h₂ h₃ heq
  have h4' : 4 ≤ S.card := Nat.succ_le_of_lt (lt_of_le_of_ne hlo hne.symm)
  exact ⟨h4', h₄.2⟩


end A023393M3

end CaseThree

namespace CaseFour

namespace A023393AngleTick
noncomputable section

def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z
def gamma (k : ℕ) : ℝ := 1 - ((k:ℝ)*(3141592654/1000000000000000))^2/2

/-- If a ≤ b, then increasing only b does not reduce the squared chord at fixed cosine. -/
theorem increase_larger {a b H z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hH : b ≤ H) (hz : z ≤ 1) :
    D a b z ≤ D a H z := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hz)
  have ht : 0 ≤ H+b-2*a*z := by nlinarith only [hab,hH,h₁]
  have h₂ := mul_nonneg (sub_nonneg.mpr hH) ht
  unfold D
  nlinarith only [h₂]

/-- The squared chord is convex in the smaller radius at fixed larger radius and cosine. -/
theorem radial_endpoints {A B a H z : ℝ} (ha : A ≤ a ∧ a ≤ B)
    (h₀ : D A H z ≤ 4) (h₁ : D B H z ≤ 4) : D a H z ≤ 4 := by
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with h | h
  · have he : a = A := le_antisymm (ha.2.trans_eq h.symm) ha.1
    simpa only [he] using h₀
  · let t := (a-A)/(B-A)
    have hp : 0 < B-A := sub_pos.mpr h
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha.1) hp.le
    have ht₁ : t ≤ 1 := (div_le_one₀ hp).mpr (by linarith only [ha.2])
    have he : t*(B-A) = a-A := div_mul_cancel₀ _ hp.ne'
    have hq := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)
    have hE : (1-t)*D A H z + t*D B H z = D a H z + (B-a)*(a-A) := by
      calc
        _ = D A H z + (t*(B-A))*(B+A-2*H*z) := by unfold D; ring
        _ = _ := by rw [he]; unfold D; ring
    have ht := mul_nonneg ht₀ (sub_nonneg.mpr h₁)
    have hs := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h₀)
    nlinarith only [hE,hq,ht,hs]

theorem tick_cosine (k : ℕ) : gamma k ≤ Real.cos ((k:ℝ)*Real.pi/1000000) := by
  let x : ℝ := (k:ℝ)*(3141592654/1000000000000000)
  let d : ℝ := (k:ℝ)*Real.pi/1000000
  have hp : Real.pi < (3141592654/1000000000 : ℝ) := by
    have ha := Real.pi_lt_d20
    linarith only [ha]
  have hd : d ≤ x := by
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg hk (show 0 ≤ (3141592654/1000000000 : ℝ)-Real.pi by linarith only [hp])
    dsimp only [d,x]
    nlinarith only [hm]
  have hd0 : 0 ≤ d := by
    dsimp only [d]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hh := mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (hd0.trans hd) hd0)
  calc
    gamma k ≤ 1-d^2/2 := by change 1-x^2/2 ≤ _; nlinarith only [hh]
    _ ≤ _ := Real.one_sub_sq_div_two_le_cos

/-- A two-endpoint numerical certificate transfers to both circular gaps. -/
theorem ordered_box_gaps {A B H a b δ : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbH : b ≤ H) (haBox : A ≤ a ∧ a ≤ B)
    (hδ : 0 ≤ δ ∧ δ ≤ Real.pi) (hk : k ≤ 1000000)
    (h0 : D A H (gamma k) ≤ 4) (h1 : D B H (gamma k) ≤ 4)
    (hs : 4 ≤ D a b (Real.cos δ) ∧ 4 ≤ D a b (-Real.cos δ)) :
    (k:ℝ)*Real.pi/1000000 ≤ δ ∧ δ ≤ Real.pi-(k:ℝ)*Real.pi/1000000 := by
  let x := (k:ℝ)*Real.pi/1000000
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxπ : x ≤ Real.pi := by
    have hk' : (k:ℝ) ≤ 1000000 := by exact_mod_cast hk
    have hm := mul_nonneg (sub_nonneg.mpr hk') Real.pi_pos.le
    dsimp only [x]
    nlinarith only [hm]
  have hg : gamma k ≤ 1 := by unfold gamma; nlinarith only [sq_nonneg ((k:ℝ)*(3141592654/1000000000000000))]
  have dh : D a b (gamma k) ≤ 4 := (increase_larger ha.le hab hbH hg).trans
    (radial_endpoints haBox h0 h1)
  have stop (z : ℝ) (hd : 4 ≤ D a b z) : z ≤ gamma k := by
    by_contra! hz
    have hb := ha.trans_le hab
    have he := mul_pos (mul_pos ha hb) (sub_pos.mpr hz)
    unfold D at hd dh
    nlinarith only [hd,dh,he]
  have f : gamma k ≤ Real.cos x := tick_cosine k
  change x ≤ δ ∧ δ ≤ Real.pi-x
  constructor
  · by_contra! h
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi hδ.1 hxπ h
    exact (not_lt_of_ge ((stop _ hs.1).trans f)) hl
  · by_contra! h
    have hl : Real.pi-δ < x := by linarith only [h]
    have hnon : 0 ≤ Real.pi-δ := sub_nonneg.mpr hδ.2
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hnon hxπ hl
    rw [Real.cos_pi_sub] at hh
    exact (not_lt_of_ge ((stop _ hs.2).trans f)) hh

end
end A023393AngleTick



namespace A023393Assignment
noncomputable section
open scoped BigOperators

/-- An arbitrary finite list of angles can be sorted, with ties retained. -/
theorem sorted_enumeration {ι : Type} [Fintype ι] (θ : ι → ℝ) (m : ℕ)
    (hm : Fintype.card ι = m) :
    ∃ e : Fin m ≃ ι, Monotone (fun i => θ (e i)) := by
  classical
  let l := (Finset.univ : Finset ι).toList
  let le (i j : ι) := decide (θ i ≤ θ j)
  let s := l.mergeSort le
  have hs : s.Perm l := List.mergeSort_perm _ _
  have hn : s.length = m := hs.length_eq.trans
    ((Finset.length_toList _).trans (Finset.card_univ.trans hm))
  have hnd : s.Nodup := hs.nodup_iff.mpr (Finset.nodup_toList _)
  let f (i : Fin m) := s.get (Fin.cast hn.symm i)
  have hf : Function.Injective f := (List.nodup_iff_injective_get.mp hnd).comp (Fin.cast_injective hn.symm)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf,by simpa only [Fintype.card_fin] using hm.symm⟩
  refine ⟨Equiv.ofBijective f hb,?_⟩
  have htrans (a b c : ι) : le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact le_trans
  have htotal (a b : ι) : le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hsorted : s.Pairwise (fun i j => le i j) := List.pairwise_mergeSort htrans htotal l
  intro i j hji
  rcases Fin.eq_or_lt_of_le hji with h | h
  · exact h ▸ le_rfl
  · have hc : Fin.cast hn.symm i < Fin.cast hn.symm j := h
    have hj := hsorted.rel_get_of_lt hc
    exact of_decide_eq_true hj

/-- Certified assignment duals lower-bound every cyclic angle order, not just one chosen order. -/
theorem circular_assignment {n : ℕ} (θ : Fin (n+2) → ℝ) (C : ℝ)
    (u v : Fin (n+2) → ℝ)
    (hd : ∀ i j, i≠j → θ i ≤ θ j →
      u i+v j ≤ θ j-θ i ∧ u j+v i ≤ C-(θ j-θ i)) :
    (∑ i, u i) + (∑ i, v i) ≤ C := by
  classical
  obtain ⟨e,he⟩ := sorted_enumeration θ (n+2) (Fintype.card_fin _)
  let p := finRotate (n+2)
  let wrap (i : Fin (n+2)) := if i = Fin.last (n+1) then C else 0
  have hi (i : Fin (n+2)) :
      u (e i) + v (e (p i)) ≤ θ (e (p i)) - θ (e i) + wrap i := by
    by_cases hh : i = Fin.last (n+1)
    · have h0 : p i = 0 := by rw [hh]; exact finRotate_last
      have hz : (0 : Fin (n+2)) < i := by
        rw [hh]
        apply Fin.mk_lt_mk.mpr
        change 0 < n+1
        omega
      have hj := (hd (e 0) (e i) (fun hn => (ne_of_lt hz) (e.injective hn)) (he hz.le)).2
      rw [h0]
      simp only [wrap,if_pos hh]
      linarith only [hj]
    · have hz : i.val < n+1 := by
        by_contra! h
        apply hh
        apply Fin.ext
        change i.val = n+1
        have h' := i.isLt
        omega
      have h0 : p i = ⟨i.val+1,by omega⟩ := finRotate_of_lt hz
      have hn : i < p i := by rw [h0]; exact Fin.mk_lt_mk.mpr (by omega)
      have h := (hd (e i) (e (p i)) (fun hE => (ne_of_lt hn) (e.injective hE)) (he hn.le)).1
      simpa only [wrap,if_neg hh,add_zero] using h
  have hsum :
      (∑ i, (u (e i)+v (e (p i)))) ≤ (∑ i, (θ (e (p i))-θ (e i)+wrap i)) :=
    Finset.sum_le_sum (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_sub_distrib] at hsum
  have hu := e.sum_comp u
  have hv := (p.trans e).sum_comp v
  have hθ := Equiv.sum_comp p (fun i => θ (e i))
  have hw : ∑ i, wrap i = C := by simp [wrap]
  change (∑ i, u (e i))+(∑ i, v (e (p i))) ≤
    (∑ i, θ (e (p i)))-(∑ i, θ (e i))+(∑ i, wrap i) at hsum
  rw [hu] at hsum
  change (∑ i, v (e (p i))) = ∑ i, v i at hv
  rw [hv,hθ,hw] at hsum
  simpa using hsum

end
end A023393Assignment


namespace A023393M3
noncomputable section
open scoped BigOperators
open A023393AngleTick

def rad (k : ℕ) : ℝ := (k:ℝ)/1000

structure TickRow where
  a : ℕ
  b : ℕ
  k : ℕ

def TickRow.OK (e : TickRow) : Prop :=
  e.a ≤ e.b ∧ e.k ≤ 1000000 ∧
    e.k^2 * (3141592654:ℕ)^2 * (e.a*e.b) +
      (e.b-e.a)^2 * (1000000000000000:ℕ)^2 ≤
        (2000:ℕ)^2 * (1000000000000000:ℕ)^2

instance (e : TickRow) : Decidable e.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def tableOK (T : List TickRow) : Bool := T.all fun e => decide e.OK

def look (T : List TickRow) (a b : ℕ) : ℕ :=
  match T with
  | [] => 0
  | e :: es => if e.a = a ∧ e.b = b then e.k else look es a b

theorem look_found {T : List TickRow} {a b : ℕ} (hc : tableOK T = true) :
    look T a b = 0 ∨ (TickRow.mk a b (look T a b)).OK := by
  induction T with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    have hh : decide e.OK = true ∧ tableOK es = true := by
      simpa only [tableOK,List.all_cons,Bool.and_eq_true] using hc
    by_cases h : e.a = a ∧ e.b = b
    · rcases e with ⟨x,y,k⟩
      change x=a ∧ y=b at h
      rcases h with ⟨rfl,rfl⟩
      exact Or.inr (by simpa [look] using of_decide_eq_true hh.1)
    · simpa only [look,if_neg h] using ih hh.2

theorem row_to_chord {a b k : ℕ} (h : (TickRow.mk a b k).OK) :
    D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases h with ⟨hab,_,hh⟩
  have hr : (k:ℝ)^2 * (3141592654:ℝ)^2 * ((a:ℝ)*(b:ℝ)) +
      ((b:ℝ)-(a:ℝ))^2 * (1000000000000000:ℝ)^2 ≤
        (2000:ℝ)^2 * (1000000000000000:ℝ)^2 := by
    exact_mod_cast hh
  unfold D rad gamma
  nlinarith only [hr]

theorem gamma_antitone {i j : ℕ} (h : i ≤ j) : gamma j ≤ gamma i := by
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hj : (i:ℝ) ≤ j := by exact_mod_cast h
  have hm := mul_nonneg (sub_nonneg.mpr hj) (add_nonneg (hi.trans hj) hi)
  unfold gamma
  nlinarith only [hm]

theorem read_bound {T : List TickRow} {a b k : ℕ} (hT : tableOK T = true)
    (hk : 0 < k) (hle : k ≤ look T a b) :
    k ≤ 1000000 ∧ D (rad a) (rad b) (gamma k) ≤ 4 := by
  rcases look_found (a:=a) (b:=b) hT with h | h
  · omega
  · have hb := row_to_chord h
    have hs := gamma_antitone hle
    have h1 : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have h2 : 0 ≤ rad b := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hh := mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr hs)
    constructor
    · exact hle.trans h.2.1
    · unfold D at *
      nlinarith only [hb,hh]

structure Box where
  L : Fin 14 → ℕ
  H : Fin 14 → ℕ

def Box.Holds (b : Box) (r : Fin 14 → ℝ) : Prop :=
  ∀ i, rad (b.L i) ≤ r i ∧ r i ≤ rad (b.H i)

def goLeft (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨B.L,fun j => if j ≤ i then min (B.H j) p else B.H j⟩

def goRight (B : Box) (i : Fin 14) (p : ℕ) : Box :=
  ⟨fun j => if i ≤ j then max (B.L j) p else B.L j,B.H⟩

theorem rad_mono : Monotone rad := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem rad_min (a b : ℕ) : rad (min a b) = min (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (rad_mono h)]
  · rw [min_eq_right h,min_eq_right (rad_mono h)]

theorem rad_max (a b : ℕ) : rad (max a b) = max (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (rad_mono h)]
  · rw [max_eq_left h,max_eq_left (rad_mono h)]

theorem left_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : r i ≤ rad p) : (goLeft B i p).Holds r := by
  intro j
  refine ⟨(h j).1,?_⟩
  by_cases hj : j ≤ i
  · change r j ≤ rad (if j ≤ i then min (B.H j) p else B.H j)
    rw [if_pos hj,rad_min]
    exact le_min (h j).2 ((hm hj).trans hp)
  · simpa only [goLeft,if_neg hj] using (h j).2

theorem right_holds {B : Box} {r : Fin 14 → ℝ} (h : B.Holds r) (hm : Monotone r)
    (i : Fin 14) (p : ℕ) (hp : rad p ≤ r i) : (goRight B i p).Holds r := by
  intro j
  refine ⟨?_,(h j).2⟩
  by_cases hj : i ≤ j
  · change rad (if i ≤ j then max (B.L j) p else B.L j) ≤ r j
    rw [if_pos hj,rad_max]
    exact max_le (h j).1 (hp.trans (hm hj))
  · simpa only [goRight,if_neg hj] using (h j).1

def rawW (T : List TickRow) (B : Box) (i j : Fin 14) : ℕ :=
  min (look T (B.L i) (B.H j)) (look T (min (B.H i) (B.H j)) (B.H j))

def w (T : List TickRow) (B : Box) (i j : Fin 14) : ℕ :=
  if i ≤ j then rawW T B i j else rawW T B j i

theorem rawW_valid {T : List TickRow} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi) (i j : Fin 14) (hij : i ≤ j)
    (hd : 4 ≤ D (r i) (r j) (Real.cos |θ j-θ i|) ∧
      4 ≤ D (r i) (r j) (-Real.cos |θ j-θ i|)) :
    (rawW T B i j : ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧
      |θ j-θ i|≤ Real.pi-(rawW T B i j : ℝ)*Real.pi/1000000 := by
  let k := rawW T B i j
  have hth : 0 ≤ |θ j-θ i| ∧ |θ j-θ i| ≤ Real.pi := by
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    have hi := hθ i
    have hj := hθ j
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  change (k:ℝ)*Real.pi/1000000 ≤ |θ j-θ i| ∧ |θ j-θ i|≤ Real.pi-(k:ℝ)*Real.pi/1000000
  by_cases hk : k=0
  · simpa only [hk,Nat.cast_zero,zero_mul,zero_div,sub_zero] using hth
  · have hpos := Nat.pos_of_ne_zero hk
    have hr0 := read_bound hT hpos (min_le_left _ _)
    have hr1 := read_bound hT hpos (min_le_right _ _)
    have hab := hm hij
    have hL := (hB i).1
    have hU : r i ≤ rad (min (B.H i) (B.H j)) := by
      rw [rad_min]
      exact le_min (hB i).2 (hab.trans (hB j).2)
    exact ordered_box_gaps (lt_of_lt_of_le (by norm_num) (hR i)) hab (hB j).2 ⟨hL,hU⟩
      hth hr0.1 hr0.2 hr1.2 hd

theorem absolute_cos_gap (x : ℝ) : Real.cos |x| = Real.cos x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg]

theorem D_swap (a b z : ℝ) : D a b z = D b a z := by unfold D; ring

theorem w_valid {T : List TickRow} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (i j : Fin 14) (hij : i≠j) (hijθ : θ i ≤ θ j) :
    (w T B i j : ℝ)*Real.pi/1000000 ≤ θ j-θ i ∧
      θ j-θ i≤ Real.pi-(w T B i j : ℝ)*Real.pi/1000000 := by
  have he : |θ j-θ i| = θ j-θ i := abs_of_nonneg (sub_nonneg.mpr hijθ)
  by_cases h : i ≤ j
  · have h' := rawW_valid hT hB hR hm hθ i j h (by rw [absolute_cos_gap]; exact hD i j hij)
    simpa only [w,if_pos h,he] using h'
  · have hji := (le_of_lt (lt_of_not_ge h))
    have h' := rawW_valid hT hB hR hm hθ j i hji (by rw [absolute_cos_gap]; exact hD j i hij.symm)
    rw [abs_sub_comm (θ i) (θ j),he] at h'
    simpa only [w,if_neg h] using h'


end
end A023393M3


namespace A023393M3
noncomputable section
open scoped BigOperators
open A023393AngleTick

def insideIndex {m : ℕ} (start : ℕ) (hb : start+m+2 ≤ 14) (i : Fin (m+2)) : Fin 14 :=
  ⟨start+i.val,by have hi := i.isLt; omega⟩

theorem insideIndex_inj {m start : ℕ} (h : start+m+2 ≤ 14) :
    Function.Injective (insideIndex start h) := by
  intro i j he
  apply Fin.ext
  have hh := congrArg Fin.val he
  change start+i.val = start+j.val at hh
  omega

def uVal (U : List ℤ) {n : ℕ} (i : Fin n) : ℤ := U[i.val]?.getD 0

def zScale (z : ℤ) : ℝ := (z : ℝ)*(Real.pi/1000000)

theorem zScale_add (x y : ℤ) : zScale (x+y) = zScale x+zScale y := by
  unfold zScale
  push_cast
  ring

theorem scaled_sum {n : ℕ} (f : Fin n → ℤ) : (∑ i, zScale (f i)) = zScale (∑ i, f i) := by
  unfold zScale
  rw [← Finset.sum_mul, Int.cast_sum]

theorem assignment_no {T : List TickRow} {B : Box} {r θ : Fin 14 → ℝ}
    (hT : tableOK T = true) (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (start n : ℕ) (hidx : start+n+2 ≤ 14) (U V : List ℤ)
    (hW : ∀ i j : Fin (n+2), i≠j →
      uVal U i+uVal V j ≤ (w T B (insideIndex start hidx i) (insideIndex start hidx j) : ℤ))
    (hpos : (1000000:ℤ) < (∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)) :
    False := by
  let f := insideIndex start hidx
  have hf : Function.Injective f := insideIndex_inj hidx
  let W (i j : Fin (n+2)) := w T B (f i) (f j)
  have hsymm (i j : Fin (n+2)) (hij : i ≠ j) : W i j = W j i := by
    have hne := fun h => hij (hf h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [W,w,h.le,not_le.mpr h]
    · simp [W,w,h.le,not_le.mpr h]
  have hsc (i j : Fin (n+2)) (hij : i≠j) :
      zScale (uVal U i) + zScale (uVal V j) ≤ (W i j : ℝ)*Real.pi/1000000 := by
    rw [← zScale_add]
    have hh : (↑(uVal U i+uVal V j):ℝ) ≤ (W i j:ℝ) := by exact_mod_cast hW i j hij
    have hmp := mul_le_mul_of_nonneg_right hh
      (div_nonneg Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 1000000))
    unfold zScale
    calc
      _ ≤ (W i j:ℝ)*(Real.pi/1000000) := hmp
      _ = _ := by ring
  have hd := A023393Assignment.circular_assignment (fun i : Fin (n+2) => θ (f i)) Real.pi
    (fun i => zScale (uVal U i)) (fun i => zScale (uVal V i)) (by
      intro i j hij hmo
      have hne := fun h => hij (hf h)
      have hv := w_valid hT hB hR hm hθ hD (f i) (f j) hne hmo
      change (W i j:ℝ)*Real.pi/1000000 ≤ _ ∧ _ at hv
      refine ⟨(hsc i j hij).trans hv.1,?_⟩
      have hs := hsc j i hij.symm
      rw [hsymm j i hij.symm] at hs
      linarith only [hv.2,hs])
  rw [scaled_sum, scaled_sum, ← zScale_add] at hd
  have hr : (1000000:ℝ) < (↑((∑ i : Fin (n+2), uVal U i) + (∑ i : Fin (n+2), uVal V i)):ℝ) :=
    by exact_mod_cast hpos
  have hh := mul_lt_mul_of_pos_right hr
    (div_pos Real.pi_pos (by norm_num : (0:ℝ) < 1000000))
  unfold zScale at hd
  linarith only [hd,hh]

theorem opposite_radial_no {B : Box} {r θ : Fin 14 → ℝ}
    (hB : B.Holds r) (hR : ∀ i, 1 ≤ r i)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hsmall : (B.H 0)^2 + (B.H 1)^2 < 4000000) :
    False := by
  have hg := hD 0 1 (by decide)
  have hc : ((B.H 0:ℝ)^2+(B.H 1:ℝ)^2) < (4000000:ℝ) := by exact_mod_cast hsmall
  have ha : 0 ≤ r 0 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 0)
  have hb : 0 ≤ r 1 := (by norm_num : (0:ℝ) ≤ 1).trans (hR 1)
  have h0 := (hB 0).2
  have h1 := (hB 1).2
  have hh0 := mul_nonneg (sub_nonneg.mpr h0)
    (add_nonneg (ha.trans h0) ha)
  have hh1 := mul_nonneg (sub_nonneg.mpr h1)
    (add_nonneg (hb.trans h1) hb)
  have hsum := add_le_add hg.1 hg.2
  unfold D at hsum
  unfold rad at h0 h1 hh0 hh1
  nlinarith only [hh0,hh1,hc,hsum]

inductive Tree where
  | radial
  | assign (start n : ℕ) (u v : List ℤ)
  | split (index : Fin 14) (pivot : ℕ) (left right : Tree)

def check (T : List TickRow) (B : Box) : Tree → Bool
  | .radial => decide ((B.H 0)^2+(B.H 1)^2 < 4000000)
  | .assign start n u v =>
    if h : start+n+2 ≤ 14 then
      decide (∀ i j : Fin (n+2),
        i≠j → uVal u i+uVal v j ≤ (w T B (insideIndex start h i) (insideIndex start h j):ℤ)) &&
      decide ((1000000:ℤ) < (∑ i : Fin (n+2), uVal u i) + (∑ i : Fin (n+2), uVal v i))
    else false
  | .split i p l r => check T (goLeft B i p) l && check T (goRight B i p) r

theorem certificate_sound (T : List TickRow) (t : Tree) (hT : tableOK T = true)
    (r θ : Fin 14 → ℝ) (hR : ∀ i, 1 ≤ r i) (hm : Monotone r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) :
    ∀ B, B.Holds r → check T B t = true → False := by
  induction t with
  | radial =>
    intro B hB hC
    exact opposite_radial_no hB hR hD (of_decide_eq_true hC)
  | assign start n u v =>
    intro B hB hC
    by_cases h : start+n+2≤14
    · rw [check,dif_pos h,Bool.and_eq_true] at hC
      exact assignment_no hT hB hR hm hθ hD start n h u v
        (of_decide_eq_true hC.1) (of_decide_eq_true hC.2)
    · simp only [check,dif_neg h,Bool.false_eq_true] at hC
  | split i p l q hl hq =>
    intro B hB hC
    have hc' : check T (goLeft B i p) l = true ∧ check T (goRight B i p) q = true := by
      simpa only [check,Bool.and_eq_true] using hC
    rcases le_total (r i) (rad p) with h | h
    · exact hl _ (left_holds hB hm i p h) hc'.1
    · exact hq _ (right_holds hB hm i p h) hc'.2


end
end A023393M3


namespace A023393M3
noncomputable section
open A023393AngleTick

def table4 : List TickRow :=
  [⟨3399,4216,153500⟩,
   ⟨3003,4216,142254⟩,
   ⟨4216,5013,127007⟩,
   ⟨4216,4216,151000⟩,
   ⟨5013,5013,126993⟩,
   ⟨3795,4216,155590⟩,
   ⟨2607,3399,196379⟩,
   ⟨2607,4216,114054⟩,
   ⟨3993,4216,154192⟩,
   ⟨3993,5013,122396⟩,
   ⟨3399,5013,91077⟩,
   ⟨3399,3795,173745⟩,
   ⟨3201,4216,149320⟩,
   ⟨3003,3399,195318⟩,
   ⟨2607,3003,223021⟩,
   ⟨3399,3399,187296⟩,
   ⟨3795,5013,115768⟩,
   ⟨2607,3795,162821⟩,
   ⟨3399,3993,165007⟩,
   ⟨3003,3795,173164⟩,
   ⟨3003,3993,159741⟩,
   ⟨1815,3003,219367⟩,
   ⟨2805,4216,131199⟩,
   ⟨2607,3993,142251⟩,
   ⟨2607,3201,210433⟩,
   ⟨3003,4092,152325⟩,
   ⟨4092,4216,152976⟩,
   ⟨2211,3003,226865⟩,
   ⟨2409,4216,85615⟩,
   ⟨3003,3201,204324⟩,
   ⟨1419,3003,188283⟩,
   ⟨3003,3003,211994⟩,
   ⟨4092,5013,124769⟩,
   ⟨3597,4216,155451⟩,
   ⟨3795,3993,162736⟩,
   ⟨3201,5013,67268⟩,
   ⟨1815,2607,268740⟩,
   ⟨2211,3399,186817⟩,
   ⟨2805,3201,208250⟩,
   ⟨3795,3795,167752⟩,
   ⟨1419,2607,266272⟩,
   ⟨2409,3003,226012⟩,
   ⟨2409,3399,193309⟩,
   ⟨2607,4092,130562⟩,
   ⟨2607,2607,244196⟩,
   ⟨2211,3795,134177⟩,
   ⟨3597,5013,105875⟩,
   ⟨2211,2607,259914⟩,
   ⟨1419,2409,299182⟩,
   ⟨2211,3201,207926⟩,
   ⟨1419,2805,230048⟩,
   ⟨1815,2805,245155⟩,
   ⟨1815,3399,156482⟩,
   ⟨3993,3993,159433⟩,
   ⟨2409,3201,210513⟩,
   ⟨3201,4092,157481⟩,
   ⟨1815,3201,190413⟩,
   ⟨2805,3399,196872⟩,
   ⟨2211,2805,244099⟩,
   ⟨2409,3795,151793⟩,
   ⟨2607,2805,234263⟩,
   ⟨3201,3993,163511⟩,
   ⟨1419,2211,330031⟩,
   ⟨1221,3003,150939⟩,
   ⟨2607,3597,180636⟩,
   ⟨3003,3597,184960⟩,
   ⟨2805,4092,143833⟩,
   ⟨1815,2409,290717⟩,
   ⟨1221,2409,298614⟩,
   ⟨3201,3201,198881⟩,
   ⟨4092,4092,155576⟩,
   ⟨3003,4158,147081⟩,
   ⟨2409,2805,240055⟩,
   ⟨1419,1815,388835⟩,
   ⟨3399,4092,160126⟩,
   ⟨1000,2607,234719⟩,
   ⟨3399,3597,181173⟩,
   ⟨3993,4092,157300⟩,
   ⟨3795,4092,159758⟩,
   ⟨2805,3003,218271⟩,
   ⟨3201,4158,153226⟩,
   ⟨4158,4216,151986⟩,
   ⟨3201,3795,174413⟩,
   ⟨1617,2409,296188⟩,
   ⟨1617,3003,208278⟩,
   ⟨2805,3993,153028⟩,
   ⟨3201,3399,192053⟩,
   ⟨1815,2211,311503⟩,
   ⟨1221,2607,257246⟩,
   ⟨2211,3597,162747⟩,
   ⟨2409,3993,125317⟩,
   ⟨1000,1815,431529⟩,
   ⟨4158,5013,126056⟩,
   ⟨2211,3993,97273⟩,
   ⟨3894,5013,119426⟩,
   ⟨1000,2409,291097⟩,
   ⟨1000,2211,340733⟩,
   ⟨2805,3795,169540⟩,
   ⟨1221,1617,444102⟩,
   ⟨2409,2607,252785⟩,
   ⟨1419,1419,448639⟩,
   ⟨2508,4216,101858⟩,
   ⟨1815,1815,350754⟩,
   ⟨1221,2805,210018⟩,
   ⟨3300,4216,151722⟩,
   ⟨1122,2409,296401⟩,
   ⟨3300,5013,80788⟩,
   ⟨2607,4158,122077⟩,
   ⟨2013,3003,224981⟩,
   ⟨1419,3201,135614⟩,
   ⟨1000,2805,163711⟩,
   ⟨3102,4216,146202⟩,
   ⟨3597,3795,171460⟩,
   ⟨3894,4216,155070⟩,
   ⟨2409,4092,109545⟩,
   ⟨1221,1815,408349⟩,
   ⟨1221,2211,336662⟩,
   ⟨1617,3201,170837⟩,
   ⟨2805,2805,226958⟩,
   ⟨4158,4158,153107⟩,
   ⟨2013,2607,265359⟩,
   ⟨2013,3399,175460⟩,
   ⟨2508,3201,210765⟩,
   ⟨2211,2211,287932⟩,
   ⟨1221,1419,481273⟩,
   ⟨2706,4216,123591⟩,
   ⟨1716,2409,293716⟩,
   ⟨1716,3201,181950⟩,
   ⟨1617,2805,240472⟩,
   ⟨2805,4158,137280⟩,
   ⟨3201,3597,183900⟩,
   ⟨1617,2607,269414⟩,
   ⟨2211,4092,71917⟩,
   ⟨1000,2013,386888⟩,
   ⟨3597,3993,164655⟩,
   ⟨1617,3399,123284⟩,
   ⟨3993,4158,155705⟩,
   ⟨1122,1815,418476⟩,
   ⟨2607,3300,203600⟩,
   ⟨2013,3597,144440⟩,
   ⟨2805,3597,184036⟩,
   ⟨3498,5013,99248⟩,
   ⟨1122,1617,457933⟩,
   ⟨2904,4216,137322⟩,
   ⟨3003,3300,199987⟩,
   ⟨2013,2805,246010⟩,
   ⟨2706,3201,209578⟩,
   ⟨1000,1617,476220⟩,
   ⟨2310,4216,61805⟩,
   ⟨2409,4158,97562⟩,
   ⟨1122,2805,193873⟩,
   ⟨2508,3003,224756⟩,
   ⟨1617,1815,369783⟩,
   ⟨4092,4158,154252⟩,
   ⟨3597,3597,176986⟩,
   ⟨1419,2013,359678⟩,
   ⟨2013,2211,300279⟩,
   ⟨2211,2409,274491⟩,
   ⟨3498,4216,154724⟩,
   ⟨2211,3300,197681⟩,
   ⟨2013,3201,201754⟩,
   ⟨1419,1617,418210⟩,
   ⟨1419,3102,163933⟩,
   ⟨1617,2211,321498⟩,
   ⟨1122,3003,117847⟩,
   ⟨1221,1716,426125⟩,
   ⟨2508,2805,237360⟩,
   ⟨1000,1419,522567⟩,
   ⟨1320,3003,172749⟩,
   ⟨1815,3795,34218⟩,
   ⟨3003,3894,166672⟩,
   ⟨3399,3894,169543⟩,
   ⟨1221,2013,372873⟩,
   ⟨3399,4158,156672⟩,
   ⟨3795,4158,157600⟩,
   ⟨2409,3597,173979⟩,
   ⟨3597,4158,158005⟩,
   ⟨3894,3993,161250⟩,
   ⟨2112,3795,121486⟩,
   ⟨1716,2805,243384⟩,
   ⟨2508,4092,121324⟩,
   ⟨2607,3102,216901⟩,
   ⟨2805,3102,213427⟩,
   ⟨3003,3102,208328⟩,
   ⟨1815,3597,113117⟩,
   ⟨1815,3300,174244⟩,
   ⟨2904,3201,206488⟩,
   ⟨1617,2508,283022⟩,
   ⟨2112,2409,279108⟩,
   ⟨2112,2607,262867⟩,
   ⟨1320,1419,464589⟩,
   ⟨2310,3003,226737⟩,
   ⟨3597,4092,160773⟩,
   ⟨1419,2706,248679⟩,
   ⟨1815,2706,257180⟩,
   ⟨2211,2706,252171⟩,
   ⟨2409,2706,246578⟩,
   ⟨2409,3102,218457⟩,
   ⟨1617,3102,190405⟩,
   ⟨1419,2508,283050⟩,
   ⟨1122,1716,438099⟩,
   ⟨1221,3102,111151⟩,
   ⟨2409,2409,264267⟩,
   ⟨1815,2013,331421⟩,
   ⟨2013,2013,316254⟩,
   ⟨2607,3894,152941⟩,
   ⟨3003,3498,190311⟩,
   ⟨1221,2706,234602⟩,
   ⟨1419,2904,210070⟩,
   ⟨3201,3894,169147⟩,
   ⟨2013,3300,189067⟩,
   ⟨2805,3300,202735⟩,
   ⟨1815,3102,205369⟩,
   ⟨3300,3597,182730⟩,
   ⟨1320,2607,262686⟩,
   ⟨1320,2409,299442⟩,
   ⟨2409,3300,202145⟩,
   ⟨2706,3399,196909⟩,
   ⟨3102,3201,201782⟩,
   ⟨3102,4092,155259⟩,
   ⟨1000,1716,453773⟩,
   ⟨2607,3498,188738⟩,
   ⟨3300,3993,164512⟩,
   ⟨2211,3102,217632⟩,
   ⟨3300,3795,174297⟩,
   ⟨2310,3201,209599⟩,
   ⟨2706,3795,166628⟩,
   ⟨1419,2112,344959⟩,
   ⟨2112,3399,181874⟩,
   ⟨1000,2112,364107⟩,
   ⟨1221,2508,278466⟩,
   ⟨1617,2706,255269⟩,
   ⟨2508,4158,111410⟩,
   ⟨2706,4092,137925⟩,
   ⟨1122,2508,273600⟩,
   ⟨3102,3102,205228⟩,
   ⟨2013,2409,283371⟩,
   ⟨1000,2310,316506⟩,
   ⟨1221,2310,317946⟩,
   ⟨1815,2310,301237⟩,
   ⟨2310,3597,169051⟩,
   ⟨2211,3498,175222⟩,
   ⟨2409,3498,183945⟩,
   ⟨3498,3597,179253⟩,
   ⟨3498,3993,165041⟩,
   ⟨1419,2310,314805⟩,
   ⟨2409,2904,233204⟩,
   ⟨2310,3399,190562⟩,
   ⟨2607,2706,239393⟩,
   ⟨1617,2904,224875⟩,
   ⟨3102,3993,161945⟩,
   ⟨1815,2508,279900⟩,
   ⟨1320,2508,281472⟩,
   ⟨2904,3003,215313⟩,
   ⟨1551,2805,237769⟩,
   ⟨1551,3003,202858⟩,
   ⟨2508,3993,134754⟩,
   ⟨2508,3399,195209⟩,
   ⟨2310,3300,200347⟩,
   ⟨2013,3795,104571⟩,
   ⟨2310,3993,113246⟩,
   ⟨1815,3498,136499⟩,
   ⟨3399,3498,184400⟩,
   ⟨2310,3795,144026⟩,
   ⟨1122,2706,223059⟩,
   ⟨1221,2904,182652⟩,
   ⟨1815,2904,232584⟩,
   ⟨2211,2904,235674⟩,
   ⟨2607,2904,228806⟩,
   ⟨3300,3300,192915⟩,
   ⟨3201,3300,195635⟩,
   ⟨3201,3498,188141⟩,
   ⟨2112,3003,226316⟩,
   ⟨2013,2706,255870⟩,
   ⟨1518,2409,298047⟩,
   ⟨1716,3003,214663⟩,
   ⟨2508,2706,243172⟩,
   ⟨1155,2805,199881⟩,
   ⟨1155,1617,453238⟩,
   ⟨1155,2607,252298⟩,
   ⟨1155,3003,130713⟩,
   ⟨1551,2607,268866⟩,
   ⟨1551,3201,161466⟩,
   ⟨1551,2508,283431⟩,
   ⟨2310,3498,180165⟩,
   ⟨3300,3498,186455⟩]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem table4_verified : tableOK table4 = true := by decide

def initialBox4 : Box :=
  ⟨fun i => if i.val < 10 then 1000 else 5013,
   fun i => if i.val < 10 then 4216 else 5013⟩

def aB : Box := initialBox4

def aBl : Box := goLeft aB 4 2607

def uBl : Tree := .assign 0 3 [234719,234719,234719,234719,234719] [0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBl_ok : check table4 aBl uBl = true := by decide

def aBr : Box := goRight aB 4 2607

def aBrl : Box := goLeft aBr 3 2607

def aBrll : Box := goLeft aBrl 4 3399

def aBrlll : Box := goLeft aBrll 9 3399

def uBrlll : Tree := .assign 4 4 [187296,187296,187296,187296,187296,187296] [0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrlll_ok : check table4 aBrlll uBrlll = true := by decide

def aBrllr : Box := goRight aBrll 9 3399

def aBrllrl : Box := goLeft aBrllr 0 1815

def aBrllrll : Box := goLeft aBrllrl 8 3399

def uBrllrll : Tree := .split 2 1815 (.assign 0 2 [350754,350754,350754,234719] [0,0,0,-116035]) (.assign 2 5 [156482,156482,187296,187296,187296,187296,187296] [-30814,-30814,0,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrll_ok : check table4 aBrllrll uBrllrll = true := by decide

def aBrllrlr : Box := goRight aBrllrl 8 3399

def aBrllrlrl : Box := goLeft aBrllrlr 2 1815

def uBrllrlrl : Tree := .assign 0 2 [350754,350754,350754,234719] [0,0,0,-116035]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrl_ok : check table4 aBrllrlrl uBrllrlrl = true := by decide

def aBrllrlrr : Box := goRight aBrllrlr 2 1815

def aBrllrlrrl : Box := goLeft aBrllrlrr 7 3399

def uBrllrlrrl : Tree := .assign 2 4 [156482,156482,187296,187296,187296,187296] [-30814,-30814,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrl_ok : check table4 aBrllrlrrl uBrllrlrrl = true := by decide

def aBrllrlrrr : Box := goRight aBrllrlrr 7 3399

def aBrllrlrrrl : Box := goLeft aBrllrlrrr 0 1419

def aBrllrlrrrll : Box := goLeft aBrllrlrrrl 6 3399

def uBrllrlrrrll : Tree := .split 2 2211 (.assign 0 2 [287932,287932,287932,234719] [0,0,0,-53213]) (.split 1 1815 (.split 2 2409 (.assign 0 2 [290717,290717,290717,234719] [0,0,0,-55998]) (.split 9 3795 (.assign 2 6 [176268,176268,187296,187296,187296,162821,162821,162821] [-11028,-11028,0,0,0,-24475,-24475,-24475]) (.split 4 3003 (.split 8 3795 (.assign 2 6 [176268,176268,187296,187296,187296,162821,162821,96643] [-11028,-11028,0,0,0,-24475,-24475,-90653]) (.split 7 3795 (.assign 2 6 [158857,158857,187296,187296,187296,162821,96643,96643] [-11028,-11028,0,0,0,-24475,-73242,-73242]) (.split 1 1419 (.split 0 1221 (.radial) (.assign 0 3 [270296,270296,257246,257246,150939] [0,0,-13050,-13050,-119357])) (.assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076])))) (.assign 2 6 [130657,130657,187296,187296,187296,142254,142254,142254] [-56639,-56639,0,0,0,-45042,-45042,-45042])))) (.assign 1 4 [156482,186817,186817,186817,186817,186817] [-30335,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrll_ok : check table4 aBrllrlrrrll uBrllrlrrrll = true := by decide

def aBrllrlrrrlr : Box := goRight aBrllrlrrrl 6 3399

def aBrllrlrrrlrl : Box := goLeft aBrllrlrrrlr 2 2211

def uBrllrlrrrlrl : Tree := .assign 0 2 [287932,287932,287932,234719] [0,0,0,-53213]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrl_ok : check table4 aBrllrlrrrlrl uBrllrlrrrlrl = true := by decide

def aBrllrlrrrlrr : Box := goRight aBrllrlrrrlr 2 2211

def aBrllrlrrrlrrl : Box := goLeft aBrllrlrrrlrr 5 3399

def aBrllrlrrrlrrll : Box := goLeft aBrllrlrrrlrrl 8 3795

def uBrllrlrrrlrrll : Tree := .assign 2 5 [158652,158652,187296,187296,162821,162821,162821] [-28644,-28644,0,0,-24475,-24475,-24475]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrll_ok : check table4 aBrllrlrrrlrrll uBrllrlrrrlrrll = true := by decide

def aBrllrlrrrlrrlr : Box := goRight aBrllrlrrrlrrl 8 3795

def aBrllrlrrrlrrlrl : Box := goLeft aBrllrlrrrlrrlr 1 1815

def uBrllrlrrrlrrlrl : Tree := .split 1 1419 (.split 7 3795 (.split 0 1221 (.radial) (.assign 0 2 [270296,270296,257246,257246] [0,0,-13050,-13050])) (.split 0 1221 (.radial) (.assign 0 2 [270296,270296,257246,257246] [0,0,-13050,-13050]))) (.assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrlrl_ok : check table4 aBrllrlrrrlrrlrl uBrllrlrrrlrrlrl = true := by decide

def aBrllrlrrrlrrlrr : Box := goRight aBrllrlrrrlrrlr 1 1815

def aBrllrlrrrlrrlrrl : Box := goLeft aBrllrlrrrlrrlrr 4 3003

def uBrllrlrrrlrrlrrl : Tree := .assign 1 3 [213861,244196,244196,223021,160136] [-3654,0,0,-21175,-57379]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrlrrl_ok : check table4 aBrllrlrrrlrrlrrl uBrllrlrrrlrrlrrl = true := by decide

def aBrllrlrrrlrrlrrr : Box := goRight aBrllrlrrrlrrlrr 4 3003

def aBrllrlrrrlrrlrrrl : Box := goLeft aBrllrlrrrlrrlrrr 7 3795

def uBrllrlrrrlrrlrrrl : Tree := .split 2 2409 (.split 1 2112 (.assign 0 2 [261042,279108,279108,234719] [0,0,0,-26323]) (.assign 1 5 [174126,186817,186817,187296,187296,134656,134656] [-13170,-479,-479,0,0,-52640,-52640])) (.assign 2 6 [121937,121937,178576,178576,173164,173164,106986,106986] [-21371,-21371,0,0,-5412,-5412,-36322,-36322])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrlrrrl_ok : check table4 aBrllrlrrrlrrlrrrl uBrllrlrrrlrrlrrrl = true := by decide

def aBrllrlrrrlrrlrrrr : Box := goRight aBrllrlrrrlrrlrrr 7 3795

def aBrllrlrrrlrrlrrrrl : Box := goLeft aBrllrlrrrlrrlrrrr 9 3993

def uBrllrlrrrlrrlrrrrl : Tree := .assign 2 6 [97581,97581,160049,160049,159741,159741,159741,159741] [-62468,-62468,0,0,-308,-308,-308,-308]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrlrrrrl_ok : check table4 aBrllrlrrrlrrlrrrrl uBrllrlrrrlrrlrrrrl = true := by decide

def aBrllrlrrrlrrlrrrrr : Box := goRight aBrllrlrrrlrrlrrrr 9 3993

def aBrllrlrrrlrrlrrrrrl : Box := goLeft aBrllrlrrrlrrlrrrrr 6 3795

def uBrllrlrrrlrrlrrrrrl : Tree := .split 1 2211 (.split 8 3993 (.split 2 2409 (.assign 0 2 [256425,274491,274491,234719] [0,0,0,-21706]) (.assign 2 6 [138740,138740,173164,173164,173164,159741,159741,120039] [-34424,-34424,0,0,0,-13423,-13423,-53125])) (.split 0 1221 (.split 7 3993 (.split 2 2409 (.assign 0 2 [256425,274491,274491,234719] [0,0,0,-21706]) (.assign 2 6 [116525,116525,173164,173164,173164,159741,120039,120039] [-34424,-34424,0,0,0,-13423,-30910,-30910])) (.split 1 2013 (.assign 0 2 [255882,286522,265359,265359] [-30640,0,-21163,-21163]) (.split 6 3597 (.assign 1 4 [168510,186817,186817,186817,186817,155797] [-11357,0,0,0,0,-24070]) (.split 4 3201 (.assign 1 3 [232839,244196,244196,207926,181632] [-6172,0,0,-36270,-57379]) (.assign 4 8 [95872,95872,134479,151000,151000,151000,122396,122396,122396,122396] [-55128,-55128,-16521,0,0,0,-28604,-28604,-28604,-28604]))))) (.assign 0 2 [272964,275632,259914,259914] [-2668,0,-15718,-15718]))) (.assign 1 4 [186817,186817,186817,186817,186817,134177] [0,0,0,0,0,-52640])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrlrrrrrl_ok : check table4 aBrllrlrrrlrrlrrrrrl uBrllrlrrrlrrlrrrrrl = true := by decide

def aBrllrlrrrlrrlrrrrrr : Box := goRight aBrllrlrrrlrrlrrrrr 6 3795

def uBrllrlrrrlrrlrrrrrr : Tree := .split 5 3201 (.assign 1 3 [226683,244196,244196,207926,207926] [-17513,0,0,-36270,-36270]) (.split 1 2211 (.split 6 3993 (.split 8 3993 (.split 2 2409 (.assign 0 2 [256425,274491,274491,234719] [0,0,0,-21706]) (.assign 2 6 [129395,129395,163819,167589,163511,163511,163511,123809] [-38194,-38194,-3770,0,-4078,-4078,-4078,-43780])) (.split 7 3993 (.split 0 1221 (.split 1 2013 (.assign 0 2 [255882,286522,265359,265359] [-30640,0,-21163,-21163]) (.split 4 3201 (.assign 1 3 [232839,244196,244196,207926,181632] [-6172,0,0,-36270,-57379]) (.assign 4 8 [95872,95872,144372,144372,151000,151000,115768,115768,115768,115768] [-48500,-48500,0,0,0,0,-28604,-28604,-28604,-28604]))) (.assign 0 2 [272964,275632,259914,259914] [-2668,0,-15718,-15718])) (.assign 5 7 [95872,144372,151000,151000,151000,122396,122396,122396,122396] [-55128,-6628,0,0,0,-28604,-28604,-28604,-28604]))) (.assign 5 7 [95872,151000,151000,151000,151000,122396,122396,122396,122396] [-55128,0,0,0,0,-28604,-28604,-28604,-28604])) (.split 2 2409 (.assign 1 3 [252785,252785,252785,186817,186817] [0,0,0,-65968,-65968]) (.assign 1 3 [237704,244196,244196,193309,193309] [-6492,0,0,-50887,-50887])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrlrrrrrr_ok : check table4 aBrllrlrrrlrrlrrrrrr uBrllrlrrrlrrlrrrrrr = true := by decide

def uBrllrlrrrlrrlrrrrr : Tree := .split 6 3795 uBrllrlrrrlrrlrrrrrl uBrllrlrrrlrrlrrrrrr

theorem uBrllrlrrrlrrlrrrrr_ok : check table4 aBrllrlrrrlrrlrrrrr uBrllrlrrrlrrlrrrrr = true := by
  rw [uBrllrlrrrlrrlrrrrr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrlrrrrrl_ok,uBrllrlrrrlrrlrrrrrr_ok⟩

def uBrllrlrrrlrrlrrrr : Tree := .split 9 3993 uBrllrlrrrlrrlrrrrl uBrllrlrrrlrrlrrrrr

theorem uBrllrlrrrlrrlrrrr_ok : check table4 aBrllrlrrrlrrlrrrr uBrllrlrrrlrrlrrrr = true := by
  rw [uBrllrlrrrlrrlrrrr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrlrrrrl_ok,uBrllrlrrrlrrlrrrrr_ok⟩

def uBrllrlrrrlrrlrrr : Tree := .split 7 3795 uBrllrlrrrlrrlrrrl uBrllrlrrrlrrlrrrr

theorem uBrllrlrrrlrrlrrr_ok : check table4 aBrllrlrrrlrrlrrr uBrllrlrrrlrrlrrr = true := by
  rw [uBrllrlrrrlrrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrlrrrl_ok,uBrllrlrrrlrrlrrrr_ok⟩

def uBrllrlrrrlrrlrr : Tree := .split 4 3003 uBrllrlrrrlrrlrrl uBrllrlrrrlrrlrrr

theorem uBrllrlrrrlrrlrr_ok : check table4 aBrllrlrrrlrrlrr uBrllrlrrrlrrlrr = true := by
  rw [uBrllrlrrrlrrlrr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrlrrl_ok,uBrllrlrrrlrrlrrr_ok⟩

def uBrllrlrrrlrrlr : Tree := .split 1 1815 uBrllrlrrrlrrlrl uBrllrlrrrlrrlrr

theorem uBrllrlrrrlrrlr_ok : check table4 aBrllrlrrrlrrlr uBrllrlrrrlrrlr = true := by
  rw [uBrllrlrrrlrrlr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrlrl_ok,uBrllrlrrrlrrlrr_ok⟩

def uBrllrlrrrlrrl : Tree := .split 8 3795 uBrllrlrrrlrrll uBrllrlrrrlrrlr

theorem uBrllrlrrrlrrl_ok : check table4 aBrllrlrrrlrrl uBrllrlrrrlrrl = true := by
  rw [uBrllrlrrrlrrl,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrll_ok,uBrllrlrrrlrrlr_ok⟩

def aBrllrlrrrlrrr : Box := goRight aBrllrlrrrlrr 5 3399

def aBrllrlrrrlrrrl : Box := goLeft aBrllrlrrrlrrr 5 3795

def aBrllrlrrrlrrrll : Box := goLeft aBrllrlrrrlrrrl 1 1815

def uBrllrlrrrlrrrll : Tree := .split 6 3795 (.split 9 3795 (.assign 2 6 [134177,134177,162821,167752,167752,167752,167752,167752] [-33575,-33575,-4931,0,0,0,0,0]) (.split 8 3795 (.assign 2 5 [134177,134177,162821,167752,167752,167752,167752] [-33575,-33575,-4931,0,0,0,0]) (.split 7 3795 (.split 2 2409 (.assign 0 2 [290717,290717,290717,234719] [0,0,0,-55998]) (.assign 2 6 [134382,134382,162821,167752,167752,167752,101574,101574] [-15959,-15959,-4931,0,0,0,-48767,-48767])) (.split 9 3993 (.assign 2 6 [102289,102289,147267,167752,167752,147182,147182,147182] [-49909,-49909,-4931,0,0,-5016,-5016,-5016]) (.split 1 1419 (.split 0 1221 (.radial) (.assign 0 2 [270296,270296,257246,257246] [0,0,-13050,-13050])) (.assign 0 2 [256795,288348,266272,266272] [-31553,0,-22076,-22076])))))) (.assign 5 7 [126309,151000,151000,151000,151000,115768,115768,115768,115768] [-24691,0,0,0,0,-35232,-35232,-35232,-35232])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrrll_ok : check table4 aBrllrlrrrlrrrll uBrllrlrrrlrrrll = true := by decide

def aBrllrlrrrlrrrlr : Box := goRight aBrllrlrrrlrrrl 1 1815

def uBrllrlrrrlrrrlr : Tree := .split 6 3795 (.split 9 3795 (.assign 1 7 [34218,134177,134177,162821,167752,167752,167752,167752,167752] [-133534,-33575,-33575,-4931,0,0,0,0,0]) (.split 8 3795 (.assign 2 5 [134177,134177,162821,167752,167752,167752,167752] [-33575,-33575,-4931,0,0,0,0]) (.split 7 3795 (.split 2 2409 (.split 4 3003 (.split 1 2112 (.assign 0 2 [261042,279108,279108,234719] [0,0,0,-26323]) (.assign 1 5 [210330,223021,223021,251665,162821,162821,162821] [-41335,-28644,-28644,0,-88844,-88844,-88844])) (.split 1 2112 (.assign 0 2 [261042,279108,279108,234719] [0,0,0,-26323]) (.assign 1 5 [174126,186817,186817,225804,173164,173164,173164] [-51678,-38987,-38987,0,-52640,-52640,-52640]))) (.assign 2 6 [134382,134382,162821,167752,167752,167752,101574,101574] [-15959,-15959,-4931,0,0,0,-48767,-48767])) (.split 9 3993 (.assign 2 6 [102289,102289,147267,167752,167752,147182,147182,147182] [-49909,-49909,-4931,0,0,-5016,-5016,-5016]) (.split 4 3003 (.split 6 3597 (.split 1 2211 (.split 1 2013 (.assign 0 2 [255882,286522,265359,265359] [-30640,0,-21163,-21163]) (.assign 1 4 [204714,223021,223021,223021,162747,162747] [-18307,0,0,0,-60274,-60274])) (.assign 1 4 [223021,223021,223021,223021,162747,162747] [0,0,0,0,-60274,-60274])) (.assign 5 7 [126309,141107,151000,151000,157628,122396,122396,122396,122396] [-31319,-16521,-6628,-6628,0,-35232,-35232,-35232,-35232])) (.split 7 3993 (.split 1 2211 (.split 2 2409 (.assign 0 2 [256425,274491,274491,234719] [0,0,0,-21706]) (.split 8 3993 (.assign 2 6 [130333,130333,164757,167752,167752,159741,159741,120039] [-34424,-34424,0,0,0,-5016,-5016,-44718]) (.split 5 3597 (.assign 2 6 [111826,111826,168465,171460,171460,159741,120039,120039] [-34424,-34424,0,0,0,-8724,-26211,-26211]) (.assign 5 7 [134479,134479,144372,151000,151000,122396,122396,122396,122396] [-16521,-16521,-6628,0,0,-28604,-28604,-28604,-28604])))) (.split 6 3597 (.assign 1 5 [186817,186817,186817,205243,181173,181173,115699] [-18426,-18426,-18426,0,-24070,-24070,-89544]) (.assign 5 7 [126309,141107,151000,151000,157628,122396,122396,122396,122396] [-31319,-16521,-6628,-6628,0,-35232,-35232,-35232,-35232]))) (.assign 5 7 [119681,119681,151000,151000,151000,122396,122396,122396,122396] [-31319,-31319,0,0,0,-28604,-28604,-28604,-28604]))))))) (.assign 5 7 [126309,151000,151000,151000,151000,115768,115768,115768,115768] [-24691,0,0,0,0,-35232,-35232,-35232,-35232])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrrlr_ok : check table4 aBrllrlrrrlrrrlr uBrllrlrrrlrrrlr = true := by decide

def uBrllrlrrrlrrrl : Tree := .split 1 1815 uBrllrlrrrlrrrll uBrllrlrrrlrrrlr

theorem uBrllrlrrrlrrrl_ok : check table4 aBrllrlrrrlrrrl uBrllrlrrrlrrrl = true := by
  rw [uBrllrlrrrlrrrl,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrrll_ok,uBrllrlrrrlrrrlr_ok⟩

def aBrllrlrrrlrrrr : Box := goRight aBrllrlrrrlrrr 5 3795

def uBrllrlrrrlrrrr : Tree := .assign 5 7 [151000,151000,151000,151000,151000,115768,115768,115768,115768] [0,0,0,0,0,-35232,-35232,-35232,-35232]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrlrrrr_ok : check table4 aBrllrlrrrlrrrr uBrllrlrrrlrrrr = true := by decide

def uBrllrlrrrlrrr : Tree := .split 5 3795 uBrllrlrrrlrrrl uBrllrlrrrlrrrr

theorem uBrllrlrrrlrrr_ok : check table4 aBrllrlrrrlrrr uBrllrlrrrlrrr = true := by
  rw [uBrllrlrrrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrrl_ok,uBrllrlrrrlrrrr_ok⟩

def uBrllrlrrrlrr : Tree := .split 5 3399 uBrllrlrrrlrrl uBrllrlrrrlrrr

theorem uBrllrlrrrlrr_ok : check table4 aBrllrlrrrlrr uBrllrlrrrlrr = true := by
  rw [uBrllrlrrrlrr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrrl_ok,uBrllrlrrrlrrr_ok⟩

def uBrllrlrrrlr : Tree := .split 2 2211 uBrllrlrrrlrl uBrllrlrrrlrr

theorem uBrllrlrrrlr_ok : check table4 aBrllrlrrrlr uBrllrlrrrlr = true := by
  rw [uBrllrlrrrlr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrlrl_ok,uBrllrlrrrlrr_ok⟩

def uBrllrlrrrl : Tree := .split 6 3399 uBrllrlrrrll uBrllrlrrrlr

theorem uBrllrlrrrl_ok : check table4 aBrllrlrrrl uBrllrlrrrl = true := by
  rw [uBrllrlrrrl,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrll_ok,uBrllrlrrrlr_ok⟩

def aBrllrlrrrr : Box := goRight aBrllrlrrr 0 1419

def uBrllrlrrrr : Tree := .assign 0 2 [288348,266272,266272,266272] [0,-22076,-22076,-22076]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrlrrrr_ok : check table4 aBrllrlrrrr uBrllrlrrrr = true := by decide

def uBrllrlrrr : Tree := .split 0 1419 uBrllrlrrrl uBrllrlrrrr

theorem uBrllrlrrr_ok : check table4 aBrllrlrrr uBrllrlrrr = true := by
  rw [uBrllrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrrl_ok,uBrllrlrrrr_ok⟩

def uBrllrlrr : Tree := .split 7 3399 uBrllrlrrl uBrllrlrrr

theorem uBrllrlrr_ok : check table4 aBrllrlrr uBrllrlrr = true := by
  rw [uBrllrlrr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrrl_ok,uBrllrlrrr_ok⟩

def uBrllrlr : Tree := .split 2 1815 uBrllrlrl uBrllrlrr

theorem uBrllrlr_ok : check table4 aBrllrlr uBrllrlr = true := by
  rw [uBrllrlr,check,Bool.and_eq_true]
  exact ⟨uBrllrlrl_ok,uBrllrlrr_ok⟩

def uBrllrl : Tree := .split 8 3399 uBrllrll uBrllrlr

theorem uBrllrl_ok : check table4 aBrllrl uBrllrl = true := by
  rw [uBrllrl,check,Bool.and_eq_true]
  exact ⟨uBrllrll_ok,uBrllrlr_ok⟩

def aBrllrr : Box := goRight aBrllr 0 1815

def uBrllrr : Tree := .assign 0 3 [244196,244196,244196,244196,156482] [0,0,0,0,-87714]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrllrr_ok : check table4 aBrllrr uBrllrr = true := by decide

def uBrllr : Tree := .split 0 1815 uBrllrl uBrllrr

theorem uBrllr_ok : check table4 aBrllr uBrllr = true := by
  rw [uBrllr,check,Bool.and_eq_true]
  exact ⟨uBrllrl_ok,uBrllrr_ok⟩

def uBrll : Tree := .split 9 3399 uBrlll uBrllr

theorem uBrll_ok : check table4 aBrll uBrll = true := by
  rw [uBrll,check,Bool.and_eq_true]
  exact ⟨uBrlll_ok,uBrllr_ok⟩

def aBrlr : Box := goRight aBrl 4 3399

def uBrlr : Tree := .assign 4 8 [151000,151000,151000,151000,151000,151000,91077,91077,91077,91077] [0,0,0,0,0,0,-59923,-59923,-59923,-59923]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrlr_ok : check table4 aBrlr uBrlr = true := by decide

def uBrl : Tree := .split 4 3399 uBrll uBrlr

theorem uBrl_ok : check table4 aBrl uBrl = true := by
  rw [uBrl,check,Bool.and_eq_true]
  exact ⟨uBrll_ok,uBrlr_ok⟩

def aBrr : Box := goRight aBr 3 2607

def aBrrl : Box := goLeft aBrr 0 2607

def aBrrll : Box := goLeft aBrrl 2 2607

def aBrrlll : Box := goLeft aBrrll 3 3399

def aBrrllll : Box := goLeft aBrrlll 9 3399

def uBrrllll : Tree := .assign 3 5 [187296,187296,187296,187296,187296,187296,187296] [0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrllll_ok : check table4 aBrrllll uBrrllll = true := by decide

def aBrrlllr : Box := goRight aBrrlll 9 3399

def aBrrlllrl : Box := goLeft aBrrlllr 4 3399

def aBrrlllrll : Box := goLeft aBrrlllrl 8 3399

def uBrrlllrll : Tree := .assign 3 5 [187296,187296,187296,187296,187296,187296,114054] [0,0,0,0,0,0,-73242]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrll_ok : check table4 aBrrlllrll uBrrlllrll = true := by decide

def aBrrlllrlr : Box := goRight aBrrlllrl 8 3399

def aBrrlllrlrl : Box := goLeft aBrrlllrlr 7 3399

def uBrrlllrlrl : Tree := .assign 3 5 [187296,187296,187296,187296,187296,114054,114054] [0,0,0,0,0,-73242,-73242]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrl_ok : check table4 aBrrlllrlrl uBrrlllrlrl = true := by decide

def aBrrlllrlrr : Box := goRight aBrrlllrlr 7 3399

def aBrrlllrlrrl : Box := goLeft aBrrlllrlrr 6 3399

def aBrrlllrlrrll : Box := goLeft aBrrlllrlrrl 2 1815

def uBrrlllrlrrll : Tree := .assign 0 1 [350754,350754,350754] [0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrll_ok : check table4 aBrrlllrlrrll uBrrlllrlrrll = true := by decide

def aBrrlllrlrrlr : Box := goRight aBrrlllrlrrl 2 1815

def aBrrlllrlrrlrl : Box := goLeft aBrrlllrlrrlr 1 1815

def aBrrlllrlrrlrll : Box := goLeft aBrrlllrlrrlrl 6 3003

def uBrrlllrlrrlrll : Tree := .assign 2 3 [226740,219367,219367,219367,219367] [0,-7373,-7373,-7373,-7373]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrll_ok : check table4 aBrrlllrlrrlrll uBrrlllrlrrlrll = true := by decide

def aBrrlllrlrrlrlr : Box := goRight aBrrlllrlrrlrl 6 3003

def aBrrlllrlrrlrlrl : Box := goLeft aBrrlllrlrrlrlr 9 3795

def uBrrlllrlrrlrlrl : Tree := .assign 2 6 [58693,187296,187296,187296,187296,162821,162821,162821] [-128603,0,0,0,0,-24475,-24475,-24475]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrl_ok : check table4 aBrrlllrlrrlrlrl uBrrlllrlrrlrlrl = true := by decide

def aBrrlllrlrrlrlrr : Box := goRight aBrrlllrlrrlrlr 9 3795

def aBrrlllrlrrlrlrrl : Box := goLeft aBrrlllrlrrlrlrr 8 3795

def uBrrlllrlrrlrlrrl : Tree := .assign 3 5 [187296,187296,187296,197639,173164,173164,124397] [-10343,-10343,-10343,0,-24475,-24475,-73242]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrl_ok : check table4 aBrrlllrlrrlrlrrl uBrrlllrlrrlrlrrl = true := by decide

def aBrrlllrlrrlrlrrr : Box := goRight aBrrlllrlrrlrlrr 8 3795

def aBrrlllrlrrlrlrrrl : Box := goLeft aBrrlllrlrrlrlrrr 7 3795

def uBrrlllrlrrlrlrrrl : Tree := .split 2 2211 (.split 1 1419 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 5 3003 (.assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]) (.split 0 1419 (.assign 0 1 [407363,388835,330031] [0,-18528,-77332]) (.split 4 3003 (.assign 0 3 [311503,311503,342587,219367,219367] [-31084,-31084,0,-123220,-123220]) (.assign 3 5 [159096,187296,187296,187296,173164,142254,142254] [-28200,0,0,0,-14132,-45042,-45042]))))) (.assign 2 4 [158652,187296,187296,187296,187296,134656] [-479,0,0,0,0,-24475])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrrl_ok : check table4 aBrrlllrlrrlrlrrrl uBrrlllrlrrlrlrrrl = true := by decide

def aBrrlllrlrrlrlrrrr : Box := goRight aBrrlllrlrrlrlrrr 7 3795

def aBrrlllrlrrlrlrrrrl : Box := goLeft aBrrlllrlrrlrlrrrr 3 3003

def aBrrlllrlrrlrlrrrrll : Box := goLeft aBrrlllrlrrlrlrrrrl 1 1419

def uBrrlllrlrrlrlrrrrll : Tree := .split 0 1221 (.radial) (.split 5 3003 (.assign 0 4 [158312,158312,226740,219367,219367,219367] [-68428,-68428,0,-7373,-7373,-7373]) (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 4 3003 (.split 2 2409 (.assign 0 1 [448639,448639,298614] [0,0,-150025]) (.assign 2 6 [130657,159096,159096,187296,187296,114054,114054,114054] [-28439,0,0,0,0,-45042,-45042,-45042])) (.split 2 2409 (.assign 0 1 [448639,448639,298614] [0,0,-150025]) (.assign 2 6 [130657,159096,187296,187296,187296,142254,142254,142254] [-56639,-28200,0,0,0,-45042,-45042,-45042])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrrrll_ok : check table4 aBrrlllrlrrlrlrrrrll uBrrlllrlrrlrlrrrrll = true := by decide

def aBrrlllrlrrlrlrrrrlr : Box := goRight aBrrlllrlrrlrlrrrrl 1 1419

def aBrrlllrlrrlrlrrrrlrl : Box := goLeft aBrrlllrlrrlrlrrrrlr 5 3003

def uBrrlllrlrrlrlrrrrlrl : Tree := .assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrrrlrl_ok : check table4 aBrrlllrlrrlrlrrrrlrl uBrrlllrlrrlrlrrrrlrl = true := by decide

def aBrrlllrlrrlrlrrrrlrr : Box := goRight aBrrlllrlrrlrlrrrrlr 5 3003

def aBrrlllrlrrlrlrrrrlrrl : Box := goLeft aBrrlllrlrrlrlrrrrlrr 0 1419

def aBrrlllrlrrlrlrrrrlrrll : Box := goLeft aBrrlllrlrrlrlrrrrlrrl 2 2211

def uBrrlllrlrrlrlrrrrlrrll : Tree := .assign 0 1 [407363,388835,330031] [0,-18528,-77332]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrrrlrrll_ok : check table4 aBrrlllrlrrlrlrrrrlrrll uBrrlllrlrrlrlrrrrlrrll = true := by decide

def aBrrlllrlrrlrlrrrrlrrlr : Box := goRight aBrrlllrlrrlrlrrrrlrrl 2 2211

def aBrrlllrlrrlrlrrrrlrrlrl : Box := goLeft aBrrlllrlrrlrlrrrrlrrlr 4 3003

def uBrrlllrlrrlrlrrrrlrrlrl : Tree := .split 8 3993 (.assign 2 5 [158362,203340,203340,195318,195318,142251,142251] [-44978,0,0,-8022,-8022,-61089,-61089]) (.split 7 3993 (.split 4 2805 (.assign 0 3 [199935,266272,270487,234263,234263] [-70552,-4215,0,-36224,-36224]) (.split 0 1221 (.split 5 3201 (.assign 3 5 [163853,180998,192053,192053,159741,137912,137912] [-23858,-6713,0,0,-32312,-49799,-49799]) (.assign 3 5 [152030,169175,187296,187296,163511,141682,141682] [-27628,-10483,0,0,-23785,-37976,-37976])) (.split 2 2409 (.assign 0 3 [253373,290717,328446,226012,226012] [-75073,-37729,0,-102434,-102434]) (.assign 2 6 [134999,163438,180583,187296,187296,153028,124831,124831] [-39216,-10777,0,0,0,-27555,-49384,-49384])))) (.split 1 1617 (.split 0 1221 (.split 2 2409 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.assign 2 6 [130657,159096,159096,187296,187296,114054,114054,114054] [-28439,0,0,0,0,-45042,-45042,-45042])) (.split 2 2409 (.assign 0 3 [258844,296188,333917,226012,226012] [-75073,-37729,0,-107905,-107905]) (.assign 2 6 [130657,159096,159096,187296,187296,114054,114054,114054] [-28439,0,0,0,0,-45042,-45042,-45042]))) (.assign 1 4 [139960,203493,211994,211994,186817,186817] [-63533,0,0,0,-16676,-16676])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrrrlrrlrl_ok : check table4 aBrrlllrlrrlrlrrrrlrrlrl uBrrlllrlrrlrlrrrrlrrlrl = true := by decide

def aBrrlllrlrrlrlrrrrlrrlrr : Box := goRight aBrrlllrlrrlrlrrrrlrrlr 4 3003

def uBrrlllrlrrlrlrrrrlrrlrr : Tree := .split 6 3201 (.assign 1 4 [144659,216971,213369,207926,207926,207926] [-72312,0,-3602,-9045,-9045,-9045]) (.split 9 3993 (.assign 2 6 [124828,169806,187296,187296,187296,159741,159741,159741] [-62468,-17490,0,0,0,-27555,-27555,-27555]) (.split 7 3993 (.assign 3 5 [159096,187296,187296,191066,163511,146024,146024] [-31970,-3770,-3770,0,-27555,-45042,-45042]) (.split 0 1221 (.split 1 1617 (.split 5 3201 (.split 2 2409 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.assign 2 6 [135414,163853,192053,192053,192053,142254,142254,142254] [-56639,-28200,0,0,0,-49799,-49799,-49799])) (.split 2 2409 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.assign 2 6 [123591,152030,180230,187296,187296,142254,142254,142254] [-56639,-28200,0,0,0,-37976,-37976,-37976]))) (.assign 1 4 [131306,194839,203340,195318,195318,195318] [-72034,-8501,0,-8022,-8022,-8022])) (.split 1 1617 (.split 5 3201 (.split 2 2409 (.assign 0 1 [420636,418210,298614] [0,-2426,-122022]) (.assign 2 6 [135414,163853,192053,192053,192053,142254,142254,142254] [-56639,-28200,0,0,0,-49799,-49799,-49799])) (.split 2 2409 (.assign 0 1 [420636,418210,298614] [0,-2426,-122022]) (.assign 2 6 [123591,152030,180230,187296,187296,142254,142254,142254] [-56639,-28200,0,0,0,-37976,-37976,-37976]))) (.assign 1 4 [131306,194839,203340,195318,195318,195318] [-72034,-8501,0,-8022,-8022,-8022])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrrrlrrlrr_ok : check table4 aBrrlllrlrrlrlrrrrlrrlrr uBrrlllrlrrlrlrrrrlrrlrr = true := by decide

def uBrrlllrlrrlrlrrrrlrrlr : Tree := .split 4 3003 uBrrlllrlrrlrlrrrrlrrlrl uBrrlllrlrrlrlrrrrlrrlrr

theorem uBrrlllrlrrlrlrrrrlrrlr_ok : check table4 aBrrlllrlrrlrlrrrrlrrlr uBrrlllrlrrlrlrrrrlrrlr = true := by
  rw [uBrrlllrlrrlrlrrrrlrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrrrrlrrlrl_ok,uBrrlllrlrrlrlrrrrlrrlrr_ok⟩

def uBrrlllrlrrlrlrrrrlrrl : Tree := .split 2 2211 uBrrlllrlrrlrlrrrrlrrll uBrrlllrlrrlrlrrrrlrrlr

theorem uBrrlllrlrrlrlrrrrlrrl_ok : check table4 aBrrlllrlrrlrlrrrrlrrl uBrrlllrlrrlrlrrrrlrrl = true := by
  rw [uBrrlllrlrrlrlrrrrlrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrrrrlrrll_ok,uBrrlllrlrrlrlrrrrlrrlr_ok⟩

def aBrrlllrlrrlrlrrrrlrrr : Box := goRight aBrrlllrlrrlrlrrrrlrr 0 1419

def uBrrlllrlrrlrlrrrrlrrr : Tree := .split 4 3003 (.assign 0 3 [266272,266272,297356,219367,219367] [-31084,-31084,0,-77989,-77989]) (.split 2 2211 (.split 0 1617 (.assign 0 1 [379778,369783,321498] [0,-9995,-58280]) (.assign 0 5 [186169,186169,219367,258203,195318,195318,195318] [-72034,-72034,-38836,0,-62885,-62885,-62885])) (.split 3 2805 (.split 9 3993 (.assign 2 6 [124828,169806,187296,187296,187296,159741,159741,159741] [-62468,-17490,0,0,0,-27555,-27555,-27555]) (.split 2 2409 (.assign 0 2 [290717,290717,290717,230048] [0,0,0,-60669]) (.assign 2 6 [130657,159096,187296,187296,187296,142254,142254,142254] [-56639,-28200,0,0,0,-45042,-45042,-45042]))) (.assign 3 5 [176241,187296,187296,187296,142254,142254,142254] [-11055,0,0,0,-45042,-45042,-45042])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrrrlrrr_ok : check table4 aBrrlllrlrrlrlrrrrlrrr uBrrlllrlrrlrlrrrrlrrr = true := by decide

def uBrrlllrlrrlrlrrrrlrr : Tree := .split 0 1419 uBrrlllrlrrlrlrrrrlrrl uBrrlllrlrrlrlrrrrlrrr

theorem uBrrlllrlrrlrlrrrrlrr_ok : check table4 aBrrlllrlrrlrlrrrrlrr uBrrlllrlrrlrlrrrrlrr = true := by
  rw [uBrrlllrlrrlrlrrrrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrrrrlrrl_ok,uBrrlllrlrrlrlrrrrlrrr_ok⟩

def uBrrlllrlrrlrlrrrrlr : Tree := .split 5 3003 uBrrlllrlrrlrlrrrrlrl uBrrlllrlrrlrlrrrrlrr

theorem uBrrlllrlrrlrlrrrrlr_ok : check table4 aBrrlllrlrrlrlrrrrlr uBrrlllrlrrlrlrrrrlr = true := by
  rw [uBrrlllrlrrlrlrrrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrrrrlrl_ok,uBrrlllrlrrlrlrrrrlrr_ok⟩

def uBrrlllrlrrlrlrrrrl : Tree := .split 1 1419 uBrrlllrlrrlrlrrrrll uBrrlllrlrrlrlrrrrlr

theorem uBrrlllrlrrlrlrrrrl_ok : check table4 aBrrlllrlrrlrlrrrrl uBrrlllrlrrlrlrrrrl = true := by
  rw [uBrrlllrlrrlrlrrrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrrrrll_ok,uBrrlllrlrrlrlrrrrlr_ok⟩

def aBrrlllrlrrlrlrrrrr : Box := goRight aBrrlllrlrrlrlrrrr 3 3003

def uBrrlllrlrrlrlrrrrr : Tree := .assign 3 5 [187296,187296,187296,187296,142254,142254,142254] [0,0,0,0,-45042,-45042,-45042]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrlrrrrr_ok : check table4 aBrrlllrlrrlrlrrrrr uBrrlllrlrrlrlrrrrr = true := by decide

def uBrrlllrlrrlrlrrrr : Tree := .split 3 3003 uBrrlllrlrrlrlrrrrl uBrrlllrlrrlrlrrrrr

theorem uBrrlllrlrrlrlrrrr_ok : check table4 aBrrlllrlrrlrlrrrr uBrrlllrlrrlrlrrrr = true := by
  rw [uBrrlllrlrrlrlrrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrrrrl_ok,uBrrlllrlrrlrlrrrrr_ok⟩

def uBrrlllrlrrlrlrrr : Tree := .split 7 3795 uBrrlllrlrrlrlrrrl uBrrlllrlrrlrlrrrr

theorem uBrrlllrlrrlrlrrr_ok : check table4 aBrrlllrlrrlrlrrr uBrrlllrlrrlrlrrr = true := by
  rw [uBrrlllrlrrlrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrrrl_ok,uBrrlllrlrrlrlrrrr_ok⟩

def uBrrlllrlrrlrlrr : Tree := .split 8 3795 uBrrlllrlrrlrlrrl uBrrlllrlrrlrlrrr

theorem uBrrlllrlrrlrlrr_ok : check table4 aBrrlllrlrrlrlrr uBrrlllrlrrlrlrr = true := by
  rw [uBrrlllrlrrlrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrrl_ok,uBrrlllrlrrlrlrrr_ok⟩

def uBrrlllrlrrlrlr : Tree := .split 9 3795 uBrrlllrlrrlrlrl uBrrlllrlrrlrlrr

theorem uBrrlllrlrrlrlr_ok : check table4 aBrrlllrlrrlrlr uBrrlllrlrrlrlr = true := by
  rw [uBrrlllrlrrlrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrlrl_ok,uBrrlllrlrrlrlrr_ok⟩

def uBrrlllrlrrlrl : Tree := .split 6 3003 uBrrlllrlrrlrll uBrrlllrlrrlrlr

theorem uBrrlllrlrrlrl_ok : check table4 aBrrlllrlrrlrl uBrrlllrlrrlrl = true := by
  rw [uBrrlllrlrrlrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrll_ok,uBrrlllrlrrlrlr_ok⟩

def aBrrlllrlrrlrr : Box := goRight aBrrlllrlrrlr 1 1815

def uBrrlllrlrrlrr : Tree := .assign 1 4 [156482,156482,187296,187296,187296,187296] [-30814,-30814,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrlrr_ok : check table4 aBrrlllrlrrlrr uBrrlllrlrrlrr = true := by decide

def uBrrlllrlrrlr : Tree := .split 1 1815 uBrrlllrlrrlrl uBrrlllrlrrlrr

theorem uBrrlllrlrrlr_ok : check table4 aBrrlllrlrrlr uBrrlllrlrrlr = true := by
  rw [uBrrlllrlrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrlrl_ok,uBrrlllrlrrlrr_ok⟩

def uBrrlllrlrrl : Tree := .split 2 1815 uBrrlllrlrrll uBrrlllrlrrlr

theorem uBrrlllrlrrl_ok : check table4 aBrrlllrlrrl uBrrlllrlrrl = true := by
  rw [uBrrlllrlrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrll_ok,uBrrlllrlrrlr_ok⟩

def aBrrlllrlrrr : Box := goRight aBrrlllrlrr 6 3399

def aBrrlllrlrrrl : Box := goLeft aBrrlllrlrrr 2 1815

def uBrrlllrlrrrl : Tree := .assign 0 1 [350754,350754,350754] [0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrl_ok : check table4 aBrrlllrlrrrl uBrrlllrlrrrl = true := by decide

def aBrrlllrlrrrr : Box := goRight aBrrlllrlrrr 2 1815

def aBrrlllrlrrrrl : Box := goLeft aBrrlllrlrrrr 5 3399

def aBrrlllrlrrrrll : Box := goLeft aBrrlllrlrrrrl 8 3795

def uBrrlllrlrrrrll : Tree := .assign 3 5 [162821,162821,162821,167752,167752,167752,118985] [-4931,-4931,-4931,0,0,0,-48767]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrll_ok : check table4 aBrrlllrlrrrrll uBrrlllrlrrrrll = true := by decide

def aBrrlllrlrrrrlr : Box := goRight aBrrlllrlrrrrl 8 3795

def aBrrlllrlrrrrlrl : Box := goLeft aBrrlllrlrrrrlr 1 1815

def aBrrlllrlrrrrlrll : Box := goLeft aBrrlllrlrrrrlrl 9 3993

def uBrrlllrlrrrrlrll : Tree := .assign 3 5 [142251,142251,142251,159433,159433,159433,159433] [-17182,-17182,-17182,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrll_ok : check table4 aBrrlllrlrrrrlrll uBrrlllrlrrrrlrll = true := by decide

def aBrrlllrlrrrrlrlr : Box := goRight aBrrlllrlrrrrlrl 9 3993

def aBrrlllrlrrrrlrlrl : Box := goLeft aBrrlllrlrrrrlrlr 7 3795

def uBrrlllrlrrrrlrlrl : Tree := .split 3 3003 (.split 1 1419 (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 5 3003 (.assign 2 4 [183350,211994,211994,211994,162821,162821] [-28644,0,0,0,-49173,-49173]) (.split 2 2409 (.assign 0 1 [448639,448639,291097] [0,0,-157542]) (.assign 2 6 [139794,168233,168233,178576,173164,173164,124397,124397] [-38782,-10343,-10343,0,-5412,-5412,-54179,-54179])))) (.split 5 3003 (.assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]) (.split 0 1419 (.split 2 2211 (.assign 0 1 [407363,388835,330031] [0,-18528,-77332]) (.split 4 3003 (.split 4 2805 (.assign 0 3 [199935,266272,270487,234263,234263] [-70552,-4215,0,-36224,-36224]) (.assign 3 5 [150376,167521,178576,173164,173164,134823,134823] [-20769,-3624,0,-5412,-5412,-36322,-36322])) (.assign 3 5 [150376,178576,178576,173164,173164,142254,142254] [-28200,0,0,-5412,-5412,-36322,-36322]))) (.split 4 3003 (.assign 0 3 [266272,266272,297356,219367,219367] [-31084,-31084,0,-77989,-77989]) (.assign 3 5 [150376,178576,178576,173164,173164,142254,142254] [-28200,0,0,-5412,-5412,-36322,-36322]))))) (.assign 3 5 [178576,178576,178576,173164,173164,142254,142254] [0,0,0,-5412,-5412,-36322,-36322])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrl_ok : check table4 aBrrlllrlrrrrlrlrl uBrrlllrlrrrrlrlrl = true := by decide

def aBrrlllrlrrrrlrlrr : Box := goRight aBrrlllrlrrrrlrlr 7 3795

def aBrrlllrlrrrrlrlrrl : Box := goLeft aBrrlllrlrrrrlrlrr 3 3003

def aBrrlllrlrrrrlrlrrll : Box := goLeft aBrrlllrlrrrrlrlrrl 6 3795

def aBrrlllrlrrrrlrlrrlll : Box := goLeft aBrrlllrlrrrrlrlrrll 8 3993

def uBrrlllrlrrrrlrlrrlll : Tree := .split 1 1419 (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 5 3003 (.assign 2 5 [167016,211994,211994,211994,162821,142251,142251] [-44978,0,0,0,-49173,-69743,-69743]) (.assign 2 5 [142318,187296,187296,197639,173164,152594,152594] [-55321,-10343,-10343,0,-24475,-45045,-45045]))) (.split 5 3003 (.assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]) (.assign 3 5 [155674,155674,173164,176159,162736,162736,134539] [-20485,-20485,-2995,0,-13423,-13423,-41620]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlll_ok : check table4 aBrrlllrlrrrrlrlrrlll uBrrlllrlrrrrlrlrrlll = true := by decide

def aBrrlllrlrrrrlrlrrllr : Box := goRight aBrrlllrlrrrrlrlrrll 8 3993

def aBrrlllrlrrrrlrlrrllrl : Box := goLeft aBrrlllrlrrrrlrlrrllr 1 1419

def uBrrlllrlrrrrlrlrrllrl : Tree := .split 0 1221 (.radial) (.split 5 3003 (.assign 0 4 [158312,158312,226740,219367,219367,219367] [-68428,-68428,0,-7373,-7373,-7373]) (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 4 3003 (.split 0 1320 (.radial) (.assign 0 3 [262686,262686,312958,223021,223021] [-50272,-50272,0,-89937,-89937])) (.split 2 2409 (.assign 0 1 [448639,448639,298614] [0,0,-150025]) (.assign 2 6 [116525,144964,173164,173164,173164,142254,142254,142254] [-56639,-28200,0,0,0,-30910,-30910,-30910])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrllrl_ok : check table4 aBrrlllrlrrrrlrlrrllrl uBrrlllrlrrrrlrlrrllrl = true := by decide

def aBrrlllrlrrrrlrlrrllrr : Box := goRight aBrrlllrlrrrrlrlrrllr 1 1419

def aBrrlllrlrrrrlrlrrllrrl : Box := goLeft aBrrlllrlrrrrlrlrrllrr 5 3003

def uBrrlllrlrrrrlrlrrllrrl : Tree := .assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrllrrl_ok : check table4 aBrrlllrlrrrrlrlrrllrrl uBrrlllrlrrrrlrlrrllrrl = true := by decide

def aBrrlllrlrrrrlrlrrllrrr : Box := goRight aBrrlllrlrrrrlrlrrllrr 5 3003

def aBrrlllrlrrrrlrlrrllrrrl : Box := goLeft aBrrlllrlrrrrlrlrrllrrr 0 1419

def aBrrlllrlrrrrlrlrrllrrrll : Box := goLeft aBrrlllrlrrrrlrlrrllrrrl 2 2211

def uBrrlllrlrrrrlrlrrllrrrll : Tree := .assign 0 1 [407363,388835,330031] [0,-18528,-77332]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrllrrrll_ok : check table4 aBrrlllrlrrrrlrlrrllrrrll uBrrlllrlrrrrlrlrrllrrrll = true := by decide

def aBrrlllrlrrrrlrlrrllrrrlr : Box := goRight aBrrlllrlrrrrlrlrrllrrrl 2 2211

def aBrrlllrlrrrrlrlrrllrrrlrl : Box := goLeft aBrrlllrlrrrrlrlrrllrrrlr 4 3003

def uBrrlllrlrrrrlrlrrllrrrlrl : Tree := .split 4 2805 (.assign 0 3 [199935,266272,270487,234263,234263] [-70552,-4215,0,-36224,-36224]) (.split 7 3993 (.split 2 2409 (.split 0 1221 (.split 2 2310 (.assign 0 1 [423618,408349,316506] [0,-15269,-107112]) (.assign 2 6 [97057,149306,166451,173164,173164,156652,128455,128455] [-66650,-14401,-3624,0,0,-13423,-35252,-35252])) (.assign 0 3 [253373,290717,328446,226012,226012] [-75073,-37729,0,-102434,-102434])) (.assign 2 6 [120867,149306,166451,173164,173164,156652,128455,128455] [-42840,-14401,-3624,0,0,-13423,-35252,-35252])) (.split 2 2409 (.split 0 1221 (.split 0 1122 (.assign 0 1 [418856,418476,291097] [0,-380,-127759]) (.split 6 3597 (.split 3 2805 (.split 5 3201 (.split 1 1617 (.assign 0 3 [225752,296188,306195,240055,164029] [-46182,-10007,0,-66140,-107905]) (.assign 0 3 [200703,291134,290717,240472,164446] [-46599,0,-417,-50662,-82856])) (.split 1 1617 (.assign 0 3 [225752,296188,306195,240055,164029] [-46182,-10007,0,-66140,-107905]) (.assign 0 3 [200703,291134,290717,240472,164446] [-46599,0,-417,-50662,-82856]))) (.assign 3 5 [170118,170118,181173,192419,153500,153500,153500] [-22301,-22301,-11246,0,-38919,-38919,-38919])) (.split 1 1617 (.assign 0 1 [444315,444102,296401] [0,-213,-147914]) (.split 5 3201 (.assign 1 3 [202941,240030,226012,226012,188571] [-17734,0,-14018,-14018,-32104]) (.split 3 2805 (.assign 0 3 [200703,291134,290717,240472,164446] [-46599,0,-417,-50662,-82856]) (.assign 3 5 [155624,155624,173745,179876,155451,155451,155451] [-24252,-24252,-6131,0,-24425,-24425,-24425])))))) (.assign 0 3 [253373,290717,328446,226012,226012] [-75073,-37729,0,-102434,-102434])) (.assign 2 6 [116525,144964,162109,173164,173164,134823,134823,134823] [-49208,-20769,-3624,0,0,-30910,-30910,-30910])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrllrrrlrl_ok : check table4 aBrrlllrlrrrrlrlrrllrrrlrl uBrrlllrlrrrrlrlrrllrrrlrl = true := by decide

def aBrrlllrlrrrrlrlrrllrrrlrr : Box := goRight aBrrlllrlrrrrlrlrrllrrrlr 4 3003

def aBrrlllrlrrrrlrlrrllrrrlrrl : Box := goLeft aBrrlllrlrrrrlrlrrllrrrlrr 7 3993

def uBrrlllrlrrrrlrlrrllrrrlrrl : Tree := .assign 3 5 [144964,173164,173164,176159,162736,145249,145249] [-31195,-2995,-2995,0,-13423,-30910,-30910]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrllrrrlrrl_ok : check table4 aBrrlllrlrrrrlrlrrllrrrlrrl uBrrlllrlrrrrlrlrrllrrrlrrl = true := by decide

def aBrrlllrlrrrrlrlrrllrrrlrrr : Box := goRight aBrrlllrlrrrrlrlrrllrrrlrr 7 3993

def aBrrlllrlrrrrlrlrrllrrrlrrrl : Box := goLeft aBrrlllrlrrrrlrlrrllrrrlrrr 0 1221

def uBrrlllrlrrrrlrlrrllrrrlrrrl : Tree := .split 2 2409 (.split 6 3597 (.split 2 2310 (.assign 0 1 [423618,408349,316506] [0,-15269,-107112]) (.split 5 3201 (.assign 2 6 [103451,155700,183900,183900,183900,142254,142254,142254] [-80449,-28200,0,0,0,-41646,-41646,-41646]) (.split 5 3300 (.assign 2 6 [95215,147464,175664,182730,182730,142254,142254,142254] [-80449,-28200,0,0,0,-33410,-33410,-33410]) (.split 4 3201 (.split 6 3498 (.assign 2 6 [94483,146732,174932,184400,184400,142254,142254,142254] [-80449,-28200,0,0,0,-32678,-32678,-32678]) (.assign 5 7 [109392,127852,151000,151000,151000,122396,122396,122396,122396] [-41608,-23148,0,0,0,-28604,-28604,-28604,-28604])) (.assign 4 8 [95872,109392,119681,151000,151000,151000,122396,122396,122396,122396] [-55128,-41608,-31319,0,0,0,-28604,-28604,-28604,-28604]))))) (.split 0 1122 (.assign 0 1 [418856,418476,291097] [0,-380,-127759]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [444315,444102,296401] [0,-213,-147914]) (.split 3 2805 (.split 1 1716 (.assign 0 1 [428810,426125,296401] [0,-2685,-132409]) (.assign 1 3 [214079,240055,240379,208250,208250] [-26300,-324,0,-32129,-32129])) (.assign 3 5 [162109,173164,173164,186361,155451,155451,155451] [-24252,-13197,-13197,0,-30910,-30910,-30910]))) (.split 7 4092 (.assign 3 5 [138479,166679,173745,176022,159758,149687,149687] [-35633,-7433,-2277,0,-16264,-24425,-24425]) (.split 4 3201 (.split 8 4158 (.assign 3 5 [139400,167600,173745,178119,157600,157600,149577] [-35523,-10519,-4374,0,-20519,-20519,-25346]) (.split 3 2805 (.split 3 2706 (.assign 0 2 [267198,290717,290717,223059] [0,0,0,-44139]) (.assign 3 5 [148016,166679,173745,179876,155451,155451,155451] [-31860,-13197,-6131,0,-24425,-24425,-24425])) (.assign 3 5 [155624,166679,173745,179876,155451,155451,155451] [-24252,-13197,-6131,0,-24425,-24425,-24425]))) (.assign 4 8 [93499,93499,132106,151000,151000,151000,124769,124769,124769,124769] [-57501,-57501,-18894,0,0,0,-26231,-26231,-26231,-26231])))))) (.assign 2 6 [116525,144964,173164,173164,173164,142254,142254,142254] [-56639,-28200,0,0,0,-30910,-30910,-30910])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrllrrrlrrrl_ok : check table4 aBrrlllrlrrrrlrlrrllrrrlrrrl uBrrlllrlrrrrlrlrrllrrrlrrrl = true := by decide

def aBrrlllrlrrrrlrlrrllrrrlrrrr : Box := goRight aBrrlllrlrrrrlrlrrllrrrlrrr 0 1221

def uBrrlllrlrrrrlrlrrllrrrlrrrr : Tree := .split 2 2409 (.split 6 3597 (.split 3 2805 (.assign 0 2 [270687,290717,290717,210018] [0,0,0,-60669]) (.assign 3 5 [170118,181173,181173,192419,153500,153500,153500] [-22301,-11246,-11246,0,-38919,-38919,-38919])) (.split 3 2805 (.assign 0 2 [270687,290717,290717,210018] [0,0,0,-60669]) (.assign 3 5 [162109,173164,173164,186361,155451,155451,155451] [-24252,-13197,-13197,0,-30910,-30910,-30910]))) (.assign 2 6 [116525,144964,173164,173164,173164,142254,142254,142254] [-56639,-28200,0,0,0,-30910,-30910,-30910])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrllrrrlrrrr_ok : check table4 aBrrlllrlrrrrlrlrrllrrrlrrrr uBrrlllrlrrrrlrlrrllrrrlrrrr = true := by decide

def uBrrlllrlrrrrlrlrrllrrrlrrr : Tree := .split 0 1221 uBrrlllrlrrrrlrlrrllrrrlrrrl uBrrlllrlrrrrlrlrrllrrrlrrrr

theorem uBrrlllrlrrrrlrlrrllrrrlrrr_ok : check table4 aBrrlllrlrrrrlrlrrllrrrlrrr uBrrlllrlrrrrlrlrrllrrrlrrr = true := by
  rw [uBrrlllrlrrrrlrlrrllrrrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrllrrrlrrrl_ok,uBrrlllrlrrrrlrlrrllrrrlrrrr_ok⟩

def uBrrlllrlrrrrlrlrrllrrrlrr : Tree := .split 7 3993 uBrrlllrlrrrrlrlrrllrrrlrrl uBrrlllrlrrrrlrlrrllrrrlrrr

theorem uBrrlllrlrrrrlrlrrllrrrlrr_ok : check table4 aBrrlllrlrrrrlrlrrllrrrlrr uBrrlllrlrrrrlrlrrllrrrlrr = true := by
  rw [uBrrlllrlrrrrlrlrrllrrrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrllrrrlrrl_ok,uBrrlllrlrrrrlrlrrllrrrlrrr_ok⟩

def uBrrlllrlrrrrlrlrrllrrrlr : Tree := .split 4 3003 uBrrlllrlrrrrlrlrrllrrrlrl uBrrlllrlrrrrlrlrrllrrrlrr

theorem uBrrlllrlrrrrlrlrrllrrrlr_ok : check table4 aBrrlllrlrrrrlrlrrllrrrlr uBrrlllrlrrrrlrlrrllrrrlr = true := by
  rw [uBrrlllrlrrrrlrlrrllrrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrllrrrlrl_ok,uBrrlllrlrrrrlrlrrllrrrlrr_ok⟩

def uBrrlllrlrrrrlrlrrllrrrl : Tree := .split 2 2211 uBrrlllrlrrrrlrlrrllrrrll uBrrlllrlrrrrlrlrrllrrrlr

theorem uBrrlllrlrrrrlrlrrllrrrl_ok : check table4 aBrrlllrlrrrrlrlrrllrrrl uBrrlllrlrrrrlrlrrllrrrl = true := by
  rw [uBrrlllrlrrrrlrlrrllrrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrllrrrll_ok,uBrrlllrlrrrrlrlrrllrrrlr_ok⟩

def aBrrlllrlrrrrlrlrrllrrrr : Box := goRight aBrrlllrlrrrrlrlrrllrrr 0 1419

def uBrrlllrlrrrrlrlrrllrrrr : Tree := .split 4 3003 (.assign 0 3 [266272,266272,297356,219367,219367] [-31084,-31084,0,-77989,-77989]) (.split 2 2211 (.split 0 1617 (.assign 0 1 [379778,369783,321498] [0,-9995,-58280]) (.assign 0 2 [311503,311503,311503,208278] [0,0,0,-103225])) (.split 3 2805 (.split 7 3993 (.assign 3 5 [144964,173164,173164,176159,162736,145249,145249] [-31195,-2995,-2995,0,-13423,-30910,-30910]) (.split 2 2409 (.assign 0 2 [290717,290717,290717,230048] [0,0,0,-60669]) (.assign 2 6 [116525,144964,173164,173164,173164,142254,142254,142254] [-56639,-28200,0,0,0,-30910,-30910,-30910]))) (.assign 3 5 [162109,173164,173164,184410,153500,153500,153500] [-22301,-11246,-11246,0,-30910,-30910,-30910])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrllrrrr_ok : check table4 aBrrlllrlrrrrlrlrrllrrrr uBrrlllrlrrrrlrlrrllrrrr = true := by decide

def uBrrlllrlrrrrlrlrrllrrr : Tree := .split 0 1419 uBrrlllrlrrrrlrlrrllrrrl uBrrlllrlrrrrlrlrrllrrrr

theorem uBrrlllrlrrrrlrlrrllrrr_ok : check table4 aBrrlllrlrrrrlrlrrllrrr uBrrlllrlrrrrlrlrrllrrr = true := by
  rw [uBrrlllrlrrrrlrlrrllrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrllrrrl_ok,uBrrlllrlrrrrlrlrrllrrrr_ok⟩

def uBrrlllrlrrrrlrlrrllrr : Tree := .split 5 3003 uBrrlllrlrrrrlrlrrllrrl uBrrlllrlrrrrlrlrrllrrr

theorem uBrrlllrlrrrrlrlrrllrr_ok : check table4 aBrrlllrlrrrrlrlrrllrr uBrrlllrlrrrrlrlrrllrr = true := by
  rw [uBrrlllrlrrrrlrlrrllrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrllrrl_ok,uBrrlllrlrrrrlrlrrllrrr_ok⟩

def uBrrlllrlrrrrlrlrrllr : Tree := .split 1 1419 uBrrlllrlrrrrlrlrrllrl uBrrlllrlrrrrlrlrrllrr

theorem uBrrlllrlrrrrlrlrrllr_ok : check table4 aBrrlllrlrrrrlrlrrllr uBrrlllrlrrrrlrlrrllr = true := by
  rw [uBrrlllrlrrrrlrlrrllr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrllrl_ok,uBrrlllrlrrrrlrlrrllrr_ok⟩

def uBrrlllrlrrrrlrlrrll : Tree := .split 8 3993 uBrrlllrlrrrrlrlrrlll uBrrlllrlrrrrlrlrrllr

theorem uBrrlllrlrrrrlrlrrll_ok : check table4 aBrrlllrlrrrrlrlrrll uBrrlllrlrrrrlrlrrll = true := by
  rw [uBrrlllrlrrrrlrlrrll,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlll_ok,uBrrlllrlrrrrlrlrrllr_ok⟩

def aBrrlllrlrrrrlrlrrlr : Box := goRight aBrrlllrlrrrrlrlrrl 6 3795

def aBrrlllrlrrrrlrlrrlrl : Box := goLeft aBrrlllrlrrrrlrlrrlr 8 3993

def uBrrlllrlrrrrlrlrrlrl : Tree := .split 1 1419 (.split 0 1221 (.radial) (.split 5 3003 (.assign 0 4 [158312,158312,226740,219367,219367,219367] [-68428,-68428,0,-7373,-7373,-7373]) (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 4 3003 (.split 2 2409 (.assign 0 1 [448639,448639,298614] [0,0,-150025]) (.assign 2 6 [114120,142559,142559,160049,159741,159741,159741,120039] [-34424,-17490,-17490,0,-308,-308,-308,-28505])) (.assign 3 5 [131849,160049,160049,159741,159741,159741,131544] [-17490,0,0,-308,-308,-308,-17795]))))) (.split 5 3003 (.assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]) (.split 0 1419 (.split 2 2211 (.assign 0 1 [407363,388835,330031] [0,-18528,-77332]) (.split 4 3003 (.split 4 2805 (.assign 0 3 [199935,266272,270487,234263,234263] [-70552,-4215,0,-36224,-36224]) (.assign 3 5 [136191,153336,160049,159741,159741,159741,131544] [-17490,-6713,0,-308,-308,-308,-22137])) (.assign 3 5 [131849,160049,160049,159741,159741,159741,131544] [-17490,0,0,-308,-308,-308,-17795]))) (.split 4 3003 (.assign 0 3 [266272,266272,297356,219367,219367] [-31084,-31084,0,-77989,-77989]) (.assign 3 5 [131849,160049,160049,159741,159741,159741,131544] [-17490,0,0,-308,-308,-308,-17795]))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrl_ok : check table4 aBrrlllrlrrrrlrlrrlrl uBrrlllrlrrrrlrlrrlrl = true := by decide

def aBrrlllrlrrrrlrlrrlrr : Box := goRight aBrrlllrlrrrrlrlrrlr 8 3993

def aBrrlllrlrrrrlrlrrlrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrr 1 1419

def uBrrlllrlrrrrlrlrrlrrl : Tree := .split 0 1221 (.radial) (.split 5 3003 (.assign 0 4 [158312,158312,226740,219367,219367,219367] [-68428,-68428,0,-7373,-7373,-7373]) (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 4 3003 (.split 0 1320 (.radial) (.assign 0 3 [262686,262686,312958,223021,223021] [-50272,-50272,0,-89937,-89937])) (.split 0 1320 (.radial) (.split 7 3993 (.split 2 2409 (.assign 0 1 [448639,448639,299182] [0,0,-149457]) (.assign 2 6 [103410,131849,160049,160049,159741,159741,131544,131544] [-45929,-17490,0,0,-308,-308,-17795,-17795])) (.split 2 2409 (.assign 0 1 [448639,448639,299182] [0,0,-149457]) (.split 6 3993 (.assign 2 6 [103102,131541,159741,159741,159741,142254,142254,142254] [-56639,-28200,0,0,0,-17487,-17487,-17487]) (.split 2 2508 (.assign 0 1 [448639,448639,281472] [0,0,-167167]) (.assign 2 6 [101858,114054,142254,142254,142254,142254,142254,142254] [-40396,-28200,0,0,0,0,0,0])))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrl uBrrlllrlrrrrlrlrrlrrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrr : Box := goRight aBrrlllrlrrrrlrlrrlrr 1 1419

def aBrrlllrlrrrrlrlrrlrrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrr 5 3003

def uBrrlllrlrrrrlrlrrlrrrl : Tree := .assign 1 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrl uBrrlllrlrrrrlrlrrlrrrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrrr : Box := goRight aBrrlllrlrrrrlrlrrlrrr 5 3003

def aBrrlllrlrrrrlrlrrlrrrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrr 0 1419

def aBrrlllrlrrrrlrlrrlrrrrll : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrl 2 2211

def uBrrlllrlrrrrlrlrrlrrrrll : Tree := .assign 0 1 [407363,388835,330031] [0,-18528,-77332]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrll_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrll uBrrlllrlrrrrlrlrrlrrrrll = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrl 2 2211

def aBrrlllrlrrrrlrlrrlrrrrlrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlr 4 3003

def aBrrlllrlrrrrlrlrrlrrrrlrll : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrl 4 2805

def uBrrlllrlrrrrlrlrrlrrrrlrll : Tree := .assign 0 3 [199935,266272,270487,234263,234263] [-70552,-4215,0,-36224,-36224]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrll_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrll uBrrlllrlrrrrlrlrrlrrrrlrll = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrlr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrl 4 2805

def aBrrlllrlrrrrlrlrrlrrrrlrlrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrlr 7 3993

def uBrrlllrlrrrrlrlrrlrrrrlrlrl : Tree := .split 2 2409 (.split 0 1221 (.split 0 1122 (.assign 0 1 [418856,418476,291097] [0,-380,-127759]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [444315,444102,296401] [0,-213,-147914]) (.assign 1 3 [202941,240030,226012,226012,188571] [-17734,0,-14018,-14018,-32104])) (.split 8 4092 (.assign 3 5 [136796,153941,167589,163511,163511,154316,137808] [-23754,-10483,0,-4078,-4078,-10108,-22742]) (.split 3 2805 (.split 1 1617 (.assign 0 3 [225752,296188,306195,240055,164029] [-46182,-10007,0,-66140,-107905]) (.assign 0 3 [200703,291134,290717,240472,164446] [-46599,0,-417,-50662,-82856])) (.assign 3 5 [149468,149468,167589,163511,163511,141682,141682] [-10483,-10483,0,-4078,-4078,-18269,-18269]))))) (.assign 0 3 [253373,290717,328446,226012,226012] [-75073,-37729,0,-102434,-102434])) (.assign 2 6 [107752,136191,153336,160049,159741,159741,131544,131544] [-45929,-17490,-6713,0,-308,-308,-22137,-22137])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrlrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrl uBrrlllrlrrrrlrlrrlrrrrlrlrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrlrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrlr 7 3993

def aBrrlllrlrrrrlrlrrlrrrrlrlrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrlrr 9 4092

def uBrrlllrlrrrrlrlrrlrrrrlrlrrl : Tree := .assign 3 5 [130562,143833,152325,155576,155576,155576,155576] [-25014,-11743,-3251,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrlrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrrl uBrrlllrlrrrrlrlrrlrrrrlrlrrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrlrrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrlrr 9 4092

def aBrrlllrlrrrrlrlrrlrrrrlrlrrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrlrrr 6 3993

def uBrrlllrlrrrrlrlrrlrrrrlrlrrrl : Tree := .split 5 3201 (.split 0 1221 (.split 2 2409 (.split 3 2805 (.split 1 1617 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.assign 1 3 [210707,247796,240055,226012,188571] [-17734,0,-7741,-21784,-39870])) (.split 1 1617 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.assign 1 3 [202941,240030,226012,226012,188571] [-17734,0,-14018,-14018,-32104]))) (.split 3 2805 (.split 5 3102 (.assign 1 3 [186045,239013,234263,223021,198671] [-34738,0,-4750,-15992,-22112]) (.split 1 1617 (.split 2 2508 (.split 8 4092 (.assign 2 6 [108809,137248,150519,161945,161945,152750,152750,128820] [-43205,-22188,-8917,0,0,-6686,-6686,-23194]) (.split 0 1122 (.radial) (.assign 0 1 [444102,453524,283022] [-9422,0,-170502]))) (.assign 2 6 [117601,129797,146942,161945,161945,140116,140116,140116] [-38258,-26062,-8917,0,0,-15743,-15743,-15743])) (.assign 1 3 [199417,239013,234263,223021,185580] [-14743,0,-4750,-15992,-28580]))) (.assign 2 6 [103102,148686,148686,159741,159741,137912,137912,137912] [-52297,-6713,-6713,0,0,-17487,-17487,-17487]))) (.split 2 2409 (.assign 0 3 [253373,290717,328446,226012,226012] [-75073,-37729,0,-102434,-102434]) (.split 3 2805 (.assign 0 3 [228928,266272,270487,234263,175184] [-24245,-4215,0,-36224,-77989]) (.assign 2 6 [103102,148686,148686,159741,159741,137912,137912,137912] [-52297,-6713,-6713,0,0,-17487,-17487,-17487])))) (.assign 5 7 [95872,144372,151000,151000,153373,124769,124769,124769,124769] [-57501,-9001,-2373,-2373,0,-28604,-28604,-28604,-28604])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrlrrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrrrl uBrrlllrlrrrrlrlrrlrrrrlrlrrrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrlrrrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrlrrr 6 3993

def aBrrlllrlrrrrlrlrrlrrrrlrlrrrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrlrrrr 5 3201

def aBrrlllrlrrrrlrlrrlrrrrlrlrrrrll : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrlrrrrl 0 1221

def uBrrlllrlrrrrlrlrrlrrrrlrlrrrrll : Tree := .split 1 1617 (.split 3 2805 (.split 1 1518 (.radial) (.split 2 2409 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.split 1 1551 (.radial) (.split 8 4092 (.assign 2 6 [102123,130562,143833,152325,152325,152325,152325,128395] [-42780,-21763,-8492,0,0,0,0,-16508]) (.split 0 1122 (.radial) (.split 7 4092 (.split 2 2508 (.assign 1 3 [194798,243845,237360,224756,183364] [-21898,0,-6485,-19089,-33332]) (.assign 2 6 [114492,126688,143833,152325,152325,152325,135817,135817] [-33959,-21763,-8492,0,0,0,-12634,-12634])) (.split 0 1155 (.radial) (.assign 0 3 [200227,272372,268866,237769,168601] [-37888,0,-3506,-34603,-69514])))))))) (.split 8 4092 (.assign 3 5 [143833,143833,152325,155576,155576,155576,142942] [-11743,-11743,-3251,0,0,0,-12634]) (.split 2 2409 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.split 6 4092 (.assign 2 6 [95686,141270,141270,152325,152325,139691,139691,139691] [-54076,-8492,-8492,0,0,-10071,-10071,-10071]) (.split 0 1122 (.radial) (.split 2 2508 (.assign 0 1 [444102,453524,283022] [-9422,0,-170502]) (.assign 2 6 [101858,131199,131199,142254,142254,142254,142254,142254] [-40396,-11055,-11055,0,0,0,0,0]))))))) (.split 3 2805 (.assign 1 3 [201924,239013,234263,223021,185580] [-14743,0,-4750,-15992,-31087]) (.split 2 2409 (.assign 1 3 [202941,240030,226012,226012,188571] [-17734,0,-14018,-14018,-32104]) (.split 8 4092 (.assign 2 6 [98249,143833,143833,152325,152325,152325,152325,128395] [-42780,-8492,-8492,0,0,0,0,-12634]) (.split 2 2508 (.assign 1 3 [197842,237518,224756,224756,187315] [-16478,0,-12762,-12762,-27005]) (.assign 2 6 [101858,131199,131199,142254,142254,142254,142254,142254] [-40396,-11055,-11055,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrlrrrrll_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrrrrll uBrrlllrlrrrrlrlrrlrrrrlrlrrrrll = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrlrrrrlr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrlrrrrl 0 1221

def uBrrlllrlrrrrlrlrrlrrrrlrlrrrrlr : Tree := .split 1 1617 (.split 3 2805 (.assign 0 3 [228928,266272,270487,234263,175184] [-24245,-4215,0,-36224,-77989]) (.split 8 4092 (.assign 3 5 [143833,143833,152325,155576,155576,155576,142942] [-11743,-11743,-3251,0,0,0,-12634]) (.split 2 2409 (.assign 0 3 [258844,296188,333917,226012,226012] [-75073,-37729,0,-107905,-107905]) (.split 3 2904 (.assign 0 3 [228928,266272,285008,228806,197093] [-46154,-18736,0,-56202,-77989]) (.assign 2 6 [85615,137322,137322,142254,142254,142254,142254,142254] [-56639,-4932,-4932,0,0,0,0,0]))))) (.assign 0 3 [211401,268740,283483,223021,223021] [-72082,-14743,0,-60462,-60462])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrlrrrrlr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrrrrlr uBrrlllrlrrrrlrlrrlrrrrlrlrrrrlr = true := by decide

def uBrrlllrlrrrrlrlrrlrrrrlrlrrrrl : Tree := .split 0 1221 uBrrlllrlrrrrlrlrrlrrrrlrlrrrrll uBrrlllrlrrrrlrlrrlrrrrlrlrrrrlr

theorem uBrrlllrlrrrrlrlrrlrrrrlrlrrrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrrrrl uBrrlllrlrrrrlrlrrlrrrrlrlrrrrl = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrlrrrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrlrrrrll_ok,uBrrlllrlrrrrlrlrrlrrrrlrlrrrrlr_ok⟩

def aBrrlllrlrrrrlrlrrlrrrrlrlrrrrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrlrrrr 5 3201

def uBrrlllrlrrrrlrlrrlrrrrlrlrrrrr : Tree := .assign 5 7 [95872,151000,151000,151000,153373,124769,124769,124769,124769] [-57501,-2373,-2373,-2373,0,-28604,-28604,-28604,-28604]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrlrrrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrrrrr uBrrlllrlrrrrlrlrrlrrrrlrlrrrrr = true := by decide

def uBrrlllrlrrrrlrlrrlrrrrlrlrrrr : Tree := .split 5 3201 uBrrlllrlrrrrlrlrrlrrrrlrlrrrrl uBrrlllrlrrrrlrlrrlrrrrlrlrrrrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrlrrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrrrr uBrrlllrlrrrrlrlrrlrrrrlrlrrrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrlrrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrlrrrrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrlrrrrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrlrrr : Tree := .split 6 3993 uBrrlllrlrrrrlrlrrlrrrrlrlrrrl uBrrlllrlrrrrlrlrrlrrrrlrlrrrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrlrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrrr uBrrlllrlrrrrlrlrrlrrrrlrlrrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrlrrrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrlrrrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrlrr : Tree := .split 9 4092 uBrrlllrlrrrrlrlrrlrrrrlrlrrl uBrrlllrlrrrrlrlrrlrrrrlrlrrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrlrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlrr uBrrlllrlrrrrlrlrrlrrrrlrlrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrlrrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrlrrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrlr : Tree := .split 7 3993 uBrrlllrlrrrrlrlrrlrrrrlrlrl uBrrlllrlrrrrlrlrrlrrrrlrlrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrlr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrlr uBrrlllrlrrrrlrlrrlrrrrlrlr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrlrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrlrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrl : Tree := .split 4 2805 uBrrlllrlrrrrlrlrrlrrrrlrll uBrrlllrlrrrrlrlrrlrrrrlrlr

theorem uBrrlllrlrrrrlrlrrlrrrrlrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrl uBrrlllrlrrrrlrlrrlrrrrlrl = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrll_ok,uBrrlllrlrrrrlrlrrlrrrrlrlr_ok⟩

def aBrrlllrlrrrrlrlrrlrrrrlrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlr 4 3003

def aBrrlllrlrrrrlrlrrlrrrrlrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrr 9 4092

def uBrrlllrlrrrrlrlrrlrrrrlrrl : Tree := .assign 2 6 [71917,130562,152325,152325,152325,152325,152325,152325] [-80408,-21763,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrl uBrrlllrlrrrrlrlrrlrrrrlrrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrr 9 4092

def aBrrlllrlrrrrlrlrrlrrrrlrrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrrr 7 3993

def uBrrlllrlrrrrlrlrrlrrrrlrrrl : Tree := .split 2 2409 (.split 0 1221 (.split 0 1122 (.assign 0 1 [418856,418476,291097] [0,-380,-127759]) (.split 5 3201 (.split 1 1617 (.assign 0 1 [444315,444102,296401] [0,-213,-147914]) (.split 3 2805 (.split 1 1716 (.assign 0 1 [428810,426125,296401] [0,-2685,-132409]) (.assign 1 3 [214079,240055,240379,208250,208250] [-26300,-324,0,-32129,-32129])) (.assign 3 5 [148994,160049,160049,159741,159741,142254,142254] [-11055,0,0,-308,-308,-17795,-17795]))) (.split 6 3894 (.assign 3 5 [136142,164342,171408,169147,163511,146024,146024] [-31970,-3770,0,-2261,-7897,-22088,-22088]) (.assign 5 7 [95872,148030,148030,151000,153373,124769,124769,124769,124769] [-57501,-5343,-5343,-2373,0,-28604,-28604,-28604,-28604])))) (.split 3 2805 (.assign 0 2 [270687,290717,290717,210018] [0,0,0,-60669]) (.assign 3 5 [148994,160049,160049,159741,159741,142254,142254] [-11055,0,0,-308,-308,-17795,-17795]))) (.assign 2 6 [103410,131849,160049,160049,159741,159741,131544,131544] [-45929,-17490,0,0,-308,-308,-17795,-17795])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrl uBrrlllrlrrrrlrlrrlrrrrlrrrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrrrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrrr 7 3993

def aBrrlllrlrrrrlrlrrlrrrrlrrrrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrrrr 4 3201

def aBrrlllrlrrrrlrlrrlrrrrlrrrrll : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrrrrl 6 3993

def uBrrlllrlrrrrlrlrrlrrrrlrrrrll : Tree := .split 8 4092 (.assign 3 5 [131541,159741,159741,164716,157300,157300,140792] [-26738,-4975,-4975,0,-7416,-7416,-17487]) (.split 0 1221 (.split 2 2409 (.split 5 3201 (.split 0 1122 (.assign 0 1 [418856,418476,291097] [0,-380,-127759]) (.split 3 2805 (.split 1 1617 (.assign 0 1 [444315,444102,296401] [0,-213,-147914]) (.split 7 4092 (.split 1 1716 (.assign 0 1 [428810,426125,296401] [0,-2685,-132409]) (.assign 1 3 [214079,240055,240379,208250,208250] [-26300,-324,0,-32129,-32129])) (.split 1 1716 (.assign 0 1 [428810,426125,296401] [0,-2685,-132409]) (.assign 1 3 [214079,240055,240379,208250,208250] [-26300,-324,0,-32129,-32129])))) (.assign 3 5 [148686,159741,159741,171679,154192,154192,154192] [-22993,-11938,-11938,0,-17487,-17487,-17487]))) (.assign 5 7 [93499,141999,148627,151000,151000,124769,124769,124769,124769] [-57501,-9001,-2373,0,0,-26231,-26231,-26231,-26231])) (.assign 2 6 [103102,131541,159741,159741,159741,142254,142254,142254] [-56639,-28200,0,0,0,-17487,-17487,-17487])) (.split 2 2409 (.split 5 3201 (.split 3 2805 (.assign 0 2 [270687,290717,290717,210018] [0,0,0,-60669]) (.assign 3 5 [148686,159741,159741,171679,154192,154192,154192] [-22993,-11938,-11938,0,-17487,-17487,-17487])) (.assign 5 7 [93499,141999,148627,151000,151000,124769,124769,124769,124769] [-57501,-9001,-2373,0,0,-26231,-26231,-26231,-26231])) (.assign 2 6 [103102,131541,159741,159741,159741,142254,142254,142254] [-56639,-28200,0,0,0,-17487,-17487,-17487])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrll_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrll uBrrlllrlrrrrlrlrrlrrrrlrrrrll = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrrrrl 6 3993

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrrrrlr 5 3201

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrll : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrrrrlrl 0 1221

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlll : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrrrrlrll 8 4092

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlll : Tree := .split 3 2805 (.split 2 2409 (.split 1 1617 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.split 1 1716 (.assign 0 1 [426125,428744,293716] [-2619,0,-135028]) (.assign 1 3 [214079,240055,240379,208250,208250] [-26300,-324,0,-32129,-32129]))) (.assign 2 6 [102123,130562,152325,152325,152325,152325,152325,128395] [-42780,-21763,0,0,0,0,0,-16508])) (.assign 3 5 [141270,152325,152325,155576,155576,155576,142942] [-11743,-3251,-3251,0,0,0,-10071])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlll_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlll uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlll = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrrrrlrll 8 4092

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr 3 2805

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrl : Tree := .split 6 4092 (.split 2 2409 (.split 1 1617 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.split 7 4092 (.split 1 1716 (.assign 0 1 [426125,428744,293716] [-2619,0,-135028]) (.assign 1 3 [214079,240055,240379,208250,208250] [-26300,-324,0,-32129,-32129])) (.split 1 1716 (.assign 0 1 [426125,428744,293716] [-2619,0,-135028]) (.assign 1 3 [214079,240055,240379,208250,208250] [-26300,-324,0,-32129,-32129])))) (.split 8 4158 (.assign 2 6 [98882,127321,152325,152325,152325,147081,147081,135134] [-49519,-25004,0,0,0,-5244,-5244,-13267]) (.split 1 1617 (.split 7 4092 (.assign 2 6 [95686,124125,152325,152325,152325,152325,135817,135817] [-50202,-21763,0,0,0,0,-10071,-10071]) (.split 0 1122 (.radial) (.split 2 2508 (.assign 0 1 [444102,453524,283022] [-9422,0,-170502]) (.assign 2 6 [111929,124125,152325,152325,152325,142254,142254,142254] [-40396,-28200,0,0,0,-10071,-10071,-10071])))) (.split 3 2706 (.assign 1 3 [200652,240248,239393,210433,210433] [-39596,0,-855,-29815,-29815]) (.assign 2 6 [95686,133662,152325,152325,152325,142254,142254,142254] [-56639,-18663,0,0,0,-10071,-10071,-10071]))))) (.split 2 2409 (.split 1 1617 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.split 0 1122 (.assign 0 1 [418856,418476,291097] [0,-380,-127759]) (.split 1 1716 (.assign 0 1 [428810,426125,296401] [0,-2685,-132409]) (.assign 1 3 [214079,240055,240379,208250,208250] [-26300,-324,0,-32129,-32129])))) (.split 8 4158 (.assign 2 6 [93638,122077,147081,147081,147081,147081,147081,135134] [-49519,-25004,0,0,0,0,0,-8023]) (.assign 6 6 [124769,124769,126056,126056,126056,126056,126056,126056] [-1287,-1287,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrl uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr 3 2805

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrr : Tree := .split 8 4158 (.assign 3 5 [136026,147081,147081,153107,153107,153107,147026] [-15827,-6026,-6026,0,0,0,-4827]) (.split 2 2409 (.split 7 4092 (.assign 3 5 [141270,152325,152325,155576,155576,145505,145505] [-14306,-3251,-3251,0,0,-10071,-10071]) (.split 1 1617 (.assign 0 1 [444102,449193,296188] [-5091,0,-153005]) (.split 1 1716 (.assign 0 1 [426125,428744,293716] [-2619,0,-135028]) (.assign 1 3 [203638,229614,226012,207926,207926] [-25976,0,-3602,-21688,-21688])))) (.assign 2 6 [85615,131199,142254,142254,142254,142254,142254,142254] [-56639,-11055,0,0,0,0,0,0]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrr uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrr = true := by decide

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr : Tree := .split 3 2805 uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrl uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrll : Tree := .split 8 4092 uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlll uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr

theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrll_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrll uBrrlllrlrrrrlrlrrlrrrrlrrrrlrll = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrrrrlrll,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlll_ok,uBrrlllrlrrrrlrlrrlrrrrlrrrrlrllr_ok⟩

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrrrrlrl 0 1221

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrl : Box := goLeft aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr 8 4092

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrl : Tree := .split 3 2805 (.split 2 2409 (.assign 0 2 [270687,290717,290717,210018] [0,0,0,-60669]) (.assign 2 6 [102123,130562,152325,152325,152325,152325,152325,128395] [-42780,-21763,0,0,0,0,0,-16508])) (.assign 3 5 [141270,152325,152325,155576,155576,155576,142942] [-11743,-3251,-3251,0,0,0,-10071])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrl uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrl = true := by decide

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr 8 4092

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrr : Tree := .split 3 2805 (.split 2 2409 (.assign 0 2 [270687,290717,290717,210018] [0,0,0,-60669]) (.split 1 1617 (.split 8 4158 (.assign 2 6 [93638,122077,147081,147081,147081,147081,147081,135134] [-49519,-25004,0,0,0,0,0,-8023]) (.split 7 4092 (.assign 2 6 [95686,124125,152325,152325,152325,152325,135817,135817] [-50202,-21763,0,0,0,0,-10071,-10071]) (.split 6 4092 (.split 5 3102 (.assign 0 4 [131987,184769,234263,234263,168148,168148] [-56997,-4215,0,0,-20836,-20836]) (.split 3 2706 (.assign 0 2 [261481,270507,266272,243628] [-9026,0,-4235,-26879]) (.assign 2 6 [94672,132648,151311,155259,155259,145188,145188,145188] [-59573,-21597,-2934,0,0,-9057,-9057,-9057]))) (.assign 6 6 [124769,124769,126056,126056,126056,126056,126056,126056] [-1287,-1287,0,0,0,0,0,0])))) (.split 2 2508 (.split 7 4092 (.assign 2 6 [95686,124125,152325,152325,152325,152325,135817,135817] [-50202,-21763,0,0,0,0,-10071,-10071]) (.split 8 4158 (.assign 2 6 [93638,122077,147081,147081,147081,147081,147081,135134] [-49519,-25004,0,0,0,0,0,-8023]) (.split 6 4092 (.split 3 2706 (.assign 1 3 [204431,244107,243172,210513,210513] [-39676,0,-935,-33594,-33594]) (.assign 2 6 [95686,133662,152325,152325,152325,142254,142254,142254] [-56639,-18663,0,0,0,-10071,-10071,-10071])) (.assign 6 6 [124769,124769,126056,126056,126056,126056,126056,126056] [-1287,-1287,0,0,0,0,0,0])))) (.assign 2 6 [101858,114054,142254,142254,142254,142254,142254,142254] [-40396,-28200,0,0,0,0,0,0])))) (.split 8 4158 (.assign 3 5 [136026,147081,147081,153107,153107,153107,147026] [-15827,-6026,-6026,0,0,0,-4827]) (.split 2 2409 (.split 7 4092 (.assign 3 5 [141270,152325,152325,155576,155576,145505,145505] [-14306,-3251,-3251,0,0,-10071,-10071]) (.split 1 1617 (.assign 0 1 [420636,418210,298614] [0,-2426,-122022]) (.split 6 4092 (.split 5 3102 (.assign 0 4 [128835,208089,226012,226012,208139,208139] [-96988,-17734,0,0,-17684,-17684]) (.assign 3 5 [140256,151311,155259,162033,152976,152976,152976] [-21777,-10722,-6774,0,-9057,-9057,-9057])) (.assign 6 6 [124769,124769,126056,126056,126056,126056,126056,126056] [-1287,-1287,0,0,0,0,0,0])))) (.assign 2 6 [85615,131199,142254,142254,142254,142254,142254,142254] [-56639,-11055,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrr uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrr = true := by decide

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr : Tree := .split 8 4092 uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrl uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrl : Tree := .split 0 1221 uBrrlllrlrrrrlrlrrlrrrrlrrrrlrll uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr

theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrl uBrrlllrlrrrrlrlrrlrrrrlrrrrlrl = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrrrrlrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrrrlrll_ok,uBrrlllrlrrrrlrlrrlrrrrlrrrrlrlr_ok⟩

def aBrrlllrlrrrrlrlrrlrrrrlrrrrlrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrrrrlr 5 3201

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlrr : Tree := .assign 5 7 [95872,151000,151000,151000,153373,124769,124769,124769,124769] [-57501,-2373,-2373,-2373,0,-28604,-28604,-28604,-28604]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlrr uBrrlllrlrrrrlrlrrlrrrrlrrrrlrr = true := by decide

def uBrrlllrlrrrrlrlrrlrrrrlrrrrlr : Tree := .split 5 3201 uBrrlllrlrrrrlrlrrlrrrrlrrrrlrl uBrrlllrlrrrrlrlrrlrrrrlrrrrlrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrlr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrlr uBrrlllrlrrrrlrlrrlrrrrlrrrrlr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrrrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrrrlrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrrrrlrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrrrrl : Tree := .split 6 3993 uBrrlllrlrrrrlrlrrlrrrrlrrrrll uBrrlllrlrrrrlrlrrlrrrrlrrrrlr

theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrl uBrrlllrlrrrrlrlrrlrrrrlrrrrl = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrrrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrrrll_ok,uBrrlllrlrrrrlrlrrlrrrrlrrrrlr_ok⟩

def aBrrlllrlrrrrlrlrrlrrrrlrrrrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrrlrrrr 4 3201

def uBrrlllrlrrrrlrlrrlrrrrlrrrrr : Tree := .assign 4 8 [95872,95872,144372,151000,151000,151000,122396,122396,122396,122396] [-55128,-55128,-6628,0,0,0,-28604,-28604,-28604,-28604]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrlrrrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrrr uBrrlllrlrrrrlrlrrlrrrrlrrrrr = true := by decide

def uBrrlllrlrrrrlrlrrlrrrrlrrrr : Tree := .split 4 3201 uBrrlllrlrrrrlrlrrlrrrrlrrrrl uBrrlllrlrrrrlrlrrlrrrrlrrrrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrrr uBrrlllrlrrrrlrlrrlrrrrlrrrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrrrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrrrrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrrr : Tree := .split 7 3993 uBrrlllrlrrrrlrlrrlrrrrlrrrl uBrrlllrlrrrrlrlrrlrrrrlrrrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrrr uBrrlllrlrrrrlrlrrlrrrrlrrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrrrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlrr : Tree := .split 9 4092 uBrrlllrlrrrrlrlrrlrrrrlrrl uBrrlllrlrrrrlrlrrlrrrrlrrr

theorem uBrrlllrlrrrrlrlrrlrrrrlrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlrr uBrrlllrlrrrrlrlrrlrrrrlrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrlr : Tree := .split 4 3003 uBrrlllrlrrrrlrlrrlrrrrlrl uBrrlllrlrrrrlrlrrlrrrrlrr

theorem uBrrlllrlrrrrlrlrrlrrrrlr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrlr uBrrlllrlrrrrlrlrrlrrrrlr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrlrl_ok,uBrrlllrlrrrrlrlrrlrrrrlrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrrrl : Tree := .split 2 2211 uBrrlllrlrrrrlrlrrlrrrrll uBrrlllrlrrrrlrlrrlrrrrlr

theorem uBrrlllrlrrrrlrlrrlrrrrl_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrl uBrrlllrlrrrrlrlrrlrrrrl = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrll_ok,uBrrlllrlrrrrlrlrrlrrrrlr_ok⟩

def aBrrlllrlrrrrlrlrrlrrrrr : Box := goRight aBrrlllrlrrrrlrlrrlrrrr 0 1419

def uBrrlllrlrrrrlrlrrlrrrrr : Tree := .split 4 3003 (.assign 0 3 [266272,266272,297356,219367,219367] [-31084,-31084,0,-77989,-77989]) (.split 2 2211 (.split 0 1617 (.assign 0 1 [379778,369783,321498] [0,-9995,-58280]) (.assign 0 2 [311503,311503,311503,208278] [0,0,0,-103225])) (.split 9 4092 (.assign 2 6 [71917,130562,152325,152325,152325,152325,152325,152325] [-80408,-21763,0,0,0,0,0,0]) (.split 7 3993 (.split 3 2805 (.split 5 3201 (.assign 0 4 [161951,161951,234263,234263,139829,139829] [-4215,-4215,0,0,-26337,-26337]) (.split 2 2409 (.assign 0 2 [290717,290717,290717,230048] [0,0,0,-60669]) (.assign 2 6 [107180,135619,163819,167589,163511,163511,135314,135314] [-49699,-21260,-3770,0,-4078,-4078,-21565,-21565]))) (.assign 3 5 [148994,160049,160049,159741,159741,142254,142254] [-11055,0,0,-308,-308,-17795,-17795])) (.split 5 3201 (.split 6 3993 (.split 3 2805 (.assign 0 4 [161951,161951,234263,234263,139829,139829] [-4215,-4215,0,0,-26337,-26337]) (.assign 3 5 [148686,159741,159741,171679,154192,154192,154192] [-22993,-11938,-11938,0,-17487,-17487,-17487])) (.split 0 1617 (.split 3 2805 (.assign 0 4 [161951,161951,234263,234263,139829,139829] [-4215,-4215,0,0,-26337,-26337]) (.split 4 3102 (.assign 0 4 [178626,178626,223021,223021,198671,170352] [-34738,-34738,0,0,-14693,-43012]) (.split 2 2409 (.split 3 2904 (.assign 0 4 [162330,162330,233204,233204,158748,158748] [-23134,-23134,0,0,-26716,-26716]) (.assign 3 5 [137322,146202,146202,151000,151000,151000,151000] [-13678,-4798,-4798,0,0,0,0])) (.assign 2 6 [85615,131199,146202,146202,146202,146202,146202,146202] [-60587,-15003,0,0,0,0,0,0])))) (.assign 0 4 [189534,189534,223021,223021,185580,185580] [-14743,-14743,0,0,-18697,-18697]))) (.assign 5 7 [95872,144372,151000,151000,153373,124769,124769,124769,124769] [-57501,-9001,-2373,-2373,0,-28604,-28604,-28604,-28604])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrlrrrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrrr uBrrlllrlrrrrlrlrrlrrrrr = true := by decide

def uBrrlllrlrrrrlrlrrlrrrr : Tree := .split 0 1419 uBrrlllrlrrrrlrlrrlrrrrl uBrrlllrlrrrrlrlrrlrrrrr

theorem uBrrlllrlrrrrlrlrrlrrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrrr uBrrlllrlrrrrlrlrrlrrrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrrl_ok,uBrrlllrlrrrrlrlrrlrrrrr_ok⟩

def uBrrlllrlrrrrlrlrrlrrr : Tree := .split 5 3003 uBrrlllrlrrrrlrlrrlrrrl uBrrlllrlrrrrlrlrrlrrrr

theorem uBrrlllrlrrrrlrlrrlrrr_ok : check table4 aBrrlllrlrrrrlrlrrlrrr uBrrlllrlrrrrlrlrrlrrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrrl_ok,uBrrlllrlrrrrlrlrrlrrrr_ok⟩

def uBrrlllrlrrrrlrlrrlrr : Tree := .split 1 1419 uBrrlllrlrrrrlrlrrlrrl uBrrlllrlrrrrlrlrrlrrr

theorem uBrrlllrlrrrrlrlrrlrr_ok : check table4 aBrrlllrlrrrrlrlrrlrr uBrrlllrlrrrrlrlrrlrr = true := by
  rw [uBrrlllrlrrrrlrlrrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrrl_ok,uBrrlllrlrrrrlrlrrlrrr_ok⟩

def uBrrlllrlrrrrlrlrrlr : Tree := .split 8 3993 uBrrlllrlrrrrlrlrrlrl uBrrlllrlrrrrlrlrrlrr

theorem uBrrlllrlrrrrlrlrrlr_ok : check table4 aBrrlllrlrrrrlrlrrlr uBrrlllrlrrrrlrlrrlr = true := by
  rw [uBrrlllrlrrrrlrlrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrlrl_ok,uBrrlllrlrrrrlrlrrlrr_ok⟩

def uBrrlllrlrrrrlrlrrl : Tree := .split 6 3795 uBrrlllrlrrrrlrlrrll uBrrlllrlrrrrlrlrrlr

theorem uBrrlllrlrrrrlrlrrl_ok : check table4 aBrrlllrlrrrrlrlrrl uBrrlllrlrrrrlrlrrl = true := by
  rw [uBrrlllrlrrrrlrlrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrll_ok,uBrrlllrlrrrrlrlrrlr_ok⟩

def aBrrlllrlrrrrlrlrrr : Box := goRight aBrrlllrlrrrrlrlrr 3 3003

def uBrrlllrlrrrrlrlrrr : Tree := .assign 3 5 [142254,142254,142254,151000,151000,151000,151000] [-8746,-8746,-8746,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrlrrr_ok : check table4 aBrrlllrlrrrrlrlrrr uBrrlllrlrrrrlrlrrr = true := by decide

def uBrrlllrlrrrrlrlrr : Tree := .split 3 3003 uBrrlllrlrrrrlrlrrl uBrrlllrlrrrrlrlrrr

theorem uBrrlllrlrrrrlrlrr_ok : check table4 aBrrlllrlrrrrlrlrr uBrrlllrlrrrrlrlrr = true := by
  rw [uBrrlllrlrrrrlrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrrl_ok,uBrrlllrlrrrrlrlrrr_ok⟩

def uBrrlllrlrrrrlrlr : Tree := .split 7 3795 uBrrlllrlrrrrlrlrl uBrrlllrlrrrrlrlrr

theorem uBrrlllrlrrrrlrlr_ok : check table4 aBrrlllrlrrrrlrlr uBrrlllrlrrrrlrlr = true := by
  rw [uBrrlllrlrrrrlrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrlrl_ok,uBrrlllrlrrrrlrlrr_ok⟩

def uBrrlllrlrrrrlrl : Tree := .split 9 3993 uBrrlllrlrrrrlrll uBrrlllrlrrrrlrlr

theorem uBrrlllrlrrrrlrl_ok : check table4 aBrrlllrlrrrrlrl uBrrlllrlrrrrlrl = true := by
  rw [uBrrlllrlrrrrlrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrll_ok,uBrrlllrlrrrrlrlr_ok⟩

def aBrrlllrlrrrrlrr : Box := goRight aBrrlllrlrrrrlr 1 1815

def aBrrlllrlrrrrlrrl : Box := goLeft aBrrlllrlrrrrlrr 5 3003

def uBrrlllrlrrrrlrrl : Tree := .assign 1 3 [226740,226740,219367,219367,219367] [0,0,-7373,-7373,-7373]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrl_ok : check table4 aBrrlllrlrrrrlrrl uBrrlllrlrrrrlrrl = true := by decide

def aBrrlllrlrrrrlrrr : Box := goRight aBrrlllrlrrrrlrr 5 3003

def aBrrlllrlrrrrlrrrl : Box := goLeft aBrrlllrlrrrrlrrr 0 1815

def aBrrlllrlrrrrlrrrll : Box := goLeft aBrrlllrlrrrrlrrrl 3 3003

def aBrrlllrlrrrrlrrrlll : Box := goLeft aBrrlllrlrrrrlrrrll 7 3795

def uBrrlllrlrrrrlrrrlll : Tree := .split 1 2211 (.split 0 1419 (.split 4 3003 (.split 2 2211 (.split 4 2805 (.assign 0 3 [207544,287932,287932,244099,244099] [-80388,0,0,-43833,-43833]) (.assign 3 5 [150376,167521,178576,173164,173164,134823,134823] [-20769,-3624,0,-5412,-5412,-36322,-36322])) (.split 4 2805 (.assign 0 3 [189362,269750,259914,244099,244099] [-80388,0,-9836,-25651,-25651]) (.assign 3 5 [150376,167521,178576,173164,173164,134823,134823] [-20769,-3624,0,-5412,-5412,-36322,-36322]))) (.assign 3 5 [150376,178576,178576,173164,173164,142254,142254] [-28200,0,0,-5412,-5412,-36322,-36322])) (.split 4 3003 (.assign 0 3 [228830,259914,259914,219367,219367] [-31084,0,0,-40547,-40547]) (.assign 3 5 [150376,178576,178576,173164,173164,142254,142254] [-28200,0,0,-5412,-5412,-36322,-36322]))) (.assign 1 5 [174696,174696,203340,195318,195318,142678,142678] [-8501,-8501,0,-8022,-8022,-40519,-40519])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrlll_ok : check table4 aBrrlllrlrrrrlrrrlll uBrrlllrlrrrrlrrrlll = true := by decide

def aBrrlllrlrrrrlrrrllr : Box := goRight aBrrlllrlrrrrlrrrll 7 3795

def aBrrlllrlrrrrlrrrllrl : Box := goLeft aBrrlllrlrrrrlrrrllr 9 3993

def uBrrlllrlrrrrlrrrllrl : Tree := .assign 3 5 [142559,142559,160049,159741,159741,159741,159741] [-17490,-17490,0,-308,-308,-308,-308]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrl_ok : check table4 aBrrlllrlrrrrlrrrllrl uBrrlllrlrrrrlrrrllrl = true := by decide

def aBrrlllrlrrrrlrrrllrr : Box := goRight aBrrlllrlrrrrlrrrllr 9 3993

def aBrrlllrlrrrrlrrrllrrl : Box := goLeft aBrrlllrlrrrrlrrrllrr 6 3795

def aBrrlllrlrrrrlrrrllrrll : Box := goLeft aBrrlllrlrrrrlrrrllrrl 1 2211

def aBrrlllrlrrrrlrrrllrrlll : Box := goLeft aBrrlllrlrrrrlrrrllrrll 0 1419

def aBrrlllrlrrrrlrrrllrrllll : Box := goLeft aBrrlllrlrrrrlrrrllrrlll 8 3993

def uBrrlllrlrrrrlrrrllrrllll : Tree := .assign 3 5 [155674,155674,173164,176159,162736,162736,134539] [-20485,-20485,-2995,0,-13423,-13423,-41620]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrllll_ok : check table4 aBrrlllrlrrrrlrrrllrrllll uBrrlllrlrrrrlrrrllrrllll = true := by decide

def aBrrlllrlrrrrlrrrllrrlllr : Box := goRight aBrrlllrlrrrrlrrrllrrlll 8 3993

def aBrrlllrlrrrrlrrrllrrlllrl : Box := goLeft aBrrlllrlrrrrlrrrllrrlllr 4 3003

def uBrrlllrlrrrrlrrrllrrlllrl : Tree := .split 0 1221 (.split 2 2211 (.split 1 2013 (.assign 0 1 [409256,372873,336662] [0,-36383,-72594]) (.assign 1 3 [237968,237968,224981,224981,175460] [0,0,-12987,-12987,-62508])) (.split 1 2013 (.split 7 3993 (.split 3 2805 (.split 6 3597 (.assign 1 4 [160140,209770,218271,218271,186817,143452] [-30335,0,0,0,-22953,-47023]) (.split 2 2409 (.split 5 3201 (.assign 1 3 [230283,247796,240055,226012,197058] [-6645,0,-7741,-21784,-39870]) (.split 5 3300 (.assign 1 3 [224359,247796,240055,226012,180889] [-6645,0,-7741,-21784,-50115]) (.assign 5 7 [109392,134479,144372,151000,151000,122396,122396,122396,122396] [-41608,-16521,-6628,0,0,-28604,-28604,-28604,-28604]))) (.assign 2 6 [127235,155674,155674,173164,173164,152594,124397,124397] [-38782,-10343,-10343,0,0,-13423,-41620,-41620]))) (.assign 3 5 [162109,162109,173164,176159,162736,140907,140907] [-9708,-9708,-2995,0,-13423,-30910,-30910])) (.split 4 2805 (.assign 0 3 [194807,276251,265359,245155,245155] [-81444,0,-10892,-31096,-31096]) (.split 6 3597 (.assign 1 4 [153863,203493,211994,211994,186817,143452] [-30335,0,0,0,-16676,-40746]) (.split 5 3201 (.assign 1 3 [216535,234048,223021,223021,194067] [-3654,0,-11027,-11027,-26122]) (.split 3 2805 (.split 5 3300 (.assign 1 3 [215576,239013,234263,223021,177898] [-3654,0,-4750,-15992,-41332]) (.assign 5 7 [109392,134479,151000,151000,151000,122396,122396,122396,122396] [-41608,-16521,0,0,0,-28604,-28604,-28604,-28604])) (.assign 3 5 [155624,155624,173745,179876,155451,155451,155451] [-24252,-24252,-6131,0,-24425,-24425,-24425])))))) (.assign 1 4 [173887,203493,211994,211994,186817,115928] [-11357,0,0,0,-16676,-69316]))) (.assign 0 3 [191486,259914,259914,219367,219367] [-68428,0,0,-40547,-40547])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrlllrl_ok : check table4 aBrrlllrlrrrrlrrrllrrlllrl uBrrlllrlrrrrlrrrllrrlllrl = true := by decide

def aBrrlllrlrrrrlrrrllrrlllrr : Box := goRight aBrrlllrlrrrrlrrrllrrlllr 4 3003

def aBrrlllrlrrrrlrrrllrrlllrrl : Box := goLeft aBrrlllrlrrrrlrrrllrrlllrr 7 3993

def uBrrlllrlrrrrlrrrllrrlllrrl : Tree := .assign 3 5 [144964,173164,173164,176159,162736,145249,145249] [-31195,-2995,-2995,0,-13423,-30910,-30910]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrlllrrl_ok : check table4 aBrrlllrlrrrrlrrrllrrlllrrl uBrrlllrlrrrrlrrrllrrlllrrl = true := by decide

def aBrrlllrlrrrrlrrrllrrlllrrr : Box := goRight aBrrlllrlrrrrlrrrllrrlllrr 7 3993

def aBrrlllrlrrrrlrrrllrrlllrrrl : Box := goLeft aBrrlllrlrrrrlrrrllrrlllrrr 2 2211

def uBrrlllrlrrrrlrrrllrrlllrrrl : Tree := .split 2 2013 (.assign 0 1 [403102,359678,359678] [0,-43424,-43424]) (.split 0 1221 (.split 5 3201 (.assign 1 3 [213640,224981,227551,204324,204324] [-13911,-2570,0,-23227,-23227]) (.split 6 3597 (.split 1 2013 (.assign 0 1 [409256,372873,336662] [0,-36383,-72594]) (.assign 1 4 [183482,183482,203340,195318,195318,164298] [-19858,-19858,0,-8022,-8022,-39042])) (.split 7 4092 (.assign 3 5 [138479,166679,173745,176022,159758,149687,149687] [-35633,-7433,-2277,0,-16264,-24425,-24425]) (.split 4 3201 (.split 8 4158 (.assign 3 5 [139400,167600,173745,178119,157600,157600,149577] [-35523,-10519,-4374,0,-20519,-20519,-25346]) (.split 3 2805 (.split 1 2013 (.assign 0 1 [409256,372873,336662] [0,-36383,-72594]) (.assign 1 3 [244099,244099,250595,208250,181956] [-6496,-6496,0,-42345,-68639])) (.assign 3 5 [155624,166679,173745,179876,155451,155451,155451] [-24252,-13197,-6131,0,-24425,-24425,-24425]))) (.assign 4 8 [93499,93499,132106,151000,151000,151000,124769,124769,124769,124769] [-57501,-57501,-18894,0,0,0,-26231,-26231,-26231,-26231]))))) (.split 3 2805 (.split 6 3597 (.split 1 2013 (.assign 0 2 [266198,300279,300279,210018] [0,0,0,-56180]) (.assign 1 4 [184543,184543,205462,196379,196379,165359] [-20919,-20919,0,-9083,-9083,-40103])) (.split 3 2706 (.assign 0 2 [270363,287932,287932,234602] [0,0,0,-35761]) (.assign 3 5 [154501,173164,173164,186361,155451,155451,155451] [-31860,-13197,-13197,0,-30910,-30910,-30910]))) (.assign 3 5 [162109,173164,173164,184410,153500,153500,153500] [-22301,-11246,-11246,0,-30910,-30910,-30910])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrlllrrrl_ok : check table4 aBrrlllrlrrrrlrrrllrrlllrrrl uBrrlllrlrrrrlrrrllrrlllrrrl = true := by decide

def aBrrlllrlrrrrlrrrllrrlllrrrr : Box := goRight aBrrlllrlrrrrlrrrllrrlllrrr 2 2211

def uBrrlllrlrrrrlrrrllrrlllrrrr : Tree := .split 5 3201 (.assign 1 3 [209110,226623,223021,207926,207926] [-17513,0,-3602,-18697,-18697]) (.split 0 1221 (.split 2 2409 (.split 6 3597 (.split 4 3201 (.assign 1 4 [149458,199088,204324,204324,186817,143452] [-30335,0,0,0,-12271,-36341]) (.assign 3 5 [145907,181173,181173,185353,153500,153500,153500] [-39446,-4180,-4180,0,-31853,-31853,-31853])) (.split 7 4092 (.assign 3 5 [138479,166679,173745,176022,159758,149687,149687] [-35633,-7433,-2277,0,-16264,-24425,-24425]) (.split 4 3201 (.split 8 4158 (.assign 3 5 [139400,167600,173745,178119,157600,157600,149577] [-35523,-10519,-4374,0,-20519,-20519,-25346]) (.split 3 2805 (.split 5 3300 (.assign 1 3 [216618,240055,240379,208250,192081] [-17837,-324,0,-32129,-42374]) (.assign 5 7 [105732,130819,149713,151000,151000,126056,126056,126056,126056] [-45268,-20181,-1287,0,0,-24944,-24944,-24944,-24944])) (.assign 3 5 [155624,166679,173745,179876,155451,155451,155451] [-24252,-13197,-6131,0,-24425,-24425,-24425]))) (.assign 4 8 [93499,93499,132106,151000,151000,151000,124769,124769,124769,124769] [-57501,-57501,-18894,0,0,0,-26231,-26231,-26231,-26231])))) (.assign 2 6 [110040,138479,166679,173745,173745,142835,142835,142835] [-57220,-28781,-581,0,0,-24425,-24425,-24425])) (.split 2 2409 (.split 6 3597 (.split 4 3201 (.assign 1 4 [149458,199088,204324,204324,186817,143452] [-30335,0,0,0,-12271,-36341]) (.assign 3 5 [145907,181173,181173,185353,153500,153500,153500] [-39446,-4180,-4180,0,-31853,-31853,-31853])) (.split 7 4092 (.assign 3 5 [138479,166679,173745,176022,159758,149687,149687] [-35633,-7433,-2277,0,-16264,-24425,-24425]) (.split 4 3201 (.split 8 4158 (.assign 3 5 [139400,167600,173745,178119,157600,157600,149577] [-35523,-10519,-4374,0,-20519,-20519,-25346]) (.split 3 2805 (.split 3 2706 (.assign 0 2 [262515,274491,274491,234602] [0,0,0,-27913]) (.assign 3 5 [148016,166679,173745,179876,155451,155451,155451] [-31860,-13197,-6131,0,-24425,-24425,-24425])) (.assign 3 5 [155624,166679,173745,179876,155451,155451,155451] [-24252,-13197,-6131,0,-24425,-24425,-24425]))) (.assign 4 8 [93499,93499,132106,151000,151000,151000,124769,124769,124769,124769] [-57501,-57501,-18894,0,0,0,-26231,-26231,-26231,-26231])))) (.assign 2 6 [110040,138479,166679,173745,173745,142835,142835,142835] [-57220,-28781,-581,0,0,-24425,-24425,-24425])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrlllrrrr_ok : check table4 aBrrlllrlrrrrlrrrllrrlllrrrr uBrrlllrlrrrrlrrrllrrlllrrrr = true := by decide

def uBrrlllrlrrrrlrrrllrrlllrrr : Tree := .split 2 2211 uBrrlllrlrrrrlrrrllrrlllrrrl uBrrlllrlrrrrlrrrllrrlllrrrr

theorem uBrrlllrlrrrrlrrrllrrlllrrr_ok : check table4 aBrrlllrlrrrrlrrrllrrlllrrr uBrrlllrlrrrrlrrrllrrlllrrr = true := by
  rw [uBrrlllrlrrrrlrrrllrrlllrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrlllrrrl_ok,uBrrlllrlrrrrlrrrllrrlllrrrr_ok⟩

def uBrrlllrlrrrrlrrrllrrlllrr : Tree := .split 7 3993 uBrrlllrlrrrrlrrrllrrlllrrl uBrrlllrlrrrrlrrrllrrlllrrr

theorem uBrrlllrlrrrrlrrrllrrlllrr_ok : check table4 aBrrlllrlrrrrlrrrllrrlllrr uBrrlllrlrrrrlrrrllrrlllrr = true := by
  rw [uBrrlllrlrrrrlrrrllrrlllrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrlllrrl_ok,uBrrlllrlrrrrlrrrllrrlllrrr_ok⟩

def uBrrlllrlrrrrlrrrllrrlllr : Tree := .split 4 3003 uBrrlllrlrrrrlrrrllrrlllrl uBrrlllrlrrrrlrrrllrrlllrr

theorem uBrrlllrlrrrrlrrrllrrlllr_ok : check table4 aBrrlllrlrrrrlrrrllrrlllr uBrrlllrlrrrrlrrrllrrlllr = true := by
  rw [uBrrlllrlrrrrlrrrllrrlllr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrlllrl_ok,uBrrlllrlrrrrlrrrllrrlllrr_ok⟩

def uBrrlllrlrrrrlrrrllrrlll : Tree := .split 8 3993 uBrrlllrlrrrrlrrrllrrllll uBrrlllrlrrrrlrrrllrrlllr

theorem uBrrlllrlrrrrlrrrllrrlll_ok : check table4 aBrrlllrlrrrrlrrrllrrlll uBrrlllrlrrrrlrrrllrrlll = true := by
  rw [uBrrlllrlrrrrlrrrllrrlll,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrllll_ok,uBrrlllrlrrrrlrrrllrrlllr_ok⟩

def aBrrlllrlrrrrlrrrllrrllr : Box := goRight aBrrlllrlrrrrlrrrllrrll 0 1419

def uBrrlllrlrrrrlrrrllrrllr : Tree := .split 4 3003 (.assign 0 3 [228830,259914,259914,219367,219367] [-31084,0,0,-40547,-40547]) (.split 2 2211 (.split 3 2805 (.assign 0 2 [273881,287932,287932,230048] [0,0,0,-43833]) (.assign 3 5 [162109,173164,173164,184410,153500,153500,153500] [-22301,-11246,-11246,0,-30910,-30910,-30910])) (.split 5 3201 (.assign 0 4 [154311,209110,223021,223021,194067,194067] [-58453,-3654,0,0,-18697,-18697]) (.split 8 3993 (.assign 2 5 [124828,169806,187296,187877,173745,153175,153175] [-55902,-10924,-581,0,-14132,-27555,-27555]) (.split 7 3993 (.assign 3 5 [139254,167454,174520,173745,163511,146024,146024] [-31970,-3770,0,-775,-11009,-25200,-25200]) (.split 6 3597 (.split 4 3201 (.assign 1 4 [149458,199088,204324,204324,186817,143452] [-30335,0,0,0,-12271,-36341]) (.assign 3 5 [145907,181173,181173,185353,153500,153500,153500] [-39446,-4180,-4180,0,-31853,-31853,-31853])) (.split 7 4092 (.assign 3 5 [138479,166679,173745,176022,159758,149687,149687] [-35633,-7433,-2277,0,-16264,-24425,-24425]) (.split 4 3201 (.split 3 2805 (.assign 0 3 [214951,269750,259914,244099,149665] [-14051,0,-9836,-25651,-79337]) (.assign 3 5 [155624,166679,173745,179876,155451,155451,155451] [-24252,-13197,-6131,0,-24425,-24425,-24425])) (.assign 4 8 [93499,93499,132106,151000,151000,151000,124769,124769,124769,124769] [-57501,-57501,-18894,0,0,0,-26231,-26231,-26231,-26231]))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrllr_ok : check table4 aBrrlllrlrrrrlrrrllrrllr uBrrlllrlrrrrlrrrllrrllr = true := by decide

def uBrrlllrlrrrrlrrrllrrll : Tree := .split 0 1419 uBrrlllrlrrrrlrrrllrrlll uBrrlllrlrrrrlrrrllrrllr

theorem uBrrlllrlrrrrlrrrllrrll_ok : check table4 aBrrlllrlrrrrlrrrllrrll uBrrlllrlrrrrlrrrllrrll = true := by
  rw [uBrrlllrlrrrrlrrrllrrll,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrlll_ok,uBrrlllrlrrrrlrrrllrrllr_ok⟩

def aBrrlllrlrrrrlrrrllrrlr : Box := goRight aBrrlllrlrrrrlrrrllrrl 1 2211

def uBrrlllrlrrrrlrrrllrrlr : Tree := .assign 1 4 [194839,194839,203340,195318,195318,142678] [-8501,-8501,0,-8022,-8022,-60662]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrlr_ok : check table4 aBrrlllrlrrrrlrrrllrrlr uBrrlllrlrrrrlrrrllrrlr = true := by decide

def uBrrlllrlrrrrlrrrllrrl : Tree := .split 1 2211 uBrrlllrlrrrrlrrrllrrll uBrrlllrlrrrrlrrrllrrlr

theorem uBrrlllrlrrrrlrrrllrrl_ok : check table4 aBrrlllrlrrrrlrrrllrrl uBrrlllrlrrrrlrrrllrrl = true := by
  rw [uBrrlllrlrrrrlrrrllrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrll_ok,uBrrlllrlrrrrlrrrllrrlr_ok⟩

def aBrrlllrlrrrrlrrrllrrr : Box := goRight aBrrlllrlrrrrlrrrllrr 6 3795

def aBrrlllrlrrrrlrrrllrrrl : Box := goLeft aBrrlllrlrrrrlrrrllrrr 5 3201

def uBrrlllrlrrrrlrrrllrrrl : Tree := .split 0 1419 (.split 1 2211 (.split 2 2211 (.split 2 2013 (.assign 0 1 [403102,359678,359678] [0,-43424,-43424]) (.assign 1 3 [213640,224981,227551,204324,204324] [-13911,-2570,0,-23227,-23227])) (.assign 1 3 [209110,226623,223021,207926,207926] [-17513,0,-3602,-18697,-18697])) (.assign 1 3 [226623,226623,223021,207926,207926] [0,0,-3602,-18697,-18697])) (.assign 0 4 [164568,219367,219367,219367,190413,190413] [-54799,0,0,0,-28954,-28954])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrrl_ok : check table4 aBrrlllrlrrrrlrrrllrrrl uBrrlllrlrrrrlrrrllrrrl = true := by decide

def aBrrlllrlrrrrlrrrllrrrr : Box := goRight aBrrlllrlrrrrlrrrllrrr 5 3201

def aBrrlllrlrrrrlrrrllrrrrl : Box := goLeft aBrrlllrlrrrrlrrrllrrrr 0 1419

def uBrrlllrlrrrrlrrrllrrrrl : Tree := .split 6 3993 (.split 4 3003 (.split 1 2211 (.split 2 2211 (.split 5 3300 (.split 8 3993 (.split 2 2013 (.assign 0 1 [403102,359678,359678] [0,-43424,-43424]) (.assign 1 3 [223145,237968,224981,224981,179858] [-5614,0,-12987,-12987,-48901])) (.split 2 2013 (.assign 0 1 [403102,359678,359678] [0,-43424,-43424]) (.assign 1 3 [223145,237968,224981,224981,179858] [-5614,0,-12987,-12987,-48901]))) (.assign 5 7 [116020,151000,151000,151000,157628,122396,122396,122396,122396] [-41608,-6628,-6628,-6628,0,-35232,-35232,-35232,-35232])) (.split 5 3300 (.assign 1 3 [210611,234048,223021,223021,177898] [-3654,0,-11027,-11027,-36367]) (.assign 5 7 [116020,151000,151000,151000,157628,122396,122396,122396,122396] [-41608,-6628,-6628,-6628,0,-35232,-35232,-35232,-35232]))) (.assign 1 3 [234048,234048,223021,223021,186817] [0,0,-11027,-11027,-47231])) (.split 7 3993 (.split 2 2211 (.split 6 3894 (.assign 3 5 [136142,164342,171408,169147,163511,146024,146024] [-31970,-3770,0,-2261,-7897,-22088,-22088]) (.assign 5 7 [98842,151000,151000,151000,153970,122396,122396,122396,122396] [-55128,-2970,-2970,-2970,0,-31574,-31574,-31574,-31574])) (.split 8 3993 (.assign 3 5 [135619,163819,167589,163511,163511,163511,135314] [-21260,-3770,0,-4078,-4078,-4078,-21565]) (.split 1 2211 (.split 6 3894 (.assign 3 5 [136142,164342,171408,169147,163511,146024,146024] [-31970,-3770,0,-2261,-7897,-22088,-22088]) (.assign 5 7 [95872,148030,148030,151000,151000,122396,122396,122396,122396] [-55128,-2970,-2970,0,0,-28604,-28604,-28604,-28604])) (.split 4 3201 (.assign 1 3 [226623,226623,223021,207926,186817] [0,0,-3602,-18697,-39806]) (.assign 4 8 [95872,95872,144372,144372,151000,151000,115768,115768,115768,115768] [-48500,-48500,0,0,0,0,-28604,-28604,-28604,-28604]))))) (.assign 5 7 [95872,144372,151000,151000,151000,122396,122396,122396,122396] [-55128,-6628,0,0,0,-28604,-28604,-28604,-28604]))) (.assign 5 7 [95872,151000,151000,151000,151000,122396,122396,122396,122396] [-55128,0,0,0,0,-28604,-28604,-28604,-28604])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrrrl_ok : check table4 aBrrlllrlrrrrlrrrllrrrrl uBrrlllrlrrrrlrrrllrrrrl = true := by decide

def aBrrlllrlrrrrlrrrllrrrrr : Box := goRight aBrrlllrlrrrrlrrrllrrrr 0 1419

def uBrrlllrlrrrrlrrrllrrrrr : Tree := .split 4 3003 (.assign 0 3 [213112,244196,244196,219367,219367] [-31084,0,0,-24829,-24829]) (.split 2 2211 (.split 7 3993 (.split 8 3993 (.assign 3 5 [135619,163819,167589,163511,163511,163511,135314] [-21260,-3770,0,-4078,-4078,-4078,-21565]) (.split 3 2805 (.assign 0 2 [273881,287932,287932,230048] [0,0,0,-43833]) (.assign 3 5 [149468,160523,167589,163511,163511,146024,146024] [-14825,-3770,0,-4078,-4078,-18269,-18269]))) (.assign 5 7 [95872,144372,151000,151000,151000,122396,122396,122396,122396] [-55128,-6628,0,0,0,-28604,-28604,-28604,-28604])) (.split 7 3993 (.split 1 2211 (.split 6 3894 (.assign 3 5 [136142,164342,171408,169147,163511,146024,146024] [-31970,-3770,0,-2261,-7897,-22088,-22088]) (.assign 5 7 [98842,151000,151000,151000,153970,122396,122396,122396,122396] [-55128,-2970,-2970,-2970,0,-31574,-31574,-31574,-31574])) (.split 4 3201 (.assign 1 3 [226623,226623,223021,207926,186817] [0,0,-3602,-18697,-39806]) (.assign 4 8 [102500,102500,151000,151000,151000,151000,115768,115768,115768,115768] [-48500,-48500,0,0,0,0,-35232,-35232,-35232,-35232]))) (.assign 5 7 [95872,144372,151000,151000,151000,122396,122396,122396,122396] [-55128,-6628,0,0,0,-28604,-28604,-28604,-28604])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrllrrrrr_ok : check table4 aBrrlllrlrrrrlrrrllrrrrr uBrrlllrlrrrrlrrrllrrrrr = true := by decide

def uBrrlllrlrrrrlrrrllrrrr : Tree := .split 0 1419 uBrrlllrlrrrrlrrrllrrrrl uBrrlllrlrrrrlrrrllrrrrr

theorem uBrrlllrlrrrrlrrrllrrrr_ok : check table4 aBrrlllrlrrrrlrrrllrrrr uBrrlllrlrrrrlrrrllrrrr = true := by
  rw [uBrrlllrlrrrrlrrrllrrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrrrl_ok,uBrrlllrlrrrrlrrrllrrrrr_ok⟩

def uBrrlllrlrrrrlrrrllrrr : Tree := .split 5 3201 uBrrlllrlrrrrlrrrllrrrl uBrrlllrlrrrrlrrrllrrrr

theorem uBrrlllrlrrrrlrrrllrrr_ok : check table4 aBrrlllrlrrrrlrrrllrrr uBrrlllrlrrrrlrrrllrrr = true := by
  rw [uBrrlllrlrrrrlrrrllrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrrl_ok,uBrrlllrlrrrrlrrrllrrrr_ok⟩

def uBrrlllrlrrrrlrrrllrr : Tree := .split 6 3795 uBrrlllrlrrrrlrrrllrrl uBrrlllrlrrrrlrrrllrrr

theorem uBrrlllrlrrrrlrrrllrr_ok : check table4 aBrrlllrlrrrrlrrrllrr uBrrlllrlrrrrlrrrllrr = true := by
  rw [uBrrlllrlrrrrlrrrllrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrrl_ok,uBrrlllrlrrrrlrrrllrrr_ok⟩

def uBrrlllrlrrrrlrrrllr : Tree := .split 9 3993 uBrrlllrlrrrrlrrrllrl uBrrlllrlrrrrlrrrllrr

theorem uBrrlllrlrrrrlrrrllr_ok : check table4 aBrrlllrlrrrrlrrrllr uBrrlllrlrrrrlrrrllr = true := by
  rw [uBrrlllrlrrrrlrrrllr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrllrl_ok,uBrrlllrlrrrrlrrrllrr_ok⟩

def uBrrlllrlrrrrlrrrll : Tree := .split 7 3795 uBrrlllrlrrrrlrrrlll uBrrlllrlrrrrlrrrllr

theorem uBrrlllrlrrrrlrrrll_ok : check table4 aBrrlllrlrrrrlrrrll uBrrlllrlrrrrlrrrll = true := by
  rw [uBrrlllrlrrrrlrrrll,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrlll_ok,uBrrlllrlrrrrlrrrllr_ok⟩

def aBrrlllrlrrrrlrrrlr : Box := goRight aBrrlllrlrrrrlrrrl 3 3003

def uBrrlllrlrrrrlrrrlr : Tree := .assign 3 5 [142254,142254,142254,151000,151000,151000,151000] [-8746,-8746,-8746,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrlr_ok : check table4 aBrrlllrlrrrrlrrrlr uBrrlllrlrrrrlrrrlr = true := by decide

def uBrrlllrlrrrrlrrrl : Tree := .split 3 3003 uBrrlllrlrrrrlrrrll uBrrlllrlrrrrlrrrlr

theorem uBrrlllrlrrrrlrrrl_ok : check table4 aBrrlllrlrrrrlrrrl uBrrlllrlrrrrlrrrl = true := by
  rw [uBrrlllrlrrrrlrrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrll_ok,uBrrlllrlrrrrlrrrlr_ok⟩

def aBrrlllrlrrrrlrrrr : Box := goRight aBrrlllrlrrrrlrrr 0 1815

def uBrrlllrlrrrrlrrrr : Tree := .split 3 3003 (.assign 0 4 [219367,219367,219367,219367,156482,156482] [0,0,0,0,-62885,-62885]) (.assign 3 5 [142254,142254,142254,151000,151000,151000,151000] [-8746,-8746,-8746,0,0,0,0])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrlrrrr_ok : check table4 aBrrlllrlrrrrlrrrr uBrrlllrlrrrrlrrrr = true := by decide

def uBrrlllrlrrrrlrrr : Tree := .split 0 1815 uBrrlllrlrrrrlrrrl uBrrlllrlrrrrlrrrr

theorem uBrrlllrlrrrrlrrr_ok : check table4 aBrrlllrlrrrrlrrr uBrrlllrlrrrrlrrr = true := by
  rw [uBrrlllrlrrrrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrrl_ok,uBrrlllrlrrrrlrrrr_ok⟩

def uBrrlllrlrrrrlrr : Tree := .split 5 3003 uBrrlllrlrrrrlrrl uBrrlllrlrrrrlrrr

theorem uBrrlllrlrrrrlrr_ok : check table4 aBrrlllrlrrrrlrr uBrrlllrlrrrrlrr = true := by
  rw [uBrrlllrlrrrrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrrl_ok,uBrrlllrlrrrrlrrr_ok⟩

def uBrrlllrlrrrrlr : Tree := .split 1 1815 uBrrlllrlrrrrlrl uBrrlllrlrrrrlrr

theorem uBrrlllrlrrrrlr_ok : check table4 aBrrlllrlrrrrlr uBrrlllrlrrrrlr = true := by
  rw [uBrrlllrlrrrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrlrl_ok,uBrrlllrlrrrrlrr_ok⟩

def uBrrlllrlrrrrl : Tree := .split 8 3795 uBrrlllrlrrrrll uBrrlllrlrrrrlr

theorem uBrrlllrlrrrrl_ok : check table4 aBrrlllrlrrrrl uBrrlllrlrrrrl = true := by
  rw [uBrrlllrlrrrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrll_ok,uBrrlllrlrrrrlr_ok⟩

def aBrrlllrlrrrrr : Box := goRight aBrrlllrlrrrr 5 3399

def aBrrlllrlrrrrrl : Box := goLeft aBrrlllrlrrrrr 6 3795

def aBrrlllrlrrrrrll : Box := goLeft aBrrlllrlrrrrrl 1 1815

def aBrrlllrlrrrrrlll : Box := goLeft aBrrlllrlrrrrrll 8 3795

def uBrrlllrlrrrrrlll : Tree := .assign 3 5 [162821,162821,167752,167752,167752,167752,118985] [-4931,-4931,0,0,0,0,-48767]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrlll_ok : check table4 aBrrlllrlrrrrrlll uBrrlllrlrrrrrlll = true := by decide

def aBrrlllrlrrrrrllr : Box := goRight aBrrlllrlrrrrrll 8 3795

def aBrrlllrlrrrrrllrl : Box := goLeft aBrrlllrlrrrrrllr 7 3795

def uBrrlllrlrrrrrllrl : Tree := .split 5 3597 (.split 1 1419 (.split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 4 3003 (.split 2 2409 (.assign 0 1 [448639,448639,291097] [0,0,-157542]) (.assign 2 6 [138090,166529,166529,175168,171460,171460,122693,122693] [-37078,-8639,-8639,0,-3708,-3708,-52475,-52475])) (.assign 3 5 [135722,163922,175168,171460,171460,142254,142254] [-28200,0,0,-3708,-3708,-21668,-21668]))) (.split 3 3003 (.split 0 1419 (.split 2 2211 (.assign 0 1 [407363,388835,330031] [0,-18528,-77332]) (.split 4 3003 (.split 4 2805 (.assign 0 3 [199935,266272,270487,234263,234263] [-70552,-4215,0,-36224,-36224]) (.assign 3 5 [135722,152867,175168,171460,171460,133119,133119] [-19065,-1920,0,-3708,-3708,-21668,-21668])) (.assign 3 5 [135722,163922,175168,171460,171460,142254,142254] [-28200,0,0,-3708,-3708,-21668,-21668]))) (.split 4 3003 (.assign 0 3 [266272,266272,297356,219367,219367] [-31084,-31084,0,-77989,-77989]) (.assign 3 5 [135722,163922,175168,171460,171460,142254,142254] [-28200,0,0,-3708,-3708,-21668,-21668]))) (.assign 3 5 [163922,163922,175168,171460,171460,142254,142254] [0,0,0,-3708,-3708,-21668,-21668]))) (.assign 5 7 [141107,141107,141107,151000,151000,115768,115768,115768,115768] [-9893,-9893,-9893,0,0,-35232,-35232,-35232,-35232])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrllrl_ok : check table4 aBrrlllrlrrrrrllrl uBrrlllrlrrrrrllrl = true := by decide

def aBrrlllrlrrrrrllrr : Box := goRight aBrrlllrlrrrrrllr 7 3795

def aBrrlllrlrrrrrllrrl : Box := goLeft aBrrlllrlrrrrrllrr 8 3993

def uBrrlllrlrrrrrllrrl : Tree := .assign 3 5 [147267,147267,167752,167752,162736,162736,134539] [-20485,-20485,0,0,-5016,-5016,-33213]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrllrrl_ok : check table4 aBrrlllrlrrrrrllrrl uBrrlllrlrrrrrllrrl = true := by decide

def aBrrlllrlrrrrrllrrr : Box := goRight aBrrlllrlrrrrrllrr 8 3993

def aBrrlllrlrrrrrllrrrl : Box := goLeft aBrrlllrlrrrrrllrrr 1 1419

def uBrrlllrlrrrrrllrrrl : Tree := .split 2 2211 (.assign 0 1 [448639,448639,330031] [0,0,-118608]) (.split 4 3003 (.split 9 4092 (.assign 2 6 [79911,138556,138556,167752,167752,135493,135493,135493] [-63576,-4931,-4931,0,0,-7994,-7994,-7994]) (.split 7 3993 (.split 2 2409 (.assign 0 1 [448639,448639,291097] [0,0,-157542]) (.assign 2 6 [118828,147267,147267,167752,167752,147182,118985,118985] [-33370,-4931,-4931,0,0,-5016,-33213,-33213])) (.assign 5 7 [119681,119681,151000,151000,153373,124769,124769,124769,124769] [-33692,-33692,-2373,-2373,0,-28604,-28604,-28604,-28604]))) (.split 7 3993 (.assign 3 5 [128306,156506,167752,167752,162736,145249,145249] [-31195,-2995,0,0,-5016,-14252,-14252]) (.assign 5 7 [119681,119681,151000,151000,151000,122396,122396,122396,122396] [-31319,-31319,0,0,0,-28604,-28604,-28604,-28604])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrllrrrl_ok : check table4 aBrrlllrlrrrrrllrrrl uBrrlllrlrrrrrllrrrl = true := by decide

def aBrrlllrlrrrrrllrrrr : Box := goRight aBrrlllrlrrrrrllrrr 1 1419

def uBrrlllrlrrrrrllrrrr : Tree := .split 3 3003 (.split 0 1419 (.split 2 2211 (.assign 0 1 [407363,388835,330031] [0,-18528,-77332]) (.split 4 3003 (.split 9 4092 (.assign 2 6 [79911,138556,138556,167752,167752,135493,135493,135493] [-63576,-4931,-4931,0,0,-7994,-7994,-7994]) (.split 7 3993 (.split 2 2409 (.split 0 1221 (.split 0 1122 (.assign 0 1 [418856,418476,291097] [0,-380,-127759]) (.split 6 3597 (.split 4 2805 (.assign 0 3 [254542,290717,300724,240055,240055] [-46182,-10007,0,-60669,-60669]) (.split 3 2805 (.split 1 1617 (.assign 0 3 [225752,296188,306195,240055,164029] [-46182,-10007,0,-66140,-107905]) (.assign 0 3 [200703,291134,290717,240472,164446] [-46599,0,-417,-50662,-82856])) (.assign 3 5 [154685,154685,176986,176986,164655,142826,142826] [-11627,-11627,0,0,-12331,-23486,-23486]))) (.assign 5 7 [119681,134479,144372,151000,153373,124769,124769,124769,124769] [-33692,-18894,-9001,-2373,0,-28604,-28604,-28604,-28604]))) (.assign 0 3 [253373,290717,328446,226012,226012] [-75073,-37729,0,-102434,-102434])) (.assign 2 6 [118828,147267,147267,167752,167752,147182,118985,118985] [-33370,-4931,-4931,0,0,-5016,-33213,-33213])) (.assign 5 7 [119681,119681,151000,151000,153373,124769,124769,124769,124769] [-33692,-33692,-2373,-2373,0,-28604,-28604,-28604,-28604]))) (.split 7 3993 (.assign 3 5 [128306,156506,167752,167752,162736,145249,145249] [-31195,-2995,0,0,-5016,-14252,-14252]) (.assign 5 7 [119681,119681,151000,151000,151000,122396,122396,122396,122396] [-31319,-31319,0,0,0,-28604,-28604,-28604,-28604])))) (.split 4 3003 (.assign 0 3 [266272,266272,297356,219367,219367] [-31084,-31084,0,-77989,-77989]) (.split 2 2211 (.split 7 3993 (.assign 3 5 [128306,156506,167752,167752,162736,145249,145249] [-31195,-2995,0,0,-5016,-14252,-14252]) (.assign 5 7 [119681,119681,151000,151000,151000,122396,122396,122396,122396] [-31319,-31319,0,0,0,-28604,-28604,-28604,-28604])) (.split 7 3993 (.assign 3 5 [128306,156506,167752,167752,162736,145249,145249] [-31195,-2995,0,0,-5016,-14252,-14252]) (.assign 5 7 [119681,119681,151000,151000,151000,122396,122396,122396,122396] [-31319,-31319,0,0,0,-28604,-28604,-28604,-28604]))))) (.assign 3 5 [156506,156506,167752,167752,153500,153500,153500] [-11246,-11246,0,0,-14252,-14252,-14252])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrllrrrr_ok : check table4 aBrrlllrlrrrrrllrrrr uBrrlllrlrrrrrllrrrr = true := by decide

def uBrrlllrlrrrrrllrrr : Tree := .split 1 1419 uBrrlllrlrrrrrllrrrl uBrrlllrlrrrrrllrrrr

theorem uBrrlllrlrrrrrllrrr_ok : check table4 aBrrlllrlrrrrrllrrr uBrrlllrlrrrrrllrrr = true := by
  rw [uBrrlllrlrrrrrllrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrllrrrl_ok,uBrrlllrlrrrrrllrrrr_ok⟩

def uBrrlllrlrrrrrllrr : Tree := .split 8 3993 uBrrlllrlrrrrrllrrl uBrrlllrlrrrrrllrrr

theorem uBrrlllrlrrrrrllrr_ok : check table4 aBrrlllrlrrrrrllrr uBrrlllrlrrrrrllrr = true := by
  rw [uBrrlllrlrrrrrllrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrllrrl_ok,uBrrlllrlrrrrrllrrr_ok⟩

def uBrrlllrlrrrrrllr : Tree := .split 7 3795 uBrrlllrlrrrrrllrl uBrrlllrlrrrrrllrr

theorem uBrrlllrlrrrrrllr_ok : check table4 aBrrlllrlrrrrrllr uBrrlllrlrrrrrllr = true := by
  rw [uBrrlllrlrrrrrllr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrllrl_ok,uBrrlllrlrrrrrllrr_ok⟩

def uBrrlllrlrrrrrll : Tree := .split 8 3795 uBrrlllrlrrrrrlll uBrrlllrlrrrrrllr

theorem uBrrlllrlrrrrrll_ok : check table4 aBrrlllrlrrrrrll uBrrlllrlrrrrrll = true := by
  rw [uBrrlllrlrrrrrll,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrlll_ok,uBrrlllrlrrrrrllr_ok⟩

def aBrrlllrlrrrrrlr : Box := goRight aBrrlllrlrrrrrl 1 1815

def aBrrlllrlrrrrrlrl : Box := goLeft aBrrlllrlrrrrrlr 8 3795

def uBrrlllrlrrrrrlrl : Tree := .assign 3 5 [162821,162821,167752,167752,167752,167752,118985] [-4931,-4931,0,0,0,0,-48767]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrlrl_ok : check table4 aBrrlllrlrrrrrlrl uBrrlllrlrrrrrlrl = true := by decide

def aBrrlllrlrrrrrlrr : Box := goRight aBrrlllrlrrrrrlr 8 3795

def aBrrlllrlrrrrrlrrl : Box := goLeft aBrrlllrlrrrrrlrr 0 1815

def aBrrlllrlrrrrrlrrll : Box := goLeft aBrrlllrlrrrrrlrrl 8 3993

def uBrrlllrlrrrrrlrrll : Tree := .assign 3 5 [147267,147267,167752,167752,162736,162736,134539] [-20485,-20485,0,0,-5016,-5016,-33213]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrlrrll_ok : check table4 aBrrlllrlrrrrrlrrll uBrrlllrlrrrrrlrrll = true := by decide

def aBrrlllrlrrrrrlrrlr : Box := goRight aBrrlllrlrrrrrlrrl 8 3993

def aBrrlllrlrrrrrlrrlrl : Box := goLeft aBrrlllrlrrrrrlrrlr 7 3795

def uBrrlllrlrrrrrlrrlrl : Tree := .split 6 3597 (.split 0 1419 (.split 1 2211 (.split 4 3003 (.split 4 2805 (.assign 0 3 [189362,269750,259914,244099,244099] [-80388,0,-9836,-25651,-25651]) (.assign 3 5 [137540,154685,176986,176986,171460,133119,133119] [-19065,-1920,0,0,-5526,-23486,-23486])) (.assign 3 5 [137540,165740,176986,176986,171460,142254,142254] [-28200,0,0,0,-5526,-23486,-23486])) (.assign 1 5 [169407,169407,187296,187296,180636,180636,152066] [-17889,-17889,0,0,-6660,-6660,-35230])) (.split 4 3003 (.assign 0 3 [213112,244196,244196,219367,219367] [-31084,0,0,-24829,-24829]) (.assign 3 5 [137540,165740,176986,176986,171460,142254,142254] [-28200,0,0,0,-5526,-23486,-23486]))) (.assign 5 7 [119681,134479,134479,151000,151000,122396,122396,122396,122396] [-31319,-16521,-16521,0,0,-28604,-28604,-28604,-28604])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrlrrlrl_ok : check table4 aBrrlllrlrrrrrlrrlrl uBrrlllrlrrrrrlrrlrl = true := by decide

def aBrrlllrlrrrrrlrrlrr : Box := goRight aBrrlllrlrrrrrlrrlr 7 3795

def uBrrlllrlrrrrrlrrlrr : Tree := .split 3 3003 (.split 0 1419 (.split 7 3993 (.split 4 3003 (.split 1 2211 (.split 2 2211 (.split 9 4092 (.assign 3 5 [138556,138556,167752,167752,162736,151047,151047] [-20485,-20485,0,0,-5016,-7994,-7994]) (.split 0 1221 (.split 1 2013 (.assign 0 1 [409256,372873,336662] [0,-36383,-72594]) (.split 6 3597 (.assign 1 4 [175798,175798,211994,211994,144440,144440] [0,0,0,0,-31358,-31358]) (.assign 5 7 [119681,134479,144372,151000,153373,124769,124769,124769,124769] [-33692,-18894,-9001,-2373,0,-28604,-28604,-28604,-28604]))) (.assign 0 3 [219504,287932,287932,219367,219367] [-68428,0,0,-68565,-68565]))) (.split 9 4092 (.assign 2 6 [88622,147267,147267,167752,167752,147182,135493,135493] [-63576,-4931,-4931,0,0,-5016,-16705,-16705]) (.split 0 1221 (.split 2 2409 (.split 6 3597 (.split 5 3498 (.assign 1 4 [148848,198478,211994,211994,175222,151840] [-38723,0,0,0,-23256,-35731]) (.assign 5 7 [127852,127852,144372,151000,153373,124769,124769,124769,124769] [-25521,-25521,-9001,-2373,0,-28604,-28604,-28604,-28604])) (.assign 5 7 [119681,134479,144372,151000,153373,124769,124769,124769,124769] [-33692,-18894,-9001,-2373,0,-28604,-28604,-28604,-28604])) (.assign 2 6 [118828,147267,147267,167752,167752,147182,118985,118985] [-33370,-4931,-4931,0,0,-5016,-33213,-33213])) (.assign 0 3 [191486,259914,263568,223021,223021] [-72082,-3654,0,-40547,-40547])))) (.assign 1 5 [183350,183350,211994,211994,162821,162821,125917] [-28644,-28644,0,0,-49173,-49173,-86077])) (.assign 3 5 [128306,156506,167752,167752,162736,145249,145249] [-31195,-2995,0,0,-5016,-14252,-14252])) (.assign 5 7 [119681,119681,151000,151000,151000,122396,122396,122396,122396] [-31319,-31319,0,0,0,-28604,-28604,-28604,-28604])) (.split 4 3003 (.assign 0 3 [213112,244196,244196,219367,219367] [-31084,0,0,-24829,-24829]) (.split 2 2211 (.split 7 3993 (.assign 3 5 [128306,156506,167752,167752,162736,145249,145249] [-31195,-2995,0,0,-5016,-14252,-14252]) (.assign 5 7 [119681,119681,151000,151000,151000,122396,122396,122396,122396] [-31319,-31319,0,0,0,-28604,-28604,-28604,-28604])) (.split 7 3993 (.assign 3 5 [128306,156506,167752,167752,162736,145249,145249] [-31195,-2995,0,0,-5016,-14252,-14252]) (.assign 5 7 [119681,119681,151000,151000,151000,122396,122396,122396,122396] [-31319,-31319,0,0,0,-28604,-28604,-28604,-28604]))))) (.assign 3 5 [156506,156506,167752,167752,153500,153500,153500] [-11246,-11246,0,0,-14252,-14252,-14252])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrlrrlrr_ok : check table4 aBrrlllrlrrrrrlrrlrr uBrrlllrlrrrrrlrrlrr = true := by decide

def uBrrlllrlrrrrrlrrlr : Tree := .split 7 3795 uBrrlllrlrrrrrlrrlrl uBrrlllrlrrrrrlrrlrr

theorem uBrrlllrlrrrrrlrrlr_ok : check table4 aBrrlllrlrrrrrlrrlr uBrrlllrlrrrrrlrrlr = true := by
  rw [uBrrlllrlrrrrrlrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrlrrlrl_ok,uBrrlllrlrrrrrlrrlrr_ok⟩

def uBrrlllrlrrrrrlrrl : Tree := .split 8 3993 uBrrlllrlrrrrrlrrll uBrrlllrlrrrrrlrrlr

theorem uBrrlllrlrrrrrlrrl_ok : check table4 aBrrlllrlrrrrrlrrl uBrrlllrlrrrrrlrrl = true := by
  rw [uBrrlllrlrrrrrlrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrlrrll_ok,uBrrlllrlrrrrrlrrlr_ok⟩

def aBrrlllrlrrrrrlrrr : Box := goRight aBrrlllrlrrrrrlrr 0 1815

def uBrrlllrlrrrrrlrrr : Tree := .split 3 3003 (.split 7 3795 (.split 1 2211 (.assign 0 3 [259914,259914,259914,219367,156482] [0,0,0,-40547,-103432]) (.assign 1 5 [166674,166674,195318,195318,162821,162821,162821] [-28644,-28644,0,0,-32497,-32497,-32497])) (.split 1 2211 (.assign 0 3 [259914,259914,259914,219367,156482] [0,0,0,-40547,-103432]) (.assign 0 3 [213861,244196,244196,223021,160136] [-3654,0,0,-21175,-57379]))) (.assign 3 5 [156506,156506,167752,167752,153500,153500,153500] [-11246,-11246,0,0,-14252,-14252,-14252])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrlrrr_ok : check table4 aBrrlllrlrrrrrlrrr uBrrlllrlrrrrrlrrr = true := by decide

def uBrrlllrlrrrrrlrr : Tree := .split 0 1815 uBrrlllrlrrrrrlrrl uBrrlllrlrrrrrlrrr

theorem uBrrlllrlrrrrrlrr_ok : check table4 aBrrlllrlrrrrrlrr uBrrlllrlrrrrrlrr = true := by
  rw [uBrrlllrlrrrrrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrlrrl_ok,uBrrlllrlrrrrrlrrr_ok⟩

def uBrrlllrlrrrrrlr : Tree := .split 8 3795 uBrrlllrlrrrrrlrl uBrrlllrlrrrrrlrr

theorem uBrrlllrlrrrrrlr_ok : check table4 aBrrlllrlrrrrrlr uBrrlllrlrrrrrlr = true := by
  rw [uBrrlllrlrrrrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrlrl_ok,uBrrlllrlrrrrrlrr_ok⟩

def uBrrlllrlrrrrrl : Tree := .split 1 1815 uBrrlllrlrrrrrll uBrrlllrlrrrrrlr

theorem uBrrlllrlrrrrrl_ok : check table4 aBrrlllrlrrrrrl uBrrlllrlrrrrrl = true := by
  rw [uBrrlllrlrrrrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrll_ok,uBrrlllrlrrrrrlr_ok⟩

def aBrrlllrlrrrrrr : Box := goRight aBrrlllrlrrrrr 6 3795

def uBrrlllrlrrrrrr : Tree := .assign 5 7 [126309,151000,151000,151000,151000,115768,115768,115768,115768] [-24691,0,0,0,0,-35232,-35232,-35232,-35232]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrlrrrrrr_ok : check table4 aBrrlllrlrrrrrr uBrrlllrlrrrrrr = true := by decide

def uBrrlllrlrrrrr : Tree := .split 6 3795 uBrrlllrlrrrrrl uBrrlllrlrrrrrr

theorem uBrrlllrlrrrrr_ok : check table4 aBrrlllrlrrrrr uBrrlllrlrrrrr = true := by
  rw [uBrrlllrlrrrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrrl_ok,uBrrlllrlrrrrrr_ok⟩

def uBrrlllrlrrrr : Tree := .split 5 3399 uBrrlllrlrrrrl uBrrlllrlrrrrr

theorem uBrrlllrlrrrr_ok : check table4 aBrrlllrlrrrr uBrrlllrlrrrr = true := by
  rw [uBrrlllrlrrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrrl_ok,uBrrlllrlrrrrr_ok⟩

def uBrrlllrlrrr : Tree := .split 2 1815 uBrrlllrlrrrl uBrrlllrlrrrr

theorem uBrrlllrlrrr_ok : check table4 aBrrlllrlrrr uBrrlllrlrrr = true := by
  rw [uBrrlllrlrrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrrl_ok,uBrrlllrlrrrr_ok⟩

def uBrrlllrlrr : Tree := .split 6 3399 uBrrlllrlrrl uBrrlllrlrrr

theorem uBrrlllrlrr_ok : check table4 aBrrlllrlrr uBrrlllrlrr = true := by
  rw [uBrrlllrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrrl_ok,uBrrlllrlrrr_ok⟩

def uBrrlllrlr : Tree := .split 7 3399 uBrrlllrlrl uBrrlllrlrr

theorem uBrrlllrlr_ok : check table4 aBrrlllrlr uBrrlllrlr = true := by
  rw [uBrrlllrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrlrl_ok,uBrrlllrlrr_ok⟩

def uBrrlllrl : Tree := .split 8 3399 uBrrlllrll uBrrlllrlr

theorem uBrrlllrl_ok : check table4 aBrrlllrl uBrrlllrl = true := by
  rw [uBrrlllrl,check,Bool.and_eq_true]
  exact ⟨uBrrlllrll_ok,uBrrlllrlr_ok⟩

def aBrrlllrr : Box := goRight aBrrlllr 4 3399

def uBrrlllrr : Tree := .assign 4 8 [151000,151000,151000,151000,151000,151000,91077,91077,91077,91077] [0,0,0,0,0,0,-59923,-59923,-59923,-59923]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlllrr_ok : check table4 aBrrlllrr uBrrlllrr = true := by decide

def uBrrlllr : Tree := .split 4 3399 uBrrlllrl uBrrlllrr

theorem uBrrlllr_ok : check table4 aBrrlllr uBrrlllr = true := by
  rw [uBrrlllr,check,Bool.and_eq_true]
  exact ⟨uBrrlllrl_ok,uBrrlllrr_ok⟩

def uBrrlll : Tree := .split 9 3399 uBrrllll uBrrlllr

theorem uBrrlll_ok : check table4 aBrrlll uBrrlll = true := by
  rw [uBrrlll,check,Bool.and_eq_true]
  exact ⟨uBrrllll_ok,uBrrlllr_ok⟩

def aBrrllr : Box := goRight aBrrll 3 3399

def uBrrllr : Tree := .assign 3 9 [151000,151000,151000,151000,151000,151000,151000,91077,91077,91077,91077] [0,0,0,0,0,0,0,-59923,-59923,-59923,-59923]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrllr_ok : check table4 aBrrllr uBrrllr = true := by decide

def uBrrll : Tree := .split 3 3399 uBrrlll uBrrllr

theorem uBrrll_ok : check table4 aBrrll uBrrll = true := by
  rw [uBrrll,check,Bool.and_eq_true]
  exact ⟨uBrrlll_ok,uBrrllr_ok⟩

def aBrrlr : Box := goRight aBrrl 2 2607

def aBrrlrl : Box := goLeft aBrrlr 1 2607

def aBrrlrll : Box := goLeft aBrrlrl 9 3399

def uBrrlrll : Tree := .assign 2 6 [187296,187296,187296,187296,187296,187296,187296,187296] [0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrll_ok : check table4 aBrrlrll uBrrlrll = true := by decide

def aBrrlrlr : Box := goRight aBrrlrl 9 3399

def aBrrlrlrl : Box := goLeft aBrrlrlr 2 3399

def aBrrlrlrll : Box := goLeft aBrrlrlrl 8 3399

def uBrrlrlrll : Tree := .assign 2 6 [187296,187296,187296,187296,187296,187296,187296,114054] [0,0,0,0,0,0,0,-73242]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrll_ok : check table4 aBrrlrlrll uBrrlrlrll = true := by decide

def aBrrlrlrlr : Box := goRight aBrrlrlrl 8 3399

def aBrrlrlrlrl : Box := goLeft aBrrlrlrlr 3 3399

def aBrrlrlrlrll : Box := goLeft aBrrlrlrlrl 7 3399

def uBrrlrlrlrll : Tree := .assign 2 6 [187296,187296,187296,187296,187296,187296,114054,114054] [0,0,0,0,0,0,-73242,-73242]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrll_ok : check table4 aBrrlrlrlrll uBrrlrlrlrll = true := by decide

def aBrrlrlrlrlr : Box := goRight aBrrlrlrlrl 7 3399

def aBrrlrlrlrlrl : Box := goLeft aBrrlrlrlrlr 4 3399

def aBrrlrlrlrlrll : Box := goLeft aBrrlrlrlrlrl 6 3399

def uBrrlrlrlrlrll : Tree := .assign 2 6 [187296,187296,187296,187296,187296,114054,114054,114054] [0,0,0,0,0,-73242,-73242,-73242]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrlrll_ok : check table4 aBrrlrlrlrlrll uBrrlrlrlrlrll = true := by decide

def aBrrlrlrlrlrlr : Box := goRight aBrrlrlrlrlrl 6 3399

def aBrrlrlrlrlrlrl : Box := goLeft aBrrlrlrlrlrlr 6 3795

def uBrrlrlrlrlrlrl : Tree := .assign 2 6 [162821,162821,162821,162821,162821,114054,114054,114054] [0,0,0,0,0,-48767,-48767,-48767]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrlrlrl_ok : check table4 aBrrlrlrlrlrlrl uBrrlrlrlrlrlrl = true := by decide

def aBrrlrlrlrlrlrr : Box := goRight aBrrlrlrlrlrlr 6 3795

def aBrrlrlrlrlrlrrl : Box := goLeft aBrrlrlrlrlrlrr 5 3399

def aBrrlrlrlrlrlrrll : Box := goLeft aBrrlrlrlrlrlrrl 0 1815

def aBrrlrlrlrlrlrrlll : Box := goLeft aBrrlrlrlrlrlrrll 1 1815

def aBrrlrlrlrlrlrrllll : Box := goLeft aBrrlrlrlrlrlrrlll 7 3993

def uBrrlrlrlrlrlrrllll : Tree := .assign 2 6 [142251,142251,142251,142251,142251,142251,114054,114054] [0,0,0,0,0,0,-28197,-28197]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrlrlrrllll_ok : check table4 aBrrlrlrlrlrlrrllll uBrrlrlrlrlrlrrllll = true := by decide

def aBrrlrlrlrlrlrrlllr : Box := goRight aBrrlrlrlrlrlrrlll 7 3993

def uBrrlrlrlrlrlrrlllr : Tree := .split 1 1419 (.split 2 3003 (.split 5 3003 (.split 0 1221 (.radial) (.assign 0 4 [150939,150939,211994,211994,211994,211994] [-61055,-61055,0,0,0,0])) (.split 6 3993 (.assign 2 6 [131541,131541,131541,159741,159741,131544,131544,131544] [-17490,-17490,-17490,0,0,-17487,-17487,-17487]) (.split 4 3003 (.split 7 4092 (.assign 2 6 [130562,130562,130562,152325,152325,152325,135817,135817] [-21763,-21763,-21763,0,0,0,-16508,-16508]) (.split 1 1221 (.radial) (.split 0 1221 (.radial) (.split 5 3201 (.split 4 2805 (.assign 0 3 [210018,210018,226958,226958,226958] [-16940,-16940,0,0,0]) (.assign 2 6 [114054,114054,131199,142254,142254,142254,142254,142254] [-28200,-28200,-11055,0,0,0,0,0])) (.assign 5 7 [93499,148627,151000,151000,151000,124769,124769,124769,124769] [-57501,-2373,0,0,0,-26231,-26231,-26231,-26231]))))) (.assign 2 6 [114054,114054,142254,142254,142254,142254,142254,142254] [-28200,-28200,0,0,0,0,0,0])))) (.assign 2 6 [142254,142254,142254,142254,142254,142254,142254,142254] [0,0,0,0,0,0,0,0])) (.split 5 3003 (.assign 1 3 [188283,211994,211994,211994,211994] [-23711,0,0,0,0]) (.split 0 1419 (.split 6 3993 (.assign 2 6 [131541,131541,131541,159741,159741,131544,131544,131544] [-17490,-17490,-17490,0,0,-17487,-17487,-17487]) (.split 4 3003 (.split 4 2805 (.assign 0 3 [166801,233138,230048,230048,230048] [-66337,0,-3090,-3090,-3090]) (.assign 2 6 [114054,114054,131199,142254,142254,142254,142254,142254] [-28200,-28200,-11055,0,0,0,0,0])) (.assign 2 6 [114054,114054,142254,142254,142254,142254,142254,142254] [-28200,-28200,0,0,0,0,0,0]))) (.split 6 3993 (.assign 2 6 [131541,131541,131541,159741,159741,131544,131544,131544] [-17490,-17490,-17490,0,0,-17487,-17487,-17487]) (.split 4 3003 (.split 2 2805 (.assign 0 3 [230048,230048,260036,218271,218271] [-29988,-29988,0,-41765,-41765]) (.assign 2 6 [131199,131199,131199,142254,142254,142254,142254,142254] [-11055,-11055,-11055,0,0,0,0,0])) (.assign 2 6 [114054,114054,142254,142254,142254,142254,142254,142254] [-28200,-28200,0,0,0,0,0,0])))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrlrlrrlllr_ok : check table4 aBrrlrlrlrlrlrrlllr uBrrlrlrlrlrlrrlllr = true := by decide

def uBrrlrlrlrlrlrrlll : Tree := .split 7 3993 uBrrlrlrlrlrlrrllll uBrrlrlrlrlrlrrlllr

theorem uBrrlrlrlrlrlrrlll_ok : check table4 aBrrlrlrlrlrlrrlll uBrrlrlrlrlrlrrlll = true := by
  rw [uBrrlrlrlrlrlrrlll,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrlrlrrllll_ok,uBrrlrlrlrlrlrrlllr_ok⟩

def aBrrlrlrlrlrlrrllr : Box := goRight aBrrlrlrlrlrlrrll 1 1815

def uBrrlrlrlrlrlrrllr : Tree := .split 5 3003 (.assign 1 3 [226740,219367,219367,219367,219367] [0,-7373,-7373,-7373,-7373]) (.split 0 1419 (.split 6 3993 (.assign 2 6 [131541,131541,131541,159741,159741,131544,131544,131544] [-17490,-17490,-17490,0,0,-17487,-17487,-17487]) (.split 4 3003 (.split 4 2805 (.assign 0 3 [171016,241568,234263,234263,234263] [-70552,0,-7305,-7305,-7305]) (.assign 2 6 [114054,114054,131199,142254,142254,142254,142254,142254] [-28200,-28200,-11055,0,0,0,0,0])) (.assign 2 6 [114054,114054,142254,142254,142254,142254,142254,142254] [-28200,-28200,0,0,0,0,0,0]))) (.split 4 3003 (.assign 0 3 [195656,226740,219367,219367,219367] [-31084,0,-7373,-7373,-7373]) (.assign 2 6 [114054,114054,142254,142254,142254,142254,142254,142254] [-28200,-28200,0,0,0,0,0,0])))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrlrlrrllr_ok : check table4 aBrrlrlrlrlrlrrllr uBrrlrlrlrlrlrrllr = true := by decide

def uBrrlrlrlrlrlrrll : Tree := .split 1 1815 uBrrlrlrlrlrlrrlll uBrrlrlrlrlrlrrllr

theorem uBrrlrlrlrlrlrrll_ok : check table4 aBrrlrlrlrlrlrrll uBrrlrlrlrlrlrrll = true := by
  rw [uBrrlrlrlrlrlrrll,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrlrlrrlll_ok,uBrrlrlrlrlrlrrllr_ok⟩

def aBrrlrlrlrlrlrrlr : Box := goRight aBrrlrlrlrlrlrrl 0 1815

def uBrrlrlrlrlrlrrlr : Tree := .assign 0 4 [156482,156482,187296,187296,187296,187296] [-30814,-30814,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrlrlrrlr_ok : check table4 aBrrlrlrlrlrlrrlr uBrrlrlrlrlrlrrlr = true := by decide

def uBrrlrlrlrlrlrrl : Tree := .split 0 1815 uBrrlrlrlrlrlrrll uBrrlrlrlrlrlrrlr

theorem uBrrlrlrlrlrlrrl_ok : check table4 aBrrlrlrlrlrlrrl uBrrlrlrlrlrlrrl = true := by
  rw [uBrrlrlrlrlrlrrl,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrlrlrrll_ok,uBrrlrlrlrlrlrrlr_ok⟩

def aBrrlrlrlrlrlrrr : Box := goRight aBrrlrlrlrlrlrr 5 3399

def uBrrlrlrlrlrlrrr : Tree := .assign 5 7 [126309,151000,151000,151000,151000,115768,115768,115768,115768] [-24691,0,0,0,0,-35232,-35232,-35232,-35232]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrlrlrrr_ok : check table4 aBrrlrlrlrlrlrrr uBrrlrlrlrlrlrrr = true := by decide

def uBrrlrlrlrlrlrr : Tree := .split 5 3399 uBrrlrlrlrlrlrrl uBrrlrlrlrlrlrrr

theorem uBrrlrlrlrlrlrr_ok : check table4 aBrrlrlrlrlrlrr uBrrlrlrlrlrlrr = true := by
  rw [uBrrlrlrlrlrlrr,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrlrlrrl_ok,uBrrlrlrlrlrlrrr_ok⟩

def uBrrlrlrlrlrlr : Tree := .split 6 3795 uBrrlrlrlrlrlrl uBrrlrlrlrlrlrr

theorem uBrrlrlrlrlrlr_ok : check table4 aBrrlrlrlrlrlr uBrrlrlrlrlrlr = true := by
  rw [uBrrlrlrlrlrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrlrlrl_ok,uBrrlrlrlrlrlrr_ok⟩

def uBrrlrlrlrlrl : Tree := .split 6 3399 uBrrlrlrlrlrll uBrrlrlrlrlrlr

theorem uBrrlrlrlrlrl_ok : check table4 aBrrlrlrlrlrl uBrrlrlrlrlrl = true := by
  rw [uBrrlrlrlrlrl,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrlrll_ok,uBrrlrlrlrlrlr_ok⟩

def aBrrlrlrlrlrr : Box := goRight aBrrlrlrlrlr 4 3399

def uBrrlrlrlrlrr : Tree := .assign 4 8 [151000,151000,151000,151000,151000,151000,91077,91077,91077,91077] [0,0,0,0,0,0,-59923,-59923,-59923,-59923]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrlrr_ok : check table4 aBrrlrlrlrlrr uBrrlrlrlrlrr = true := by decide

def uBrrlrlrlrlr : Tree := .split 4 3399 uBrrlrlrlrlrl uBrrlrlrlrlrr

theorem uBrrlrlrlrlr_ok : check table4 aBrrlrlrlrlr uBrrlrlrlrlr = true := by
  rw [uBrrlrlrlrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrlrl_ok,uBrrlrlrlrlrr_ok⟩

def uBrrlrlrlrl : Tree := .split 7 3399 uBrrlrlrlrll uBrrlrlrlrlr

theorem uBrrlrlrlrl_ok : check table4 aBrrlrlrlrl uBrrlrlrlrl = true := by
  rw [uBrrlrlrlrl,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrll_ok,uBrrlrlrlrlr_ok⟩

def aBrrlrlrlrr : Box := goRight aBrrlrlrlr 3 3399

def uBrrlrlrlrr : Tree := .assign 3 9 [151000,151000,151000,151000,151000,151000,151000,91077,91077,91077,91077] [0,0,0,0,0,0,0,-59923,-59923,-59923,-59923]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrlrr_ok : check table4 aBrrlrlrlrr uBrrlrlrlrr = true := by decide

def uBrrlrlrlr : Tree := .split 3 3399 uBrrlrlrlrl uBrrlrlrlrr

theorem uBrrlrlrlr_ok : check table4 aBrrlrlrlr uBrrlrlrlr = true := by
  rw [uBrrlrlrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrlrl_ok,uBrrlrlrlrr_ok⟩

def uBrrlrlrl : Tree := .split 8 3399 uBrrlrlrll uBrrlrlrlr

theorem uBrrlrlrl_ok : check table4 aBrrlrlrl uBrrlrlrl = true := by
  rw [uBrrlrlrl,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrll_ok,uBrrlrlrlr_ok⟩

def aBrrlrlrr : Box := goRight aBrrlrlr 2 3399

def uBrrlrlrr : Tree := .assign 0 12 [0,0,151000,151000,151000,151000,151000,151000,151000,151000,91077,91077,91077,91077] [-151000,-151000,0,0,0,0,0,0,0,0,-59923,-59923,-59923,-59923]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrlrr_ok : check table4 aBrrlrlrr uBrrlrlrr = true := by decide

def uBrrlrlr : Tree := .split 2 3399 uBrrlrlrl uBrrlrlrr

theorem uBrrlrlr_ok : check table4 aBrrlrlr uBrrlrlr = true := by
  rw [uBrrlrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlrlrl_ok,uBrrlrlrr_ok⟩

def uBrrlrl : Tree := .split 9 3399 uBrrlrll uBrrlrlr

theorem uBrrlrl_ok : check table4 aBrrlrl uBrrlrl = true := by
  rw [uBrrlrl,check,Bool.and_eq_true]
  exact ⟨uBrrlrll_ok,uBrrlrlr_ok⟩

def aBrrlrr : Box := goRight aBrrlr 1 2607

def uBrrlrr : Tree := .assign 1 7 [114054,114054,114054,114054,114054,114054,114054,114054,114054] [0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrlrr_ok : check table4 aBrrlrr uBrrlrr = true := by decide

def uBrrlr : Tree := .split 1 2607 uBrrlrl uBrrlrr

theorem uBrrlr_ok : check table4 aBrrlr uBrrlr = true := by
  rw [uBrrlr,check,Bool.and_eq_true]
  exact ⟨uBrrlrl_ok,uBrrlrr_ok⟩

def uBrrl : Tree := .split 2 2607 uBrrll uBrrlr

theorem uBrrl_ok : check table4 aBrrl uBrrl = true := by
  rw [uBrrl,check,Bool.and_eq_true]
  exact ⟨uBrrll_ok,uBrrlr_ok⟩

def aBrrr : Box := goRight aBrr 0 2607

def uBrrr : Tree := .assign 0 8 [114054,114054,114054,114054,114054,114054,114054,114054,114054,114054] [0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem uBrrr_ok : check table4 aBrrr uBrrr = true := by decide

def uBrr : Tree := .split 0 2607 uBrrl uBrrr

theorem uBrr_ok : check table4 aBrr uBrr = true := by
  rw [uBrr,check,Bool.and_eq_true]
  exact ⟨uBrrl_ok,uBrrr_ok⟩

def uBr : Tree := .split 3 2607 uBrl uBrr

theorem uBr_ok : check table4 aBr uBr = true := by
  rw [uBr,check,Bool.and_eq_true]
  exact ⟨uBrl_ok,uBrr_ok⟩

def uB : Tree := .split 4 2607 uBl uBr

theorem uB_ok : check table4 aB uB = true := by
  rw [uB,check,Bool.and_eq_true]
  exact ⟨uBl_ok,uBr_ok⟩

def case4 : Tree := uB

theorem case4_verified : check table4 initialBox4 case4 = true := uB_ok

theorem no_sorted_case4 (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1≤r i) (hm : Monotone r) (hb : initialBox4.Holds r)
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) : False :=
  certificate_sound table4 case4 table4_verified r θ hr hm hθ hD initialBox4 hb case4_verified


end
end A023393M3


namespace A023393M3
noncomputable section
open A023393AngleTick

theorem lower_than_ten : ∀ i : Fin 14,
    ¬ i ∈ ({10,11,12,13} : Finset (Fin 14)) → i.val < 10 := by decide

theorem high_if_last_four : ∀ i : Fin 14,
    i ∈ ({10,11,12,13} : Finset (Fin 14)) ↔ 10 ≤ i.val := by decide

theorem no_case_exactly_four
    (case4_verified : ∀ r θ : Fin 14 → ℝ,
      (∀ i, 1≤r i) → Monotone r → initialBox4.Holds r →
      (∀ i, 0≤θ i ∧ θ i≤Real.pi) →
      (∀ i j, i≠j →
        4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
        4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) → False)
    (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 4) : False := by
  classical
  let R : ℝ := 5013/1000
  let Q : ℝ := 4216/1000
  obtain ⟨e,he⟩ := A023393Assignment.sorted_enumeration r 14 (Fintype.card_fin _)
  let rr (i : Fin 14) := r (e i)
  let tt (i : Fin 14) := θ (e i)
  let S := Finset.univ.filter (fun i => rr i = R)
  let S₀ := Finset.univ.filter (fun i => r i = R)
  let E : Finset (Fin 14) := {10,11,12,13}
  have hE : E.card = 4 := by decide
  have hmap : S.map e.toEmbedding = S₀ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hix⟩ := Finset.mem_map.mp hx
      have hEq : rr i = R := (Finset.mem_filter.mp hi).2
      change e i = x at hix
      rw [← hix]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq⟩
    · intro hx
      have hEq : r x = R := (Finset.mem_filter.mp hx).2
      refine Finset.mem_map.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change r (e (e.symm x)) = R
      simpa only [Equiv.apply_symm_apply] using hEq
  have hS : S.card = 4 := by
    rw [← Finset.card_map (f:=e.toEmbedding),hmap]
    exact hc
  have hSub : S ⊆ E := by
    intro i hi
    by_contra hh
    have hiL : i.val < 10 := lower_than_ten i hh
    have hir : rr i = R := (Finset.mem_filter.mp hi).2
    have hu : insert i E ⊆ S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with hc | hE'
      · simpa only [hc] using hi
      · have hjL : 10 ≤ j.val := (high_if_last_four j).1 hE'
        have hjr : rr j = R := by
          refine le_antisymm (hr (e j)).2.1 ?_
          have hij : i ≤ j := le_of_lt (Fin.mk_lt_mk.mpr (hiL.trans_le hjL))
          exact hir.symm.trans_le (he hij)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjr⟩
    have h := Finset.card_le_card hu
    rw [Finset.card_insert_of_notMem hh,hE,hS] at h
    omega
  have hSE : S = E := Finset.eq_of_subset_of_card_le hSub (by rw [hE,hS])
  have hb : initialBox4.Holds rr := by
    intro i
    by_cases h : i.val < 10
    · have hN : ¬ i ∈ E := fun hl => (not_le_of_gt h) ((high_if_last_four i).1 hl)
      have hnr : rr i ≠ R := fun heq =>
        hN (hSE ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩ : i ∈ S))
      have hv := ((hr (e i)).2.2).resolve_right hnr
      simp only [initialBox4,if_pos h]
      exact ⟨by norm_num [rad]; exact (hr (e i)).1, hv.le⟩
    · have hiE : i ∈ E := (high_if_last_four i).2 (le_of_not_gt h)
      have hiS : i ∈ S := hSE.symm ▸ hiE
      have hEq : rr i = R := (Finset.mem_filter.mp hiS).2
      simp only [initialBox4,if_neg h,hEq]
      exact ⟨le_rfl,le_rfl⟩
  exact case4_verified rr tt (fun i => (hr (e i)).1) he hb (fun i => hθ (e i))
    (fun i j hn => hD _ _ (fun hi => hn (e.injective hi)))


end
end A023393M3

namespace A023393M3
open A023393AngleTick
theorem no_case_exactly_four_unconditional (r θ : Fin 14 → ℝ)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ (5013/1000 : ℝ) ∧
      (r i < (4216/1000 : ℝ) ∨ r i = (5013/1000 : ℝ)))
    (hθ : ∀ i, 0≤θ i ∧ θ i≤Real.pi)
    (hD : ∀ i j, i≠j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i)))
    (hc : (Finset.univ.filter (fun i => r i = (5013/1000 : ℝ))).card = 4) : False :=
  no_case_exactly_four no_sorted_case4 r θ hr hθ hD hc
end A023393M3

end CaseFour

theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H1_R1.H1 := by
  intro r θ hr hθ hD nOuter hc
  rcases hc with h3 | h4
  · exact CaseThree.A023393M3.no_case_exactly_three_unconditional r θ hr hθ hD h3
  · exact CaseFour.A023393M3.no_case_exactly_four_unconditional r θ hr hθ hD h4

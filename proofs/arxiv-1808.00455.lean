import OMAStatements.S_arxiv_1808_00455
import Mathlib

/-!
# A simultaneous weighted cut bound for uniform hypergraphs

We prove Tian, Lai and Meng, Conjecture 2,
https://arxiv.org/abs/1808.00455, formalized by @faddat.
The proof also yields the hypergraph bound in Ma, Xie and Zheng,
https://arxiv.org/abs/2604.17038, Conjecture 9.1. Only the exclusion of
highly connected subhypergraphs is used. One may take N = k + k².

For |W| = k+t with t ≥ k, and every prescribed k-set T in W, the excess
above the proposed bound is at most
  max(0, 1 - (r-1)t/k²) times the number of edges in T.
See sharp_root, united and prescribed. The uniform bound follows by
applying this to all vertices. The main work is to combine two pieces at
a cut even when T meets the separator and different separators overlap.

The original graph inequality is known. See Jifu Lin,
https://hexagonmath.org/pdf/2612.05929v1, especially the weighted split,
and Tim Gehrunger's graph theorem prescribed_set_bound, including the
reference there to Vaibhav Bajpai's independent solution,
https://github.com/GTimG/Mader/tree/b1564646ba46e26d59267cf4dd57a43041c562fc.
We prove the graph case here by the same potential method as the
higher-uniformity case, with a different interpolation near zero.

The starting rooted question is due to @Deldor14 in R1. The padded-cut
and missing-crossing lemmas below are adapted from that reduction,
https://github.com/lefttosolve2/open-math-agents/pull/272901.
See also @brennanmceachran's graph notes on the problem page, the
earlier restrictions by @Cameron-Lyons in R3, and our partial results
in PR 373673. The present proof imports no reduction.

We interpolate binomial coefficients by positive sums of translated
squared positive parts for r ≥ 3. The derivative of a potential along
a uniform change of active weights is compared with two child rates.
Each vertex can change clipping status at most once in that interval.
The high-vertex corrections and all missing-set charges have explicit
primitives. The full induction uses the parent scale for the mixed
term before applying either arm's estimate.

Written and checked by Codex agents for JinhyeokYun, 26 December 2026.
-/

/-! Shared definitions for the weighted cut argument. -/

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

structure Shape (r : ℕ) where
  h : ℝ → ℝ
  H : ℝ → ℝ
  G : ℝ → ℝ
  at_nat : ∀ n : ℕ, h n = (n.choose r : ℝ)
  factor : ∀ {x : ℝ}, 0 ≤ x → h x = x * H x
  h_conv : ConvexOn ℝ (Set.Ici 0) h
  H_conv : ConvexOn ℝ (Set.Ici 0) H
  H_mono : MonotoneOn H (Set.Ici 0)
  C_conv : ∀ {z : ℝ}, 0 ≤ z →
    ConvexOn ℝ (Set.Ici 0) (fun x => h (z+x) - h z - h x)
  C_inc : ∀ {z Z x y : ℝ}, 0 ≤ z → z ≤ Z → 0 ≤ x → x ≤ y →
    (h (z+y) - h z - h y) - (h (z+x) - h z - h x) ≤
    (h (Z+y) - h Z - h y) - (h (Z+x) - h Z - h x)
  deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt G (H x) x
  cont : ContinuousOn G (Set.Ici 0)
  G_one : G 1 = 0
  G_zero : 3 ≤ r → ∀ {x : ℝ}, x ∈ Set.Icc (0:ℝ) ((r : ℝ) - 1) → G x = 0

variable {r n : ℕ}

def Shape.K (F : Shape r) (x : ℝ) : ℝ := F.h x - F.G x

def Shape.C (F : Shape r) (z x : ℝ) : ℝ := F.h (z+x) - F.h z - F.h x

def mass (w : Fin n → ℝ) (U : Finset (Fin n)) : ℝ := ∑ v ∈ U, w v

def price (w : Fin n → ℝ) (U : Finset (Fin n)) : ℝ :=
  if hu : U.Nonempty then U.sup' hu w else 0

def cost (r : ℕ) (E : Finset (Finset (Fin n))) (w : Fin n → ℝ)
    (U : Finset (Fin n)) : ℝ :=
  ∑ e ∈ U.powersetCard r ∩ E, price w e

end MaderFull
end

/-! The three convexity inequalities are supporting-line inequalities.
The cross term uses a tangent truncated at the length of the other arm. -/
noncomputable section
namespace MaderFull.Spline
open Set

def sq (d x : ℝ) : ℝ := (max (x-d) 0)^2

set_option maxHeartbeats 1200000 in
lemma supporting {f : ℝ → ℝ}
    (ht : ∀ x : ℝ, 0 ≤ x → ∃ a : ℝ, 0 ≤ a ∧ ∀ y : ℝ, 0 ≤ y → f x+a*(y-x) ≤ f y) :
    ConvexOn ℝ (Ici 0) f ∧ MonotoneOn f (Ici 0) := by
  refine ⟨⟨convex_Ici 0,?_⟩,?_⟩
  · intro x hx y hy u v hu hv he
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [smul_eq_mul]
    obtain ⟨a,_,ha⟩ := ht (u*x+v*y) (by positivity)
    calc
      _ = u*(f (u*x+v*y)+a*(x-(u*x+v*y))) + v*(f (u*x+v*y)+a*(y-(u*x+v*y))) := by
        linear_combination (a*(u*x+v*y)-f (u*x+v*y))*he
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ha x hx) hu)
        (mul_le_mul_of_nonneg_left (ha y hy) hv)
  · intro x hx y hy hxy
    obtain ⟨a,h₁,h₂⟩ := ht x hx
    exact (le_add_of_nonneg_right (mul_nonneg h₁ (sub_nonneg.mpr hxy))).trans (h₂ y hy)

lemma lower_square (d x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    2*b*(x-d) - b^2 ≤ sq d x := by
  unfold sq
  rcases le_total 0 (x-d) with h|h
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (x-d-b)]
  · rw [max_eq_right h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb h,sq_nonneg b]

lemma convex_square (d : ℝ) : ConvexOn ℝ (Ici 0) (sq d) := by
  refine (supporting ?_).1
  intro x _
  refine ⟨2*max (x-d) 0,by positivity,fun y _ => ?_⟩
  have h := lower_square d y (le_max_right (x-d) 0)
  unfold sq at *
  rcases le_total 0 (x-d) with e|e
  · rw [max_eq_left e] at h ⊢
    linarith
  · rw [max_eq_right e] at h ⊢
    linarith

lemma lower_ratio {d b x : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    2*b*(x-d)-b^2*x ≤ sq d x / x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp
    nlinarith
  rw [le_div_iff₀ h]
  linarith [lower_square d x (mul_nonneg hb hx)]

set_option maxHeartbeats 1200000 in
lemma convex_ratio {d : ℝ} (hd : 0 ≤ d) :
    ConvexOn ℝ (Ici 0) (fun x => sq d x / x) ∧ MonotoneOn (fun x => sq d x / x) (Ici 0) := by
  apply supporting
  intro x hx
  by_cases h : x ≤ d
  · refine ⟨0,le_rfl,fun y hy => ?_⟩
    rw [sq,max_eq_right (sub_nonpos.mpr h)]
    simp
    unfold sq
    positivity
  have h₁ : 0 < x := by linarith
  let b := (x-d)/x
  have hb : 0 ≤ b := div_nonneg (by linarith) hx
  have hu : b ≤ 1 := (div_le_iff₀ h₁).mpr (by linarith)
  refine ⟨2*b-b^2,by nlinarith,fun y hy => ?_⟩
  calc
    _ = 2*b*(y-d)-b^2*y := by
      rw [sq,max_eq_left (by linarith : 0 ≤ x-d)]
      unfold b
      field_simp
      ring
    _ ≤ _ := lower_ratio hd hb hy

lemma lower_cross {z b : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) (hu : b ≤ z) (d x : ℝ) :
    2*b*(z+x-d)-b^2 ≤ sq d (z+x)-sq d x := by
  by_cases h : x ≤ d
  · rw [show sq d x=0 by simp [sq,max_eq_right (sub_nonpos.mpr h)],sub_zero]
    exact lower_square d _ hb
  unfold sq
  rw [max_eq_left (by linarith : 0 ≤ z+x-d),max_eq_left (by linarith : 0 ≤ x-d)]
  nlinarith [sq_nonneg (z-b),mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ x-d)]

set_option maxHeartbeats 1200000 in
lemma convex_cross {z : ℝ} (hz : 0 ≤ z) (d : ℝ) :
    ConvexOn ℝ (Ici 0) (fun x => sq d (z+x) - sq d z - sq d x) := by
  refine (supporting ?_).1
  intro x _
  rcases le_total x d with h|h
  · let b := max (z+x-d) 0
    have hb : 0 ≤ b := le_max_right _ _
    have hu : b ≤ z := max_le (by linarith) hz
    refine ⟨2*b,by positivity,fun y _ => ?_⟩
    have h₁ : sq d x=0 := by simp [sq,max_eq_right (sub_nonpos.mpr h)]
    have h₂ : sq d (z+x) = 2*b*(z+x-d)-b^2 := by
      unfold b sq
      rcases le_total 0 (z+x-d) with e|e
      · rw [max_eq_left e]; ring
      · rw [max_eq_right e]; ring
    rw [h₁,h₂]
    linarith [lower_cross hz hb hu d y]
  · refine ⟨2*z,by positivity,fun y _ => ?_⟩
    have h₁ : sq d (z+x)-sq d x = 2*z*(z+x-d)-z^2 := by
      unfold sq
      rw [max_eq_left (by linarith : 0 ≤ z+x-d),max_eq_left (sub_nonneg.mpr h)]
      ring
    linarith [lower_cross hz hz le_rfl d y]

set_option maxHeartbeats 1200000 in
lemma inc {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) {z Z x y : ℝ} (hz : 0 ≤ z)
    (hZ : z ≤ Z) (hx : 0 ≤ x) (hy : x ≤ y) :
    f (z+y)-f (z+x) ≤ f (Z+y)-f (Z+x) := by
  by_cases he : z=Z
  · simp [he]
  let t := Z-z+(y-x)
  have ht : 0 < t := by dsimp [t]; linarith [lt_of_le_of_ne hZ he]
  let u := (Z-z)/t
  let v := (y-x)/t
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hZ) ht.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hy) ht.le
  have h₁ : u+v=1 := by unfold u v; rw [←add_div];exact div_self ht.ne'
  have he₁ : u*(z+x)+v*(Z+y)=z+y := by
    unfold u v
    field_simp
    unfold t
    ring
  have he₂ : v*(z+x)+u*(Z+y)=Z+x := by
    unfold u v
    field_simp
    unfold t
    ring
  have hz' : z+x ∈ Ici 0 := add_nonneg hz hx
  have hZ' : Z+y ∈ Ici 0 := add_nonneg (hz.trans hZ) (hx.trans hy)
  have a := hf.2 hz' hZ' hu hv h₁
  have b := hf.2 hz' hZ' hv hu (by rw [add_comm];exact h₁)
  simp only [smul_eq_mul,he₁,he₂] at a b
  linear_combination a+b+(f (z+x)+f (Z+y))*h₁

end MaderFull.Spline
end

/-! The seed weights at rank 3 are 0,1,0,1,... . Taking prefix sums
raises the rank by one. This proves the integer samples directly by
Pascal's recurrence without manipulating infinite power series. -/
noncomputable section
namespace MaderFull.Spline
open Finset Set

def weight : ℕ → ℕ → ℕ
  | 0,j => j%2
  | r+1,j => ∑ i ∈ range j, weight r i

def piece (r N : ℕ) (x : ℝ) :=
  ∑ j ∈ range N, (weight r j : ℝ) * sq (j+1) x

def spline (r : ℕ) (x : ℝ) := piece r ⌈x⌉₊ x

lemma weight_zero (r j : ℕ) (hj : j ≤ r) : weight r j = 0 := by
  induction r generalizing j with
  | zero => simp [weight,show j=0 by omega]
  | succ r ih =>
    rw [weight]
    refine sum_eq_zero fun i hi => ih i ?_
    exact Nat.le_of_lt_succ ((mem_range.mp hi).trans_le hj)

lemma weight_succ (r j : ℕ) :
    weight (r+1) (j+1)=weight (r+1) j+weight r j := by
  simp only [weight,sum_range_succ]

lemma spline_eq (r N : ℕ) {x : ℝ} (hN : x ≤ N) :
    spline r x = piece r N x := by
  unfold spline piece
  apply sum_subset (range_mono (Nat.ceil_le.mpr hN))
  intro i _ h
  have hv : ⌈x⌉₊ ≤ i := le_of_not_gt (fun a => h (mem_range.mpr a))
  have hi : x ≤ i := Nat.ceil_le.mp hv
  simp [sq,max_eq_right (show x-((i:ℝ)+1) ≤ 0 by linarith)]

lemma spline_zero (r : ℕ) {x : ℝ} (hx : x ≤ (r:ℝ)+2) :
    spline r x=0 := by
  unfold spline piece
  refine sum_eq_zero fun j _ => ?_
  by_cases h : j ≤ r
  · simp [weight_zero r j h]
  have h' : (r:ℝ)+1 ≤ j := by exact_mod_cast (show r+1 ≤ j by omega)
  simp [sq,max_eq_right (show x-((j:ℝ)+1) ≤ 0 by linarith)]

lemma spline_nat (r n : ℕ) : spline r n = piece r n n := spline_eq r n le_rfl

lemma seed_step (n : ℕ) :
    spline 0 (↑(n+2:ℕ)) = spline 0 n + (n:ℝ)^2 := by
  rw [spline_nat,spline_nat]
  unfold piece
  rw [sum_range_succ',sum_range_succ']
  simp only [weight,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have hm : ∀ j : ℕ, (j+1+1)%2=j%2 := by intros; omega
  simp [hm,sq,show (n:ℝ)+2-(1+1)=(n:ℝ) by ring,
    show ∀ j : ℕ,(n:ℝ)+2-(j+1+1+1)=(n:ℝ)-(j+1) by intro j; ring]

lemma next_step (r n : ℕ) : spline (r+1) (↑(n+1:ℕ)) =
    spline (r+1) n + spline r n := by
  rw [spline_nat,spline_nat,spline_nat]
  unfold piece
  rw [sum_range_succ',weight_zero _ 0 (Nat.zero_le _),Nat.cast_zero,zero_mul,add_zero,
    ←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [weight_succ,Nat.cast_add,add_mul]
  push_cast
  simp only [sq,show (n:ℝ)+1-(i+1+1)=(n:ℝ)-(i+1) by ring]

set_option maxHeartbeats 1200000 in
lemma seed_choose (n : ℕ) : spline 0 n = (n.choose 3:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|(_|n)
    · rw [spline_nat]; simp [piece]
    · rw [spline_nat]; norm_num [piece,weight,Nat.choose]
    · rw [seed_step,ih n (by omega),
        show (n+2).choose 3=(n+1).choose 2+((n.choose 2)+(n.choose 3)) by
          rw [Nat.choose_succ_succ,Nat.choose_succ_succ n 2]]
      push_cast
      rw [Nat.cast_choose_two,Nat.cast_choose_two]
      push_cast
      ring

set_option maxHeartbeats 1200000 in
lemma sample (r n : ℕ) : spline r n = (n.choose (r+3) : ℝ) := by
  induction r generalizing n with
  | zero => exact seed_choose n
  | succ r ih =>
    induction n with
    | zero => rw [spline_nat]; simp [piece]
    | succ n hn =>
      rw [next_step,hn,ih,show r+1+3 = r+3+1 by omega,Nat.choose_succ_succ,
          Nat.cast_add,add_comm]

end MaderFull.Spline
end

/-! Each bounded interval uses the same finite list of nonnegative
weights. The primitive has the prescribed derivative on the whole line. -/
noncomputable section
namespace MaderFull.Spline
open Finset Set Filter Topology

set_option maxHeartbeats 1200000 in
lemma convex_local {f : ℝ → ℝ} {v : ℕ → ℝ → ℝ} (r : ℕ)
    (hc : ∀ i, ConvexOn ℝ (Ici 0) (v i))
    (he : ∀ L : ℝ, ∃ N : ℕ, ∀ x ≤ L, f x = ∑ i ∈ range N, (weight r i:ℝ)*v i x) :
    ConvexOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u w hu hw huw
  simp only [smul_eq_mul]
  let L := max (u*x+w*y) (max x y)
  obtain ⟨N,hN⟩ := he L
  rw [hN _ (le_max_left _ _),hN x ((le_max_left x y).trans (le_max_right _ _)),
     hN y ((le_max_right x y).trans (le_max_right _ _)),mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := (hc i).2 hx hy hu hw huw
  simp only [smul_eq_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) (weight r i))).trans_eq ?_
  ring

lemma spline_convex (r : ℕ) : ConvexOn ℝ (Ici 0) (spline r) := by
  refine convex_local (v:=fun i => sq (i+1)) r (fun i => convex_square _) ?_
  exact fun L => ⟨⌈L⌉₊,fun _ h => spline_eq r _ (h.trans (Nat.le_ceil L))⟩

def avg (r : ℕ) (x : ℝ) := spline r x / x

lemma avg_eq (r N : ℕ) {x : ℝ} (hx : x ≤ N) :
    avg r x = ∑ i ∈ range N, (weight r i:ℝ)*(sq (i+1) x / x) := by
  simp only [avg,spline_eq r N hx,piece,sum_div,mul_div_assoc]

lemma avg_convex (r : ℕ) : ConvexOn ℝ (Ici 0) (avg r) := by
  refine convex_local (v:=fun i x => sq (i+1) x / x) r
    (fun i => (convex_ratio (show 0 ≤ (i:ℝ)+1 by positivity)).1) ?_
  exact fun L => ⟨⌈L⌉₊,fun _ h => avg_eq r _ (h.trans (Nat.le_ceil L))⟩

lemma avg_mono (r : ℕ) : MonotoneOn (avg r) (Ici 0) := by
  intro x hx y hy h
  rw [avg_eq _ _ (h.trans (Nat.le_ceil y)),avg_eq _ _ (Nat.le_ceil y)]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (convex_ratio (show 0 ≤ (i:ℝ)+1 by positivity)).2 hx hy h

set_option maxHeartbeats 1200000 in
lemma spline_cross (r : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ConvexOn ℝ (Ici 0) (fun x => spline r (z+x)-spline r z-spline r x) := by
  refine convex_local (v:=fun i x => sq (i+1) (z+x)-sq (i+1) z-sq (i+1) x) r
    (fun i => convex_cross hz _) ?_
  intro L
  obtain ⟨N,hN⟩ := exists_nat_gt (max z (z+L))
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  rw [spline_eq _ N (by linarith : z+x ≤ N),spline_eq _ N h₁.le,spline_eq _ N (by linarith : x ≤ N)]
  simp only [piece,mul_sub,sum_sub_distrib]

lemma spline_cont (r : ℕ) : Continuous (spline r) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt x
  have hv : Continuous (piece r N) := by unfold piece sq; fun_prop
  apply hv.continuousAt.congr
  filter_upwards [gt_mem_nhds hN] with y hy
  exact (spline_eq r N (le_of_lt hy)).symm

set_option maxHeartbeats 1200000 in
lemma avg_cont (r : ℕ) : Continuous (avg r) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x=0
  · subst x
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with y hy
    change y < 1 at hy
    rw [avg,spline_zero r (show y ≤ (r:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) r]),zero_div]
  exact (spline_cont r).continuousAt.div continuousAt_id h

def primitive (r : ℕ) (x : ℝ) := ∫ y in 0..x, avg r y

lemma primitive_deriv (r : ℕ) (x : ℝ) : HasDerivAt (primitive r) (avg r x) x :=
  intervalIntegral.integral_hasDerivAt_right ((avg_cont r).intervalIntegrable 0 x)
    ((avg_cont r).stronglyMeasurableAtFilter _ _) (avg_cont r).continuousAt

set_option maxHeartbeats 1200000 in
lemma primitive_zero (r : ℕ) {x : ℝ} (hx : 0 ≤ x) (he : x ≤ (r:ℝ)+2) :
    primitive r x=0 := by
  unfold primitive
  apply (intervalIntegral.integral_congr (g:=fun _ : ℝ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
  rw [uIcc_of_le hx]
  intro y hy
  rw [avg,spline_zero _ (hy.2.trans he),zero_div]

def large (r : ℕ) : Shape (r+3) where
  h := spline r
  H := avg r
  G := primitive r
  at_nat := sample r
  factor := by
    intro x hx
    rcases hx.eq_or_lt with h|h
    · subst x
      simp [spline_zero r (show (0:ℝ) ≤ (r:ℝ)+2 by positivity)]
    · unfold avg
      field_simp
  h_conv := spline_convex r
  H_conv := avg_convex r
  H_mono := avg_mono r
  C_conv := spline_cross r
  C_inc := by
    intro z Z x y hz hZ hx hy
    linarith [inc (spline_convex r) hz hZ hx hy]
  deriv := fun {_} _ => primitive_deriv r _
  cont := (continuous_iff_continuousAt.mpr
    (fun _ => (primitive_deriv r _).continuousAt)).continuousOn
  G_one := primitive_zero r zero_le_one (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  G_zero := by
    intro _ x hx
    apply primitive_zero r hx.1
    have h := hx.2
    push_cast at h
    linarith

def graph : Shape 2 where
  h := fun x => x*(x-1)/2
  H := fun x => (x-1)/2
  G := fun x => (x-1)^2/4
  at_nat := fun n => (Nat.cast_choose_two ℝ n).symm
  factor := fun {_} _ => by ring
  h_conv := by
    refine ⟨convex_Ici 0,?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    rw [show v=1-u by linarith]
    have h := mul_nonneg (mul_nonneg hu (show 0 ≤ 1-u by linarith)) (sq_nonneg (x-y))
    linarith
  H_conv := by
    refine ⟨convex_Ici 0,?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    linarith
  H_mono := by intro x _ y _ h; linarith
  C_conv := by
    intro z _
    refine ⟨convex_Ici 0,?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    apply le_of_eq
    ring
  C_inc := by
    intro z Z x y hz hZ hx hy
    linarith [mul_nonneg (sub_nonneg.mpr hZ) (sub_nonneg.mpr hy)]
  deriv := by
    intro x _
    have h := (((hasDerivAt_id' x).sub_const 1).pow 2).div_const 4
    rw [show (x-1)/2 = (↑(2:ℕ)*(x-1)^((2:ℕ)-1)*1)/4 by norm_num; ring]
    exact h
  cont := by fun_prop
  G_one := by norm_num
  G_zero := by intro h;omega

end MaderFull.Spline

namespace MaderFull
theorem shape_exists {r : ℕ} (hr : 2 ≤ r) : Nonempty (Shape r) := by
  rcases hr.eq_or_lt with h|h
  · subst r;exact ⟨Spline.graph⟩
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le h
    rw [hs,Nat.add_comm]
    exact ⟨Spline.large s⟩
end MaderFull
end

/-! A capacity at remaining vertex weights which pays for every finite
sequence of activations. Only a single activation inequality is required. -/
noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

def after (w : Fin n → ℝ) (U : Finset (Fin n)) (s : ℝ) (v : Fin n) : ℝ :=
  if v ∈ U then s*w v else w v

def UnitBox (w : Fin n → ℝ) : Prop := ∀ v, w v ∈ Set.Icc (0 : ℝ) 1

def Pays (F : Shape r) (E : Finset (Finset (Fin n))) (W : Finset (Fin n))
    (α : ℝ) (P : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w, UnitBox w → 0 ≤ P w ∧
    ∀ U ⊆ W, ∀ c ∈ Set.Icc (0 : ℝ) 1,
      P (after w U c) + α*(F.G (mass w U/α) - F.G (c*mass w U/α))
        - (1-c)*cost r E w U ≤ P w

def Certificate (F : Shape r) (E : Finset (Finset (Fin n))) (W : Finset (Fin n))
    (α B : ℝ) : Prop :=
  ∃ P, Pays F E W α P ∧ P (fun _ => 1) ≤ B

lemma box_one : UnitBox (n:=n) (fun _ => 1) := fun _ => ⟨zero_le_one,le_rfl⟩

lemma UnitBox.after_mem {w : Fin n → ℝ} (hw : UnitBox w) (U : Finset (Fin n))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : UnitBox (after w U s) := by
  intro v
  by_cases hv : v ∈ U
  · rw [after,if_pos hv]
    exact ⟨mul_nonneg hs.1 (hw v).1,mul_le_one₀ hs.2 (hw v).1 (hw v).2⟩
  · simpa only [after,if_neg hv] using hw v

lemma after_one (w : Fin n → ℝ) (U : Finset (Fin n)) : after w U 1 = w := by
  funext v
  simp [after]

end MaderFull
end

/-! A padded cut for an induced r-uniform family and its missing count. -/
noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n : ℕ}

structure Padded (r k : ℕ) (E : Finset (Finset (Fin n)))
    (W S A B : Finset (Fin n)) : Prop where
  sep : S.card = k
  posA : A.Nonempty
  posB : B.Nonempty
  sub : S ⊆ W
  arms : A ∪ B = W \ S
  disj : Disjoint A B
  cut : ∀ e ∈ E, e ⊆ A ∪ B → e ⊆ A ∨ e ⊆ B

def absent (r : ℕ) (E : Finset (Finset (Fin n))) (W : Finset (Fin n)) : ℝ :=
  ((W.powersetCard r \ E).card : ℝ)

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

def touch (r : ℕ) (U V : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (U.powersetCard r).filter (fun e => (e ∩ V).Nonempty)

lemma le_price {w : Fin n → ℝ} {U : Finset (Fin n)} {v : Fin n} (hv : v ∈ U) :
    w v ≤ price w U := by
  rw [price, dif_pos ⟨v, hv⟩]
  exact le_sup' w hv

lemma price_le {w : Fin n → ℝ} {U : Finset (Fin n)} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ v ∈ U, w v ≤ a) : price w U ≤ a := by
  unfold price
  split
  · exact sup'_le _ _ h
  exact ha

lemma price_nonneg {w : Fin n → ℝ} (h : UnitBox w) (U : Finset (Fin n)) :
    0 ≤ price w U := by
  by_cases he : U.Nonempty
  · obtain ⟨v, hv⟩ := he
    exact (h v).1.trans (le_price hv)
  rw [price, dif_neg he]

lemma price_mono {w w' : Fin n → ℝ} {U : Finset (Fin n)} (h : ∀ v ∈ U, w v ≤ w' v) :
    price w U ≤ price w' U := by
  unfold price
  split
  · exact sup'_le _ _ (fun v hv => (h v hv).trans (le_sup' _ hv))
  exact le_rfl

lemma price_scale {w w' : Fin n → ℝ} {U : Finset (Fin n)} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ v ∈ U, w' v = s * w v) : price w' U = s * price w U := by
  unfold price
  split
  · rename_i hu
    refine le_antisymm (sup'_le _ _ (fun v hv => ?_)) ?_
    · rw [h v hv]
      exact mul_le_mul_of_nonneg_left (le_sup' _ hv) hs
    obtain ⟨v, hv, hm⟩ := exists_mem_eq_sup' hu w
    rw [hm, ← h v hv]
    exact le_sup' _ hv
  exact (mul_zero _).symm

lemma price_one {U : Finset (Fin n)} (h : U.Nonempty) :
    price (fun _ => 1) U = 1 := by
  obtain ⟨v, hv⟩ := h
  exact le_antisymm (price_le zero_le_one (fun _ _ => le_rfl)) (le_price (w := fun _ => 1) hv)

lemma price_le_one {w : Fin n → ℝ} (h : UnitBox w) (U : Finset (Fin n)) :
    price w U ≤ 1 :=
  price_le zero_le_one (fun i _ => (h i).2)

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

namespace Clip
private def share (V e : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ e then 1 / ((V ∩ e).card : ℝ) else 0

private lemma swap_mem {V : Finset (Fin n)} {i j x : Fin n}
    (hi : i ∈ V) (hj : j ∈ V) (hx : x ∈ V) : Equiv.swap i j x ∈ V := by
  by_cases h : x = i
  · simpa only [h, Equiv.swap_apply_left] using hj
  by_cases h' : x = j
  · simpa only [h', Equiv.swap_apply_right] using hi
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

private lemma share_total {V e : Finset (Fin n)} (hv : (e ∩ V).Nonempty) :
    ∑ i ∈ V, share V e i = 1 := by
  rw [inter_comm] at hv
  have hz : 0 < ((V ∩ e).card : ℝ) := by exact_mod_cast card_pos.mpr hv
  unfold share
  rw [← sum_filter, show V.filter (fun i => i ∈ e) = V ∩ e by ext; simp,
    sum_const, nsmul_eq_mul]
  field_simp

set_option maxHeartbeats 1200000 in
private lemma share_swap {V : Finset (Fin n)} {i j : Fin n} (hi : i ∈ V)
    (hj : j ∈ V) (e : Finset (Fin n)) :
    share V e i = share V (e.image (Equiv.swap i j)) j := by
  have hs : V ∩ (e.image (Equiv.swap i j)) = (V ∩ e).image (Equiv.swap i j) := by
    ext v
    constructor
    · intro h
      obtain ⟨hv, hi'⟩ := mem_inter.mp h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi'
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨by
        simpa only [Equiv.swap_apply_self] using swap_mem hi hj hv, hx⟩,rfl⟩
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨swap_mem hi hj (mem_inter.mp hx).1,
        mem_image.mpr ⟨x,(mem_inter.mp hx).2,rfl⟩⟩
  have hjm : j ∈ e.image (Equiv.swap i j) ↔ i ∈ e := by
    constructor
    · intro h
      obtain ⟨x, hx, hjx⟩ := mem_image.mp h
      rwa [show i = x from (Equiv.swap i j).injective (by rw [hjx, Equiv.swap_apply_left])]
    · exact fun h => mem_image.mpr ⟨i, h, Equiv.swap_apply_left i j⟩
  unfold share
  simp only [hs, card_image_of_injective _ (Equiv.swap i j).injective, hjm]

set_option maxHeartbeats 1200000 in
private lemma share_balance {V : Finset (Fin n)} {G : Finset (Finset (Fin n))}
    {i j : Fin n} (hi : i ∈ V) (hj : j ∈ V)
    (hg : ∀ e ∈ G, e.image (Equiv.swap i j) ∈ G) :
    ∑ e ∈ G, share V e i = ∑ e ∈ G, share V e j := by
  let τ := fun (e : Finset (Fin n)) (_ : e ∈ G) => e.image (Equiv.swap i j)
  have ht : ∀ e ∈ G, (e.image (Equiv.swap i j)).image (Equiv.swap i j) = e := by
    intro e _
    simp [image_image, Function.comp_def]
  exact sum_bij' τ τ hg hg ht ht (fun e _ => share_swap hi hj e)

set_option maxHeartbeats 1200000 in
private lemma mean_bound {V : Finset (Fin n)} {G : Finset (Finset (Fin n))}
    (w : Fin n → ℝ) (cost' : Finset (Fin n) → ℝ)
    (hs : ∀ e ∈ G, (e ∩ V).Nonempty)
    (hg : ∀ i ∈ V, ∀ j ∈ V, ∀ e ∈ G, e.image (Equiv.swap i j) ∈ G)
    (hm : ∀ e ∈ G, ∀ i ∈ V, i ∈ e → w i ≤ cost' e) (hv : V.Nonempty) :
    (mass w V / V.card) * G.card ≤ ∑ e ∈ G, cost' e := by
  have hz : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  obtain ⟨j,hj⟩ := hv
  let d := ∑ e ∈ G, share V e j
  have hd : ∀ i ∈ V, ∑ e ∈ G, share V e i = d :=
    fun i hi => share_balance hi hj (hg i hi j hj)
  have he : (G.card : ℝ) = V.card * d := by
    calc
      (G.card : ℝ) = ∑ _ ∈ G, (1 : ℝ) := by simp
      _ = ∑ e ∈ G, ∑ i ∈ V, share V e i :=
        sum_congr rfl (fun e h => (share_total (hs e h)).symm)
      _ = _ := by rw [sum_comm, sum_eq_card_nsmul hd, nsmul_eq_mul]
  calc
    _ = mass w V * d := by rw [he]; field_simp
    _ = ∑ e ∈ G, ∑ i ∈ V, w i * share V e i := by
      rw [mass, sum_mul, sum_comm]
      exact sum_congr rfl (fun i hi => by rw [← mul_sum, hd i hi])
    _ ≤ _ := by
      apply sum_le_sum
      intro e he'
      calc
        _ ≤ ∑ i ∈ V, cost' e * share V e i := by
          apply sum_le_sum
          intro i hi
          by_cases h : i ∈ e
          · exact mul_le_mul_of_nonneg_right (hm e he' i hi h) (by
              unfold share
              split <;> positivity)
          simp [share,h]
        _ = _ := by rw [← mul_sum, share_total (hs e he'), mul_one]

set_option maxHeartbeats 1200000 in
private lemma touch_swap {V U : Finset (Fin n)} (hv : V ⊆ U)
    {i j : Fin n} (hi : i ∈ V) (hj : j ∈ V) {e : Finset (Fin n)}
    (he : e ∈ touch r U V) : e.image (Equiv.swap i j) ∈ touch r U V := by
  obtain ⟨h, x, hx⟩ := mem_filter.mp he
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp h
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro v hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    exact swap_mem (hv hi) (hv hj) (h₁ ha)
  · rwa [card_image_of_injective _ (Equiv.swap i j).injective]
  · exact ⟨_,mem_inter.mpr
      ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, rfl⟩,
        swap_mem hi hj (mem_inter.mp hx).2⟩⟩

lemma mean_touch (w : Fin n → ℝ) {V U : Finset (Fin n)}
    (hv : V ⊆ U) (hne : V.Nonempty) :
    (mass w V / V.card) * (touch r U V).card ≤ ∑ e ∈ touch r U V, price w e :=
  mean_bound w (price w) (fun _ h => (mem_filter.mp h).2)
    (fun _ hi _ hj _ h => touch_swap hv hi hj h)
    (fun _ _ _ _ hie => le_price hie) hne

set_option maxHeartbeats 1200000 in
lemma mean_mix (w : Fin n → ℝ) {S V U : Finset (Fin n)}
    (hs : Disjoint S U) (hv : V ⊆ U) (hne : V.Nonempty) :
    (mass w V / V.card) *
      ((touch r (S ∪ U) V).filter (fun e => (e ∩ S).Nonempty)).card ≤
    ∑ e ∈ (touch r (S ∪ U) V).filter (fun e => (e ∩ S).Nonempty), price w (e ∩ U) := by
  refine mean_bound w (fun e => price w (e ∩ U))
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) ?_
    (fun _ _ _ hi hie => le_price (mem_inter.mpr ⟨hie, hv hi⟩)) hne
  intro i hi j hj e he
  obtain ⟨he', x, hx⟩ := mem_filter.mp he
  obtain ⟨he₁, he₂⟩ := mem_inter.mp hx
  have hm : Equiv.swap i j x = x := Equiv.swap_apply_of_ne_of_ne
    (fun heq => disjoint_left.mp hs he₂ (heq.symm ▸ hv hi))
    (fun heq => disjoint_left.mp hs he₂ (heq.symm ▸ hv hj))
  exact mem_filter.mpr ⟨touch_swap (hv.trans subset_union_right) hi hj he',
    x, mem_inter.mpr ⟨mem_image.mpr ⟨x, he₁, hm⟩,he₂⟩⟩

set_option maxHeartbeats 1200000 in
lemma card_touch (F : Shape r) {U L : Finset (Fin n)} (hl : L ⊆ U) :
    ((touch r U (U \ L)).card : ℝ) = F.h U.card - F.h L.card := by
  have ht : touch r U (U \ L) = U.powersetCard r \ L.powersetCard r := by
    ext e
    simp only [touch, mem_filter, mem_powersetCard, mem_sdiff]
    constructor
    · rintro ⟨hu, x, hx⟩
      exact ⟨hu,fun h => (mem_sdiff.mp (mem_inter.mp hx).2).2 (h.1 (mem_inter.mp hx).1)⟩
    · rintro ⟨hu,hl'⟩
      refine ⟨hu, ?_⟩
      by_contra hn
      exact hl' ⟨fun x hx => by
        by_contra hx'
        exact hn ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hu.1 hx,hx'⟩⟩⟩,hu.2⟩
  have hm : L.powersetCard r ⊆ U.powersetCard r := powersetCard_mono hl
  rw [ht, card_sdiff_of_subset hm, Nat.cast_sub (card_le_card hm),
    card_powersetCard, card_powersetCard,F.at_nat,F.at_nat]

end Clip
end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

namespace Clip

set_option maxHeartbeats 1200000 in
private lemma increment {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {x y d : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hd : 0 ≤ d) :
    f (x+d) - f x ≤ f (y+d) - f y := by
  rcases hd.eq_or_lt with hd | hd
  · simp [← hd]
  have hm : 0 < y - x + d := by linarith
  have h₁ : 0 ≤ (y-x)/(y-x+d) := div_nonneg (sub_nonneg.mpr hy) hm.le
  have h₂ : 0 ≤ d/(y-x+d) := div_nonneg hd.le hm.le
  have h₃ : (y-x)/(y-x+d) + d/(y-x+d) = 1 := by rw [← add_div,div_self hm.ne']
  have he₁ := hf.2 (show x ∈ Set.Ici (0:ℝ) from hx)
    (show y + d ∈ Set.Ici (0:ℝ) from by change 0 ≤ y+d; linarith) h₁ h₂ h₃
  have he₂ := hf.2 (show x ∈ Set.Ici (0:ℝ) from hx)
    (show y + d ∈ Set.Ici (0:ℝ) from by change 0 ≤ y+d; linarith) h₂ h₁
    ((add_comm _ _).trans h₃)
  simp only [smul_eq_mul] at he₁ he₂
  rw [show (y-x)/(y-x+d)*x + d/(y-x+d)*(y+d) = x+d by field_simp; ring] at he₁
  rw [show d/(y-x+d)*x + (y-x)/(y-x+d)*(y+d) = y by field_simp; ring] at he₂
  linear_combination he₁ + he₂ + (f x + f (y+d))*h₃

set_option maxHeartbeats 1200000 in
lemma arm_scalar (F : Shape r) {j m u y a : ℝ}
    (hj : 0 < j) (hm : 0 ≤ m) (hu : 1 ≤ u) (hy : 0 ≤ y) (hy' : y ≤ m)
    (ha : j + m ≤ a) :
    F.h (j*u + y) - F.h y ≤
      u * (F.h (j+m) - F.h m) + j*u * (F.H (a*u) - F.H a) := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hm₁ : 0 < j + m := by linarith
  have hjm : j*u+m ≤ (j+m)*u := by nlinarith
  have h₀ := increment F.h_conv hy hy' (mul_pos hj hu₀).le
  rw [add_comm y, add_comm m (j*u)] at h₀
  refine h₀.trans ?_
  have hs : j/(j+m) + m/(j+m) = 1 := by rw [← add_div,div_self hm₁.ne']
  have he := F.H_conv.2
    (show (j+m)*u ∈ Set.Ici (0:ℝ) from (mul_pos hm₁ hu₀).le)
    (show j+m ∈ Set.Ici (0:ℝ) from hm₁.le)
    (div_nonneg hj.le hm₁.le) (div_nonneg hm hm₁.le) hs
  simp only [smul_eq_mul] at he
  rw [show j/(j+m)*((j+m)*u) + m/(j+m)*(j+m) = j*u+m by field_simp] at he
  have hd : F.H (j*u+m) - F.H (j+m) ≤
      j/(j+m)*(F.H ((j+m)*u) - F.H (j+m)) := by
    linear_combination he + F.H (j+m)*hs
  have hi : F.H ((j+m)*u) - F.H (j+m) ≤ F.H (a*u) - F.H a := by
    have h := increment F.H_conv hm₁.le ha
      (show 0 ≤ (j+m)*(u-1) by exact mul_nonneg hm₁.le (sub_nonneg.mpr hu))
    rw [show j+m+(j+m)*(u-1) = (j+m)*u by ring] at h
    have hle : a+(j+m)*(u-1) ≤ a*u := by nlinarith
    exact h.trans (sub_le_sub (F.H_mono
      (show 0 ≤ a+(j+m)*(u-1) by nlinarith) (show 0 ≤ a*u by nlinarith) hle) le_rfl)
  have hd' : F.H (j*u+m) - F.H (j+m) ≤
      j/(j+m)*(F.H (a*u)-F.H a) :=
    hd.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have hmj : F.H m ≤ F.H (j+m) :=
    F.H_mono hm hm₁.le (by linarith)
  have hpa : 0 < a := hm₁.trans_le ha
  have ha' : a ≤ a*u := by nlinarith
  have hn : 0 ≤ F.H (a*u) - F.H a :=
    sub_nonneg.mpr (F.H_mono hpa.le (mul_pos hpa hu₀).le ha')
  have hjm' : 0 ≤ j*u+m := by positivity
  have hj' : (j*u+m)*(F.H (j*u+m)-F.H (j+m)) ≤ j*u*(F.H (a*u)-F.H a) := by
    calc
      _ ≤ (j*u+m) * (j/(j+m) * (F.H (a*u) - F.H a)) :=
        mul_le_mul_of_nonneg_left hd' hjm'
      _ ≤ ((j+m)*u) * (j/(j+m) * (F.H (a*u) - F.H a)) :=
        mul_le_mul_of_nonneg_right hjm (by positivity)
      _ = _ := by field_simp
  rw [F.factor hjm', F.factor hm, F.factor hm₁.le]
  linear_combination hj' + mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hm)
    (sub_nonneg.mpr hmj)

set_option maxHeartbeats 1200000 in
lemma mix_scalar (F : Shape r) {j m n' α z y u : ℝ}
    (hj : 0 < j) (hz : 0 ≤ z) (hz' : z ≤ m)
    (hy : 0 ≤ y) (hy' : y ≤ n') (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : 1 ≤ α) :
    α*(F.C (z/α) ((j*u+y)/α) - F.C (z/α) (y/α)) ≤
      u * (F.C m (j+n') - F.C m n') := by
  have h₀ : 0 < α := zero_lt_one.trans_le ha
  have hm := hz.trans hz'
  have hn := hy.trans hy'
  have hm' : z/α ≤ m := (div_le_self hz ha).trans hz'
  have hn' : y/α ≤ n' := (div_le_self hy ha).trans hy'
  have h₁ : 0 ≤ u/α := by positivity
  have h₂ : u/α ≤ 1 := (div_le_self hu ha).trans hu'
  have h₃ : 0 ≤ j*u/α := by positivity
  have hc : F.C (z/α) ((j*u+y)/α) - F.C (z/α) (y/α) ≤
      F.C m ((j*u+y)/α) - F.C m (y/α) :=
    F.C_inc (by positivity) hm' (by positivity) (by rw [add_div]; linarith)
  have hic := increment (F.C_conv hm) (by positivity) hn' h₃
  change F.C m (y/α + j*u/α) - F.C m (y/α) ≤
    F.C m (n' + j*u/α) - F.C m n' at hic
  rw [show y/α+j*u/α = (j*u+y)/α by ring] at hic
  have hx := (F.C_conv hm).2 (show j+n' ∈ Set.Ici (0:ℝ) from by exact add_nonneg hj.le hn)
    (show n' ∈ Set.Ici (0:ℝ) from hn) h₁ (sub_nonneg.mpr h₂) (by ring)
  simp only [smul_eq_mul] at hx
  change F.C m (u/α*(j+n') + (1-u/α)*n') ≤
    u/α*F.C m (j+n') + (1-u/α)*F.C m n' at hx
  rw [show u/α*(j+n') + (1-u/α)*n' = n' + j*u/α by ring] at hx
  calc
    _ ≤ α*(u/α * (F.C m (j+n') - F.C m n')) := by
      apply mul_le_mul_of_nonneg_left _ h₀.le
      linarith only [hc,hic,hx]
    _ = _ := by field_simp

end Clip
end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

namespace Clip

set_option maxHeartbeats 1200000 in
lemma card_mix (F : Shape r) {S U L : Finset (Fin n)}
    (hs : Disjoint S U) (hl : L ⊆ U) :
    (((touch r (S ∪ U) (U \ L)).filter (fun e => (e ∩ S).Nonempty)).card : ℝ) =
    F.C S.card U.card - F.C S.card L.card := by
  have hp : touch r U (U \ L) ⊆ touch r (S ∪ U) (U \ L) := by
    intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨powersetCard_mono subset_union_right h,h'⟩
  have heq : (touch r (S ∪ U) (U \ L)).filter (fun e => (e ∩ S).Nonempty) =
      touch r (S ∪ U) (U \ L) \ touch r U (U \ L) := by
    ext e
    simp only [touch,mem_filter,mem_sdiff,mem_powersetCard]
    constructor
    · rintro ⟨he, x, hx⟩
      exact ⟨he, fun h =>
        disjoint_left.mp hs (mem_inter.mp hx).2 (h.1.1 (mem_inter.mp hx).1)⟩
    · rintro ⟨he,hn⟩
      refine ⟨he, ?_⟩
      by_contra hem
      refine hn ⟨⟨?_,he.1.2⟩,he.2⟩
      intro x hx
      exact (mem_union.mp (he.1.1 hx)).resolve_left (fun hu =>
        hem ⟨x,mem_inter.mpr ⟨hx,hu⟩⟩)
  have hv : (S ∪ U) \ (S ∪ L) = U \ L := by
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · intro h
      exact ⟨h.1.resolve_left (fun hs' => h.2 (.inl hs')), fun hl' => h.2 (.inr hl')⟩
    · intro h
      exact ⟨.inr h.1, fun h' => h'.elim
        (fun hs' => disjoint_left.mp hs hs' h.1) h.2⟩
  have hsu : S ∪ L ⊆ S ∪ U := by
    intro i hi
    exact mem_union.mpr ((mem_union.mp hi).imp_right (fun h => hl h))
  have hsl : Disjoint S L := hs.mono_right hl
  have hcs := card_touch F hsu
  rw [hv,card_union_of_disjoint hs,card_union_of_disjoint hsl,Nat.cast_add,Nat.cast_add] at hcs
  rw [heq,card_sdiff_of_subset hp,Nat.cast_sub (card_le_card hp),hcs,card_touch F hl]
  unfold Shape.C
  ring

lemma sum_unit {w : Fin n → ℝ} (hw : UnitBox w) (U : Finset (Fin n)) :
    mass w U ∈ Set.Icc (0:ℝ) U.card := by
  refine ⟨sum_nonneg (fun i _ => (hw i).1), ?_⟩
  calc
    _ ≤ ∑ _ ∈ U, (1:ℝ) := sum_le_sum (fun i _ => (hw i).2)
    _ = _ := by simp

lemma mass_add (w : Fin n → ℝ) {U L : Finset (Fin n)} (hl : L ⊆ U) :
    mass w (U \ L) + mass w L = mass w U := sum_sdiff hl

lemma card_add {U L : Finset (Fin n)} (hl : L ⊆ U) :
    ((U \ L).card : ℝ) + L.card = U.card := by
  rw [← Nat.cast_add,card_sdiff_of_subset hl,Nat.sub_add_cancel (card_le_card hl)]

end Clip
open Clip

set_option maxHeartbeats 1200000 in
theorem clip_mix (F : Shape r) (α : ℝ) (w : Fin n → ℝ) (S U L : Finset (Fin n))
    (hs : Disjoint S U) (hl : L ⊆ U) (ha : 1 ≤ α) (hw : UnitBox w) :
    α * (F.C (mass w S / α) (mass w U / α) - F.C (mass w S / α) (mass w L / α)) ≤
    ∑ e ∈ (touch r (S ∪ U) (U \ L)).filter (fun e => (e ∩ S).Nonempty), price w (e ∩ U) := by
  by_cases h : (U \ L).Nonempty
  · have hj : 0 < ((U \ L).card : ℝ) := by exact_mod_cast card_pos.mpr h
    have hv := sum_unit hw (U \ L)
    have hs' := sum_unit hw S
    have hl' := sum_unit hw L
    have hq := mix_scalar F hj hs'.1 hs'.2 hl'.1 hl'.2
      (div_nonneg hv.1 hj.le) ((div_le_one hj).mpr hv.2) ha
    rw [mul_div_cancel₀ _ hj.ne', mass_add w hl, card_add hl, ← card_mix F hs hl] at hq
    exact hq.trans (mean_mix w hs sdiff_subset h)
  · have hu : U = L := Subset.antisymm
      (by intro i hi; by_contra hn; exact h ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩) hl
    rw [hu, sub_self, mul_zero]
    exact sum_nonneg (fun _ _ => price_nonneg hw _)

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

open Clip
set_option maxHeartbeats 1200000 in
private lemma average_vertex (F : Shape r) (w : Fin n → ℝ) (V : Finset (Fin n))
    {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (hw : UnitBox w)
    (hv : 0 < (V.card:ℝ)) :
    let u := mass w V / V.card / p
    p * (V.card*u * (F.H (a*u) - F.H a)) ≤
      ∑ i ∈ V, w i * (F.H (a * w i / p) - F.H a) := by
  let u := mass w V / V.card / p
  have hju : p * (V.card*u) = mass w V := by unfold u; field_simp
  have hmv : 0 ≤ mass w V := (sum_unit hw V).1
  have hu : 0 ≤ u := div_nonneg (div_nonneg hmv hv.le) hp.le
  have hweight : ∑ _ ∈ V, (1:ℝ) / V.card = 1 := by
    rw [sum_const,nsmul_eq_mul]
    field_simp
  have he := F.h_conv.map_sum_le (t:=V)
    (w:=fun _ => (1:ℝ)/V.card) (p:=fun i => a * w i / p)
    (fun _ _ => by positivity) hweight
    (fun i _ => show 0 ≤ a * w i / p from div_nonneg
      (mul_nonneg ha.le (hw i).1) hp.le)
  simp only [smul_eq_mul] at he
  have hmean : ∑ i ∈ V, (1:ℝ)/V.card * (a*w i / p) = a*u := by
    rw [← mul_sum,← sum_div,← mul_sum]
    unfold u mass
    ring
  rw [hmean,F.factor (mul_nonneg ha.le hu),← mul_sum] at he
  have hb : mass w V * F.H (a*u) ≤ ∑ i ∈ V, w i * F.H (a*w i/p) := by
    calc
      _ = p * V.card / a * (a*u * F.H (a*u)) := by
        rw [← hju]
        field_simp
      _ ≤ p * V.card / a * ((1:ℝ)/V.card * ∑ i ∈ V, F.h (a*w i/p)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by
        rw [mul_sum,mul_sum]
        apply sum_congr rfl
        intro i _
        rw [F.factor (div_nonneg (mul_nonneg ha.le (hw i).1) hp.le)]
        field_simp
  change p * (V.card*u * (F.H (a*u) - F.H a)) ≤ _
  simp only [mul_sub,sum_sub_distrib, ← sum_mul]
  unfold mass at hju hb
  linear_combination hb + (F.H (a*u) - F.H a)*hju

set_option maxHeartbeats 1200000 in
theorem clip_arm (F : Shape r) (a : ℕ) (p : ℝ) (w : Fin n → ℝ) (U L : Finset (Fin n))
    (hl : L ⊆ U) (hu : U.card ≤ a) (hp : 0 < p) (hw : UnitBox w)
    (hlo : ∀ i ∈ L, w i ≤ p) (hhi : ∀ i ∈ U \ L, p ≤ w i) :
    p * (F.h (mass w U / p) - F.h (mass w L / p)) ≤
      (∑ e ∈ touch r U (U \ L), price w e) +
      ∑ i ∈ U \ L, w i * (F.H (a * w i / p) - F.H a) := by
  by_cases h : (U \ L).Nonempty
  · let V := U \ L
    have hj : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr h
    have hcard : (V.card:ℝ) + L.card = U.card := card_add hl
    have hm : 0 ≤ (L.card:ℝ) := by positivity
    have ha : (V.card:ℝ) + L.card ≤ a := by rw [hcard]; exact_mod_cast hu
    have ha₀ : 0 < (a : ℝ) := by linarith
    have hju : p * V.card ≤ mass w V := by
      calc
        _ = ∑ _ ∈ V, p := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ _ := sum_le_sum hhi
    let u := mass w V / V.card / p
    have hu' : 1 ≤ u := (one_le_div hp).mpr ((le_div_iff₀ hj).mpr hju)
    have hy : mass w L / p ≤ L.card := by
      rw [div_le_iff₀ hp]
      calc
        _ ≤ ∑ _ ∈ L, p := sum_le_sum hlo
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    have hx : V.card*u + mass w L / p = mass w U / p := by
      rw [← mass_add w hl]
      change V.card*u + mass w L / p = (mass w V + mass w L)/p
      unfold u
      field_simp
    have hs := arm_scalar F hj hm hu' (div_nonneg (sum_unit hw L).1 hp.le) hy ha
    rw [hx,hcard,← card_touch F hl] at hs
    refine (mul_le_mul_of_nonneg_left hs hp.le).trans ?_
    rw [mul_add, ← mul_assoc p u, show p*u = mass w V/V.card by unfold u; field_simp]
    exact add_le_add (mean_touch w sdiff_subset h)
      (average_vertex F w V hp ha₀ hw hj)
  · have hu' : U = L := Subset.antisymm
      (by intro i hi; by_contra hn; exact h ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩) hl
    rw [hu',sub_self,mul_zero,show L \ L = ∅ from sdiff_self,sum_empty,add_zero]
    exact sum_nonneg (fun _ _ => price_nonneg hw _)

end MaderFull
end

/-! Integrating a rate estimate on one interval with no clipping events.
The statement allows the left endpoint to be zero. -/
noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

lemma at_zero_h (F : Shape r) : F.h 0 = 0 := by
  rw [F.factor le_rfl,zero_mul]

set_option maxHeartbeats 1200000 in
lemma slope_G (F : Shape r) {x s : ℝ} (hx : 0≤x) (hs : 0<s) :
    HasDerivAt (fun u => F.G (u*x)) (F.h (s*x)/s) s := by
  rcases hx.eq_or_lt with ez | hp
  · subst x
    simpa only [mul_zero,at_zero_h,zero_div] using (hasDerivAt_const s (F.G 0))
  have h := (F.deriv (mul_pos hs hp)).comp s ((hasDerivAt_id' s).mul_const x)
  change HasDerivAt (fun u => F.G (u*x)) (F.H (s*x)*(1*x)) s at h
  rw [F.factor (mul_pos hs hp).le,show s*x*F.H (s*x)/s = F.H (s*x)*(1*x) by
    field_simp]
  exact h

lemma cont_G (F : Shape r) {x a b : ℝ} (hx : 0≤x) (ha : 0≤a) :
    ContinuousOn (fun s => F.G (s*x)) (Set.Icc a b) :=
  F.cont.comp ((continuous_id'.mul continuous_const).continuousOn)
    (fun _ hu => mul_nonneg (ha.trans hu.1) hx)

set_option maxHeartbeats 1200000 in
lemma pay_line {f : ℝ → ℝ} {a b d : ℝ} (_ha : 0≤a) (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b))
    (hf : ∀ s ∈ Set.Ioo a b, ∃ v, HasDerivAt f v s ∧ v ≤ d) :
    f b - f a ≤ (b-a)*d := by
  have hp : ∀ s ∈ interior (Set.Icc a b),
      ∃ v, HasDerivAt (fun x => x*d-f x) v s ∧ 0 ≤ v := by
    rw [interior_Icc]
    intro s hs
    obtain ⟨v,hv,hvd⟩ := hf s hs
    refine ⟨_,((hasDerivAt_id' s).mul_const d).sub hv,?_⟩
    simpa using sub_nonneg.mpr hvd
  have hm : MonotoneOn (fun x => x*d-f x) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuous_id'.mul continuous_const).continuousOn.sub hc) ?_ ?_
    · intro x hx
      obtain ⟨v,hv,_⟩ := hp x hx
      exact hv.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨v,hv,h⟩ := hp x hx
      rwa [hv.deriv]
  have e := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp at e
  linarith

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

/-- A differentiable function of the multiplier. The rate is its derivative
with respect to the logarithm of the multiplier, only used in the open interval. -/
def Rate (a b : ℝ) (f q : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc a b) ∧
  ∀ s ∈ Set.Ioo a b, HasDerivAt f (q s/s) s

/-- An amount that covers the integrated rate. -/
def Covers (a b D : ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ f, Rate a b f q ∧ f b-f a ≤ D

section
variable {a b D E t : ℝ} {f g q u : ℝ → ℝ}

theorem Rate.add (h : Rate a b f q) (k : Rate a b g u) :
    Rate a b (fun s => f s+g s) (fun s => q s+u s) := by
  refine ⟨h.1.add k.1,fun s hs => ?_⟩
  rw [add_div]
  exact (h.2 s hs).add (k.2 s hs)

theorem Rate.sub (h : Rate a b f q) (k : Rate a b g u) :
    Rate a b (fun s => f s-g s) (fun s => q s-u s) := by
  refine ⟨h.1.sub k.1,fun s hs => ?_⟩
  rw [sub_div]
  exact (h.2 s hs).sub (k.2 s hs)

theorem Rate.smul (h : Rate a b f q) (t : ℝ) :
    Rate a b (fun s => t*f s) (fun s => t*q s) := by
  refine ⟨continuousOn_const.mul h.1,fun s hs => ?_⟩
  rw [mul_div_assoc]
  exact (h.2 s hs).const_mul t

theorem Rate.compare (h : Rate a b f q) (k : Rate a b g u)
    (ha : 0≤a) (hab : a≤b) (dom : ∀ s ∈ Set.Ioo a b, q s ≤ u s) :
    f b - f a ≤ g b - g a := by
  have ho := h.sub k
  have e := pay_line (d:=0) ha hab ho.1 (by
    intro s hs
    exact ⟨_,ho.2 s hs,div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (dom s hs)) (ha.trans hs.1.le)⟩)
  linarith

theorem rate_const (a b t : ℝ) : Rate a b (fun _ => t) (fun _ => 0) :=
  ⟨continuousOn_const,fun s _ => by simpa using hasDerivAt_const s t⟩

theorem rate_line (ha : 0≤a) (t : ℝ) :
    Rate a b (fun s => s*t) (fun s => s*t) := by
  refine ⟨(continuous_id'.mul continuous_const).continuousOn,fun s hs => ?_⟩
  have h : 0<s := lt_of_le_of_lt ha hs.1
  rw [mul_div_cancel_left₀ _ h.ne']
  simpa only [one_mul] using (hasDerivAt_id' s).mul_const t

theorem rate_mass (F : Shape r) {x α : ℝ} (ha : 0≤a) (hx : 0≤x) (hα : 0<α) :
    Rate a b (fun s => α*F.G (s*x/α)) (fun s => α*F.h (s*x/α)) := by
  simp only [mul_div_assoc]
  refine ⟨continuousOn_const.mul (cont_G F (div_nonneg hx hα.le) ha),fun s hs => ?_⟩
  rw [mul_div_assoc]
  exact (slope_G F (div_nonneg hx hα.le) (lt_of_le_of_lt ha hs.1)).const_mul α

theorem Covers.add (h : Covers a b D q) (k : Covers a b E u) :
    Covers a b (D+E) (fun s => q s+u s) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hz⟩ := k
  refine ⟨_,hf.add hg,?_⟩
  linarith only [he,hz]

theorem Covers.smul (h : Covers a b D q) (ht : 0≤t) :
    Covers a b (t*D) (fun s => t*q s) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨_,hf.smul t,by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left he ht⟩

theorem Covers.mono (h : Covers a b D q) (hd : D ≤ E) :
    Covers a b E q := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨_,hf,he.trans hd⟩

theorem Covers.pay (h : Covers a b D q) (k : Rate a b f u) (ha : 0≤a) (hab : a≤b)
    (dom : ∀ s ∈ Set.Ioo a b, u s ≤ q s) : f b-f a ≤ D := by
  obtain ⟨g,hg,he⟩ := h
  exact (k.compare hg ha hab dom).trans he

theorem covers_sum {ι : Type} {U : Finset ι} {Z : ι → ℝ} {v : ι → ℝ → ℝ}
    (h : ∀ i ∈ U, Covers a b (Z i) (v i)) :
    Covers a b (∑ i ∈ U, Z i) (fun s => ∑ i ∈ U, v i s) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨_,rate_const _ _ 0,by simp⟩
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem covers_linear (ha : 0≤a) (d : ℝ) :
    Covers a b ((b-a)*d) (fun s => s*d) :=
  ⟨_,rate_line ha d,by rw [sub_mul]⟩

theorem rate_reward (F : Shape r) {x α : ℝ} (ha : 0≤a) (hx : 0≤x) (hα : 0<α) (d : ℝ) :
    Rate a b (fun s => α*F.G (s*x/α)-s*d) (fun s => α*F.h (s*x/α)-s*d) :=
  (rate_mass F ha hx hα).sub (rate_line ha d)
end

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

namespace Clip

set_option maxHeartbeats 1200000 in
private lemma all_price (F : Shape r) (w : Fin n → ℝ) (U : Finset (Fin n))
    (hw : UnitBox w) :
    F.h (mass w U) ≤ ∑ e ∈ U.powersetCard r, price w e := by
  have hzr : r ≠ 0 := by
    intro hr
    subst r
    have hf := F.at_nat 0
    norm_num [at_zero_h] at hf
  by_cases hu : U.Nonempty
  · have hp : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hu
    have hm : 0 ≤ mass w U := sum_nonneg (fun i _ => (hw i).1)
    have hm' : mass w U ≤ U.card := by
      calc
        _ ≤ ∑ _ ∈ U, (1:ℝ) := sum_le_sum (fun i _ => (hw i).2)
        _ = _ := by simp
    have ht : touch r U U = U.powersetCard r := by
      apply filter_eq_self.mpr
      intro e he
      obtain ⟨hes,hec⟩ := mem_powersetCard.mp he
      rw [inter_eq_left.mpr hes]
      exact card_pos.mp (hec.symm ▸ Nat.pos_of_ne_zero hzr)
    have hb := mean_touch (r:=r) w (Subset.refl U) hu
    rw [ht, card_powersetCard, ← F.at_nat, F.factor hp.le] at hb
    rw [F.factor hm]
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hb
    exact (mul_le_mul_of_nonneg_left (F.H_mono hm hp.le hm') hm).trans hb
  · have h : mass w U = 0 := by simp [mass,not_nonempty_iff_eq_empty.mp hu]
    rw [h, at_zero_h]
    exact sum_nonneg (fun e _ => price_nonneg hw e)

set_option maxHeartbeats 1200000 in
private lemma first_step (F : Shape r) (w : Fin n → ℝ) (U : Finset (Fin n))
    (hw : UnitBox w) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) :
    F.G (mass w U) - F.G (c * mass w U) ≤
      (1-c) * ∑ e ∈ U.powersetCard r, price w e := by
  have h₀ : 0 ≤ mass w U := sum_nonneg (fun i _ => (hw i).1)
  have hp := all_price F w U hw
  have h := pay_line (d:=∑ e ∈ U.powersetCard r, price w e)
    hc.1 hc.2 (cont_G F h₀ hc.1) (by
      intro s hs
      have hs₀ := hc.1.trans_lt hs.1
      refine ⟨_,slope_G F h₀ hs₀, ?_⟩
      refine le_trans ?_ hp
      rw [div_le_iff₀ hs₀, F.factor (mul_nonneg hs₀.le h₀), F.factor h₀]
      have hd := F.H_mono (mul_nonneg hs₀.le h₀) h₀
        (mul_le_of_le_one_left h₀ hs.2.le)
      linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hs₀.le h₀)])
  simpa only [one_mul] using h

set_option maxHeartbeats 1200000 in
private lemma first_drop (r : ℕ) (E : Finset (Finset (Fin n))) {W U : Finset (Fin n)}
    (hU : U ⊆ W) {w : Fin n → ℝ} (hw : UnitBox w)
    {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) :
    (1-c) * (∑ e ∈ U.powersetCard r \ E, price w e) ≤
    (∑ e ∈ W.powersetCard r \ E, price w e)
      - (∑ e ∈ W.powersetCard r \ E, price (after w U c) e) := by
  have hp : ∀ e, 0 ≤ price w e - price (after w U c) e := by
    intro e
    apply sub_nonneg.mpr
    apply price_mono
    intro i _
    unfold after
    split
    · exact mul_le_of_le_one_left (hw i).1 hc.2
    exact le_rfl
  rw [mul_sum, ← sum_sub_distrib]
  refine le_trans (b := ∑ e ∈ U.powersetCard r \ E,
    (price w e - price (after w U c) e)) ?_ ?_
  · apply sum_le_sum
    intro e he
    have hsub := (mem_powersetCard.mp (mem_sdiff.mp he).1).1
    have hh : price (after w U c) e = c * price w e :=
      price_scale hc.1 (fun i hi => if_pos (hsub hi))
    rw [hh, sub_mul, one_mul]
  · exact sum_le_sum_of_subset_of_nonneg
      (fun e he => mem_sdiff.mpr ⟨powersetCard_mono hU (mem_sdiff.mp he).1,
        (mem_sdiff.mp he).2⟩) (fun i _ _ => hp i)

end Clip

set_option maxHeartbeats 1200000 in
theorem certificate_one (F : Shape r) (E : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    Certificate F E W 1 (((W.powersetCard r \ E).card) : ℝ) := by
  refine ⟨fun w => ∑ e ∈ W.powersetCard r \ E, price w e, ?_, ?_⟩
  · intro w hw
    refine ⟨sum_nonneg (fun e _ => price_nonneg hw e), ?_⟩
    intro U hU c hc
    have h := Clip.first_step F w U hw hc
    rw [← sum_inter_add_sum_sdiff (U.powersetCard r) E (price w)] at h
    have hd := Clip.first_drop r E hU hw hc
    simp only [cost, one_mul, div_one]
    linarith only [h,hd]
  · refine le_trans (b := ∑ _ ∈ W.powersetCard r \ E, (1 : ℝ))
      (sum_le_sum (fun e _ => price_le_one box_one e)) ?_
    simp

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

set_option maxHeartbeats 1200000 in
/-- Split once per threshold, using transitivity to reassemble the result. -/
theorem interval_pieces {R : ℝ → ℝ → Prop} {a b : ℝ} (K : Finset ℝ)
    (hab : a<b) (combine : ∀ x y z, R x y → R y z → R x z)
    (piece : ∀ x y, a≤ x → x<y → y≤ b → (∀ t ∈ K, t≤ x ∨ y≤ t) → R x y) : R a b := by
  induction K using Finset.induction_on generalizing a b with
  | empty => exact piece a b le_rfl hab le_rfl (by simp)
  | @insert z T _ ih =>
    by_cases h : a<z ∧ z<b
    · apply combine a z b
      · refine ih h.1 ?_
        intro x y hx hy hz hT
        refine piece x y hx hy (hz.trans h.2.le) ?_
        intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact Or.inr hz
        · exact hT t ht
      · refine ih h.2 ?_
        intro x y hx hy hz hT
        refine piece x y (h.1.le.trans hx) hy hz ?_
        intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact Or.inl hx
        · exact hT t ht
    · refine ih hab ?_
      intro x y hx hy hz hT
      refine piece x y hx hy hz ?_
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · by_cases hx' : t≤ x
        · exact Or.inl hx'
        exact Or.inr (hz.trans (le_of_not_gt fun hb =>
          h ⟨hx.trans_lt (lt_of_not_ge hx'),hb⟩))
      · exact hT t ht

structure Share (α θ γ : ℝ) : Prop where
  parent : 1≤α
  pos : 0<θ
  small : θ≤1
  scale : 1≤γ
  alt : θ=1 ∨ γ=1
  co : θ*γ≤α

variable {α θ γ a b : ℝ}

lemma Share.gpos (p : Share α θ γ) : 0 < γ := zero_lt_one.trans_le p.scale

lemma Share.apos (p : Share α θ γ) : 0 < α := (mul_pos p.pos p.gpos).trans_le p.co

set_option maxHeartbeats 1200000 in
lemma Share.ratio_mem (p : Share α θ γ) :
    γ/α ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(div_pos p.gpos p.apos).le,(div_le_iff₀ p.apos).mpr ?_⟩
  rw [one_mul]
  rcases p.alt with he|he
  · simpa only [he,one_mul] using p.co
  · rw [he]
    exact p.parent

/-- Arm vertices active below threshold throughout an open piece. -/
def lows (A U : Finset (Fin n)) (w : Fin n → ℝ) (b θ : ℝ) :=
  (A ∩ U).filter (fun v => b*w v ≤ θ)

def breaks (A U : Finset (Fin n)) (w : Fin n → ℝ) (θ : ℝ) :=
  (A ∩ U).image (fun v => θ/w v)

structure Window (A U L : Finset (Fin n)) (w : Fin n → ℝ) (θ a b : ℝ) : Prop where
  left : 0≤ a
  order : a<b
  right : b≤1
  lo : L ⊆ A ∩ U
  low : ∀ v ∈ L, b*w v≤θ
  high : ∀ v ∈ (A ∩ U) \ L, θ≤ a*w v
  full : θ=1 → L=A ∩ U

variable {A U L : Finset (Fin n)} {w : Fin n → ℝ}

set_option maxHeartbeats 1200000 in
lemma make_window (hw : UnitBox w) (hp : 0<θ)
    (ha : 0≤ a) (hab : a<b) (hb : b≤1)
    (ne : ∀ t ∈ breaks A U w θ, t≤ a ∨ b≤ t) :
    Window A U (lows A U w b θ) w θ a b := by
  refine ⟨ha,hab,hb,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · intro v hv
    obtain ⟨hvu,hn⟩ := mem_sdiff.mp hv
    have he : θ < b*w v := lt_of_not_ge fun he => hn (mem_filter.mpr ⟨hvu,he⟩)
    have hpos : 0<w v := lt_of_not_ge fun h =>
      (hp.trans he).not_ge (mul_nonpos_of_nonneg_of_nonpos (ha.trans hab.le) h)
    have hmem : θ/w v ∈ breaks A U w θ := mem_image_of_mem _ hvu
    rcases ne _ hmem with h|h
    · exact (div_le_iff₀ hpos).mp h
    exact False.elim (he.not_ge ((le_div_iff₀ hpos).mp h))
  · intro ht
    refine filter_eq_self.mpr fun v _ => ?_
    rw [ht]
    exact mul_le_one₀ hb (hw v).1 (hw v).2

lemma Window.low_at (q : Window A U L w θ a b) (hw : UnitBox w)
    {s : ℝ} (hs : s≤ b) {v : Fin n} (hv : v∈ L) : after w U s v ≤ θ := by
  rw [after,if_pos (mem_inter.mp (q.lo hv)).2]
  exact (mul_le_mul_of_nonneg_right hs (hw v).1).trans (q.low v hv)

lemma Window.high_at (q : Window A U L w θ a b) (hw : UnitBox w)
    {s : ℝ} (hs : a ≤ s) {v : Fin n} (hv : v∈(A∩U) \ L) : θ ≤ after w U s v := by
  rw [after,if_pos (mem_inter.mp (mem_sdiff.mp hv).1).2]
  exact (q.high v hv).trans (mul_le_mul_of_nonneg_right hs (hw v).1)

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

variable {S A U L : Finset (Fin n)} {w : Fin n → ℝ}
  {α θ γ a b : ℝ}

/-- On the common part weights are rescaled. Off it, arm weights are
clipped at one. Vertices outside the child are kept at one. -/
def side (S A : Finset (Fin n)) (α θ γ : ℝ) (w : Fin n → ℝ) (v : Fin n) :=
  if v ∈ S then γ/α*w v else if v ∈ A then min 1 (w v/θ) else 1

def ray (S : Finset (Fin n)) (α θ γ : ℝ) (w : Fin n → ℝ) (v : Fin n) :=
  if v ∈ S then γ/α*w v else w v/θ

lemma side_S (A : Finset (Fin n)) (α θ γ : ℝ) (w : Fin n → ℝ)
    {v} (hv : v ∈ S) :
    side S A α θ γ w v = γ/α*w v := if_pos hv

lemma side_A (p : Share α θ γ) (hd : Disjoint S A)
    {v} (hv : v ∈ A) (hl : w v≤θ) :
    side S A α θ γ w v = w v/θ := by
  have hn := disjoint_left.mp hd.symm hv
  have hu : w v/θ ≤ 1 := (div_le_one p.pos).mpr hl
  rw [side,if_neg hn,if_pos hv,min_eq_right hu]

lemma side_box (S A : Finset (Fin n)) (p : Share α θ γ) (hw : UnitBox w) :
    UnitBox (side S A α θ γ w) := by
  intro v
  by_cases hv : v∈ S
  · rw [side_S _ _ _ _ _ hv]
    exact ⟨mul_nonneg p.ratio_mem.1 (hw v).1,
      mul_le_one₀ p.ratio_mem.2 (hw v).1 (hw v).2⟩
  rw [side,if_neg hv]
  split
  · exact ⟨le_min zero_le_one (div_nonneg (hw v).1 p.pos.le),min_le_left _ _⟩
  · exact ⟨zero_le_one,le_rfl⟩

lemma side_start (S A : Finset (Fin n)) (p : Share α θ γ) :
    side S A α θ γ (fun _ => 1) = after (fun _ => 1) S (γ/α) := by
  funext v
  have he : (1:ℝ) ≤ 1/θ := (one_le_div p.pos).mpr p.small
  simp only [side,after,min_eq_left he,ite_self]

set_option maxHeartbeats 1200000 in
lemma Window.active (p : Share α θ γ) (hd : Disjoint S A)
    (q : Window A U L w θ a b) (hw : UnitBox w) {s : ℝ} (hs : s≤ b)
    {v} (hv : v∈(S∩U)∪L) :
    side S A α θ γ (after w U s) v = s*ray S α θ γ w v := by
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨hS,hU⟩ := mem_inter.mp hv
    rw [side_S _ _ _ _ _ hS,ray,if_pos hS,after,if_pos hU]
    ring
  · obtain ⟨hA,hU⟩ := mem_inter.mp (q.lo hv)
    rw [side_A p hd hA (q.low_at hw hs hv),ray,
      if_neg (disjoint_left.mp hd.symm hA),after,if_pos hU,mul_div_assoc]

lemma after_hit {s : ℝ} {v} (hw : Fin n → ℝ) (hv : v∈ U) :
    after hw U s v = s*hw v := if_pos hv

lemma after_miss {s : ℝ} {v} (hw : Fin n → ℝ) (hv : v∉U) :
    after hw U s v = hw v := if_neg hv

set_option maxHeartbeats 1200000 in
lemma Window.remains (p : Share α θ γ) (hd : Disjoint S A)
    (q : Window A U L w θ a b) (hw : UnitBox w) :
    side S A α θ γ (after w U a) =
      after (side S A α θ γ (after w U b)) ((S∩U)∪L) (a/b) := by
  have hb := lt_of_le_of_lt q.left q.order
  funext v
  by_cases hv : v∈(S∩U)∪L
  · rw [after_hit _ hv,q.active p hd hw q.order.le hv,
      q.active p hd hw le_rfl hv,←mul_assoc,div_mul_cancel₀ _ hb.ne']
  rw [after_miss _ hv]
  by_cases hu : v∈ U
  · have hn : v∉S := fun hs => hv (mem_union_left L (mem_inter.mpr ⟨hs,hu⟩))
    by_cases hA : v∈ A
    · have hhi : v∈(A∩U) \ L :=
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨hA,hu⟩,fun h => hv (mem_union_right _ h)⟩
      have h1 := (one_le_div p.pos).mpr (q.high_at hw le_rfl hhi)
      have h2 := (one_le_div p.pos).mpr (q.high_at hw q.order.le hhi)
      simp only [side,if_neg hn,if_pos hA,min_eq_left h1,min_eq_left h2]
    simp [side,hn,hA]
  simp [side,after,hu]

lemma ray_pos (S : Finset (Fin n)) (p : Share α θ γ) (hw : UnitBox w) (v : Fin n) :
    0≤ ray S α θ γ w v := by
  unfold ray
  split
  · exact mul_nonneg p.ratio_mem.1 (hw v).1
  · exact div_nonneg (hw v).1 p.pos.le

lemma mass_mul_local {f g : Fin n → ℝ} {T : Finset (Fin n)} {s : ℝ}
    (h : ∀ v∈ T, g v=s*f v) :
    mass g T = s*mass f T := by
  rw [mass,mass,mul_sum]
  exact sum_congr rfl h

end MaderFull
end

/-! The scalar interface for joining the two capacities at a padded cut. -/
noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

def rebate (F : Shape r) (a θ : ℝ) :=
  θ*(F.G (a/θ)-F.G a) - (1-θ)*F.h a

def Joined (F : Shape r) : Prop :=
  ∀ {n k : ℕ} {E : Finset (Finset (Fin n))} {W S A B : Finset (Fin n)}
    {α θ η γ δ X Y : ℝ},
    Padded r k E W S A B → 1 ≤ α →
    0 < θ → θ ≤ 1 → 1 ≤ γ → (θ=1 ∨ γ=1) →
    0 < η → η ≤ 1 → 1 ≤ δ → (η=1 ∨ δ=1) →
    θ*γ+η*δ=α →
    Certificate F E (S∪A) γ X → Certificate F E (S∪B) δ Y →
    Certificate F E W α
      (absent r E W - F.C A.card B.card + (θ+η-1)*F.h k +
        (θ*(X-absent r E (S∪A)) + rebate F A.card θ -
          θ*γ*(F.G ((k:ℝ)/γ)-F.G ((k:ℝ)/α))) +
        (η*(Y-absent r E (S∪B)) + rebate F B.card η -
          η*δ*(F.G ((k:ℝ)/δ)-F.G ((k:ℝ)/α))))

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

/-- The primitive for a single active high vertex. -/
def ramp (F : Shape r) (d θ x : ℝ) :=
  θ/d*(F.G (d*x/θ)-F.G d)-(x-θ)*F.H d

def vertexPot (F : Shape r) (A : Finset (Fin n)) (θ : ℝ) (w : Fin n → ℝ) :=
  ∑ v ∈ A, ramp F A.card θ (max θ (w v))

def vertexRate (F : Shape r) (A T : Finset (Fin n)) (θ : ℝ) (w : Fin n → ℝ) :=
  ∑ v ∈ T, w v*(F.H (A.card*w v/θ)-F.H A.card)

def armCharge (r : ℕ) (A U L : Finset (Fin n)) (w : Fin n → ℝ) :=
  ∑ e ∈ touch r (A∩U) ((A∩U) \ L), price w e

def crossCharge (r : ℕ) (S A B U L M : Finset (Fin n)) (w : Fin n → ℝ) :=
  let Z := (A∩U)∪(B∩U)
  ∑ e ∈ (touch r ((S∩U)∪Z) (Z \ (L∪M))).filter (fun e => (e ∩ (S∩U)).Nonempty),
    price w (e ∩ Z)

def charges (r : ℕ) (S A B U L M : Finset (Fin n)) (w : Fin n → ℝ) :=
  armCharge r A U L w + armCharge r B U M w + crossCharge r S A B U L M w

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

def RateSplit (F : Shape r) : Prop :=
  ∀ {n k : ℕ} {E : Finset (Finset (Fin n))} {W S A B U L M : Finset (Fin n)}
    {α θ η γ δ a b s : ℝ} {w : Fin n → ℝ},
    Padded r k E W S A B → U ⊆ W → Share α θ γ → Share α η δ →
    θ*γ+η*δ=α → UnitBox w → Window A U L w θ a b → Window B U M w η a b →
    s ∈ Set.Ioo a b →
    let y := after w U s
    α*F.h (mass y U / α) ≤
      θ*(γ*F.h (mass (side S A α θ γ y) ((S∩U)∪L) / γ)) +
      η*(δ*F.h (mass (side S B α η δ y) ((S∩U)∪M) / δ)) +
      charges r S A B U L M y +
      vertexRate F A ((A∩U) \ L) θ y +
      vertexRate F B ((B∩U) \ M) η y

end MaderFull
end

/-! A single Jensen inequality is applied to the full masses, and one
to the excess over the two axes at the lower clipped masses. -/
noncomputable section
namespace MaderFull
open Finset
variable {n r : ℕ}
variable {α p q z x y a b : ℝ}

set_option maxHeartbeats 1200000 in
lemma weighted_jensen {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hp : 0 < p) (hq : 0 < q) (he : p+q=α) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α*f ((x+y)/α) ≤ p*f (x/p) + q*f (y/q) := by
  have hα : 0 < α := he ▸ add_pos hp hq
  have e : p/α+q/α=1 := by rw [← add_div,he,div_self hα.ne']
  have h := hf.2 (show x/p ∈ Set.Ici 0 from div_nonneg hx hp.le)
    (show y/q ∈ Set.Ici 0 from div_nonneg hy hq.le)
    (div_nonneg hp.le hα.le) (div_nonneg hq.le hα.le) e
  simp only [smul_eq_mul] at h
  rw [show p/α*(x/p)+q/α*(y/q)=(x+y)/α by field_simp] at h
  calc
    _ ≤ α*(p/α*f (x/p)+q/α*f (y/q)) := mul_le_mul_of_nonneg_left h hα.le
    _ = _ := by field_simp

set_option maxHeartbeats 1200000 in
lemma mass_jensen (F : Shape r) (hp : 0 < p) (hq : 0 < q) (he : p+q=α)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α*F.h ((z+(x+y))/α) - p*F.h (z/α+a/p) - q*F.h (z/α+b/q) ≤
      p*(F.h (x/p)-F.h (a/p)) + q*(F.h (y/q)-F.h (b/q)) +
      α*(F.C (z/α) ((x+y)/α) - F.C (z/α) ((a+b)/α)) := by
  have hα : 0 < α := he ▸ add_pos hp hq
  have h₁ := weighted_jensen F.h_conv hp hq he hx hy
  have h₂ := weighted_jensen (F.C_conv (div_nonneg hz hα.le)) hp hq he ha hb
  unfold Shape.C
  rw [add_div z]
  linear_combination h₁+h₂-F.h (z/α)*he

end MaderFull
end

/-! The two nonnegative arm masses use separate child weights.
The excess at low mass keeps its original parent scale. -/
noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {r n : ℕ} {S U A B L M : Finset (Fin n)} {w : Fin n → ℝ}
  {α θ γ η δ a b s : ℝ}

private lemma split_nonneg (hw : UnitBox w) (U : Finset (Fin n)) :
    0 ≤ mass w U := sum_nonneg fun i _ => (hw i).1

private lemma split_add (w : Fin n → ℝ) (hd : Disjoint A B) :
    mass w (A∪B) = mass w A + mass w B := sum_union hd

set_option maxHeartbeats 1200000 in
private lemma split_side (p : Share α θ γ) (hd : Disjoint S A)
    (q : Window A U L w θ a b) (hw : UnitBox w) (hs : s ≤ b) :
    let y := after w U s
    mass (side S A α θ γ y) ((S∩U)∪L) / γ =
      mass y (S∩U)/α + mass y L/(θ*γ) := by
  let y := after w U s
  let g := side S A α θ γ y
  have h₁ : mass g (S∩U) = γ/α * mass y (S∩U) :=
    mass_mul_local fun _ hi => side_S _ _ _ _ _ (mem_inter.mp hi).1
  have h₂ : mass g L = θ⁻¹ * mass y L := by
    refine mass_mul_local fun v hv => ?_
    unfold g
    rw [side_A p hd (mem_inter.mp (q.lo hv)).1 (q.low_at hw hs hv),div_eq_inv_mul]
  have h₃ : Disjoint (S∩U) L :=
    (hd.mono_left inter_subset_left).mono_right (q.lo.trans inter_subset_left)
  change mass g ((S∩U)∪L) / γ = mass y (S∩U)/α + mass y L/(θ*γ)
  rw [split_add g h₃,h₁,h₂]
  have hg := p.gpos
  have ht := p.pos
  have ha := p.apos
  field_simp

set_option maxHeartbeats 1200000 in
private lemma split_arm (F : Shape r)
    (p : Share α θ γ) (q : Window A U L w θ a b) (hw : UnitBox w)
    (hs : s ∈ Set.Ioo a b) (hy : UnitBox (after w U s)) :
    let y := after w U s
    (θ*γ)*(F.h (mass y (A∩U)/(θ*γ)) - F.h (mass y L/(θ*γ))) ≤
      armCharge r A U L y + vertexRate F A ((A∩U) \ L) θ y := by
  have h := clip_arm F A.card θ _ (A∩U) L q.lo (card_le_card inter_subset_left)
    p.pos hy (fun _ hv => q.low_at hw hs.2.le hv) (fun _ hv => q.high_at hw hs.1.le hv)
  dsimp only
  rcases p.alt with he|he
  · rw [q.full he] at h ⊢
    simpa only [sub_self,mul_zero,armCharge,vertexRate] using h
  · rw [he,mul_one]
    exact h

set_option maxHeartbeats 1200000 in
theorem rateSplit (F : Shape r) :
    RateSplit F := by
  intro n k E W S A B U L M α θ η γ δ a b s w cut hu p q he hw l m hs
  let y := after w U s
  have hy : UnitBox y := hw.after_mem U ⟨l.left.trans hs.1.le,hs.2.le.trans l.right⟩
  have hsa : Disjoint S (A∪B) := by
    rw [cut.arms]
    exact disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv').2 hv
  obtain ⟨hA,hB⟩ := disjoint_union_right.mp hsa
  have hAB : Disjoint (A∩U) (B∩U) := cut.disj.mono inter_subset_left inter_subset_left
  have hLM : Disjoint L M := hAB.mono l.lo m.lo
  have hc : Disjoint (S∩U) ((A∩U)∪(B∩U)) :=
    hsa.mono inter_subset_left (union_subset_union inter_subset_left inter_subset_left)
  have ht : (S∩U) ∪ ((A∩U)∪(B∩U)) = U := by
    ext i
    simp only [mem_union,mem_inter]
    constructor
    · rintro (h|h|h) <;> exact h.2
    · intro hi
      by_cases h : i ∈ S
      · exact Or.inl ⟨h,hi⟩
      have hg : i ∈ A∪B := by rw [cut.arms];exact mem_sdiff.mpr ⟨hu hi,h⟩
      rcases mem_union.mp hg with hj | hj
      · exact Or.inr (Or.inl ⟨hj,hi⟩)
      · exact Or.inr (Or.inr ⟨hj,hi⟩)
  have hp : mass y U = mass y (S∩U) + (mass y (A∩U) + mass y (B∩U)) := by
    rw [←split_add y hAB,←split_add y hc,ht]
  have h₁ := split_arm F p l hw hs hy
  have h₂ := split_arm F q m hw hs hy
  have h₃ := clip_mix F α y _ _ _ hc (union_subset_union l.lo m.lo) p.parent hy
  rw [split_add y hAB,split_add y hLM] at h₃
  have h₄ := mass_jensen F (mul_pos p.pos p.gpos) (mul_pos q.pos q.gpos) he
    (split_nonneg hy (S∩U)) (split_nonneg hy (A∩U)) (split_nonneg hy (B∩U))
    (split_nonneg hy L) (split_nonneg hy M)
  dsimp only at h₁ h₂ ⊢
  rw [hp,split_side p hA l hw hs.2.le,split_side q hB m hw hs.2.le]
  unfold charges crossCharge
  dsimp only
  unfold y at *
  linear_combination h₁+h₂+h₃+h₄

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

def chosenPrice (r : ℕ) (U : Finset (Fin n)) (w : Fin n → ℝ) (e : Finset (Fin n)) :=
  if e ∈ U.powersetCard r then price w e else 0

def mixedSet (r : ℕ) (S A B U L M : Finset (Fin n)) :=
  let Z := (A∩U)∪(B∩U)
  (touch r ((S∩U)∪Z) (Z \ (L∪M))).filter (fun e => (e ∩ (S∩U)).Nonempty)

def charged (r : ℕ) (S A B U L M : Finset (Fin n)) (w : Fin n → ℝ)
    (e : Finset (Fin n)) :=
  (if e ∈ touch r (A∩U) ((A∩U) \ L) then price w e else 0) +
  (if e ∈ touch r (B∩U) ((B∩U) \ M) then price w e else 0) +
  (if e ∈ mixedSet r S A B U L M then price w (e ∩ ((A∩U)∪(B∩U))) else 0)

def PresentBound (r : ℕ) : Prop :=
  ∀ {n k : ℕ} {E : Finset (Finset (Fin n))} {W S A B U L M e : Finset (Fin n)}
    {α θ η γ δ a b s : ℝ} {w : Fin n → ℝ},
    Padded r k E W S A B → U ⊆ W → Share α θ γ → Share α η δ →
    θ*γ+η*δ=α → UnitBox w → Window A U L w θ a b → Window B U M w η a b →
    s ∈ Set.Ioo a b → e ∈ W.powersetCard r → e ∈ E →
    let y := after w U s
    θ*chosenPrice r ((S∩U)∪L) (side S A α θ γ y) e +
      η*chosenPrice r ((S∩U)∪M) (side S B α η δ y) e +
      charged r S A B U L M y e ≤ chosenPrice r U y e

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

namespace Edge
variable {k : ℕ} {E : Finset (Finset (Fin n))} {W S A B U L M e : Finset (Fin n)}
    {α θ η γ δ : ℝ} {y : Fin n → ℝ}

set_option maxHeartbeats 1200000 in
lemma scale_le (p : Share α θ γ) (hy : UnitBox y) (S A e : Finset (Fin n))
    (he : e ⊆ S ∪ A) :
    θ * price (side S A α θ γ y) e ≤ price y e := by
  rw [← price_scale (w := side S A α θ γ y) (w' := fun v => θ*side S A α θ γ y v)
    (U:=e) p.pos.le (fun _ _ => rfl)]
  apply price_mono
  intro v hv
  by_cases h : v ∈ S
  · rw [side_S _ _ _ _ _ h]
    refine (mul_le_of_le_one_left
      (mul_nonneg p.ratio_mem.1 (hy v).1) p.small).trans ?_
    exact mul_le_of_le_one_left (hy v).1 p.ratio_mem.2
  have h' := (mem_union.mp (he hv)).resolve_left h
  rw [side,if_neg h,if_pos h']
  exact (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) _) p.pos.le).trans
    (le_of_eq (mul_div_cancel₀ _ p.pos.ne'))

set_option maxHeartbeats 1200000 in
lemma both (p : Share α θ γ) (q : Share α η δ) (hs : θ*γ + η*δ = α)
    (he : e ⊆ S) :
    θ * price (side S A α θ γ y) e + η * price (side S B α η δ y) e = price y e := by
  rw [price_scale (w:=y) (w':=side S A α θ γ y) (U:=e) p.ratio_mem.1
      (fun _ hv => side_S A α θ γ y (he hv)),
    price_scale (w:=y) (w':=side S B α η δ y) (U:=e) q.ratio_mem.1
      (fun _ hv => side_S B α η δ y (he hv))]
  have hp := p.apos
  calc
    _ = ((θ*γ + η*δ)/α)*price y e := by ring
    _ = _ := by rw [hs,div_self hp.ne',one_mul]

set_option maxHeartbeats 1200000 in
private lemma arm_hit (hs : Disjoint S A) (hd : Disjoint A B)
    (hm : M ⊆ B ∩ U) (he : e ∈ touch r (A∩U) ((A∩U) \ L)) :
    e ∈ U.powersetCard r ∧ e ∉ ((S∩U)∪L).powersetCard r ∧
    e ∉ ((S∩U)∪M).powersetCard r ∧ e ∉ touch r (B∩U) ((B∩U) \ M) ∧
    ¬ (e ∩ (S∩U)).Nonempty := by
  obtain ⟨he',i,hi⟩ := mem_filter.mp he
  obtain ⟨heu,hec⟩ := mem_powersetCard.mp he'
  obtain ⟨hie,hi'⟩ := mem_inter.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi'
  have hiA := (mem_inter.mp hi₁).1
  have hnS : i ∉ S∩U := fun h => disjoint_left.mp hs (mem_inter.mp h).1 hiA
  have hnB := disjoint_left.mp hd hiA
  refine ⟨mem_powersetCard.mpr ⟨heu.trans inter_subset_right,hec⟩,
    fun h => hi₂ ((mem_union.mp ((mem_powersetCard.mp h).1 hie)).resolve_left hnS),
    fun h => hnB (mem_inter.mp (hm ((mem_union.mp ((mem_powersetCard.mp h).1 hie)).resolve_left hnS))).1,
    fun h => hnB (mem_inter.mp ((mem_powersetCard.mp (mem_filter.mp h).1).1 hie)).1, ?_⟩
  rintro ⟨v,hv⟩
  exact disjoint_left.mp hs (mem_inter.mp (mem_inter.mp hv).2).1
    (mem_inter.mp (heu (mem_inter.mp hv).1)).1

set_option maxHeartbeats 1200000 in
private lemma cross_hit (hs : Disjoint S A) (hs' : Disjoint S B)
    (he : e ∈ mixedSet r S A B U L M) :
    e ∈ U.powersetCard r ∧ e ∉ ((S∩U)∪L).powersetCard r ∧
    e ∉ ((S∩U)∪M).powersetCard r := by
  obtain ⟨he',i,hi⟩ := mem_filter.mp (mem_filter.mp he).1
  obtain ⟨heu,hec⟩ := mem_powersetCard.mp he'
  obtain ⟨hie,hi'⟩ := mem_inter.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi'
  have hnS : i ∉ S∩U := by
    intro h
    rcases mem_union.mp hi₁ with hA | hB
    · exact disjoint_left.mp hs (mem_inter.mp h).1 (mem_inter.mp hA).1
    · exact disjoint_left.mp hs' (mem_inter.mp h).1 (mem_inter.mp hB).1
  have hU : e ⊆ U := heu.trans
    (union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right))
  exact ⟨mem_powersetCard.mpr ⟨hU,hec⟩,
    fun h => hi₂ (mem_union_left M ((mem_union.mp ((mem_powersetCard.mp h).1 hie)).resolve_left hnS)),
    fun h => hi₂ (mem_union_right L ((mem_union.mp ((mem_powersetCard.mp h).1 hie)).resolve_left hnS))⟩

set_option maxHeartbeats 1200000 in
private lemma free_price (p : Share α θ γ) (q : Share α η δ)
    (hα : θ*γ+η*δ=α) (hy : UnitBox y) (hd : Disjoint A B)
    (hl : L ⊆ A∩U) (hm : M ⊆ B∩U) :
    θ*chosenPrice r ((S∩U)∪L) (side S A α θ γ y) e +
      η*chosenPrice r ((S∩U)∪M) (side S B α η δ y) e ≤ chosenPrice r U y e := by
  have hul : ((S∩U)∪L).powersetCard r ⊆ U.powersetCard r :=
    powersetCard_mono (union_subset inter_subset_right (hl.trans inter_subset_right))
  have hum : ((S∩U)∪M).powersetCard r ⊆ U.powersetCard r :=
    powersetCard_mono (union_subset inter_subset_right (hm.trans inter_subset_right))
  unfold chosenPrice
  by_cases h₁ : e ∈ ((S∩U)∪L).powersetCard r
  · rw [if_pos h₁,if_pos (hul h₁)]
    have hA : e ⊆ S∪A := (mem_powersetCard.mp h₁).1.trans
      (union_subset (inter_subset_left.trans subset_union_left)
        ((hl.trans inter_subset_left).trans subset_union_right))
    by_cases h₂ : e ∈ ((S∩U)∪M).powersetCard r
    · rw [if_pos h₂]
      have hB : e ⊆ S∪B := (mem_powersetCard.mp h₂).1.trans
        (union_subset (inter_subset_left.trans subset_union_left)
          ((hm.trans inter_subset_left).trans subset_union_right))
      refine le_of_eq (both p q hα ?_)
      intro i hi
      by_contra hn
      exact disjoint_left.mp hd ((mem_union.mp (hA hi)).resolve_left hn)
        ((mem_union.mp (hB hi)).resolve_left hn)
    rw [if_neg h₂,mul_zero,add_zero]
    exact scale_le p hy S A e hA
  rw [if_neg h₁,mul_zero,zero_add]
  by_cases h₂ : e ∈ ((S∩U)∪M).powersetCard r
  · rw [if_pos h₂,if_pos (hum h₂)]
    exact scale_le q hy S B e ((mem_powersetCard.mp h₂).1.trans
      (union_subset (inter_subset_left.trans subset_union_left)
        ((hm.trans inter_subset_left).trans subset_union_right)))
  rw [if_neg h₂,mul_zero]
  split
  · exact price_nonneg hy e
  exact le_rfl

set_option maxHeartbeats 1200000 in
theorem local_bound (p : Share α θ γ) (q : Share α η δ)
    (hα : θ*γ+η*δ=α) (hy : UnitBox y)
    (hs : Disjoint S A) (hs' : Disjoint S B) (hd : Disjoint A B)
    (hl : L ⊆ A∩U) (hm : M ⊆ B∩U) :
    θ*chosenPrice r ((S∩U)∪L) (side S A α θ γ y) e +
      η*chosenPrice r ((S∩U)∪M) (side S B α η δ y) e +
      charged r S A B U L M y e ≤ chosenPrice r U y e := by
  by_cases hA : e ∈ touch r (A∩U) ((A∩U) \ L)
  · obtain ⟨hu,h₁,h₂,hB,hc⟩ := arm_hit hs hd hm hA
    have hC : e ∉ mixedSet r S A B U L M := fun h => hc (mem_filter.mp h).2
    simp only [charged,chosenPrice,if_pos hu,if_pos hA,if_neg hB,if_neg h₁,if_neg h₂,
      if_neg hC,mul_zero,zero_add,add_zero,le_refl]
  by_cases hB : e ∈ touch r (B∩U) ((B∩U) \ M)
  · obtain ⟨hu,h₂,h₁,_,hc⟩ := arm_hit hs' hd.symm hl hB
    have hC : e ∉ mixedSet r S A B U L M := fun h => hc (mem_filter.mp h).2
    simp only [charged,chosenPrice,if_pos hu,if_neg hA,if_pos hB,if_neg h₁,if_neg h₂,
      if_neg hC,mul_zero,zero_add,add_zero,le_refl]
  by_cases hC : e ∈ mixedSet r S A B U L M
  · obtain ⟨hu,h₁,h₂⟩ := cross_hit hs hs' hC
    simp only [charged,chosenPrice,if_pos hu,if_neg hA,if_neg hB,if_neg h₁,if_neg h₂,
      if_pos hC,mul_zero,zero_add,add_zero]
    exact price_le (price_nonneg hy e) (fun _ h => le_price (mem_inter.mp h).1)
  simp only [charged,if_neg hA,if_neg hB,if_neg hC,add_zero]
  exact free_price p q hα hy hd hl hm

end Edge

set_option maxHeartbeats 1200000 in
theorem presentBound (r : ℕ) : PresentBound r := by
  intro n k E W S A B U L M e α θ η γ δ a b s w hcut _ p q hα hw hL hM hs _ _
  have hsAB : Disjoint S (A ∪ B) := by
    rw [hcut.arms]
    exact disjoint_left.mpr (fun _ hS h => (mem_sdiff.mp h).2 hS)
  exact Edge.local_bound p q hα (hw.after_mem U
    ⟨hL.left.trans hs.1.le,hs.2.le.trans hL.right⟩)
    (hsAB.mono_right subset_union_left) (hsAB.mono_right subset_union_right)
    hcut.disj hL.lo hM.lo

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

namespace Edge

set_option maxHeartbeats 1200000 in
lemma chosen_total (r : ℕ) (E : Finset (Finset (Fin n))) {W U : Finset (Fin n)}
    (w : Fin n → ℝ) (hu : U ⊆ W) :
    (∑ e ∈ W.powersetCard r ∩ E, chosenPrice r U w e) = cost r E w U := by
  unfold chosenPrice cost
  rw [← sum_filter]
  have h : (W.powersetCard r ∩ E).filter (fun e => e ∈ U.powersetCard r) =
      U.powersetCard r ∩ E := by
    ext e
    simp only [mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨powersetCard_mono hu h.1,h.2⟩,h.1⟩⟩
  rw [h]

private lemma restricted_sum {X Y : Finset (Finset (Fin n))} (f : Finset (Fin n) → ℝ)
    (h : Y ⊆ X) :
    (∑ e ∈ X, if e ∈ Y then f e else 0) = ∑ e ∈ Y, f e := by
  rw [← sum_filter, show X.filter (fun e => e ∈ Y) = Y by
    ext e
    exact mem_filter.trans ⟨fun h => h.2, fun he => ⟨h he,he⟩⟩]

private lemma touch_subset {U W Z : Finset (Fin n)} (hu : U ⊆ W) :
    touch r U Z ⊆ W.powersetCard r :=
  fun _ he => powersetCard_mono hu (mem_filter.mp he).1

set_option maxHeartbeats 1200000 in
lemma charged_total (r : ℕ) (E : Finset (Finset (Fin n)))
    {W S A B U L M : Finset (Fin n)} (w : Fin n → ℝ) (hu : U ⊆ W) :
    charges r S A B U L M w =
      (∑ e ∈ W.powersetCard r ∩ E, charged r S A B U L M w e) +
      ∑ e ∈ W.powersetCard r \ E, charged r S A B U L M w e := by
  rw [sum_inter_add_sum_sdiff]
  have hA : touch r (A∩U) ((A∩U) \ L) ⊆ W.powersetCard r :=
    touch_subset (inter_subset_right.trans hu)
  have hB : touch r (B∩U) ((B∩U) \ M) ⊆ W.powersetCard r :=
    touch_subset (inter_subset_right.trans hu)
  have hC : mixedSet r S A B U L M ⊆ W.powersetCard r := by
    intro e he
    have hz : (S∩U) ∪ ((A∩U) ∪ (B∩U)) ⊆ W :=
      (union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)).trans hu
    exact touch_subset hz (mem_filter.mp he).1
  unfold charged
  rw [sum_add_distrib, sum_add_distrib, restricted_sum _ hA,
    restricted_sum _ hB, restricted_sum _ hC]
  rfl

end Edge

set_option maxHeartbeats 1200000 in
theorem presentTotal (r : ℕ) :
  ∀ {n k : ℕ} {E : Finset (Finset (Fin n))} {W S A B U L M : Finset (Fin n)}
    {α θ η γ δ a b s : ℝ} {w : Fin n → ℝ},
    Padded r k E W S A B → U ⊆ W → Share α θ γ → Share α η δ →
    θ*γ+η*δ=α → UnitBox w → Window A U L w θ a b → Window B U M w η a b →
    s ∈ Set.Ioo a b →
    let y := after w U s
    θ*cost r E (side S A α θ γ y) ((S∩U)∪L) +
      η*cost r E (side S B α η δ y) ((S∩U)∪M) +
      charges r S A B U L M y ≤ cost r E y U +
      ∑ e ∈ W.powersetCard r \ E, charged r S A B U L M y e := by
  intro n k E W S A B U L M α θ η γ δ a b s w hcut hu p q hα hw hL hM hs
  have hl : (S∩U)∪L ⊆ W :=
    (union_subset inter_subset_right (hL.lo.trans inter_subset_right)).trans hu
  have hm : (S∩U)∪M ⊆ W :=
    (union_subset inter_subset_right (hM.lo.trans inter_subset_right)).trans hu
  have he := sum_le_sum (s:=W.powersetCard r ∩ E)
    (fun e h => presentBound r hcut hu p q hα hw hL hM hs
      (mem_inter.mp h).1 (mem_inter.mp h).2)
  dsimp only at he ⊢
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, Edge.chosen_total r E _ hl,
    Edge.chosen_total r E _ hm, Edge.chosen_total r E _ hu] at he
  rw [Edge.charged_total r E _ hu, ← add_assoc]
  exact add_le_add he le_rfl

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

def bill (S A B : Finset (Fin n)) (θ η : ℝ) (w : Fin n → ℝ) (e : Finset (Fin n)) :=
  if e ⊆ S then (0 : ℝ)
  else if e ⊆ S ∪ A then max 0 (price w (e ∩ A) - θ)
  else if e ⊆ S ∪ B then max 0 (price w (e ∩ B) - η)
  else if (e ∩ S).Nonempty then price w (e ∩ (A∪B)) else 0

def missingPot (r : ℕ) (E : Finset (Finset (Fin n))) (W S A B : Finset (Fin n))
    (θ η : ℝ) (w : Fin n → ℝ) :=
  ∑ e ∈ W.powersetCard r \ E, bill S A B θ η w e

def BillStart (F : Shape r) : Prop :=
  ∀ {n k : ℕ} {E : Finset (Finset (Fin n))} {W S A B : Finset (Fin n)}
    {θ η : ℝ}, Padded r k E W S A B → θ ≤ 1 → η ≤ 1 →
    missingPot r E W S A B θ η (fun _ => 1) ≤
      absent r E W - θ*absent r E (S∪A) - η*absent r E (S∪B) +
        (θ+η-1)*absent r E S - F.C A.card B.card

end MaderFull
end

/-! Exact initial missing-set budget at a padded cut. -/
noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r k : ℕ} {E : Finset (Finset (Fin n))}
  {W S A B e : Finset (Fin n)}

namespace Initial

def forced (r : ℕ) (A B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (A ∪ B).powersetCard r \ (A.powersetCard r ∪ B.powersetCard r)

set_option maxHeartbeats 1200000 in
lemma forced_size (F : Shape r) (hd : Disjoint A B) :
    ((forced r A B).card : ℝ) = F.C A.card B.card := by
  have hr : 0 < r := by
    by_contra! h
    have z := F.at_nat 0
    rw [Nat.cast_zero,F.factor le_rfl,zero_mul,show r=0 by omega] at z
    norm_num at z
  have sub : A.powersetCard r ∪ B.powersetCard r ⊆ (A ∪ B).powersetCard r :=
    union_subset (powersetCard_mono subset_union_left) (powersetCard_mono subset_union_right)
  have ds : Disjoint (A.powersetCard r) (B.powersetCard r) := by
    refine disjoint_left.mpr fun e ha hb => ?_
    obtain ⟨ea,es⟩ := mem_powersetCard.mp ha
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by omega)
    exact disjoint_left.mp hd (ea hv) ((mem_powersetCard.mp hb).1 hv)
  have count := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint ds,card_powersetCard,card_powersetCard,
    card_powersetCard,card_union_of_disjoint hd] at count
  have realCount : ((forced r A B).card : ℝ) +
      ((A.card.choose r:ℝ)+(B.card.choose r:ℝ)) = ((A.card+B.card).choose r:ℝ) := by
    unfold forced
    exact_mod_cast count
  rw [Shape.C,←Nat.cast_add,F.at_nat,F.at_nat,F.at_nat]
  linarith only [realCount]

lemma forced_sub (p : Padded r k E W S A B) :
    forced r A B ⊆ W.powersetCard r \ E := by
  intro e he
  obtain ⟨he',hn⟩ := mem_sdiff.mp he
  obtain ⟨hs,hr⟩ := mem_powersetCard.mp he'
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hs.trans ?_,hr⟩, ?_⟩
  · rw [p.arms]
    exact sdiff_subset
  · intro h
    exact hn (mem_union.mpr ((p.cut e h hs).imp
      (fun ha => mem_powersetCard.mpr ⟨ha,hr⟩)
      (fun hb => mem_powersetCard.mpr ⟨hb,hr⟩)))

set_option maxHeartbeats 1200000 in
lemma weight_sum {X : Finset (Fin n)} (r : ℕ) (E : Finset (Finset (Fin n)))
    (hx : X ⊆ W) (a : ℝ) :
    (∑ e ∈ W.powersetCard r \ E, if e ⊆ X then a else 0) = a*absent r E X := by
  have hf : (W.powersetCard r \ E).filter (fun e => e ⊆ X) = X.powersetCard r \ E := by
    ext e
    simp only [mem_filter,mem_sdiff,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨h.1.1.trans hx,h.1.2⟩,h.2⟩,h.1.1⟩⟩
  rw [←sum_filter,hf,sum_const,nsmul_eq_mul,absent,mul_comm]

lemma outside_hit {X : Finset (Fin n)} (he : ¬ e ⊆ S) (hx : e ⊆ S∪X) :
    (e ∩ X).Nonempty := by
  obtain ⟨v,hv,hn⟩ := not_subset.mp he
  exact ⟨v,mem_inter.mpr ⟨hv,(mem_union.mp (hx hv)).resolve_left hn⟩⟩

set_option maxHeartbeats 1200000 in
lemma avoid_forced (p : Padded r k E W S A B) (he : e ⊆ S∪A ∨ e ⊆ S∪B) :
    e ∉ forced r A B := by
  intro hf
  obtain ⟨h,hn⟩ := mem_sdiff.mp hf
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
  rw [p.arms] at hs
  have strip : ∀ X, e ⊆ S∪X → e ∈ X.powersetCard r := by
    intro X hu
    exact mem_powersetCard.mpr ⟨fun _ hv =>
      (mem_union.mp (hu hv)).resolve_left (mem_sdiff.mp (hs hv)).2,hc⟩
  exact hn (mem_union.mpr (he.imp (strip A) (strip B)))

set_option maxHeartbeats 1200000 in
lemma bill_one {θ η : ℝ} (p : Padded r k E W S A B) (ht : θ ≤ 1)
    (hn : η ≤ 1) (he : e ∈ W.powersetCard r \ E) :
    bill S A B θ η (fun _ => 1) e =
      1 - (if e ⊆ S ∪ A then θ else 0) - (if e ⊆ S ∪ B then η else 0) +
        (if e ⊆ S then θ+η-1 else 0) - (if e ∈ forced r A B then 1 else 0) := by
  obtain ⟨hw,hr⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
  have ue : e ⊆ S ∪ (A ∪ B) := by
    rw [p.arms,union_comm,sdiff_union_of_subset p.sub]
    exact hw
  by_cases hs : e ⊆ S
  · have ha : e ⊆ S∪A := hs.trans subset_union_left
    have hb : e ⊆ S∪B := hs.trans subset_union_left
    simp only [bill,if_pos hs,if_pos ha,if_pos hb,if_neg (avoid_forced p (Or.inl ha))]
    ring
  by_cases ha : e ⊆ S∪A
  · have hb : ¬ e ⊆ S∪B := by
      intro hb
      obtain ⟨v,hv,hv'⟩ := not_subset.mp hs
      exact disjoint_left.mp p.disj ((mem_union.mp (ha hv)).resolve_left hv')
        ((mem_union.mp (hb hv)).resolve_left hv')
    simp only [bill,if_neg hs,if_pos ha,if_neg hb,if_neg (avoid_forced p (Or.inl ha)),
      price_one (outside_hit hs ha),max_eq_right (sub_nonneg.mpr ht)]
    ring
  by_cases hb : e ⊆ S∪B
  · simp only [bill,if_neg hs,if_neg ha,if_pos hb,if_neg (avoid_forced p (Or.inr hb)),
      price_one (outside_hit hs hb),max_eq_right (sub_nonneg.mpr hn)]
    ring
  by_cases hc : (e ∩ S).Nonempty
  · have nf : e ∉ forced r A B := by
      obtain ⟨v,hv⟩ := hc
      intro h
      have hh := (mem_powersetCard.mp (mem_sdiff.mp h).1).1
      rw [p.arms] at hh
      exact (mem_sdiff.mp (hh (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
    simp [bill,hs,ha,hb,hc,price_one (outside_hit hs ue),nf]
  have hf : e ∈ forced r A B := by
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,hr⟩,?_⟩
    · intro v hv
      exact (mem_union.mp (ue hv)).resolve_left (fun z => hc ⟨v,mem_inter.mpr ⟨hv,z⟩⟩)
    · intro h
      rcases mem_union.mp h with h|h
      · exact ha ((mem_powersetCard.mp h).1.trans subset_union_right)
      exact hb ((mem_powersetCard.mp h).1.trans subset_union_right)
  simp [bill,hs,ha,hb,hc,hf]

end Initial

open Initial in
set_option maxHeartbeats 1200000 in
theorem billStart (F : Shape r) : BillStart F := by
  intro n k E W S A B θ η p ht hn
  have hu : A ∪ B ⊆ W := by rw [p.arms]; exact sdiff_subset
  have ha : S∪A ⊆ W := union_subset p.sub (subset_union_left.trans hu)
  have hb : S∪B ⊆ W := union_subset p.sub (subset_union_right.trans hu)
  have eq : (W.powersetCard r \ E).filter (fun e => e ∈ forced r A B) = forced r A B := by
    ext e
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨forced_sub p h,h⟩⟩
  have ec : (∑ e ∈ W.powersetCard r \ E,
      if e ∈ forced r A B then (1:ℝ) else 0) = F.C A.card B.card := by
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,forced_size F p.disj]
  apply le_of_eq
  rw [missingPot]
  refine (sum_congr rfl (fun e he => bill_one p ht hn he)).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    weight_sum r E ha,weight_sum r E hb,weight_sum r E p.sub,ec,
    sum_const,nsmul_eq_mul,mul_one]
  rfl

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

variable {a b d θ x : ℝ}

set_option maxHeartbeats 1200000 in
lemma ramp_rate (F : Shape r) (ha : 0 ≤ a) (hd : 0<d) (hp : 0<θ) (hx : 0≤ x) :
    Rate a b (fun s => ramp F d θ (s*x))
      (fun s => s*x*(F.H (d*(s*x)/θ)-F.H d)) := by
  have hg : Rate a b (fun s => F.G (s*(d*x/θ))) (fun s => F.h (s*(d*x/θ))) :=
    ⟨cont_G F (by positivity) ha,fun s hs =>
      slope_G F (by positivity) (lt_of_le_of_lt ha hs.1)⟩
  have h := ((hg.sub (rate_const _ _ (F.G d))).smul (θ/d)).sub
    (((rate_line ha x).sub (rate_const _ _ θ)).smul (F.H d))
  have e : (fun s : ℝ => ramp F d θ (s*x)) =
      (fun s => θ/d*(F.G (s*(d*x/θ))-F.G d)-F.H d*(s*x-θ)) := by
    funext s
    rw [ramp,show d*(s*x)/θ=s*(d*x/θ) by ring]
    ring
  rw [e]
  refine ⟨h.1,?_⟩
  intro s hs
  have hs' := lt_of_le_of_lt ha hs.1
  have hh := h.2 s hs
  convert hh using 1
  dsimp only
  rw [F.factor (show 0≤ s*(d*x/θ) by positivity),
    show d*(s*x)/θ=s*(d*x/θ) by ring]
  field_simp
  ring

lemma ramp_zero (F : Shape r) (d : ℝ) (hp : 0<θ) : ramp F d θ θ=0 := by
  simp [ramp,mul_div_cancel_right₀ _ hp.ne']

set_option maxHeartbeats 1200000 in
lemma ramp_nonneg (F : Shape r) (hd : 0<d) (hp : 0<θ) (hx : θ≤ x) :
    0≤ ramp F d θ x := by
  have z := rate_const θ x 0
  have t := ramp_rate (b:=x) F hp.le hd hp zero_le_one
  have e := z.compare t hp.le hx (by
    intro s hs
    have hv : d≤ d*(s*1)/θ := by
      rw [le_div_iff₀ hp,mul_one]
      exact mul_le_mul_of_nonneg_left hs.1.le hd.le
    have ha : 0≤ s := hp.le.trans hs.1.le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (F.H_mono hd.le (hd.le.trans hv) hv)))
  simpa only [mul_one,ramp_zero F d hp,sub_zero] using e

variable {A U L : Finset (Fin n)} {w : Fin n → ℝ}

lemma vertex_nonneg (F : Shape r) (he : A.Nonempty) (hp : 0<θ) (w : Fin n → ℝ) :
    0≤ vertexPot F A θ w :=
  sum_nonneg fun _ _ => ramp_nonneg F (by exact_mod_cast card_pos.mpr he) hp (le_max_left _ _)

lemma vertex_start (F : Shape r) (he : A.Nonempty) (hp : θ≤1) :
    vertexPot F A θ (fun _ => 1) = rebate F A.card θ := by
  have hd : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr he
  simp only [vertexPot, ramp, max_eq_right hp, sum_const, nsmul_eq_mul, rebate, mul_one,
    F.factor hd.le]
  field_simp

set_option maxHeartbeats 1200000 in
lemma vertex_still (F : Shape r) (q : Window A U L w θ a b) (hw : UnitBox w)
    {v : Fin n} (hv : v∈ A) (hn : v∉(A∩U) \ L) :
    ramp F A.card θ (max θ (after w U a v)) =
      ramp F A.card θ (max θ (after w U b v)) := by
  by_cases hu : v∈ U
  · have hv' : v∈ L := by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv,hu⟩,h⟩)
    rw [max_eq_left (q.low_at hw q.order.le hv'),max_eq_left (q.low_at hw le_rfl hv')]
  simp [after,hu]

set_option maxHeartbeats 1200000 in
lemma vertex_payment (F : Shape r) (he : A.Nonempty) (hp : 0<θ)
    (q : Window A U L w θ a b) (hw : UnitBox w) :
    Covers a b (vertexPot F A θ (after w U b) - vertexPot F A θ (after w U a))
      (fun s => vertexRate F A ((A∩U) \ L) θ (after w U s)) := by
  let J := (A∩U) \ L
  let d : ℝ := A.card
  have hd : 0<d := by unfold d;exact_mod_cast card_pos.mpr he
  let X := fun t v => ramp F d θ (max θ (after w U t v))
  have ee : vertexPot F A θ (after w U b) - vertexPot F A θ (after w U a) =
      ∑ v ∈ J, (X b v - X a v) := by
    rw [vertexPot,vertexPot,← Finset.sum_sub_distrib]
    symm
    apply sum_subset
    · exact (sdiff_subset).trans inter_subset_left
    · intro v hv hn
      exact sub_eq_zero.mpr (vertex_still F q hw hv hn).symm
  rw [ee]
  apply covers_sum (v:=fun i s =>
    after w U s i*(F.H (d * after w U s i/θ)-F.H d))
  intro v hv
  have hu := (mem_inter.mp (mem_sdiff.mp hv).1).2
  have p : ∀ s, after w U s v = s*w v := fun _ => if_pos hu
  have hh := ramp_rate (b:=b) F q.left hd hp (hw v).1
  simp only [p]
  refine ⟨_,hh,?_⟩
  unfold X
  rw [max_eq_right (q.high_at hw q.order.le hv),max_eq_right (q.high_at hw le_rfl hv),
    p b,p a]

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

variable {S A U L : Finset (Fin n)} {w : Fin n → ℝ}
  {α θ γ a b : ℝ} {F : Shape r}
  {P : (Fin n → ℝ) → ℝ} {E : Finset (Finset (Fin n))}

lemma cost_scale_local {f g : Fin n → ℝ} {T : Finset (Fin n)} {s : ℝ}
    (r : ℕ) (E : Finset (Finset (Fin n))) (hs : 0≤ s)
    (h : ∀ v∈ T, g v=s*f v) :
    cost r E g T = s*cost r E f T := by
  rw [cost,cost,mul_sum]
  refine sum_congr rfl fun e he => price_scale hs ?_
  intro v hv
  exact h _ ((mem_powersetCard.mp (mem_inter.mp he).1).1 hv)

lemma covers_equiv {D : ℝ} {f g : ℝ → ℝ} (h : Covers a b D f)
    (he : ∀ s∈ Set.Ioo a b, f s = g s) :
    Covers a b D g := by
  obtain ⟨k,⟨hc,hk⟩,hv⟩ := h
  refine ⟨k,⟨hc,fun s hs => ?_⟩,hv⟩
  rw [←he s hs]
  exact hk s hs

def flow (F : Shape r) (E : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (γ : ℝ) (y : Fin n → ℝ) :=
  γ*F.h (mass y T/γ)-cost r E y T

set_option maxHeartbeats 1200000 in
lemma child_move (p : Share α θ γ) (hd : Disjoint S A)
    (q : Window A U L w θ a b) (hw : UnitBox w) (hP : Pays F E (S∪A) γ P) :
    Covers a b (P (side S A α θ γ (after w U b)) -
      P (side S A α θ γ (after w U a)))
      (fun s => flow F E ((S∩U)∪L) γ (side S A α θ γ (after w U s))) := by
  let T := (S∩U)∪L
  let f := ray S α θ γ w
  let y := fun t => side S A α θ γ (after w U t)
  have ht : T ⊆ S∪A := union_subset_union inter_subset_left (q.lo.trans inter_subset_left)
  have hb := lt_of_le_of_lt q.left q.order
  have he : a/b∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg q.left hb.le,(div_le_one hb).mpr q.order.le⟩
  have hz := side_box S A p (hw.after_mem U ⟨hb.le,q.right⟩)
  have hp := (hP _ hz).2 T ht _ he
  change P (after (y b) T (a/b)) + γ*(F.G (mass (y b) T/γ) -
    F.G (a/b*mass (y b) T/γ)) - (1-a/b)*cost r E (y b) T ≤ P (y b) at hp
  have rm : after (y b) T (a/b) = y a := (q.remains p hd hw).symm
  have em : ∀ s≤ b, mass (y s) T = s*mass f T :=
    fun s hs => mass_mul_local (fun _ hv => q.active p hd hw hs hv)
  have ec : ∀ s, 0≤ s → s≤ b → cost r E (y s) T = s*cost r E f T :=
    fun s hs ht' => cost_scale_local r E hs (fun _ hv => q.active p hd hw ht' hv)
  rw [rm,em b le_rfl,ec b hb.le le_rfl,
    ← mul_assoc (a/b),div_mul_cancel₀ _ hb.ne',
    sub_mul 1,one_mul,←mul_assoc (a/b),div_mul_cancel₀ _ hb.ne'] at hp
  have hm : 0 ≤ mass f T := sum_nonneg fun v _ => ray_pos S p hw v
  have kk := rate_reward (b:=b) F q.left hm p.gpos (cost r E f T)
  have hv : Covers a b (P (y b)-P (y a))
      (fun s => γ*F.h (s*mass f T/γ)-s*cost r E f T) := by
    refine ⟨_,kk,?_⟩
    linarith only [hp]
  refine covers_equiv hv ?_
  intro s hs
  change _ = γ*F.h (mass (y s) T/γ)-cost r E (y s) T
  rw [em s hs.2.le,ec s (q.left.trans hs.1.le) hs.2.le]

set_option maxHeartbeats 1200000 in
lemma flow_parent (F : Shape r) (E : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (ha : 0≤ a) (hw : UnitBox w) (hα : 0<α) :
    Rate a b (fun s => α*F.G (s*mass w U/α)-s*cost r E w U)
      (fun s => flow F E U α (after w U s)) := by
  have e := rate_reward (b:=b) F ha (show 0≤ mass w U from sum_nonneg fun v _ => (hw v).1)
    hα (cost r E w U)
  refine ⟨e.1,?_⟩
  intro s hs
  have h : ∀ v∈ U, after w U s v=s*w v := fun _ hv => if_pos hv
  dsimp only
  rw [flow,mass_mul_local h,cost_scale_local r E (ha.trans hs.1.le) h]
  exact e.2 s hs

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

variable {k : ℕ} {E : Finset (Finset (Fin n))}
  {W S A B U L M e : Finset (Fin n)} {w : Fin n → ℝ}
  {θ η a b s : ℝ}

lemma bill_nonneg (S A B e : Finset (Fin n)) (θ η : ℝ) (hw : UnitBox w) :
    0 ≤ bill S A B θ η w e := by
  unfold bill
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact price_nonneg hw _
  · exact le_rfl

set_option maxHeartbeats 1200000 in
lemma bill_inc (S A B U e : Finset (Fin n)) (θ η : ℝ)
    (hw : UnitBox w) (hab : a≤ b) :
    bill S A B θ η (after w U a) e ≤ bill S A B θ η (after w U b) e := by
  have h : ∀ T, price (after w U a) T ≤ price (after w U b) T := by
    intro T
    apply price_mono
    intro v _
    unfold after
    split
    · exact mul_le_mul_of_nonneg_right hab (hw v).1
    exact le_rfl
  unfold bill
  split_ifs
  · exact le_rfl
  · exact max_le_max le_rfl (sub_le_sub_right (h _) _)
  · exact max_le_max le_rfl (sub_le_sub_right (h _) _)
  · exact h _
  · exact le_rfl

lemma price_drop (he : e⊆U) (ha : 0≤ a) (hb : 0≤ b) (w : Fin n → ℝ) :
    price (after w U b) e - price (after w U a) e = (b-a)*price w e := by
  have scale : ∀ t, 0 ≤ t → price (after w U t) e = t*price w e :=
    fun _ ht => price_scale ht (fun _ hv => if_pos (he hv))
  rw [scale b hb,scale a ha,sub_mul]

set_option maxHeartbeats 1200000 in
lemma clipped_drop (q : Window A U L w θ a b) (hw : UnitBox w)
    (he : e ⊆ U) (hh : (e ∩ ((A∩U) \ L)).Nonempty) :
    max 0 (price (after w U b) (e∩A)-θ) - max 0 (price (after w U a) (e∩A)-θ) =
      (b-a)*price w (e∩A) := by
  obtain ⟨i,hi⟩ := hh
  obtain ⟨hie,hix⟩ := mem_inter.mp hi
  have hx : i ∈ e∩A := mem_inter.mpr ⟨hie,(mem_inter.mp (mem_sdiff.mp hix).1).1⟩
  rw [max_eq_right (sub_nonneg.mpr ((q.high_at hw q.order.le hix).trans (le_price hx))),
      max_eq_right (sub_nonneg.mpr ((q.high_at hw le_rfl hix).trans (le_price hx))),
      sub_sub_sub_cancel_right]
  exact price_drop (inter_subset_left.trans he) q.left (q.left.trans q.order.le) w

lemma mixed_projection (hs : Disjoint S B) (hab : Disjoint A B)
    (he : e ⊆ S∪A) (hu : e ⊆ U) :
    e ∩ ((A∩U)∪(B∩U)) = e∩A := by
  ext i
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨hi,⟨ha,_⟩|⟨hb,_⟩⟩
    · exact ⟨hi,ha⟩
    rcases mem_union.mp (he hi) with h|h
    · exact (disjoint_left.mp hs h hb).elim
    exact (disjoint_left.mp hab h hb).elim
  · exact fun hi => ⟨hi.1,Or.inl ⟨hi.2,hu hi.1⟩⟩

set_option maxHeartbeats 1200000 in
lemma projection_high
    (h : (e ∩ (((A∩U)∪(B∩U)) \ (L∪M))).Nonempty)
    (he : e ∩ ((A∩U)∪(B∩U)) = e∩A) :
    (e ∩ ((A∩U) \ L)).Nonempty := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨hi,h⟩ := mem_inter.mp hi
  obtain ⟨hz,hn⟩ := mem_sdiff.mp h
  have hu := (union_subset inter_subset_right inter_subset_right : (A∩U)∪(B∩U)⊆U) hz
  have ha : i∈ e∩A := he ▸ (mem_inter.mpr ⟨hi,hz⟩ : i∈ e ∩ ((A∩U)∪(B∩U)))
  exact ⟨i,mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp ha).2,hu⟩,
    fun h => hn (mem_union_left _ h)⟩⟩⟩

set_option maxHeartbeats 1200000 in
lemma mixed_drop (hsa : Disjoint S A) (hsb : Disjoint S B) (hd : Disjoint A B)
    (p : Window A U L w θ a b) (q : Window B U M w η a b)
    (hw : UnitBox w) (h : e∈ mixedSet r S A B U L M) :
    bill S A B θ η (after w U b) e - bill S A B θ η (after w U a) e =
      (b-a)*price w (e ∩ ((A∩U)∪(B∩U))) := by
  obtain ⟨het,hs⟩ := mem_filter.mp h
  obtain ⟨he,hx⟩ := mem_filter.mp het
  have hu : e ⊆ U := (mem_powersetCard.mp he).1.trans
    (union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right))
  have hn : ¬ e ⊆ S := by
    intro h
    obtain ⟨i,hi⟩ := hx
    obtain ⟨hie,hit⟩ := mem_inter.mp hi
    rcases mem_union.mp (mem_sdiff.mp hit).1 with ha|hb
    · exact disjoint_left.mp hsa (h hie) (mem_inter.mp ha).1
    · exact disjoint_left.mp hsb (h hie) (mem_inter.mp hb).1
  simp only [bill,if_neg hn]
  by_cases ea : e ⊆ S∪A
  · have hu' := mixed_projection hsb hd ea hu
    rw [if_pos ea,if_pos ea,hu']
    exact clipped_drop p hw hu (projection_high hx hu')
  by_cases eb : e ⊆ S∪B
  · have hu' := mixed_projection hsa hd.symm eb hu
    rw [if_neg ea,if_neg ea,if_pos eb,if_pos eb,union_comm (A∩U),hu']
    rw [union_comm (A∩U),union_comm L] at hx
    exact clipped_drop q hw hu (projection_high hx hu')
  have hs' : (e ∩ S).Nonempty := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp (mem_inter.mp hi).2).1⟩⟩
  have hz : e ∩ ((A∩U)∪(B∩U)) = e∩(A∪B) := by
    ext i
    simp only [mem_inter,mem_union]
    grind
  simp only [if_neg ea,if_neg eb,if_pos hs',hz]
  exact price_drop (inter_subset_left.trans hu) p.left (p.left.trans p.order.le) w

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

variable {k : ℕ} {E : Finset (Finset (Fin n))}
  {W S A B U L M e : Finset (Fin n)} {w : Fin n → ℝ}
  {θ η a b s : ℝ}

set_option maxHeartbeats 1200000 in
lemma armFacts (hsa : Disjoint S A) (hd : Disjoint A B)
    (he : e ∈ touch r (A∩U) ((A∩U) \ L)) :
    e⊆A ∧ e⊆U ∧ ¬ e⊆S ∧ ¬ e⊆S∪B ∧ ¬ e⊆B ∧ ¬ (e ∩ (S∩U)).Nonempty := by
  obtain ⟨hs,hi⟩ := mem_filter.mp he
  have hx := (mem_powersetCard.mp hs).1
  have ha : e⊆A := hx.trans inter_subset_left
  obtain ⟨i,hi⟩ := hi
  have hie := (mem_inter.mp hi).1
  have hne := disjoint_left.mp hsa.symm (ha hie)
  have hnb := disjoint_left.mp hd (ha hie)
  refine ⟨ha,hx.trans inter_subset_right,fun h => hne (h hie),?_,fun h => hnb (h hie),?_⟩
  · exact fun h => (mem_union.mp (h hie)).elim hne hnb
  · rintro ⟨j,hj⟩
    obtain ⟨hj,h'⟩ := mem_inter.mp hj
    exact disjoint_left.mp hsa (mem_inter.mp h').1 (ha hj)

lemma arm_skip (hn : ¬ e ⊆ B) : e ∉ touch r (B∩U) ((B∩U) \ M) :=
  fun hh => hn ((mem_powersetCard.mp (mem_filter.mp hh).1).1.trans inter_subset_left)

lemma mixed_skip (A B L M : Finset (Fin n)) (hn : ¬ (e∩(S∩U)).Nonempty) :
    e ∉ mixedSet r S A B U L M :=
  fun hh => hn (mem_filter.mp hh).2

set_option maxHeartbeats 1200000 in
lemma paid_edge (hsa : Disjoint S A) (hsb : Disjoint S B) (hd : Disjoint A B)
    (p : Window A U L w θ a b) (q : Window B U M w η a b)
    (hw : UnitBox w) (e : Finset (Fin n)) :
    (b-a)*charged r S A B U L M w e ≤
      bill S A B θ η (after w U b) e - bill S A B θ η (after w U a) e := by
  by_cases ea : e∈ touch r (A∩U) ((A∩U) \ L)
  · obtain ⟨ha,hu,ns,_,nb,nm⟩ := armFacts hsa hd ea
    have hsa' : e⊆S∪A := ha.trans subset_union_right
    have x := clipped_drop p hw hu (mem_filter.mp ea).2
    rw [inter_eq_left.mpr ha] at x
    simp only [charged,if_pos ea,if_neg (arm_skip (U:=U) (r:=r) (M:=M) nb),if_neg (mixed_skip A B L M nm),
      add_zero,bill,if_neg ns,if_pos hsa',inter_eq_left.mpr ha]
    exact x.ge
  by_cases eb : e∈ touch r (B∩U) ((B∩U) \ M)
  · obtain ⟨hb,hu,ns,nsa,_,nm⟩ := armFacts hsb hd.symm eb
    have hsb' : e⊆S∪B := hb.trans subset_union_right
    have x := clipped_drop q hw hu (mem_filter.mp eb).2
    rw [inter_eq_left.mpr hb] at x
    simp only [charged,if_pos eb,if_neg ea,if_neg (mixed_skip A B L M nm),
      zero_add,add_zero,bill,if_neg ns,if_neg nsa,if_pos hsb',inter_eq_left.mpr hb]
    exact x.ge
  simp only [charged,if_neg ea,if_neg eb,zero_add]
  split
  · rename_i h
    exact (mixed_drop hsa hsb hd p q hw h).ge
  rw [mul_zero]
  exact sub_nonneg.mpr (bill_inc _ _ _ _ _ _ _ hw p.order.le)

set_option maxHeartbeats 1200000 in
lemma charged_scale (r : ℕ) (S A B U L M e : Finset (Fin n)) (w : Fin n → ℝ)
    (hs : 0≤ s) :
    charged r S A B U L M (after w U s) e = s*charged r S A B U L M w e := by
  have step : ∀ T : Finset (Fin n), T ⊆ U →
      price (after w U s) T = s*price w T :=
    fun _ hi => price_scale hs (fun _ hv => if_pos (hi hv))
  rw [charged,charged,mul_add,mul_add]
  congr 1
  · congr 1
    · split
      · rename_i h
        exact step _ ((mem_powersetCard.mp (mem_filter.mp h).1).1.trans inter_subset_right)
      rw [mul_zero]
    · split
      · rename_i h
        exact step _ ((mem_powersetCard.mp (mem_filter.mp h).1).1.trans inter_subset_right)
      rw [mul_zero]
  · split
    · exact step _ (inter_subset_right.trans (union_subset inter_subset_right inter_subset_right))
    rw [mul_zero]

def missingRate (r : ℕ) (E : Finset (Finset (Fin n))) (W S A B U L M : Finset (Fin n))
    (w : Fin n → ℝ) :=
  ∑ e ∈ W.powersetCard r \ E, charged r S A B U L M w e

set_option maxHeartbeats 1200000 in
lemma pays_missing (hsa : Disjoint S A) (hsb : Disjoint S B) (hd : Disjoint A B)
    (p : Window A U L w θ a b) (q : Window B U M w η a b)
    (hw : UnitBox w) (r : ℕ) (E : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    Covers a b (missingPot r E W S A B θ η (after w U b) -
      missingPot r E W S A B θ η (after w U a))
      (fun s => missingRate r E W S A B U L M (after w U s)) := by
  have hh := covers_linear (b:=b) p.left (missingRate r E W S A B U L M w)
  have he : (b-a)*missingRate r E W S A B U L M w ≤
      missingPot r E W S A B θ η (after w U b) -
      missingPot r E W S A B θ η (after w U a) := by
    rw [missingRate,mul_sum,missingPot,missingPot,← sum_sub_distrib]
    exact sum_le_sum fun i _ => paid_edge hsa hsb hd p q hw i
  refine covers_equiv (hh.mono he) ?_
  intro s hs
  rw [missingRate,missingRate,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact (charged_scale _ _ _ _ _ _ _ i w (p.left.trans hs.1.le)).symm

end MaderFull
end

/-!
The simultaneous split of the two arms.  The same scale works on both sides
of the threshold t = k.  The common-vertex contribution is taken before
clipping the short arms, so no hypothesis about intersections is used.
-/
noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r k t a b : ℕ}

def scale (k t : ℕ) : ℝ := if t ≤ k then 1 else (t:ℝ)/k

def portion (k t a : ℕ) : ℝ :=
  if a ≤ k then (a:ℝ) / (min k t : ℕ) else 1

def baseArg (k t : ℕ) : ℝ :=
  if t ≤ k then t else (k:ℝ)/scale k t

def debt (F : Shape r) (k t : ℕ) : ℝ :=
  F.h t - (scale k t - 1) * F.h k - scale k t * F.G (baseArg k t)

lemma le_scale (hk : 0 < k) (t : ℕ) : 1 ≤ scale k t := by
  unfold scale
  split_ifs with ht
  · exact le_rfl
  · rw [one_le_div (by positivity : 0 < (k:ℝ))]
    exact_mod_cast Nat.le_of_not_ge ht

set_option maxHeartbeats 1200000 in
lemma portion_data (hk : 0 < k) (ha : 0 < a) (hat : a ≤ t) :
    0 < portion k t a ∧ portion k t a ≤ 1 ∧
    (portion k t a = 1 ∨ scale k a = 1) ∧
    portion k t a * scale k a = (a:ℝ)/t * scale k t := by
  have ht : 0 < t := ha.trans_le hat
  have hkt : 0 < min k t := lt_min hk ht
  have tk : (t:ℝ) ≠ 0 := by positivity
  have kk : (k:ℝ) ≠ 0 := by positivity
  by_cases hak : a ≤ k
  · rw [portion, if_pos hak, scale, if_pos hak]
    refine ⟨by positivity, ?_, Or.inr rfl, ?_⟩
    · rw [div_le_one (by positivity : (0:ℝ)<(min k t:ℕ))]
      exact_mod_cast le_min hak hat
    · by_cases htk : t ≤ k
      · rw [min_eq_right htk, scale, if_pos htk]
      · rw [min_eq_left (Nat.le_of_not_ge htk), scale, if_neg htk]
        field_simp
  · have htk : ¬ t ≤ k := fun h => hak (hat.trans h)
    rw [portion, if_neg hak, scale, if_neg hak, scale, if_neg htk]
    refine ⟨zero_lt_one, le_rfl, Or.inl rfl, ?_⟩
    field_simp

set_option maxHeartbeats 1200000 in
lemma arm_cancel (F : Shape r) (hk : 0 < k) (ha : 0 < a) (hat : a ≤ t)
    (m : ℝ) :
    portion k t a * ((m - debt F k a) - m) + rebate F a (portion k t a) -
      portion k t a * scale k a *
        (F.G ((k:ℝ)/scale k a) - F.G ((k:ℝ)/scale k t)) =
    -F.h a + (portion k t a * scale k a - portion k t a)*F.h k +
      (portion k t a * scale k a)*F.G (baseArg k t) := by
  have ht : 0 < t := ha.trans_le hat
  have hkt : 0 < min k t := lt_min hk ht
  have hh : (a:ℝ) / ((a:ℝ) / (min k t : ℕ)) = (min k t : ℕ) := by
    field_simp
  unfold rebate debt baseArg
  by_cases hak : a ≤ k
  · simp only [portion, if_pos hak, hh]
    by_cases htk : t ≤ k
    · simp only [scale, if_pos hak, if_pos htk, min_eq_right htk]
      ring
    · simp only [scale, if_pos hak, if_neg htk, min_eq_left (Nat.le_of_not_ge htk)]
      ring
  · have htk : ¬ t ≤ k := fun h => hak (hat.trans h)
    simp only [portion, if_neg hak, if_neg htk, div_one]
    ring

lemma portion_sum (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hab : a+b=t) :
    portion k t a * scale k a + portion k t b * scale k b = scale k t := by
  have ht : 0 < t := by omega
  rw [(portion_data hk ha (show a ≤ t by omega)).2.2.2,
    (portion_data hk hb (show b ≤ t by omega)).2.2.2,
    ← add_mul, ← add_div, ← Nat.cast_add, hab, div_self (by positivity), one_mul]

set_option maxHeartbeats 1200000 in
lemma total_cancel (F : Shape r) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=t) (m m₁ m₂ : ℝ) :
    m - F.C a b + (portion k t a + portion k t b - 1)*F.h k +
       (portion k t a*((m₁ - debt F k a) - m₁) + rebate F a (portion k t a) -
        portion k t a * scale k a *
          (F.G ((k:ℝ)/scale k a) - F.G ((k:ℝ)/scale k t))) +
       (portion k t b*((m₂ - debt F k b) - m₂) + rebate F b (portion k t b) -
        portion k t b * scale k b *
          (F.G ((k:ℝ)/scale k b) - F.G ((k:ℝ)/scale k t))) =
      m - debt F k t := by
  rw [arm_cancel F hk ha (by omega), arm_cancel F hk hb (by omega),
    Shape.C, ← Nat.cast_add, hab, debt, ← portion_sum hk ha hb hab]
  ring

def Cuts (r k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ W : Finset (Fin n), k+2 ≤ W.card →
    ∃ S A B, Padded r k E W S A B

def Origin (F : Shape r) : Prop :=
  ∀ {n : ℕ} (E : Finset (Finset (Fin n))) (W : Finset (Fin n)),
    Certificate F E W 1 (absent r E W)

variable {E : Finset (Finset (Fin n))} {W S A B : Finset (Fin n)}

set_option maxHeartbeats 1200000 in
lemma Padded.sizes (hs : Padded r k E W S A B) (hw : W.card = k + t) :
    (S∪A).card = k+A.card ∧ (S∪B).card = k+B.card ∧
    A.card+B.card=t ∧ (S∪A) ⊆ W ∧ (S∪B) ⊆ W := by
  have ha : A ⊆ W \ S := by rw [← hs.arms]; exact subset_union_left
  have hb : B ⊆ W \ S := by rw [← hs.arms]; exact subset_union_right
  have aa : Disjoint S A := disjoint_left.mpr fun _ hs' hx => (mem_sdiff.mp (ha hx)).2 hs'
  have bb : Disjoint S B := disjoint_left.mpr fun _ hs' hx => (mem_sdiff.mp (hb hx)).2 hs'
  refine ⟨by rw [card_union_of_disjoint aa,hs.sep],
    by rw [card_union_of_disjoint bb,hs.sep], ?_,
    union_subset hs.sub (ha.trans sdiff_subset),
    union_subset hs.sub (hb.trans sdiff_subset)⟩
  rw [← card_union_of_disjoint hs.disj, hs.arms, card_sdiff_of_subset hs.sub,
    hs.sep, hw, Nat.add_sub_cancel_left]

set_option maxHeartbeats 1200000 in
theorem all_cert (F : Shape r) (hJ : Joined F) (hO : Origin F)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hc : Cuts r k E)
    (ht : 0 < t) (hw : W.card = k+t) :
    Certificate F E W (scale k t) (absent r E W - debt F k t) := by
  have kp : 0 < k := by omega
  induction t using Nat.strong_induction_on generalizing W with
  | h t ih =>
    by_cases hz : t = 1
    · subst t
      have cb : F.h 1 = 0 := by
        simpa using (F.at_nat 1).trans (by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r)])
      simpa [debt, scale, baseArg, show 1 ≤ k by omega, cb,F.G_one] using hO E W
    obtain ⟨S,A,B,hs⟩ := hc W (by omega)
    obtain ⟨sa,sb,ab,-,-⟩ := hs.sizes hw
    have ha := card_pos.mpr hs.posA
    have hb := card_pos.mpr hs.posB
    obtain ⟨h₁,h₂,h₃,-⟩ := portion_data kp ha (show A.card ≤ t by omega)
    obtain ⟨h₄,h₅,h₆,-⟩ := portion_data kp hb (show B.card ≤ t by omega)
    have j := hJ hs (le_scale kp t) h₁ h₂ (le_scale kp A.card) h₃
      h₄ h₅ (le_scale kp B.card) h₆ (portion_sum kp ha hb ab)
      (ih A.card (by omega) ha sa) (ih B.card (by omega) hb sb)
    rw [total_cancel F kp ha hb ab] at j
    exact j

end MaderFull
end

/-!
Two elementary cut lemmas adapted from @Deldor14's split_cut and
missed_cross in reductions/arxiv-1808.00455.R1.lean.  The first
applies already at k+2 vertices.  In the second one we retain the
actual missing count on S, so crossing edges meeting S stay unrestricted.
-/
noncomputable section
namespace MaderFull
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n r k : ℕ} {E : Finset (Finset (Fin n))}

set_option maxHeartbeats 1200000 in
theorem padded_cut (r : ℕ) (bad : ¬ KbarGt E k)
    (W : Finset (Fin n)) (hw : k+2 ≤ W.card) :
    ∃ S A B : Finset (Fin n), Padded r k E W S A B := by
  let F := E.filter (fun e => e ⊆ W)
  have ex : ∃ X, IsCut W F X ∧ X.card ≤ k := by
    by_contra! h
    exact bad ⟨W,F,filter_subset _ _,fun _ he => (mem_filter.mp he).2,
      fun X hx => h X hx,fun _ => by omega⟩
  obtain ⟨X,⟨hx,hn⟩,hs⟩ := ex
  unfold Conn at hn
  push Not at hn
  obtain ⟨u,hu,v,hv,hno⟩ := hn
  let R := fun a b => ∃ e ∈ F.filter (fun e => e ⊆ W \ X), a ∈ e ∧ b ∈ e
  have suv : X ⊆ W \ {u,v} := by
    intro x h
    refine mem_sdiff.mpr ⟨hx h,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact (mem_sdiff.mp hu).2 h
    · exact (mem_sdiff.mp hv).2 h
  have large : k ≤ (W \ {u,v}).card := by
    have le : W.card ≤ (W \ {u,v}).card + (insert u ({v} : Finset (Fin n))).card := card_le_card_sdiff_add_card
    have h2 : (insert u ({v} : Finset (Fin n))).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨S,hxs,hsw,hkS⟩ := exists_subsuperset_card_eq suv hs large
  let A := (W \ S).filter (Relation.ReflTransGen R u)
  let B := (W \ S) \ A
  have keep : ∀ x ∈ W \ S, x ∈ W \ X := by
    intro x h
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun hx' => (mem_sdiff.mp h).2 (hxs hx')⟩
  have keepp : ∀ x ∈ ({u,v} : Finset (Fin n)), x ∈ W → x ∈ W \ S :=
    fun x h hxw => mem_sdiff.mpr ⟨hxw,fun h' => (mem_sdiff.mp (hsw h')).2 h⟩
  have ha : A.Nonempty :=
    ⟨u,mem_filter.mpr ⟨keepp u (by simp) (mem_sdiff.mp hu).1,.refl⟩⟩
  have hb : B.Nonempty := ⟨v,mem_sdiff.mpr
    ⟨keepp v (by simp) (mem_sdiff.mp hv).1,fun hv' => hno (mem_filter.mp hv').2⟩⟩
  refine ⟨S,A,B,hkS,ha,hb,fun _ h => (mem_sdiff.mp (hsw h)).1,?_,disjoint_sdiff,?_⟩
  · rw [union_comm]
    exact sdiff_union_of_subset (filter_subset _ _)
  intro e he hes'
  have eqW : A ∪ B = W \ S := by
    rw [union_comm]
    exact sdiff_union_of_subset (filter_subset _ _)
  have hes : e ⊆ W \ S := hes'.trans eqW.subset
  by_cases ha' : ∃ x ∈ e, x ∈ A
  · obtain ⟨x,hx',hxa⟩ := ha'
    left
    intro y hy
    refine mem_filter.mpr ⟨hes hy, Relation.ReflTransGen.tail (mem_filter.mp hxa).2 ?_⟩
    have heX : e ⊆ W \ X := fun z hz => keep z (hes hz)
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,fun _ h => (mem_sdiff.mp (hes h)).1⟩,
      heX⟩,hx',hy⟩
  · exact Or.inr fun y hy => mem_sdiff.mpr ⟨hes hy,fun hy' => ha' ⟨y,hy,hy'⟩⟩

set_option maxHeartbeats 1200000 in
theorem Padded.deficit {W S A B : Finset (Fin n)}
    (p : Padded r k E W S A B) :
    ((S ∪ A).powersetCard r \ E).card + ((S ∪ B).powersetCard r \ E).card +
      (W \ S).card.choose r ≤ (W.powersetCard r \ E).card +
        (S.powersetCard r \ E).card + A.card.choose r + B.card.choose r := by
  have hs := p.sub
  have hu := p.arms
  have hd := p.disj
  have sep := p.cut
  rw [hu] at sep
  let L := (S ∪ A).powersetCard r \ E
  let R := (S ∪ B).powersetCard r \ E
  let F := (W \ S).powersetCard r
  let I := A.powersetCard r ∪ B.powersetCard r
  have share : L ∩ R ⊆ S.powersetCard r \ E := by
    intro e he
    simp only [L,R,mem_sdiff,mem_inter,mem_powersetCard] at he ⊢
    refine ⟨⟨?_,he.1.1.2⟩,he.1.2⟩
    intro v hv
    rcases mem_union.mp (he.1.1.1 hv) with h|h
    · exact h
    rcases mem_union.mp (he.2.1.1 hv) with g|g
    · exact g
    exact (disjoint_left.mp hd h g).elim
  have keep : L ∪ R ⊆ W.powersetCard r \ E := by
    intro e he
    simp only [L,R,mem_union,mem_sdiff,mem_powersetCard] at he ⊢
    rcases he with h|h
    · exact ⟨⟨fun _ h' => (mem_union.mp (h.1.1 h')).elim (fun h => hs h)
        (fun g => (mem_sdiff.mp (show _ ∈ W \ S by rw [← hu]; exact mem_union_left _ g)).1),
        h.1.2⟩, h.2⟩
    · exact ⟨⟨fun _ h' => (mem_union.mp (h.1.1 h')).elim (fun h => hs h)
        (fun g => (mem_sdiff.mp (show _ ∈ W \ S by rw [← hu]; exact mem_union_right _ g)).1),
        h.1.2⟩, h.2⟩
  have combine : (L ∪ R) ∪ F ⊆ W.powersetCard r \ E ∪ I := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_union_left _ (keep h)
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    by_cases hE : e ∈ E
    · exact mem_union_right _ (mem_union.mpr ((sep e hE sub).imp
        (fun a => mem_powersetCard.mpr ⟨a,sz⟩) (fun b => mem_powersetCard.mpr ⟨b,sz⟩)))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨fun _ h => (mem_sdiff.mp (sub h)).1,sz⟩,hE⟩)
  have both : (L ∪ R) ∩ F ⊆ I := by
    intro e he
    obtain ⟨a,b⟩ := mem_inter.mp he
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp b
    have strip : ∀ T, e ∈ (S ∪ T).powersetCard r \ E → e ∈ T.powersetCard r := by
      intro T h
      refine mem_powersetCard.mpr ⟨fun v hv => ?_,sz⟩
      exact (mem_union.mp ((mem_powersetCard.mp (mem_sdiff.mp h).1).1 hv)).resolve_left
        (mem_sdiff.mp (sub hv)).2
    exact mem_union.mpr ((mem_union.mp a).imp (strip A) (strip B))
  have cov : (L ∪ R) ∪ (F \ I) ⊆ W.powersetCard r \ E := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact keep h
    exact (mem_union.mp (combine (mem_union_right _ (mem_sdiff.mp h).1))).resolve_right
      (mem_sdiff.mp h).2
  have dis : Disjoint (L ∪ R) (F \ I) := disjoint_left.mpr fun _ h g =>
    (mem_sdiff.mp g).2 (both (mem_inter.mpr ⟨h,(mem_sdiff.mp g).1⟩))
  have c := card_le_card cov
  rw [card_union_of_disjoint dis] at c
  have i : I.card ≤ A.card.choose r + B.card.choose r := by
    simpa only [card_powersetCard] using card_union_le (A.powersetCard r) (B.powersetCard r)
  have f : F.card = (W \ S).card.choose r := card_powersetCard _ _
  have sf : F.card ≤ (F \ I).card + I.card := card_le_card_sdiff_add_card
  have sc := card_le_card share
  have ce := card_union_add_card_inter L R
  change L.card + R.card + _ ≤ _
  omega

end MaderFull
end

/-!
The rooted conclusion with a prescribed k-set. We take a single activation
with multiplier min(1, (r-1)t/k²). For graphs the quadratic primitive
vanishes exactly at 1. Beyond k² a final padded split suffices.
-/
noncomputable section
namespace MaderFull
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n r k t : ℕ}

def present (r : ℕ) (E : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℝ :=
  ((T.powersetCard r ∩ E).card : ℝ)

def excess (r k t : ℕ) (E : Finset (Finset (Fin n))) (W : Finset (Fin n)) : ℝ :=
  (t.choose r:ℝ) - absent r E W - ((t:ℝ)/k - 1) * (k.choose r:ℝ)

variable {E : Finset (Finset (Fin n))} {W S A B T : Finset (Fin n)}

lemma absent_present (r : ℕ) (E : Finset (Finset (Fin n))) (T : Finset (Fin n)) :
    absent r E T + present r E T = (T.card.choose r:ℝ) := by
  rw [absent,present,← Nat.cast_add,card_sdiff_add_card_inter,card_powersetCard]

lemma cost_unit (hr : 2 ≤ r) (E : Finset (Finset (Fin n))) (T : Finset (Fin n)) :
    cost r E (fun _ => 1) T = present r E T := by
  rw [cost,present]
  calc
    _ = ∑ _e ∈ T.powersetCard r ∩ E, (1:ℝ) := by
      apply sum_congr rfl
      intro e he
      have hc := (mem_powersetCard.mp (mem_inter.mp he).1).2
      have hn : e.Nonempty := card_pos.mp (by omega)
      rw [price,dif_pos hn,sup'_const]
    _ = _ := by simp

set_option maxHeartbeats 1200000 in
lemma single_charge (F : Shape r) (hJ : Joined F) (hO : Origin F)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hc : Cuts r k E) (ht : k ≤ t)
    (hw : W.card = k+t) (hs : T ⊆ W) (htk : T.card = k)
    (c : ℝ) (hc' : c ∈ Set.Icc (0:ℝ) 1) (hz : F.G (c*(k:ℝ)/((t:ℝ)/k)) = 0) :
    excess r k t E W ≤ (1-c)*present r E T := by
  obtain ⟨P,hP,hle⟩ := all_cert F hJ hO hk hr hc (by omega : 0 < t) hw
  have hx := (hP _ box_one).2 T hs c hc'
  have hy := (hP _ (box_one.after_mem T hc')).1
  have ha : scale k t = (t:ℝ)/k := by
    by_cases h : t ≤ k
    · have : t=k := le_antisymm h ht
      subst t
      rw [scale,if_pos le_rfl,div_self (by positivity)]
    · rw [scale,if_neg h]
  have hb : baseArg k t = (k:ℝ)/((t:ℝ)/k) := by
    by_cases h : t ≤ k
    · have : t=k := le_antisymm h ht
      subst t
      rw [baseArg,if_pos le_rfl,div_self (by positivity),div_one]
    · rw [baseArg,if_neg h,ha]
  have hm : mass (fun _ => 1) T = (k:ℝ) := by simp [mass,htk]
  rw [ha,hm,hz,cost_unit hr] at hx
  rw [debt,ha,hb,F.at_nat,F.at_nat] at hle
  unfold excess
  linarith only [hx,hy,hle]

def frac (k r t : ℕ) : ℝ := ((r:ℝ)-1)*t/(k:ℝ)^2

lemma frac_pos (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : 0 < t) : 0 < frac k r t := by
  have hr' : (1:ℝ) < r := by exact_mod_cast (by omega : 1<r)
  unfold frac
  exact div_pos (mul_pos (by linarith) (by positivity)) (by positivity)

set_option maxHeartbeats 1200000 in
lemma activated_root (F : Shape r) (hJ : Joined F) (hO : Origin F)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hc : Cuts r k E) (ht : k ≤ t)
    (hw : W.card = k+t) (hs : T ⊆ W) (htk : T.card = k)
    (hgr : r = 2 → t ≤ k^2) :
    excess r k t E W ≤ max 0 (1-frac k r t)*present r E T := by
  have hp : 0 < t := by omega
  let c := min 1 (frac k r t)
  have hpos := frac_pos hk hr hp
  have hc' : c ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one hpos.le, min_le_left _ _⟩
  have eq : frac k r t * (k:ℝ) / ((t:ℝ)/k) = (r:ℝ) - 1 := by
    unfold frac
    field_simp
  have bz : F.G (c * (k:ℝ)/((t:ℝ)/k)) = 0 := by
    by_cases h : r = 2
    · have le : frac k r t ≤ 1 := by
        rw [frac,h,div_le_iff₀ (by positivity : 0 < (k:ℝ)^2)]
        have lt : (t:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hgr h
        norm_num
        exact lt
      have er : (r:ℝ)-1 = 1 := by rw [h]; norm_num
      rw [show c = frac k r t from min_eq_right le,eq,er,F.G_one]
    · apply F.G_zero (by omega)
      refine ⟨div_nonneg (mul_nonneg hc'.1 (by positivity)) (by positivity),?_⟩
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right 1 _) (Nat.cast_nonneg k))
        (by positivity : 0 ≤ (t:ℝ)/k)).trans_eq eq
  have e : 1-c = max 0 (1-frac k r t) := by
    dsimp [c]
    rcases le_total 1 (frac k r t) with u | u
    · rw [min_eq_left u,max_eq_left (by linarith),sub_self]
    · rw [min_eq_right u,max_eq_right (by linarith)]
  rw [← e]
  exact single_charge F hJ hO hk hr hc ht hw hs htk c hc' bz

set_option maxHeartbeats 1200000 in
lemma excess_split (p : Padded r k E W S A B) (hw : W.card = k+t) :
    excess r k t E W ≤
      excess r k A.card E (S∪A) + excess r k B.card E (S∪B) - present r E S := by
  have hab := (p.sizes hw).2.2.1
  have d := p.deficit
  rw [card_sdiff_of_subset p.sub,p.sep,hw,Nat.add_sub_cancel_left] at d
  have dd : absent r E (S∪A) + absent r E (S∪B) + (t.choose r:ℝ) ≤
      absent r E W + absent r E S + (A.card.choose r:ℝ) + (B.card.choose r:ℝ) := by
    unfold absent
    exact_mod_cast d
  have count := absent_present r E S
  rw [p.sep] at count
  have et : (t:ℝ)/k = (A.card:ℝ)/k + (B.card:ℝ)/k := by
    rw [← add_div, ← Nat.cast_add,hab]
  unfold excess
  rw [et]
  linarith only [dd,count]

end MaderFull
end

/-! From the rooted estimate to every large induced domain. -/
noncomputable section
namespace MaderFull
open Finset OMA.S_arxiv_1808_00455
open scoped Classical

variable {n r k t a b : ℕ} {E : Finset (Finset (Fin n))} {W T : Finset (Fin n)}

lemma frac_graph (k t : ℕ) : frac k 2 t = (t:ℝ)/(k:ℝ)^2 := by
  norm_num [frac]

set_option maxHeartbeats 1200000 in
lemma short_graph (hk : 2 ≤ k) (ht : 0 < t) (htk : t < k)
    (hs : T ⊆ W) (hT : T.card = k) :
    excess 2 k t E W ≤ max 0 (1-frac k 2 t)*present 2 E T := by
  have htk' : (t:ℝ) + 1 ≤ k := by exact_mod_cast (show t+1 ≤ k by omega)
  have ne : (k:ℝ) ≠ 0 := by positivity
  have h₁ : absent 2 E T ≤ absent 2 E W := by
    unfold absent
    apply Nat.cast_le.mpr
    apply card_le_card
    intro e he
    obtain ⟨he',heE⟩ := mem_sdiff.mp he
    obtain ⟨heT,hc⟩ := mem_powersetCard.mp he'
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨heT.trans hs,hc⟩,heE⟩
  have h₂ := absent_present 2 E T
  rw [hT,Nat.cast_choose_two] at h₂
  have pr : 0 ≤ present 2 E T := Nat.cast_nonneg _
  have pl : present 2 E T ≤ (k:ℝ)^2/2 := by
    have : 0 ≤ absent 2 E T := Nat.cast_nonneg _
    linarith only [this,h₂,show (0:ℝ) ≤ k by positivity]
  have f : frac k 2 t * present 2 E T ≤ (t:ℝ)/2 := by
    calc
      _ ≤ frac k 2 t * ((k:ℝ)^2/2) :=
        mul_le_mul_of_nonneg_left pl (frac_pos hk le_rfl ht).le
      _ = _ := by rw [frac_graph]; field_simp
  have e : excess 2 k t E W - present 2 E T ≤ -(t:ℝ)/2 := by
    unfold excess
    rw [Nat.cast_choose_two,Nat.cast_choose_two]
    have e1 : (t:ℝ)/k * ((k:ℝ) * (k-1)/2) = (t:ℝ)*(k-1)/2 := by
      field_simp
    have e2 := mul_le_mul_of_nonneg_left htk' (Nat.cast_nonneg t)
    linarith only [h₁,h₂,e1,e2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) pr)
  linarith only [e,f]

lemma frac_add (k r a b : ℕ) :
    frac k r (a+b) = frac k r a + frac k r b := by
  simp only [frac,Nat.cast_add,mul_add,add_div]

lemma clipped_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x+y) :
    max 0 (1-x) + max 0 (1-y) ≤ 1 := by
  simp only [max_def]
  split_ifs <;> linarith

set_option maxHeartbeats 1200000 in
theorem graph_all (F : Shape 2) (hJ : Joined F) (hO : Origin F)
    (hk : 2 ≤ k) (hc : Cuts 2 k E) (ht : 0 < t) (hw : W.card = k+t)
    (hs : T ⊆ W) (hT : T.card = k) :
    excess 2 k t E W ≤ max 0 (1-frac k 2 t)*present 2 E T := by
  induction t using Nat.strong_induction_on generalizing W T with
  | h t ih =>
    by_cases htk : t < k
    · exact short_graph hk ht htk hs hT
    by_cases hq : t ≤ k^2
    · exact activated_root F hJ hO hk le_rfl hc (by omega) hw hs hT (fun _ => hq)
    obtain ⟨S,A,B,p⟩ := hc W (by omega)
    obtain ⟨sa,sb,ab,-,-⟩ := p.sizes hw
    have ha := card_pos.mpr p.posA
    have hb := card_pos.mpr p.posB
    have hx := ih A.card (by omega) ha sa (T:=S) subset_union_left p.sep
    have hy := ih B.card (by omega) hb sb (T:=S) subset_union_left p.sep
    have hq' : 1 ≤ frac k 2 t := by
      rw [frac_graph,one_le_div (by positivity : 0 < (k:ℝ)^2)]
      exact_mod_cast le_of_not_ge hq
    have sum := clipped_sum (frac_pos hk le_rfl ha).le (frac_pos hk le_rfl hb).le
      (by rw [← frac_add,ab]; exact hq')
    have cm := mul_le_mul_of_nonneg_right sum
      (show 0 ≤ present 2 E S from Nat.cast_nonneg _)
    rw [max_eq_left (by linarith only [hq'] : 1-frac k 2 t ≤ 0),zero_mul]
    linarith only [hx,hy,cm,excess_split p hw]

theorem sharp_root (F : Shape r) (hJ : Joined F) (hO : Origin F)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hc : Cuts r k E) (ht : k ≤ t)
    (hw : W.card = k+t) (hs : T ⊆ W) (htk : T.card = k) :
    excess r k t E W ≤ max 0 (1-frac k r t)*present r E T := by
  by_cases hg : r = 2
  · subst r
    exact graph_all F hJ hO hk hc (by omega) hw hs htk
  exact activated_root F hJ hO hk hr hc ht hw hs htk
    (fun h => (hg h).elim)

set_option maxHeartbeats 1200000 in
theorem large_excess (F : Shape r) (hJ : Joined F) (hO : Origin F)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (bad : ¬ KbarGt E k)
    (ht : k ≤ t) (hqt : k^2 ≤ (r-1)*t) (hw : W.card = k+t) :
    excess r k t E W ≤ 0 := by
  obtain ⟨T,hT,cT⟩ := exists_subset_card_eq (show k ≤ W.card by omega)
  have bound := sharp_root F hJ hO hk hr (padded_cut r bad) ht hw hT cT
  have hf : 1 ≤ frac k r t := by
    rw [frac,one_le_div (by positivity : 0 < (k:ℝ)^2)]
    have d : (k:ℝ)^2 ≤ ((r-1 : ℕ):ℝ) * (t:ℝ) := by exact_mod_cast hqt
    rwa [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at d
  rw [max_eq_left (by linarith only [hf] : 1-frac k r t ≤ 0),zero_mul] at bound
  exact bound

set_option maxHeartbeats 1200000 in
theorem all_large (F : Shape r) (hJ : Joined F) (hO : Origin F)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (bad : ¬ KbarGt E k)
    (hw : k + k^2 ≤ W.card) :
    excess r k (W.card-k) E W ≤ 0 := by
  have h₁ : k ≤ k^2 := by nlinarith
  have h₂ : W.card-k ≤ (r-1)*(W.card-k) :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact large_excess F hJ hO hk hr bad (by omega) (by omega) (by omega)

set_option maxHeartbeats 1200000 in
/-- Tian–Lai–Meng, Conjecture 2, with N = k + k² and without the
maximality-after-augmentation hypothesis. -/
theorem full_extremal (F : Shape r) (hJ : Joined F) (hO : Origin F)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : k+k^2 ≤ n)
    (uniform : ∀ e ∈ E, e.card = r) (bad : ¬ KbarGt E k) :
    (E.card : ℝ) ≤ (n.choose r : ℝ) - ((n - k).choose r : ℝ)
        + ((n : ℝ) / (k : ℝ) - 2) * (k.choose r : ℝ) := by
  have size : (univ : Finset (Fin n)).card = n := by simp
  have bound := all_large F hJ hO hk hr bad (W:=univ) (by rwa [size])
  have cover : E ⊆ (univ : Finset (Fin n)).powersetCard r :=
    fun _ he => mem_powersetCard.mpr ⟨subset_univ _,uniform _ he⟩
  have tot := card_sdiff_add_card_eq_card cover
  rw [card_powersetCard,size] at tot
  have tr : absent r E univ + (E.card:ℝ) = (n.choose r:ℝ) := by
    unfold absent
    exact_mod_cast tot
  have frac_eq : ((n-k:ℕ):ℝ)/k = (n:ℝ)/k-1 := by
    rw [Nat.cast_sub (show k ≤ n by omega), sub_div, div_self (by positivity)]
  rw [excess,size,frac_eq] at bound
  linarith only [tr,bound]

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

def capital (F : Shape r) (E : Finset (Finset (Fin n))) (W S A B : Finset (Fin n))
    (α θ η γ δ : ℝ) (P Q : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) :=
  θ*P (side S A α θ γ w) + η*Q (side S B α η δ w) +
    vertexPot F A θ w + vertexPot F B η w + missingPot r E W S A B θ η w

variable {k : ℕ} {F : Shape r} {E : Finset (Finset (Fin n))}
  {W S A B U L M : Finset (Fin n)} {w : Fin n → ℝ}
  {α θ η γ δ X Y a b : ℝ} {P Q : (Fin n → ℝ) → ℝ}

set_option maxHeartbeats 1200000 in
lemma capital_nonneg (cut : Padded r k E W S A B)
    (p : Share α θ γ) (q : Share α η δ)
    (hP : Pays F E (S∪A) γ P) (hQ : Pays F E (S∪B) δ Q) (hw : UnitBox w) :
    0 ≤ capital F E W S A B α θ η γ δ P Q w := by
  have ha := mul_nonneg p.pos.le (hP _ (side_box S A p hw)).1
  have hb := mul_nonneg q.pos.le (hQ _ (side_box S B q hw)).1
  have va := vertex_nonneg F cut.posA p.pos w
  have vb := vertex_nonneg F cut.posB q.pos w
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hb) va) vb)
    (sum_nonneg fun _ _ => bill_nonneg _ _ _ _ _ _ hw)

set_option maxHeartbeats 1200000 in
lemma seed (hr : 2≤ r) (hk : S.card=k) (p : Share α θ γ)
    (hP : Pays F E (S∪A) γ P) (hx : P (fun _ => 1) ≤ X) :
    θ*P (side S A α θ γ (fun _ => 1)) ≤
      θ*X - θ*γ*(F.G ((k:ℝ)/γ)-F.G ((k:ℝ)/α)) + θ*(1-γ/α)*present r E S := by
  have m : mass (fun _ => 1) S = (k:ℝ) := by simp [mass,hk]
  have h := ((hP _ box_one).2 S subset_union_left _ p.ratio_mem).trans hx
  have hd := p.apos
  have hg := p.gpos
  have e : γ/α*(k:ℝ)/γ = (k:ℝ)/α := by field_simp
  rw [m,e,cost_unit hr] at h
  rw [side_start S A p]
  have ht := p.pos
  linear_combination θ*h

set_option maxHeartbeats 1200000 in
theorem capital_start (hr : 2≤ r) (hbill : BillStart F)
    (cut : Padded r k E W S A B)
    (p : Share α θ γ) (q : Share α η δ) (hα : θ*γ+η*δ=α)
    (hP : Pays F E (S∪A) γ P) (hQ : Pays F E (S∪B) δ Q)
    (hx : P (fun _ => 1) ≤ X) (hy : Q (fun _ => 1) ≤ Y) :
    capital F E W S A B α θ η γ δ P Q (fun _ => 1) ≤
      (absent r E W - F.C A.card B.card + (θ+η-1)*F.h k +
        (θ*(X-absent r E (S∪A)) + rebate F A.card θ -
          θ*γ*(F.G ((k:ℝ)/γ)-F.G ((k:ℝ)/α))) +
        (η*(Y-absent r E (S∪B)) + rebate F B.card η -
          η*δ*(F.G ((k:ℝ)/δ)-F.G ((k:ℝ)/α)))) := by
  have ha := seed hr cut.sep p hP hx
  have hb := seed hr cut.sep q hQ hy
  have hc := hbill cut p.small q.small
  have he : F.h k = absent r E S + present r E S := by
    rw [F.at_nat,absent_present,cut.sep]
  have hl : θ*(1-γ/α) + η*(1-δ/α) = θ+η-1 := by
    have hh : (θ*γ+η*δ)/α=1 := by rw [hα,div_self p.apos.ne']
    rw [add_div] at hh
    linear_combination -hh
  rw [capital,vertex_start F cut.posA p.small,vertex_start F cut.posB q.small,he]
  linear_combination ha + hb + hc + present r E S*hl

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

variable {k : ℕ} {F : Shape r} {E : Finset (Finset (Fin n))}
  {W S A B U L M : Finset (Fin n)} {w : Fin n → ℝ}
  {α θ η γ δ X Y a b : ℝ} {P Q : (Fin n → ℝ) → ℝ}

/-- Comparison of the rates on one interval where neither arm changes its
active set. The proof uses separate budgets for vertices and missing edges. -/
def Beats (F : Shape r) : Prop :=
  ∀ {n k : ℕ} {E : Finset (Finset (Fin n))} {W S A B U L M : Finset (Fin n)}
    {α θ η γ δ a b s : ℝ} {w : Fin n → ℝ},
    Padded r k E W S A B → U ⊆ W → Share α θ γ → Share α η δ →
    θ*γ+η*δ=α → UnitBox w → Window A U L w θ a b → Window B U M w η a b →
    s ∈ Set.Ioo a b →
    let y := after w U s
    flow F E U α y ≤
      θ*flow F E ((S∩U)∪L) γ (side S A α θ γ y) +
      η*flow F E ((S∩U)∪M) δ (side S B α η δ y) +
      vertexRate F A ((A∩U) \ L) θ y +
      vertexRate F B ((B∩U) \ M) η y + missingRate r E W S A B U L M y

lemma separated (cut : Padded r k E W S A B) :
    Disjoint S A ∧ Disjoint S B := by
  have h : Disjoint S (A∪B) := by
    rw [cut.arms]
    exact disjoint_left.mpr (fun _ hs he => (mem_sdiff.mp he).2 hs)
  exact disjoint_union_right.mp h

set_option maxHeartbeats 1200000 in
lemma window_pay (be : Beats F) (cut : Padded r k E W S A B)
    (p : Share α θ γ) (q : Share α η δ) (hα : θ*γ+η*δ=α)
    (hP : Pays F E (S∪A) γ P) (hQ : Pays F E (S∪B) δ Q)
    (hw : UnitBox w) (hu : U⊆W)
    (l : Window A U L w θ a b) (j : Window B U M w η a b) :
    let val := fun t => capital F E W S A B α θ η γ δ P Q (after w U t)
    let reward := fun t => α*F.G (t*mass w U/α)-t*cost r E w U
    reward b-reward a ≤ val b-val a := by
  obtain ⟨ds,dt⟩ := separated cut
  have h1 := (child_move p ds l hw hP).smul p.pos.le
  have h2 := (child_move q dt j hw hQ).smul q.pos.le
  have h3 := vertex_payment F cut.posA p.pos l hw
  have h4 := vertex_payment F cut.posB q.pos j hw
  have h5 := pays_missing ds dt cut.disj l j hw r E W
  have cov := ((((h1.add h2).add h3).add h4).add h5)
  have pay := cov.pay (flow_parent F E U l.left hw p.apos) l.left l.order.le
    (fun _ hs => be cut hu p q hα hw l j hs)
  dsimp only [capital]
  linear_combination pay

set_option maxHeartbeats 1200000 in
lemma capital_pays (be : Beats F) (cut : Padded r k E W S A B)
    (p : Share α θ γ) (q : Share α η δ) (hα : θ*γ+η*δ=α)
    (hP : Pays F E (S∪A) γ P) (hQ : Pays F E (S∪B) δ Q) :
    Pays F E W α (capital F E W S A B α θ η γ δ P Q) := by
  intro w hw
  refine ⟨capital_nonneg cut p q hP hQ hw,?_⟩
  intro U hu c hc
  rcases hc.2.eq_or_lt with h|h
  · rw [h,after_one,one_mul,sub_self,sub_self,mul_zero,zero_mul,add_zero,sub_zero]
  let P₀ := capital F E W S A B α θ η γ δ P Q
  let Z := fun t => α*F.G (t*mass w U/α)-t*cost r E w U-P₀ (after w U t)
  have res : Z 1 ≤ Z c := by
    refine interval_pieces (R:=fun x y => Z y ≤ Z x)
      (breaks A U w θ ∪ breaks B U w η) h (fun x y z hxy hyz => hyz.trans hxy) ?_
    intro x y hx hxy hy hz
    have l := make_window (A:=A) (U:=U) hw p.pos (hc.1.trans hx) hxy hy
      (fun i hi => hz i (mem_union_left _ hi))
    have j := make_window (A:=B) (U:=U) hw q.pos (hc.1.trans hx) hxy hy
      (fun i hi => hz i (mem_union_right _ hi))
    have he := window_pay be cut p q hα hP hQ hw hu l j
    dsimp only [Z,P₀] at he ⊢
    linarith only [he]
  simp only [Z,P₀,after_one,one_mul] at res
  linear_combination res

set_option maxHeartbeats 1200000 in
theorem join_from_rates (hr : 2 ≤ r) (hbill : BillStart F) (be : Beats F) : Joined F := by
  intro n k E W S A B α θ η γ δ X Y cut hα tp ts gp tg ep es dp ed he h1 h2
  have p : Share α θ γ :=
    ⟨hα,tp,ts,gp,tg,by linarith only [he,mul_pos ep (zero_lt_one.trans_le dp)]⟩
  have q : Share α η δ :=
    ⟨hα,ep,es,dp,ed,by linarith only [he,mul_pos tp (zero_lt_one.trans_le gp)]⟩
  obtain ⟨P,hp,hx⟩ := h1
  obtain ⟨Q,hq,hy⟩ := h2
  exact ⟨_,capital_pays be cut p q he hp hq,capital_start hr hbill cut p q he hp hq hx hy⟩

end MaderFull
end

noncomputable section
namespace MaderFull
open Finset
open scoped Classical

variable {n r : ℕ}

/-- The pointwise mass inequality and the edge prices use identical active sets. -/
lemma beats (F : Shape r) : Beats F := by
  intro n k E W S A B U L M α θ η γ δ a b s w cut hu p q hα hw l j hs
  have hm := rateSplit F cut hu p q hα hw l j hs
  have he := presentTotal r cut hu p q hα hw l j hs
  dsimp only [flow,missingRate] at hm he ⊢
  linear_combination hm + he

theorem united (F : Shape r) (hr : 2≤r) : Joined F :=
  join_from_rates hr (billStart F) (beats F)

set_option maxHeartbeats 1200000 in
/-- The excess is controlled at every prescribed k-set. -/
theorem prescribed {k t : ℕ} {E : Finset (Finset (Fin n))}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (bad : ¬ OMA.S_arxiv_1808_00455.KbarGt E k)
    {W T : Finset (Fin n)} (ht : k ≤ t) (hw : W.card = k+t)
    (hT : T ⊆ W) (cT : T.card=k) :
    excess r k t E W ≤ max 0 (1-frac k r t)*present r E T := by
  obtain ⟨F⟩ := shape_exists hr
  exact sharp_root F (united F hr) (fun E W => certificate_one F E W)
    hk hr (padded_cut r bad) ht hw hT cT

end MaderFull
end

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00455.main := by
  intro k r hk hr
  refine ⟨k+k^2,?_⟩
  intro n hn E uniform hmax
  obtain ⟨F⟩ := MaderFull.shape_exists hr
  exact MaderFull.full_extremal F (MaderFull.united F hr)
    (fun E W => MaderFull.certificate_one F E W) hk hr hn uniform hmax.1

import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R3

/-!
# A denominator obstruction by a local recurrence

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: the explicit uniformity question in P. Lemos,
https://arxiv.org/pdf/1702.01985#page=1

For p = 2m+1 ≥ 5, if any prime q occurs in the denominator of j with
multiplicity prime to p, there is a subgroup orbit of size divisible by p.
We give a local proof for normalized coordinates. It works for q = p and for q = 2, 3.

Use d = 1/(j-1728), t = -(u+1)/12 in the normalized recurrence.
Recursively construct the first m terms as rational functions. On
|t|^p = |d| each is t^i up to strictly smaller order. The last
collision equation, after clearing one denominator, has leading part
t^p-d. Evaluating at two inputs of equal absolute value proves that it has a zero
on the sphere, by factoring polynomials into linear factors.
The resulting point is defined over the algebraic closure of Q.
The product of the orbit of t under automorphisms preserving the
absolute value lies in Q_q. Its valuation is integral, so the orbit
size is divisible by p. The reduction uses the divisibility of the image order by that size.
-/
namespace LocalOrbit
noncomputable section

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

def Close (v : AbsoluteValue K ℝ) (x y : K) : Prop := v (x-y) < v y

variable {a b c d : K}
include hv

lemma Close.size (h : Close v a b) : v a = v b := by
  simpa using hv.add_eq_left_of_lt (x := b) (y := a-b) h

lemma Close.plus (h : Close v a b) (k : v c < v b) : Close v (a+c) b := by
  unfold Close
  rw [add_sub_right_comm]
  exact (hv _ _).trans_lt (max_lt h k)

lemma Close.minus (h : Close v a b) (k : v c < v b) : Close v (a-c) b :=
  by rw [sub_eq_add_neg]; exact h.plus hv (by rwa [map_neg_eq_map])

lemma sum_lt {r : ℝ} (h : v a < r) (k : v b < r) : v (a+b) < r :=
  (hv _ _).trans_lt (max_lt h k)

lemma Close.mul (h : Close v a b) (k : Close v c d) : Close v (a*c) (b*d) := by
  have hd := lt_of_le_of_lt (v.nonneg _) k
  have hb := lt_of_le_of_lt (v.nonneg _) h
  unfold Close
  rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring,map_mul]
  apply sum_lt hv
  · rw [map_mul,k.size hv]
    exact mul_lt_mul_of_pos_right h hd
  · rw [map_mul]
    exact mul_lt_mul_of_pos_left k hb

lemma Close.div (h : Close v a b) (k : Close v c d) : Close v (a/c) (b/d) := by
  have hd : 0 < v d := lt_of_le_of_lt (v.nonneg _) k
  have hc : 0 < v c := (k.size hv).symm ▸ hd
  have hc' : c ≠ 0 := fun h0 => hc.ne' (h0 ▸ map_zero v)
  have hd' : d ≠ 0 := fun h0 => hd.ne' (h0 ▸ map_zero v)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply h.mul hv
  unfold Close
  rw [inv_sub_inv hc' hd', map_div₀, map_mul, map_inv₀,
    div_lt_iff₀ (mul_pos hc hd),← mul_assoc, mul_comm _ (v c),mul_assoc,inv_mul_cancel₀ hd.ne',
    mul_one, k.size hv, map_sub_rev]
  exact k

omit hv in
lemma same (h : a ≠ 0) : Close v a a := by
  unfold Close
  rw [sub_self,map_zero]
  exact v.pos h

lemma Close.ne (h : Close v a b) : a ≠ 0 := by
  apply mt (fun h0 => congrArg v h0)
  rw [h.size hv,map_zero]
  exact (lt_of_le_of_lt (v.nonneg _) h).ne'

lemma int_small (n : ℕ) {r : ℝ} (h : v a < r) : v (n * a) < r := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg a) hv.apply_natCast_le_one).trans_lt h

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable [IsAlgClosed K] {t u : K}

include hv in
lemma size_eq_without_root (f : K[X]) (he : v t = v u)
    (h : ∀ x, v x = v t → f.eval x ≠ 0) : v (f.eval t) = v (f.eval u) := by
  have hs := IsAlgClosed.splits f
  induction hs using Submonoid.closure_induction with
  | one => simp
  | mem g hg =>
    obtain (⟨c,rfl⟩ | ⟨c,rfl⟩) := hg
    · simp
    · have hn : v c ≠ v t := fun hh => h (-c) (by rwa [map_neg_eq_map]) (by simp)
      simp only [eval_add,eval_X,eval_C]
      rcases hn.lt_or_gt with hh|hh
      · rw [hv.add_eq_left_of_lt (hh),
          hv.add_eq_left_of_lt (by rwa [← he]),he]
      · rw [hv.add_eq_right_of_lt (hh),
          hv.add_eq_right_of_lt (by rwa [← he])]
  | mul a b _ _ ha hb =>
    have h' (x : K) (hx : v x = v t) : a.eval x ≠ 0 ∧ b.eval x ≠ 0 := by
      simpa using h x hx
    rw [eval_mul,eval_mul,map_mul,map_mul,ha (fun x hx => (h' x hx).1),
      hb (fun x hx => (h' x hx).2)]

/-- Representable on a set by a ratio of polynomials with denominator
nowhere zero on that set. -/
def RegularOn (S : Set K) (f : K → K) : Prop :=
  ∃ A B : K[X], ∀ t ∈ S, B.eval t ≠ 0 ∧ f t = A.eval t / B.eval t

variable {S : Set K} {f g : K → K}

omit [IsAlgClosed K] in
lemma RegularOn.plain (c : K) : RegularOn S (fun _ => c) :=
  ⟨C c,1,fun _ _ => by simp⟩

omit [IsAlgClosed K] in
lemma RegularOn.var : RegularOn S (fun t => t) :=
  ⟨X,1,fun _ _ => by simp⟩

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {S : Set K} {f g : K → K}

lemma RegularOn.add (hf : RegularOn S f) (hg : RegularOn S g) :
    RegularOn S (fun x => f x + g x) := by
  obtain ⟨A,B,h⟩ := hf
  obtain ⟨D,F,k⟩ := hg
  refine ⟨A*F+D*B,B*F,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  obtain ⟨hd,hc⟩ := k t ht
  simp only [eval_add,eval_mul,ha,hc]
  exact ⟨mul_ne_zero hb hd,by field_simp⟩

lemma RegularOn.sub (hf : RegularOn S f) (hg : RegularOn S g) :
    RegularOn S (fun x => f x - g x) := by
  obtain ⟨A,B,h⟩ := hf
  obtain ⟨D,F,k⟩ := hg
  refine ⟨A*F-D*B,B*F,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  obtain ⟨hd,hc⟩ := k t ht
  simp only [eval_sub,eval_mul,ha,hc]
  exact ⟨mul_ne_zero hb hd,by field_simp⟩

lemma RegularOn.mul (hf : RegularOn S f) (hg : RegularOn S g) :
    RegularOn S (fun x => f x * g x) := by
  obtain ⟨A,B,h⟩ := hf
  obtain ⟨D,F,k⟩ := hg
  refine ⟨A*D,B*F,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  obtain ⟨hd,hc⟩ := k t ht
  simp only [eval_mul,ha,hc]
  exact ⟨mul_ne_zero hb hd,div_mul_div_comm ..⟩

lemma RegularOn.div (hf : RegularOn S f) (hg : RegularOn S g) (hn : ∀ t ∈ S, g t ≠ 0) :
    RegularOn S (fun x => f x / g x) := by
  obtain ⟨A,B,h⟩ := hf
  obtain ⟨D,F,k⟩ := hg
  refine ⟨A*F,B*D,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  obtain ⟨hd,hc⟩ := k t ht
  have he : D.eval t ≠ 0 := fun hz => hn t ht (by rw [hc,hz,zero_div])
  simp only [eval_mul,ha,hc]
  exact ⟨mul_ne_zero hb he,by field_simp⟩

lemma RegularOn.pow (hf : RegularOn S f) (n : ℕ) :
    RegularOn S (fun x => f x ^ n) := by
  obtain ⟨A,B,h⟩ := hf
  refine ⟨A^n,B^n,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  simp only [eval_pow,ha]
  exact ⟨pow_ne_zero _ hb,div_pow ..⟩

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

/- On a sphere in an algebraically closed ultrametric field a rational
function with neither zeros nor poles has constant absolute value. -/
include hv in
lemma RegularOn.root [IsAlgClosed K] {f : K → K} {r : ℝ}
    (hf : RegularOn {x | v x = r} f)
    {x y : K} (hx : v x = r) (hy : v y = r) (h : v (f x) ≠ v (f y)) :
    ∃ t, v t = r ∧ f t = 0 := by
  by_contra! hn
  obtain ⟨A,B,hf⟩ := hf
  have he := hx.trans hy.symm
  have ha : v (A.eval x) = v (A.eval y) := by
    apply size_eq_without_root hv _ he
    intro t ht hz
    exact hn t (ht.trans hx) (by rw [(hf t (ht.trans hx)).2,hz,zero_div])
  have hb := size_eq_without_root hv B he (fun t ht => (hf t (ht.trans hx)).1)
  apply h
  rw [(hf x hx).2,(hf y hy).2,map_div₀,map_div₀,ha,hb]

lemma other_unit [IsAlgClosed K] : ∃ c : K, v c = 1 ∧ v (c-1) = 1 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root (X^2-X+1 : K[X])
    (by rw [show (X^2-X+1 : K[X]).degree = 2 by compute_degree!]; decide)
  have ht : c^2-c+1 = 0 := by simpa [IsRoot] using hc
  have h3 : c^3 = -1 := by linear_combination (c+1)*ht
  have h : v c = 1 := by
    apply (pow_left_inj₀ (v.nonneg c) zero_le_one (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← map_pow,h3,map_neg_eq_map,map_one,one_pow]
  exact ⟨c,h,by rw [show c-1 = c^2 by linear_combination -ht,map_pow,h,one_pow]⟩

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

include hv in
lemma root_test [IsAlgClosed K] {p : ℕ} (hp : p ≠ 0) {d : K} (_hd : d ≠ 0)
    (f : K → K) (hf : RegularOn {x | v x ^ p = v d} f)
    (he : ∀ t, v t ^ p = v d → Close v (f t + d) (t^p)) :
    ∃ t, v t ^ p = v d ∧ f t = 0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.pos_of_ne_zero hp)
  obtain ⟨c,hc,hc'⟩ := other_unit (v := v)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (c*d) (Nat.pos_of_ne_zero hp)
  have hx' : v x^p = v d := by rw [← map_pow,hx]
  have hy' : v y^p = v d := by rw [← map_pow,hy,map_mul,hc,one_mul]
  have eq (t : K) : v t ^ p = v d ↔ v t = v x := by
    rw [← hx',pow_left_inj₀ (v.nonneg _) (v.nonneg _) hp]
  have hx0 := he x hx'
  unfold Close at hx0
  rw [hx,add_sub_cancel_right] at hx0
  have hy0 := he y hy'
  have hy1 : v (f y) = v d := by
    have hcd : v ((c-1)*d) = v d := by rw [map_mul,hc',one_mul]
    have h : Close v (f y) ((c-1)*d) := by
      unfold Close at hy0 ⊢
      rw [hcd,show f y - (c-1)*d = f y+d-c*d by ring]
      rw [hy,map_mul,hc,one_mul] at hy0
      exact hy0
    exact (h.size hv).trans hcd
  have hs : {t | v t^p = v d} = {t | v t = v x} := Set.ext eq
  rw [hs] at hf
  obtain ⟨t,ht,h0⟩ := hf.root hv (x := x) rfl ((eq y).mp hy')
    ((ne_of_lt hx0).trans_eq hy1.symm)
  exact ⟨t,(eq t).mpr ht,h0⟩

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

/-- In the coordinate t = -(u+1)/12 and d = 1/(j-1728), the shifted
cubic is y² = t³ + t²/4 - 36dt - d. -/
def den (d t : K) := t^2 + 4*t^3 - 144*(d*t) - 4*d
def top (d t : K) := t^4 + 72*(d*t^2) + 8*(d*t) + d + 1296*d^2
def correction (d t x : K) := 72*(d*(x*t)) + 1296*d^2 + 4*(d*(x+t))
def prodX (d t x : K) := (x*t)^2 + correction d t x + d

def iter (d t : K) : ℕ → K
  | 0 => 0
  | 1 => t
  | 2 => top d t / den d t
  | i+3 => prodX d t (iter d t (i+2)) /
      (iter d t (i+1) * (t - iter d t (i+2))^2)

def discrepancy (d t : K) (m : ℕ) :=
  iter d t m * (iter d t (m-1)*(t - iter d t m)^2) - prodX d t (iter d t m)

variable {t d : K} {p : ℕ}

lemma shell (hd : d ≠ 0) (h1 : v d < 1) (h : v t ^ p = v d) (hp : p ≠ 0) :
    t ≠ 0 ∧ v t < 1 ∧ ∀ n : ℕ, n < p → v d < v (t^n) := by
  have h0 : t ≠ 0 := by
    intro he
    rw [he,map_zero,zero_pow hp] at h
    exact hd (v.eq_zero.mp h.symm)
  have ht : v t < 1 := by
    apply (pow_lt_pow_iff_left₀ (v.nonneg _) zero_le_one hp).mp
    rwa [h,one_pow]
  refine ⟨h0,ht,fun n hn => ?_⟩
  rw [map_pow,← h]
  exact pow_lt_pow_right_of_lt_one₀ (v.pos h0) ht hn

lemma shrink {a b : K} (ha : a ≠ 0) (hb : v b < 1) : v (a*b) < v a := by
  rw [map_mul]
  exact mul_lt_of_lt_one_right (v.pos ha) hb

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {t d : K} {p : ℕ}
include hv

lemma denominator (hd : d ≠ 0) (h1 : v d < 1) (h : v t ^ p = v d) (hp : 4 < p) :
    Close v (den d t) (t^2) := by
  obtain ⟨ht,hv1,hv2⟩ := shell hd h1 h (by omega)
  have ha : v (t^3) < v (t^2) := by rw [pow_succ]; exact shrink (pow_ne_zero 2 ht) hv1
  have hb := hv2 2 (by omega)
  have hc := (shrink hd hv1).trans hb
  have h' := (same (v := v) (pow_ne_zero 2 ht)).plus hv (int_small hv 4 ha)
  have h'' := h'.minus hv (int_small hv 144 hc)
  exact h''.minus hv (int_small hv 4 hb)

lemma numerator (hd : d ≠ 0) (h1 : v d < 1) (h : v t ^ p = v d) (hp : 4 < p) :
    Close v (top d t) (t^4) := by
  obtain ⟨ht,hv1,hv2⟩ := shell hd h1 h (by omega)
  have ha : v (t^2) < 1 := by rw [map_pow]; exact pow_lt_one₀ (v.nonneg _) hv1 (by decide)
  have hb := hv2 4 hp
  have h' := (same (v := v) (pow_ne_zero 4 ht)).plus hv
    (int_small hv 72 ((shrink hd ha).trans hb))
  have h'' := h'.plus hv (int_small hv 8 ((shrink hd hv1).trans hb))
  have hc : v (d^2) < v d := by rw [sq]; exact shrink hd h1
  exact (h''.plus hv hb).plus hv (int_small hv 1296 (hc.trans hb))

lemma correction_small (hd : d ≠ 0) (h1 : v d < 1) (ht : v t < 1)
    {x : K} (hx : v x < 1) : v (correction d t x) < v d := by
  have ha : v (x*t) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) ht.le).trans_lt hx
  have hc : v (d^2) < v d := by rw [sq]; exact shrink hd h1
  exact sum_lt hv (sum_lt hv (int_small hv 72 (shrink hd ha)) (int_small hv 1296 hc))
    (int_small hv 4 (shrink hd (sum_lt hv hx ht)))

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {t d : K} {m : ℕ}

lemma small_close {x : K} {i : ℕ} (ht : v t < 1) (hi : 0 < i)
    (hx : Close v x (t^i)) (hv : IsNonarchimedean v) : v x < 1 := by
  rw [hx.size hv,map_pow]
  exact pow_lt_one₀ (v.nonneg _) ht hi.ne'

include hv

lemma tail_den {i : ℕ} (hi : 2 ≤ i) (ht : t ≠ 0) (ht1 : v t < 1)
    {x y : K} (hx : Close v x (t^i)) (hy : Close v y (t^(i-1))) :
    Close v (y*(t-x)^2) (t^(i+1)) := by
  have h : v x < v t := by
    rw [hx.size hv,map_pow]
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (v.pos ht) ht1 (show 1 < i by omega)
  have hc := (same ht).minus hv h
  have hh := hy.mul hv (hc.mul hv hc)
  rw [← sq,← sq,← pow_add,show i-1+2=i+1 by omega] at hh
  exact hh

lemma iter_leading (hm : 2 ≤ m) (hd : d ≠ 0) (h1 : v d < 1)
    (h : v t ^ (2*m+1) = v d) (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ m) :
    Close v (iter d t i) (t^i) := by
  obtain ⟨ht,ht1,hv2⟩ := shell hd h1 h (by omega)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => omega
    | 1 => simpa only [iter,pow_one] using same (v := v) ht
    | 2 =>
      have hh := (numerator hv hd h1 h (by omega)).div hv (denominator hv hd h1 h (by omega))
      rw [show t^4/t^2=t^2 by field_simp] at hh
      exact hh
    | i+3 =>
      have hx := ih (i+2) (by omega) (by omega) (by omega)
      have hy := ih (i+1) (by omega) (by omega) (by omega)
      have hd' := tail_den hv (i := i+2) (by omega) ht ht1 hx hy
      have hc := correction_small hv hd h1 ht1 (small_close ht1 (by omega) hx hv)
      have hlt := hv2 ((i+3)*2) (by omega)
      have hh := hx.mul hv (same ht)
      rw [← pow_succ] at hh
      have hsq := hh.mul hv hh
      rw [← sq,← sq,← pow_mul] at hsq
      have hu := ((hsq.plus hv (hc.trans hlt)).plus hv hlt).div hv hd'
      rw [pow_mul, sq (t ^ (i+2+1)), mul_div_cancel_right₀ _ (pow_ne_zero _ ht)] at hu
      exact hu

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {d : K} {m : ℕ}

lemma reg_prod {f : K → K} {S : Set K} (hf : RegularOn S f) :
    RegularOn S (fun t => prodX d t (f t)) := by
  have ht : RegularOn S (fun t => t) := RegularOn.var
  have hc (a : K) : RegularOn S (fun _ => a) := RegularOn.plain a
  exact ((((hf.mul ht).pow 2).add ((((hc 72).mul ((hc d).mul (hf.mul ht))).add
    (hc (1296*d^2))).add ((hc 4).mul ((hc d).mul (hf.add ht))))).add (hc d))

include hv

lemma reg_iter (hm : 2 ≤ m) (hd : d ≠ 0) (h1 : v d < 1) (i : ℕ) (hi : i ≤ m) :
    RegularOn {t | v t ^ (2*m+1) = v d} (fun t => iter d t i) := by
  let S := {t | v t ^ (2*m+1) = v d}
  have ht : RegularOn S (fun t => t) := RegularOn.var
  have hc (a : K) : RegularOn S (fun _ => a) := RegularOn.plain a
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact hc 0
    | 1 => exact ht
    | 2 =>
      have ha : RegularOn S (top d) :=
        (((((ht.pow 4).add ((hc 72).mul ((hc d).mul (ht.pow 2)))).add
          ((hc 8).mul ((hc d).mul ht))).add (hc d)).add (hc (1296*d^2)))
      have hb : RegularOn S (den d) :=
        ((((ht.pow 2).add ((hc 4).mul (ht.pow 3))).sub ((hc 144).mul ((hc d).mul ht))).sub
          (hc (4*d)))
      exact ha.div hb (fun t h => (denominator hv hd h1 (show v t^(2*m+1) = v d from h)
        (by omega)).ne hv)
    | i+3 =>
      have hx := ih (i+2) (by omega) (by omega)
      have hy := ih (i+1) (by omega) (by omega)
      refine (reg_prod (d := d) hx).div (hy.mul ((ht.sub hx).pow 2)) ?_
      intro t h
      obtain ⟨h0,hl,_⟩ := shell hd h1 (show v t^(2*m+1) = v d from h) (by omega)
      exact (tail_den hv (i := i+2) (by omega) h0 hl
        (iter_leading hv hm hd h1 h _ (by omega) (by omega))
        (iter_leading hv hm hd h1 h _ (by omega) (by omega))).ne hv

lemma final_close (hm : 2 ≤ m) (hd : d ≠ 0) (h1 : v d < 1) {t : K}
    (h : v t ^ (2*m+1) = v d) :
    Close v (discrepancy d t m + d) (t^(2*m+1)) := by
  obtain ⟨h0,hl,_⟩ := shell hd h1 h (by omega)
  have hx := iter_leading hv hm hd h1 h m (by omega) le_rfl
  have hy := iter_leading hv hm hd h1 h (m-1) (by omega) (by omega)
  have hz := hx.mul hv (tail_den hv hm h0 hl hx hy)
  rw [← pow_add,show m+(m+1) = 2*m+1 by omega] at hz
  have hsmall : v ((iter d t m * t)^2) < v d := by
    rw [map_pow,map_mul,hx.size hv,map_pow,← pow_succ,← pow_mul,← h]
    exact pow_lt_pow_right_of_lt_one₀ (v.pos h0) hl (by omega)
  have hc := correction_small hv hd h1 hl (small_close hl (by omega) hx hv)
  unfold discrepancy prodX
  rw [← sub_sub, sub_add_cancel]
  apply hz.minus hv
  rw [map_pow,h]
  exact sum_lt hv hsmall hc

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

include hv in
lemma exists_collision [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m)
    {d : K} (hd : d ≠ 0) (h1 : v d < 1) :
    ∃ t, v t ^ (2*m+1) = v d ∧ discrepancy d t m = 0 := by
  have hx := reg_iter hv hm hd h1 m le_rfl
  have hy := reg_iter hv hm hd h1 (m-1) (by omega)
  have hf := (hx.mul (hy.mul ((RegularOn.var.sub hx).pow 2))).sub (reg_prod (d := d) hx)
  exact root_test hv (p := 2*m+1) (by omega) hd (fun t => discrepancy d t m) hf
    (fun _ ht => final_close hv hm hd h1 ht)

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

def sumX (d t x : K) := 2*x*t*(x+t)+x*t-72*(d*(x+t))-4*d

def relation (d t x y : K) := (x-t)^2*y^2 - sumX d t x*y + prodX d t x

lemma rel_symm (d t x y : K) : relation d t x y = relation d t y x := by
  unfold relation sumX prodX correction
  ring

lemma rel_base (d t x : K) : relation d t x t = top d t - den d t*x := by
  unfold relation sumX prodX correction top den
  ring

lemma rel_next {d t x y z : K} (h : relation d t x y = 0) (hy : y ≠ 0)
    (hz : z*(y*(t-x)^2) = prodX d t x) :
    (z+y)*(x-t)^2 = sumX d t x ∧ relation d t z x = 0 := by
  have ha : (z+y)*(x-t)^2 = sumX d t x := by
    apply mul_left_cancel₀ hy
    unfold relation at h
    linear_combination h + hz
  refine ⟨ha,?_⟩
  rw [rel_symm]
  unfold relation
  linear_combination z * ha - hz

lemma iter_step {d t : K} {i : ℕ} (hi : 2 ≤ i) (hy : iter d t (i-1) ≠ 0)
    (hx : t ≠ iter d t i) :
    iter d t (i+1) * (iter d t (i-1)*(t - iter d t i)^2) = prodX d t (iter d t i) := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+2 := ⟨i-2,by omega⟩
  exact div_mul_cancel₀ _ (mul_ne_zero hy (pow_ne_zero _ (sub_ne_zero.mpr hx)))

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

lemma iter_recurrence {m : ℕ} (hm : 2 ≤ m) {t d : K}
    (hd : den d t ≠ 0) (hx : ∀ i : ℕ, 2 ≤ i → i ≤ m → t ≠ iter d t i)
    (hy : ∀ i : ℕ, 1 ≤ i → i ≤ m → iter d t i ≠ 0)
    (hc : discrepancy d t m = 0) :
    (∀ i, 2 ≤ i → i ≤ m →
      (iter d t (i+1)+iter d t (i-1))*(iter d t i-t)^2 = sumX d t (iter d t i)) ∧
    iter d t (m+1) = iter d t m := by
  have hn (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ m) : iter d t (i-1) ≠ 0 :=
    hy _ (by omega) (by omega)
  have h (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ m) :
      relation d t (iter d t i) (iter d t (i-1)) = 0 := by
    induction i,hi using Nat.le_induction with
    | base =>
      change relation d t (top d t / den d t) t = 0
      rw [rel_base,mul_div_cancel₀ _ hd,sub_self]
    | succ i hi ih =>
      exact (rel_next (ih (by omega)) (hn _ hi (by omega))
        (iter_step hi (hn _ hi (by omega)) (hx i hi (by omega)))).2
  constructor
  · intro i hi hl
    exact (rel_next (h _ hi hl) (hn _ hi hl) (iter_step hi (hn _ hi hl) (hx i hi hl))).1
  · have hn' := hn _ hm le_rfl
    have hx' := hx m hm le_rfl
    exact mul_right_cancel₀ (mul_ne_zero hn' (pow_ne_zero 2 (sub_ne_zero.mpr hx')))
      ((iter_step hm hn' hx').trans (sub_eq_zero.mp hc).symm)

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

def shift (x : K) := -12*x-1

lemma shift_inj [CharZero K] : Function.Injective (shift (K := K)) := by
  intro a b h
  unfold shift at h
  exact mul_left_cancel₀ (by norm_num : (-12:K) ≠ 0) (sub_left_inj.mp h)

lemma shift_double [CharZero K] {d t : K} (hd : den d t ≠ 0) :
    let r := 1+1728*d
    let a := shift t
    let b := shift (top d t / den d t)
    a^3-3*r*a-2*r ≠ 0 ∧ 4*(a^3-3*r*a-2*r)*(b+2*a) = 9*(a^2-r)^2 := by
  have h : (shift t)^3-3*(1+1728*d)*shift t-2*(1+1728*d) = -432*den d t := by
    unfold shift den
    ring
  dsimp only
  rw [h]
  refine ⟨mul_ne_zero (by norm_num) hd,?_⟩
  let x := top d t / den d t
  have he : den d t*x = top d t := mul_div_cancel₀ _ hd
  change 4*(-432*den d t)*(shift x+2*shift t) = _
  unfold shift den
  unfold den top at he
  linear_combination 20736*he

lemma shift_sum {d t x y z : K} (he : (y+z)*(x-t)^2 = sumX d t x) :
    let r := 1+1728*d
    (shift y+shift z)*(shift x-shift t)^2 =
      2*shift x*shift t*(shift x+shift t)-6*r*(shift x+shift t)-8*r := by
  dsimp only
  unfold shift
  unfold sumX at he
  linear_combination -1728*he

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

include hv in
lemma shell_solution [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m)
    {d : K} (hd : d ≠ 0) (h1 : v d < 1) :
    let r := 1+1728*d
    ∃ u : ℕ → K, v (-(u 1+1)/12) ^ (2*m+1) = v d ∧
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m := by
  obtain ⟨t,h,hc⟩ := exists_collision hv hm hd h1
  obtain ⟨h0,ht,_⟩ := shell hd h1 h (by omega)
  have hd' := (denominator hv hd h1 h (by omega)).ne hv
  have hx (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ m) : t ≠ iter d t i := by
    have he := iter_leading hv hm hd h1 h i (by omega) hl
    have hh : v (iter d t i) < v t := by
      rw [he.size hv,map_pow]
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (v.pos h0) ht (show 1 < i by omega)
    exact fun he' => hh.ne' (congrArg v he')
  have hy (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ m) : iter d t i ≠ 0 :=
    (iter_leading hv hm hd h1 h i hi hl).ne hv
  obtain ⟨ha,hb⟩ := iter_recurrence hm hd' hx hy hc
  obtain ⟨h₂,h₃⟩ := shift_double hd'
  refine ⟨fun i => shift (iter d t i),?_,h₂,h₃,?_,congrArg shift hb⟩
  · change v (-(shift t + 1)/12) ^ (2*m+1) = v d
    rwa [show -(shift t + 1)/12 = t by unfold shift; ring]
  · intro i hi hl
    exact ⟨fun he => (hx _ hi hl) (shift_inj he.symm),shift_sum (ha _ hi hl)⟩

end

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

lemma alg_rat : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  convert AlgebraicClosure.isAlgebraic ℚ using 1
  rfl
  exact Subsingleton.elim _ _

lemma orbit_poly (x : (AlgebraicClosure ℚ)) :
    MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x = (minpoly ℚ x).rootSet (AlgebraicClosure ℚ) := by
  have := alg_rat
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  ext y
  rw [← isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x),
    IsConjRoot.comm, isConjRoot_iff_exists_algEquiv]
  rfl

def fixingSize (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) where
  carrier := {σ | ∀ x, v (σ x) = v x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    exact (show v (a (a.symm x)) = v (a.symm x) from ha (a.symm x)).symm.trans
      (congrArg v (a.apply_symm_apply _))

lemma orbit_product (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) (x : (AlgebraicClosure ℚ)) :
    ∃ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) ∧
      v y = v x ^ (MulAction.orbit (fixingSize v) x).ncard := by
  have hf : (MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x).Finite := by rw [orbit_poly]; exact Polynomial.rootSet_finite ..
  let H := fixingSize v
  let S := MulAction.orbit H x
  let := (hf.subset (MulAction.orbit_subgroup_subset H x)).fintype
  refine ⟨∏ a : S, a.val,?_,?_⟩
  · intro σ hσ
    rw [map_prod]
    let g : H := ⟨σ,hσ⟩
    let e : S ≃ S := MulAction.toPerm g
    exact e.prod_comp (fun a => a.val)
  · have h (a : S) : v a.val = v x := by
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp a.property
      rw [← hg]
      exact g.property x
    rw [map_prod]
    simp_rw [h]
    change (∏ _a : S, v x) = v x ^ S.ncard
    rw [Finset.prod_const,Finset.card_univ,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]

end

section

open scoped Classical

lemma restrict_abs {L : Type} [Field L] [CharZero L] (ι : (AlgebraicClosure ℚ) →ₐ[ℚ] L)
    (τ : L ≃+* L) : ∃ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ∀ x, ι (σ x) = τ (ι x) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  let : Algebra (AlgebraicClosure ℚ) L := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) L := IsScalarTower.of_algebraMap_eq (fun r => (ι.commutes r).symm)
  exact ⟨τ.toRatAlgEquiv.restrictNormal (AlgebraicClosure ℚ), τ.toRatAlgEquiv.restrictNormal_commutes (AlgebraicClosure ℚ)⟩

lemma fixed_norm {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [CharZero L] [Algebra K L] [IsGalois K L]
    (ι : (AlgebraicClosure ℚ) →ₐ[ℚ] L)
    (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) (hv : ∀ x, v x = spectralNorm K L (ι x))
    (y : (AlgebraicClosure ℚ)) (hy : ∀ σ ∈ fixingSize v, σ y = y) :
    ∃ z : K, v y = ‖z‖ := by
  have he : ι y ∈ Set.range (algebraMap K L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    obtain ⟨σ,hs⟩ := restrict_abs ι τ.toRingEquiv
    have hh : σ ∈ fixingSize v := by
      intro x
      rw [hv,hv,hs]
      exact (spectralNorm_eq_of_equiv τ _).symm
    exact (hs y).symm.trans (congrArg ι (hy σ hh))
  obtain ⟨z,hz⟩ := he
  exact ⟨z,by rw [hv,← hz,spectralNorm_extends]⟩

end

section

open scoped Classical

lemma lift_abs (q : ℕ) [Fact q.Prime] :
    ∃ v : AbsoluteValue (AlgebraicClosure ℚ) ℝ, IsNonarchimedean v ∧
      (∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[q])‖) ∧
      ∀ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) → ∃ z : ℚ_[q], v y = ‖z‖ := by
  have := alg_rat
  let L := AlgebraicClosure ℚ_[q]
  let ι : (AlgebraicClosure ℚ) →ₐ[ℚ] L := IsAlgClosed.lift
  let : NormedField L := spectralNorm.normedField ℚ_[q] L
  let v := (NormedField.toAbsoluteValue L).comp (f := ι.toRingHom) ι.injective
  have he (x : (AlgebraicClosure ℚ)) : v x = spectralNorm ℚ_[q] L (ι x) := rfl
  refine ⟨v,?_,?_,fixed_norm (K := ℚ_[q]) ι v he⟩
  · intro x y
    rw [he,he,he,map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro r
    rw [he,ι.commutes]
    have h : algebraMap ℚ L r = algebraMap ℚ_[q] L (r : ℚ_[q]) := by
      rw [map_ratCast]
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ L) r
    rw [h,spectralNorm_extends]

end

section

open scoped Classical

lemma orbit_divisibility (q : ℕ) [hq : Fact q.Prime] (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ)
    (hfix : ∀ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) → ∃ z : ℚ_[q], v y = ‖z‖)
    {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (x : (AlgebraicClosure ℚ))
    (hx : v x ^ p = (q : ℝ)^(-(a : ℤ))) :
    p ∣ (MulAction.orbit (fixingSize v) x).ncard := by
  obtain ⟨y,hy,hv⟩ := orbit_product v x
  obtain ⟨z,hz⟩ := hfix y hy
  let n := (MulAction.orbit (fixingSize v) x).ncard
  have h : ‖z‖ ^ p = (q : ℝ)^(-(a : ℤ)*n) := by
    rw [← hz,hv,zpow_mul,zpow_natCast,← hx,← pow_mul,← pow_mul,mul_comm n]
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  have hq0 := zero_lt_one.trans hq1
  have hne : z ≠ 0 := by
    intro h0
    rw [h0,norm_zero,zero_pow hp.ne_zero] at h
    exact (zpow_pos hq0 _).ne' h.symm
  rw [Padic.norm_eq_zpow_neg_valuation hne,← zpow_natCast,← zpow_mul,
    zpow_right_inj₀ hq0 hq1.ne',neg_mul,neg_mul,neg_inj] at h
  have hd : (p : ℤ) ∣ (a : ℤ) * (n : ℤ) := h ▸ dvd_mul_left _ _
  exact (hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp (by push_cast; exact hd))).resolve_left ha

end

section

open scoped Classical

lemma parameter_size (q : ℕ) [hq : Fact q.Prime] (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ)
    (hv : IsNonarchimedean v)
    (he : ∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[q])‖)
    {j : ℚ} (ha : padicValNat q j.den ≠ 0) :
    let a := padicValNat q j.den
    let d := (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)⁻¹
    d ≠ 0 ∧ v d < 1 ∧ v d = (q : ℝ)^(-(a : ℤ)) := by
  have hj : j ≠ 0 := by
    intro hz
    apply ha
    simp [hz]
  have hqj : q ∣ j.den := by
    by_contra hn
    exact ha (padicValNat.eq_zero_of_not_dvd hn)
  have hn : ¬ q ∣ j.num.natAbs := hq.out.coprime_iff_not_dvd.mp
    (j.reduced.symm.coprime_dvd_left hqj)
  have hvj : v (algebraMap ℚ (AlgebraicClosure ℚ) j) = (q : ℝ) ^ (padicValNat q j.den) := by
    rw [he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hj),Padic.valuation_ratCast,
      padicValRat,padicValInt,padicValNat.eq_zero_of_not_dvd hn]
    simp
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  have hpos : 1 < v (algebraMap ℚ (AlgebraicClosure ℚ) j) := by
    rw [hvj]
    exact one_lt_pow₀ hq1 ha
  have hlt : v (-(1728 : (AlgebraicClosure ℚ))) < v (algebraMap ℚ (AlgebraicClosure ℚ) j) := by
    rw [map_neg_eq_map, ← Nat.cast_ofNat]
    exact hv.apply_natCast_le_one.trans_lt hpos
  have hs : v (algebraMap ℚ (AlgebraicClosure ℚ) j-1728) = v (algebraMap ℚ (AlgebraicClosure ℚ) j) :=
    by rw [sub_eq_add_neg]; exact hv.add_eq_left_of_lt hlt
  have hnz : algebraMap ℚ (AlgebraicClosure ℚ) j-1728 ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hs
    exact (zero_lt_one.trans hpos).ne hs
  dsimp only
  rw [map_inv₀,hs]
  refine ⟨inv_ne_zero hnz,inv_lt_one_of_one_lt₀ hpos,?_⟩
  rw [hvj,zpow_neg,zpow_natCast]

end

end
end LocalOrbit
namespace LocalOrbit
noncomputable section

section

open scoped Classical

lemma perfect_den {n p : ℕ} (hn : n ≠ 0)
    (hall : ∀ q : ℕ, q.Prime → p ∣ padicValNat q n) :
    ∃ a : ℕ, n = a^p := by
  refine ⟨∏ q ∈ n.primeFactors, q^(n.factorization q / p), ?_⟩
  rw [← Finset.prod_pow]
  have he := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at he
  refine he.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  have h := Nat.prime_of_mem_primeFactors hq
  rw [← pow_mul, Nat.factorization_def n h, Nat.div_mul_cancel (hall q h)]

end

end
end LocalOrbit
namespace LocalOrbit
noncomputable section

section

open scoped Classical

open SerreUniformity

lemma local_normalized :
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    (∀ a : ℕ, j.den ≠ a^(2*m+1)) →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∃ u : ℕ → (AlgebraicClosure ℚ), valid u ∧ ∃ H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      2*m+1 ∣ (MulAction.orbit H (-(u 1 + 1) / 12)).ncard := by
  intro j _ m hp h37 hno
  have hn : ¬∀ q : ℕ, q.Prime → 2*m+1 ∣ padicValNat q j.den := by
    intro ha
    obtain ⟨a,he⟩ := perfect_den j.den_ne_zero ha
    exact hno a he
  push Not at hn
  obtain ⟨q,hq,ha⟩ := hn
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v,hv,he,hfix⟩ := lift_abs q
  let d := (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)⁻¹
  obtain ⟨hd,h1,hsize⟩ := parameter_size q v hv he (j := j) (fun h => ha (by rw [h]; simp))
  have hm : 2 ≤ m := by omega
  obtain ⟨u,hu,hseq⟩ := shell_solution hv hm hd h1
  have hj' : 1+1728*(algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)⁻¹ =
      algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728) := by
    have hn' : algebraMap ℚ (AlgebraicClosure ℚ) j - 1728 ≠ 0 := fun hz => hd (by rw [hz,inv_zero])
    field_simp
    ring
  rw [hj'] at hseq
  exact ⟨u,hseq,fixingSize v,orbit_divisibility q v hfix hp ha _ (hu.trans hsize)⟩

end

end
end LocalOrbit

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3.H4 := by
  exact LocalOrbit.local_normalized

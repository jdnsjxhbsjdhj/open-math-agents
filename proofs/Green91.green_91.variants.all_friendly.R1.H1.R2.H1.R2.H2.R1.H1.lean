import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1

-- Step Green91.green_91.variants.all_friendly.R1.H1.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction Green91.green_91.variants.all_friendly.R1.H1.R2.H1.R2.H2.R1
-- Credit: @wholien
/-!
The proof interpolates between independent biased half-edges and shared fair edges.
The edge weight is A ⊗ A + t D ⊗ D. At t = 0 each vertex has a binomial law,
while at t = 1 the two bits agree and all graphs have the same weight.
Differentiating a single edge gives a product of two signed differences. A cubic
cutoff lets us replace these by vertex scores at a cost of order s³ per edge,
where s is the reciprocal transition width. FKG controls the two omitted factors.
The scores need not be positive: summing over pairs completes a square, leaving
only a diagonal loss of order s² per vertex. Both losses are sublinear in m.
-/
/-! Binomial estimates for raised majority. -/
namespace Sharp
open Finset Filter
open scoped Classical
noncomputable section

def B (q : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-q)*B q n f + q*B q n (fun j => f (j+1))

def p (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 2^(2*n)
lemma pc (n : ℕ) : 2*((n:ℝ)+1)*p (n+1) = (2*(n:ℝ)+1)*p n := by
  have e : ((n:ℝ)+1) * (Nat.centralBinom (n+1) : ℝ) = 2*(2*(n:ℝ)+1)*Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold p; rw [show 2*(n+1)=2*n+2 by omega,pow_add]
  field_simp; linarith

lemma central (n : ℕ) (hn : 32 ≤ n) :
    0.56418^2 ≤ ((n:ℝ)+1/4)*p n^2 ∧ ((n:ℝ)+0.253)*p n^2 ≤ 0.5643^2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e : Nat.centralBinom 32 = 1832624140942590534 := by decide +kernel
    norm_num [p,e]
  | succ n hn ih =>
    have e := congrArg (fun a : ℝ => a^2) (pc n)
    have h : (32:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    constructor
    · apply ih.1.trans
      apply le_of_mul_le_mul_left _ (show 0 < (2*((n:ℝ)+1))^2 by positivity)
      nlinarith only [congrArg (fun a : ℝ => ((n:ℝ)+1+1/4)*a) e,sq_nonneg (p n)]
    · apply le_trans _ ih.2
      apply le_of_mul_le_mul_left _ (show 0 < (2*((n:ℝ)+1))^2 by positivity)
      nlinarith only [congrArg (fun a : ℝ => ((n:ℝ)+1+0.253)*a) e,
        mul_le_mul_of_nonneg_right h (sq_nonneg (p n)),sq_nonneg (p n)]

lemma Bsum (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    B q n f = ∑ j ∈ range (n+1), (n.choose j:ℝ)*q^j*(1-q)^(n-j)*f j := by
  induction n generalizing f with
  | zero => simp [B]
  | succ n ih =>
    rw [B,ih,ih,sum_range_succ' (fun j => (↑((n+1).choose j):ℝ)*q^j*(1-q)^(n+1-j)*f j),
      sum_range_succ' (fun j => (n.choose j:ℝ)*q^j*(1-q)^(n-j)*f j),
      sum_range_succ (fun j => (n.choose j:ℝ)*q^j*(1-q)^(n-j)*f (j+1))]
    rw [sum_range_succ (fun j => (↑((n+1).choose (j+1)):ℝ)*q^(j+1)*(1-q)^(n+1-(j+1))*f (j+1)),
      mul_add,mul_add,add_add_add_comm]
    conv_rhs => rw [add_assoc]
    congr 1
    · rw [mul_sum,mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro j hj
      rw [Nat.choose_succ_succ',Nat.cast_add,show n+1-(j+1)=n-j by omega,
        show n-j=n-(j+1)+1 by have := mem_range.mp hj; omega,pow_succ q,pow_succ (1-q)]; ring
    · simp [pow_succ]; ring

lemma Bdiff (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    B q n (fun j => f (j+1) - f j) = B q n (fun j => f (j+1)) - B q n f := by
  simp only [Bsum,mul_sub,sum_sub_distrib]

lemma Bderiv (x : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    HasDerivAt (fun u => B ((1+u)/2) (n+1) f)
      (((n:ℝ)+1)/2 * B ((1+x)/2) n (fun j => f (j+1) - f j)) x := by
  have a : HasDerivAt (fun u : ℝ => (1+u)/2) (1/2) x := by simpa using ((hasDerivAt_id' x).const_add 1).div_const 2
  induction n generalizing f with
  | zero =>
    simp only [B,Nat.cast_zero]
    convert ((a.const_sub 1).mul_const (f 0)).add (a.mul_const (f 1)) using 1 <;> first | rfl | ring
  | succ n ih =>
    have h := ((a.const_sub 1).mul (ih f)).add (a.mul (ih (fun j => f (j+1))))
    convert h using 1 <;> try rfl
    push_cast; simp only [B,Bdiff, Bdiff _ _ (fun j => f (j+1))]; ring

def tail (k j : ℕ) : ℝ := if k ≤ j then 1 else 0

lemma majority (n : ℕ) : B (1/2) (2*n+1) (tail (n+1)) = 1/2 := by
  have refl (a : ℕ) (f : ℕ → ℝ) : B (1/2) a f = B (1/2) a (fun j => f (a-j)) := by
    rw [Bsum,Bsum,← sum_range_reflect (fun j => (a.choose j:ℝ)*(1/2:ℝ)^j*(1-1/2:ℝ)^(a-j)*f j)]
    apply sum_congr rfl; intro j hj; have := mem_range.mp hj
    rw [show a+1-1-j=a-j by omega,Nat.choose_symm (by omega),Nat.sub_sub_self (by omega),
      show (1-1/2:ℝ)=1/2 by norm_num]; ring
  have c (a : ℕ) (f : ℕ → ℝ) : B (1/2) a (fun j => 1-f j) = 1-B (1/2) a f := by
    induction a generalizing f with
    | zero => simp [B]
    | succ a ih => rw [B,ih,ih (fun j => f (j+1)),B]; ring
  have h := refl (2*n+1) (tail (n+1))
  rw [show (fun j => tail (n+1) (2*n+1-j)) = (fun j => 1-tail (n+1) j) by
    funext j; unfold tail; split_ifs <;> first | omega | norm_num, c] at h
  linarith

lemma compare {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h : ∀ x, a ≤ x → x ≤ b → g' x ≤ f' x) : f a - g a ≤ f b - g b := by
  have e (x : ℝ) := (hf x).sub (hg x)
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x _ => (e x).continuousAt.continuousWithinAt)
    (fun x _ => (e x).hasDerivWithinAt)
    (fun x hx => sub_nonneg.mpr (h x (interior_subset hx).1 (interior_subset hx).2))
  exact m (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma cubic (n : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    1-n*y+(n*y)^2/2-(n*y)^3/6-n*y^2/2 ≤ (1-y)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]; push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hy'))
    linarith only [show 0 ≤ (n:ℝ)^3*y^4 by positivity,show 0 ≤ (n:ℝ)*y^3 by positivity,show 0 ≤ y^3 by positivity]

lemma md (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u => B ((1+u)/2) (2*n+1) (tail (n+1)))
      (((n:ℝ)+1/2)*p n*(1-x^2)^n) x := by
  have e := Bderiv x (2*n) (tail (n+1))
  rw [show (fun j => tail (n+1) (j+1) - tail (n+1) j) = (fun j => if j = n then 1 else 0) by
    funext j; unfold tail; split_ifs <;> first | omega | norm_num,Bsum] at e
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range,show n < 2*n+1 by omega,if_true,
    show 2*n-n=n by omega,Nat.cast_mul,Nat.cast_ofNat,← Nat.centralBinom_eq_two_mul_choose] at e
  convert e using 1 <;> try rfl
  unfold p; rw [mul_assoc (↑(Nat.centralBinom n):ℝ),← mul_pow,
    show (1+x)/2*(1-(1+x)/2)=(1-x^2)/2^2 by ring,div_pow,pow_mul]; ring

def poly (t : ℝ) := t-t^3/3+t^5/10-t^7/42-t/100000
def slope (t : ℝ) := 1-t^2+t^4/2-t^6/6-1/100000

lemma biased (n : ℕ) (x : ℝ) (hx : 10^6 ≤ x) (xs : x^2 = n) :
    0.69464 ≤ B ((1+0.36/x)/2) (2*n+1) (tail (n+1)) := by
  have xp : 0 < x := by linarith
  have big : (10:ℝ)^12 ≤ n := by nlinarith
  have hn : 32 ≤ n := by exact_mod_cast (by linarith : (32:ℝ) ≤ n)
  have pn : 0 ≤ p n := by unfold p; positivity
  have lo : 0.56418*x ≤ (n+1/2)*p n := by
    have e := mul_le_mul_of_nonneg_left (central n hn).1 (Nat.cast_nonneg (α := ℝ) n)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,xs,mul_pow]
    nlinarith only [e,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (p n)),sq_nonneg (p n)]
  let g (u : ℝ) := 0.56418*poly (u*x)
  have dg (u : ℝ) : HasDerivAt g (0.56418*x*slope (u*x)) u := by
    have e := (hasDerivAt_id' u).mul_const x
    unfold g poly slope
    convert (((((e.sub ((e.pow 3).div_const 3)).add ((e.pow 5).div_const 10)).sub
      ((e.pow 7).div_const 42)).sub (e.div_const 100000)).const_mul (0.56418:ℝ)) using 1 <;> first | rfl | norm_num; ring
  have step (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 0.36/x) :
      0.56418*x*slope (u*x) ≤ ((n:ℝ)+1/2)*p n*(1-u^2)^n := by
    have ux := (le_div_iff₀ xp).mp hu'
    have us : u ≤ 0.001 := by nlinarith
    have u2 : u^2 ≤ 0.000001 := by nlinarith
    have un : n*u^2 ≤ 1 := by rw [← xs]; nlinarith [pow_le_pow_left₀ (mul_nonneg hu xp.le) ux 2]
    apply le_trans _ (mul_le_mul_of_nonneg_right lo (pow_nonneg (by linarith : 0 ≤ 1-u^2) n))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (cubic n (u^2) (sq_nonneg _) (by linarith))
    have ue := mul_le_mul_of_nonneg_right un (sq_nonneg u)
    rw [← xs] at ue ⊢; unfold slope; nlinarith only [ue,u2]
  have res := compare (by positivity : (0:ℝ) ≤ 0.36/x) (md n) dg step
  unfold g at res
  rw [zero_mul,add_zero,majority,div_mul_cancel₀ _ xp.ne'] at res
  unfold poly at res; linarith

lemma atom (n j : ℕ) (x : ℝ) (hx : 10^6 ≤ x) (xs : x^2 = n)
    (hj : n+1 ≤ j) (hk : (j:ℝ) ≤ n+0.01003*x) :
    let q := (1+0.36/x)/2
    ((2*n+1).choose j:ℝ)*q^j*(1-q)^(2*n+1-j) ≤ 0.51/x := by
  intro q
  have xp : 0 < x := by linarith
  have big : (10:ℝ)^12 ≤ n := by nlinarith
  have hn : 32 ≤ n := by exact_mod_cast (by linarith : (32:ℝ) ≤ n)
  have pn : 0 ≤ p n := by unfold p; positivity
  have pp : p n ≤ 0.5643/x := by
    apply (le_div_iff₀ xp).mpr; apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,xs]; nlinarith only [(central n hn).2,sq_nonneg (p n)]
  have cn : ((2*n+1).choose j:ℝ) ≤ 2*Nat.centralBinom n := by
    have a := Nat.choose_le_middle j (2*n+1)
    rw [show (2*n+1)/2=n by omega] at a
    have b := Nat.choose_symm (show n ≤ 2*n+1 by omega)
    rw [show 2*n+1-n=n+1 by omega,Nat.choose_succ_succ'] at b
    exact_mod_cast (by unfold Nat.centralBinom; have := Nat.choose_le_centralBinom (n+1) n; unfold Nat.centralBinom at this; omega : (2*n+1).choose j ≤ 2*Nat.centralBinom n)
  let u := 0.36/x
  have up : 0 < u := by unfold u; positivity
  have us : u ≤ 0.000001 := by unfold u; field_simp; linarith
  have ux : u*x = 0.36 := div_mul_cancel₀ _ xp.ne'
  have un : u^2*n = 0.1296 := by rw [← xs,← mul_pow,ux]; norm_num
  let l := 2*n+1-j
  have ju : (j:ℝ) ≤ 2*n+1 := by nlinarith
  have jn : j ≤ 2*n+1 := by exact_mod_cast ju
  have ll : (l:ℝ) = 2*n+1-j := by unfold l; rw [Nat.cast_sub jn]; push_cast; rfl
  have jl : l ≤ j := by unfold l; omega
  have z : (-u^2)*l + u*↑(j-l) ≤ -0.12 := by
    rw [Nat.cast_sub jl,ll]
    have z₁ := mul_le_mul_of_nonneg_left hk up.le
    have z₂ := mul_le_mul_of_nonneg_left z₁ up.le
    have z₃ := congrArg (fun a : ℝ => u*a) ux
    linarith only [un,z₁,z₂,z₃,ux,us,up,sq_nonneg u]
  have lr : (1+u)^j * (1-u)^l ≤ 0.9 := by
    calc
      _ = (1-u^2)^l * (1+u)^(j-l) := by
        rw [show 1-u^2=(1+u)*(1-u) by ring,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le jl]
      _ ≤ Real.exp (-u^2)^l * Real.exp u^(j-l) := by
        apply mul_le_mul (pow_le_pow_left₀ (by nlinarith) (by linarith [Real.add_one_le_exp (-u^2)]) _)
          (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _) (by positivity) (by positivity)
      _ ≤ Real.exp (-0.12) := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ 0.9 := by rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith [Real.add_one_le_exp 0.12]
  calc
    _ ≤ (2*Nat.centralBinom n:ℝ)*q^j*(1-q)^l := by
      have q1 : 0 ≤ 1-q := by change 0 ≤ 1-(1+u)/2; linarith
      have qp : 0 ≤ q := by unfold q; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cn (pow_nonneg qp _)) (pow_nonneg q1 _)
    _ = p n*((1+u)^j * (1-u)^l) := by
      change (2*Nat.centralBinom n:ℝ)*((1+u)/2)^j*(1-(1+u)/2)^l = _
      rw [show 1-(1+u)/2=(1-u)/2 by ring,div_pow,div_pow]
      unfold p; field_simp
      have e : (2:ℝ)^j*2^l = 2^(2*n)*2 := by rw [← pow_add,show j+l=2*n+1 by unfold l; omega,pow_succ]
      linear_combination -(↑(Nat.centralBinom n):ℝ)*(1-u)^l * e
    _ ≤ 0.5643/x*0.9 := by exact (mul_le_mul_of_nonneg_left lr pn).trans (by gcongr)
    _ ≤ _ := by field_simp; norm_num

lemma raised (n t : ℕ) (x : ℝ) (hx : 10^6 ≤ x) (xs : x^2 = n)
    (ht : (t:ℝ) ≤ n+0.01003*x) : 0.68951 ≤ B ((1+0.36/x)/2) (2*n+1) (tail t) := by
  let q := (1+0.36/x)/2
  have xp : 0 < x := by linarith
  have qp : 0 < q := by unfold q; positivity
  have qt : q < 1 := by unfold q; field_simp; linarith
  have e : B q (2*n+1) (tail (n+1)) - B q (2*n+1) (tail t) ≤ 0.01003*x*(0.51/x) := by
    rw [Bsum,Bsum,← sum_sub_distrib]
    let S := Ico (n+1) t
    apply le_trans (b := ∑ j ∈ range (2*n+1+1), if j ∈ S then 0.51/x else 0)
    · apply sum_le_sum; intro j _
      have p0 : 0 ≤ 1-q := by linarith
      have y : 0 ≤ ((2*n+1).choose j:ℝ)*q^j*(1-q)^(2*n+1-j) := by positivity
      simp only [S,mem_Ico,tail]; split_ifs <;> simp only [mul_zero,mul_one,sub_zero,sub_self] <;>
        first | omega | exact le_rfl | positivity | linarith | exact atom n j x hx xs (by omega) ((Nat.cast_le.mpr (by omega : j ≤ t)).trans ht)
    · rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : ((range (2*n+1+1)).filter (· ∈ S)).card ≤ S.card := card_le_card (fun _ h => (mem_filter.mp h).2)
      apply (Nat.cast_le.mpr h).trans; unfold S; rw [Nat.card_Ico]
      by_cases e : n+1 ≤ t
      · rw [Nat.cast_sub e]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le (by omega : t ≤ n+1)]; simp; positivity
  rw [show 0.01003*x*(0.51/x) = (0.01003*0.51:ℝ) by field_simp] at e
  unfold q at e; linarith [biased n x hx xs]

def ramp (r w k : ℕ) : ℝ := (min w (k-r) : ℕ) / (w:ℝ)
def smooth (a : ℝ) := a^2*(3-2*a)
def score (s u a : ℝ) := (1-u)*s*6*a*(1-a)-2*u*smooth a

lemma ramp_spec (r w k : ℕ) (hw : 0 < w) :
    0 ≤ ramp r w k ∧ ramp r w k ≤ 1 ∧
    (ramp r w (k+1) = ramp r w k + 1/w ∨
      ramp r w (k+1) = ramp r w k ∧ (ramp r w k = 0 ∨ ramp r w k = 1)) := by
  have wp : 0 < (w:ℝ) := by positivity
  unfold ramp
  refine ⟨by positivity, (div_le_one wp).mpr (by exact_mod_cast min_le_left _ _), ?_⟩
  rcases lt_or_ge k r with h | h
  · simp [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ r),Nat.sub_eq_zero_of_le h.le]
  rcases lt_or_ge (k-r) w with l | l
  · left; rw [min_eq_right l.le,min_eq_right (by omega : k+1-r ≤ w),
      show k+1-r=k-r+1 by omega,Nat.cast_add,Nat.cast_one,add_div]
  · simp [min_eq_left l,min_eq_left (by omega : w ≤ k+1-r),div_self wp.ne']

lemma smooth_spec {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    a^2 ≤ smooth a ∧ smooth a ≤ 1 ∧ smooth a ≤ 3*a := by
  unfold smooth
  have t := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hb)
  refine ⟨by linarith,?_,?_⟩
  · linarith [mul_nonneg (sq_nonneg (1-a)) (show 0 ≤ 1+2*a by linarith)]
  · nlinarith [show 0 ≤ a^3 by positivity]

lemma score_sq {a s u : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hu : 0 ≤ u)
    (hus : u ≤ s) (hs : s ≤ 1) : (score s u a)^2 ≤ 36*s^2*smooth a := by
  obtain ⟨l,_,h⟩ := smooth_spec ha hb
  have sp := hu.trans hus
  have p : 0 ≤ (1-u)*s*6*a*(1-a) := by
    have : 0 ≤ 1-u := by linarith
    have : 0 ≤ 1-a := by linarith
    positivity
  have q : (1-u)*s*6*a*(1-a) ≤ 6*s*a := by
    calc
      _ ≤ 1*s*6*a*1 := by gcongr <;> linarith
      _ = _ := by ring
  have v : 0 ≤ smooth a := (sq_nonneg _).trans l
  have y : 2*u*smooth a ≤ 2*s*(3*a) := by gcongr
  have z : |score s u a| ≤ 6*s*a := by
    unfold score; rw [abs_le]; constructor <;> nlinarith
  calc
    _ ≤ (6*s*a)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) z 2
    _ = 36*s^2*a^2 := by ring
    _ ≤ _ := by gcongr

lemma score_err {a b s u : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hu : 0 ≤ u)
    (hus : u ≤ s) (hs : s ≤ 1) (step : b = a+s ∨ b = a ∧ (a = 0 ∨ a = 1)) :
    let d := (1-u)*smooth b-(1+u)*smooth a
    |d-score s u a| ≤ 20*s^2 ∧ |d-score s u b| ≤ 20*s^2 := by
  intro d
  rcases step with e | ⟨rfl,h|h⟩
  · subst b
    have sp := hu.trans hus
    have up : 0 ≤ 1-u := by linarith
    have z : ∀ v : ℝ, -20 ≤ v → v ≤ 20 → |s^2*v| ≤ 20*s^2 := by
      intro v l h; rw [abs_mul,abs_of_nonneg (sq_nonneg s),mul_comm]; gcongr; exact abs_le.mpr ⟨l,h⟩
    constructor
    · rw [show d-score s u a = s^2*((1-u)*(3-6*a-2*s)) by unfold d score smooth; ring]
      apply z <;> nlinarith
    · have h : 0 ≤ smooth (a+s)-smooth a := by
        unfold smooth; nlinarith [mul_nonneg sp (mul_nonneg ha (show 0 ≤ 1-a-s by linarith)),
          mul_nonneg (sq_nonneg s) (show 0 ≤ 3-2*s by linarith)]
      rw [show d-score s u (a+s) = s^2*((1-u)*(-3+6*a+4*s))+2*u*(smooth (a+s)-smooth a) by unfold d score smooth; ring]
      have m : -3 ≤ (1-u)*(-3+6*a+4*s) := by nlinarith
      have n : (1-u)*(-3+6*a+4*s) ≤ 3 := by nlinarith
      have t : smooth (a+s)-smooth a ≤ 6*s := by
        unfold smooth; nlinarith [mul_nonneg sp (sq_nonneg (a-1/2)),mul_nonneg ha (sq_nonneg s),show 0 ≤ s^3 by positivity]
      rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left m (sq_nonneg s),
        mul_le_mul_of_nonneg_left n (sq_nonneg s),mul_le_mul hus t h sp]
  all_goals subst b; unfold d score smooth; constructor <;> ring_nf <;> simp <;> positivity

variable {V : Type} [LinearOrder V] [Fintype V]
def pairs (V : Type) [LinearOrder V] [Fintype V] := ((univ : Finset (V × V)).filter fun e => e.1 < e.2)

lemma triangle (a : V → ℝ) :
    0 ≤ ∑ i, (a i)^2 + 2 * ∑ e ∈ pairs V, a e.1*a e.2 := by
  let b (e : V × V) := a e.1*a e.2
  have flip : ∑ e ∈ pairs V, b e = ∑ e ∈ univ.filter (fun e : V × V => e.2 < e.1), b e := by
    apply sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) <;> simp [pairs,b,mul_comm]
  have diag : ∑ i, (a i)^2 = ∑ e ∈ univ.filter (fun e : V × V => e.1 = e.2), b e := by
    apply sum_bij' (fun i _ => (i,i)) (fun e _ => e.1) <;> simp [b,sq]
  have full : ∑ e, b e = (∑ i, a i)^2 := by
    rw [Fintype.sum_prod_type,sq,sum_mul]; simp [b,mul_sum]
  change 0 ≤ ∑ i, (a i)^2 + 2 * ∑ e ∈ pairs V, b e
  rw [diag,two_mul]
  nth_rw 2 [flip]
  unfold pairs
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply le_of_le_of_eq (sq_nonneg (∑ i, a i))
  rw [← full]; apply sum_congr rfl; intro e _
  rcases lt_trichotomy e.1 e.2 with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h]
  · simp [h,h.ne',not_lt.mpr h.le]

lemma quadratic (f h : V → ℝ) (C : ℝ) (hf : ∀ i, 0 ≤ f i) (hc : 0 ≤ C)
    (hh : ∀ i, h i ^ 2 ≤ C*f i) :
    0 ≤ (∑ i, C * ∏ j ∈ univ.erase i, f j) +
      2 * ∑ e ∈ pairs V, h e.1*h e.2*∏ j ∈ (univ.erase e.1).erase e.2, f j := by
  let a i := h i / f i
  have eq (i : V) : a i * f i = h i := by
    by_cases hi : f i = 0
    · have : h i = 0 := by nlinarith [hh i]
      simp [hi,this]
    exact div_mul_cancel₀ _ hi
  have ha (i : V) : a i ^ 2 * f i ≤ C := by
    rcases (hf i).eq_or_lt with hi | hi
    · simpa [← hi] using hc
    apply (mul_le_mul_iff_left₀ hi).mp
    rw [mul_assoc,← sq,← mul_pow,eq]; exact hh i
  have t := mul_nonneg (triangle a) (prod_nonneg (s := univ) (fun i _ => hf i))
  rw [add_mul,mul_assoc 2,sum_mul,sum_mul] at t
  apply t.trans; apply add_le_add
  · apply sum_le_sum; intro i _
    rw [← mul_prod_erase _ f (mem_univ i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha i) (prod_nonneg fun j _ => hf j)
  · apply le_of_eq; congr 1; apply sum_congr rfl; intro e he
    have ne := (mem_filter.mp he).2.ne'
    rw [← mul_prod_erase _ f (mem_univ e.1),← mul_prod_erase _ f (mem_erase.mpr ⟨ne,mem_univ e.2⟩ : e.2 ∈ univ.erase e.1)]
    conv_rhs => rw [← eq e.1,← eq e.2]
    ring

abbrev State (V : Type) := V × V → Bool
def A (u : ℝ) (b : Bool) := if b then 1+u else 1-u
def D (u : ℝ) (b : Bool) := if b then 1-u else -(1+u)
def P (u t : ℝ) (a b : Bool) := A u a*A u b + t*(D u a*D u b)
def edgeW (u t : ℝ) (g : State V) (e : V × V) := P u t (g e) (g e.swap)
def W (u t : ℝ) (g : State V) := ∏ e ∈ pairs V, edgeW u t g e
def total (u t : ℝ) (F : State V → ℝ) := ∑ g, W u t g * F g

lemma ppos {u t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (a b : Bool) : 0 ≤ P u t a b := by
  have h := mul_nonneg (sub_nonneg.mpr ht') (mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 1+u by linarith))
  cases a <;> cases b <;> simp [P,A,D] <;>
    nlinarith [mul_nonneg ht (sq_nonneg (1+u)),mul_nonneg ht (sq_nonneg (1-u))]

lemma wpos {u t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (g : State V) : 0 ≤ W u t g := prod_nonneg fun _ _ => ppos hu hu' ht ht' _ _

lemma associated {u t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (F G : State V → ℝ) (fp : ∀ g, 0 ≤ F g) (gp : ∀ g, 0 ≤ G g)
    (fm : Monotone F) (gm : Monotone G) :
    total u t F * total u t G ≤ (∑ g : State V, W u t g) * total u t (fun g => F g * G g) := by
  have det : P u t false true * P u t true false ≤ P u t false false * P u t true true := by
    have h := mul_nonneg ht (sq_nonneg (2+2*u^2))
    simp [P,A,D]; linarith only [h]
  have l (a b c d : Bool) : P u t a b * P u t c d ≤ P u t (a ⊓ c) (b ⊓ d) * P u t (a ⊔ c) (b ⊔ d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> first | exact le_rfl | exact le_of_eq (mul_comm _ _) | exact det | exact (mul_comm _ _).le.trans det
  have h (x y : State V) : W u t x * W u t y ≤ W u t (x ⊓ y) * W u t (x ⊔ y) := by
    unfold W; rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => mul_nonneg (ppos hu hu' ht ht' _ _) (ppos hu hu' ht ht' _ _)) (fun _ _ => l _ _ _ _)
  exact fkg (μ := W u t) (f := F) (g := G) (wpos hu hu' ht ht') fp gp fm gm h

lemma splitBit {I : Type} [Fintype I] [DecidableEq I] (i : I) (F : (I → Bool) → ℝ) :
    ∑ g, (F (Function.update g i false) + F (Function.update g i true)) = 2 * ∑ g, F g := by
  let flip (g : I → Bool) := Function.update g i (!g i)
  have h : Function.Involutive flip := by intro g; simp [flip]
  rw [two_mul]; conv_rhs => rhs; rw [← Equiv.sum_comp h.toPerm F]
  rw [← sum_add_distrib]; apply sum_congr rfl; intro g _
  change _ = F g + F (flip g)
  unfold flip
  have k := Function.update_eq_self i g
  cases e : g i <;> rw [e] at k <;> simp [k,add_comm]

def put (g : State V) (e : V × V) (a b : Bool) := Function.update (Function.update g e a) e.swap b
lemma splitEdge (e : V × V) (F : State V → ℝ) :
    ∑ g, ∑ a, ∑ b, F (put g e a b) = 4 * ∑ g, F g := by
  let H (g : State V) := ∑ b, F (Function.update g e.swap b)
  have s (i : V × V) (G : State V → ℝ) : ∑ g, ∑ b, G (Function.update g i b) = 2 * ∑ g, G g := by
    simpa only [Fintype.sum_bool,add_comm] using splitBit i G
  change ∑ g, ∑ a, H (Function.update g e a) = _
  rw [s]; unfold H; rw [s]; ring

def rest (u t : ℝ) (g : State V) (e : V × V) := ∏ z ∈ (pairs V).erase e, edgeW u t g z
lemma rest_put (u t : ℝ) (g : State V) {e : V × V} (he : e ∈ pairs V) (a b : Bool) :
    rest u t (put g e a b) e = rest u t g e := by
  apply prod_congr rfl; intro z hz
  obtain ⟨ne,hz'⟩ := mem_erase.mp hz
  have l := (mem_filter.mp he).2
  have k := (mem_filter.mp hz').2
  have n : z ≠ e.swap := by intro h; rw [h] at k; exact l.asymm k
  have m : z.swap ≠ e := by intro h; exact n (by rw [← h, Prod.swap_swap])
  have p : z.swap ≠ e.swap := by simpa using ne
  simp [edgeW,put,Function.update_of_ne,ne,n,m,p]

def changeW (u t : ℝ) (F : State V → ℝ) (e : V × V) :=
  ∑ g, D u (g e)*D u (g e.swap)*rest u t g e*F g

lemma derivative (u t : ℝ) (F : State V → ℝ) :
    HasDerivAt (fun r => total u r F) (∑ e ∈ pairs V, changeW u t F e) t := by
  unfold total W changeW rest; rw [sum_comm]
  apply HasDerivAt.fun_sum; intro g _
  rw [← sum_mul]
  apply HasDerivAt.mul_const
  have k (e : V × V) (_ : e ∈ pairs V) : HasDerivAt (fun r => edgeW u r g e) (D u (g e)*D u (g e.swap)) t := by
    unfold edgeW P
    simpa using (((hasDerivAt_id' t).mul_const (D u (g e)*D u (g e.swap))).const_add (A u (g e)*A u (g e.swap)))
  simpa only [smul_eq_mul,mul_comm] using HasDerivAt.fun_finsetProd k

def row (g : State V) (i : V) (S : Finset V) := ∑ j ∈ S, (g (i,j)).toNat
def deg (g : State V) (i : V) := row g i (univ.erase i)
def block (f : ℕ → ℝ) (S : Finset V) (g : State V) := ∏ i ∈ S, f (deg g i)
def del (e : V × V) := ((univ : Finset V).erase e.1).erase e.2
def cross (f h : ℕ → ℝ) (e : V × V) (g : State V) := h (deg g e.1)*h (deg g e.2)*block f (del e) g

lemma row_put (g : State V) (e : V × V) (a b : Bool) (i : V) (S : Finset V)
    (h : i ≠ e.1 ∨ e.2 ∉ S) (k : i ≠ e.2 ∨ e.1 ∉ S) :
    row (put g e a b) i S = row g i S := by
  apply sum_congr rfl; intro j hj
  have n : (i,j) ≠ e := by rintro rfl; simp [hj] at h
  have m : (i,j) ≠ e.swap := by
    intro he; have y := congrArg Prod.fst he; have z := congrArg Prod.snd he
    exact k.elim (fun no => no y) (fun no => no (show e.1 ∈ S from (show j=e.1 from z) ▸ hj))
  simp [put,Function.update_of_ne m,Function.update_of_ne n]

lemma ends (g : State V) {e : V × V} (ne : e.1 ≠ e.2) (a b : Bool) :
    put g e a b e = a ∧ put g e a b e.swap = b := by
  have n : e ≠ e.swap := fun h => ne (congrArg Prod.fst h)
  simp [put,Function.update_of_ne n]

lemma row_ins (g : State V) (i j : V) (S : Finset V) (hj : j ∈ S) :
    row g i S = row g i (S.erase j) + (g (i,j)).toNat := by
  unfold row; rw [sum_erase_add _ _ hj]

lemma deg_put (g : State V) {e : V × V} (ne : e.1 ≠ e.2) (a b : Bool) :
    deg (put g e a b) e.1 = row g e.1 (del e) + a.toNat ∧
    deg (put g e a b) e.2 = row g e.2 (del e.swap) + b.toNat := by
  obtain ⟨x,y⟩ := ends g ne a b
  unfold deg del; constructor
  · rw [row_ins _ _ e.2 _ (by simp [ne.symm]),row_put _ _ _ _ _ _ (.inr (notMem_erase _ _)) (.inl ne)]
    rw [show (e.1,e.2) = e by rfl,x]
  · rw [row_ins _ _ e.1 _ (by simp [ne]),row_put _ _ _ _ _ _ (.inl ne.symm) (.inr (notMem_erase _ _))]
    rw [show (e.2,e.1) = e.swap by rfl,y]; rfl

lemma block_put (f : ℕ → ℝ) (g : State V) (e : V × V) (a b : Bool) :
    block f (del e) (put g e a b) = block f (del e) g := by
  apply prod_congr rfl; intro i hi
  simp only [del,mem_erase] at hi
  unfold deg; rw [row_put _ _ _ _ _ _ (.inl hi.2.1) (.inl hi.1)]

lemma block_eq (f : ℕ → ℝ) (g : State V) {e : V × V} (ne : e.1 ≠ e.2) :
    block f univ g = cross f f e g := by
  unfold block cross del block
  rw [← mul_prod_erase _ _ (mem_univ e.1),← mul_prod_erase _ _ (show e.2 ∈ univ.erase e.1 by simp [ne.symm]),mul_assoc]

lemma resample (u t : ℝ) (F : State V → ℝ) {e : V × V} (he : e ∈ pairs V) :
    4*total u t F = ∑ g, rest u t g e * ∑ a, ∑ b, P u t a b * F (put g e a b) := by
  unfold total; rw [← splitEdge e]; apply sum_congr rfl; intro g _
  rw [mul_sum]; apply sum_congr rfl; intro a _; rw [mul_sum]; apply sum_congr rfl; intro b _
  obtain ⟨x,y⟩ := ends g (mem_filter.mp he).2.ne a b
  have w (z : State V) : W u t z = edgeW u t z e * rest u t z e := (mul_prod_erase _ _ he).symm
  rw [w,rest_put _ _ _ he,edgeW,x,y]; ring

def diff (u : ℝ) (f : ℕ → ℝ) (k : ℕ) := (1-u)*f (k+1)-(1+u)*f k
lemma diff_eq (u t : ℝ) (f : ℕ → ℝ) {e : V × V} (he : e ∈ pairs V) :
    4*changeW u t (block f univ) e = ∑ g, rest u t g e *
      (diff u f (row g e.1 (del e))*diff u f (row g e.2 (del e.swap))*block f (del e) g) := by
  have ne := (mem_filter.mp he).2.ne
  unfold changeW; rw [← splitEdge e]; apply sum_congr rfl; intro g _
  have z (a b : Bool) := ends g ne a b
  have y (a b : Bool) := deg_put g ne a b
  simp only [Fintype.sum_bool,fun a b => (z a b).1,fun a b => (z a b).2,rest_put _ _ _ he,
    block_eq f _ ne,cross,block_put,fun a b => (y a b).1,fun a b => (y a b).2,D,diff,Bool.toNat_true,Bool.toNat_false,add_zero,if_true,Bool.false_eq_true,if_false]
  ring

lemma product_error {s x y a b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : a^2 ≤ 36*s^2) (hb : b^2 ≤ 36*s^2) (hx : |x-a| ≤ 20*s^2) (hy : |y-b| ≤ 20*s^2) :
    a*b - 640*s^3 ≤ x*y := by
  have aa : |a| ≤ 6*s := by nlinarith [sq_abs a]
  have bb : |b| ≤ 6*s := by nlinarith [sq_abs b]
  have xx : |x| ≤ 26*s := by nlinarith [abs_sub_abs_le_abs_sub x a]
  have r := mul_le_mul hx bb (abs_nonneg _) (by positivity)
  have l := mul_le_mul xx hy (abs_nonneg _) (by positivity)
  rw [← abs_mul] at r l
  linarith [(abs_le.mp r).1,(abs_le.mp l).1]

lemma edge_lower {u t s : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (f h : ℕ → ℝ) (fp : ∀ k, 0 ≤ f k) (hp : ∀ k, h k ^ 2 ≤ 36*s^2)
    (err : ∀ k (a : Bool), |diff u f k - h (k+a.toNat)| ≤ 20*s^2)
    {e : V × V} (he : e ∈ pairs V) :
    total u t (cross f h e) - 640*s^3*total u t (block f (del e)) ≤
      (4*(1+t*u^2))*changeW u t (block f univ) e := by
  let H (g : State V) := cross f h e g - 640*s^3*block f (del e) g
  have eq : total u t H = total u t (cross f h e) - 640*s^3*total u t (block f (del e)) := by
    simp only [H,total,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm]
  rw [← eq]; apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<4)).mp
  rw [resample _ _ _ he,mul_left_comm 4 (4*(1+t*u^2)),diff_eq _ _ _ he,mul_sum]
  apply sum_le_sum; intro g _
  rw [mul_left_comm (4*(1+t*u^2)) (rest _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => ppos hu hu' ht ht' _ _)
  have pm : 4*(1+t*u^2) = ∑ a, ∑ b, P u t a b := by simp [Fintype.sum_bool,P,A,D]; ring
  rw [pm,sum_mul]; apply sum_le_sum; intro a _; rw [sum_mul]; apply sum_le_sum; intro b _
  apply mul_le_mul_of_nonneg_left _ (ppos hu hu' ht ht' _ _)
  obtain ⟨l,r⟩ := deg_put g (mem_filter.mp he).2.ne a b
  unfold H cross; rw [l,r,block_put,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => fp _)
  exact product_error hs hs' (hp _) (hp _) (err _ a) (err _ b)

def mass (V : Type) [LinearOrder V] [Fintype V] (u t : ℝ) := ∑ g : State V, W u t g

lemma mass_pos {u t : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < mass V u t := by
  apply sum_pos' (fun g _ => wpos hu hu'.le ht ht' g)
  refine ⟨fun _ => true,mem_univ _,prod_pos fun e _ => ?_⟩
  simp [edgeW,P,A,D]; have := sub_pos.mpr hu'; positivity

lemma inc_deg (i : V) : Monotone (fun g : State V => deg g i) := by
  intro g k h; apply sum_le_sum; intro j _
  have a : g (i,j) ≤ k (i,j) := h _
  cases e : g (i,j) <;> cases d : k (i,j) <;> simp [e,d] at a ⊢
  exact (by decide : ¬ true ≤ false) a

lemma add_vertex {u t c : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {f : ℕ → ℝ} (fp : ∀ k, 0 ≤ f k) (fm : Monotone f)
    (low : ∀ i : V, mass V u t * c ≤ total u t (fun g => f (deg g i)))
    (S : Finset V) (i : V) (hi : i ∈ S) :
    c*total u t (block f (S.erase i)) ≤ total u t (block f S) := by
  let G := block f (S.erase i)
  have gp : ∀ g, 0 ≤ G g := fun g => prod_nonneg fun _ _ => fp _
  have gm : Monotone G := fun _ _ le => prod_le_prod (fun _ _ => fp _) (fun j _ => fm (inc_deg j le))
  have pos : 0 ≤ total u t G := sum_nonneg fun g _ => mul_nonneg (wpos hu hu'.le ht ht' _) (gp g)
  apply (mul_le_mul_iff_right₀ (mass_pos (V := V) hu hu' ht ht')).mp
  rw [← mul_assoc]; apply (mul_le_mul_of_nonneg_right (low i) pos).trans
  have e : block f S = fun g => f (deg g i)*G g := by funext g; exact (mul_prod_erase _ _ hi).symm
  rw [e]; exact associated hu hu'.le ht ht' _ G (fun _ => fp _) gp (fm.comp (inc_deg i)) gm

lemma start_lower {u c : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hc : 0 ≤ c)
    {f : ℕ → ℝ} (fp : ∀ k, 0 ≤ f k) (fm : Monotone f)
    (low : ∀ i : V, mass V u 0 * c ≤ total u 0 (fun g => f (deg g i))) (S : Finset V) :
    mass V u 0 * c^S.card ≤ total u 0 (block f S) := by
  induction S using Finset.induction_on with
  | empty => simp [total,mass,block]
  | @insert i S hi ih =>
    have e := add_vertex hu hu' le_rfl zero_le_one fp fm low (insert i S) i (mem_insert_self _ _)
    rw [erase_insert hi] at e
    rw [card_insert_of_notMem hi,pow_succ',mul_left_comm]; exact (mul_le_mul_of_nonneg_left ih hc).trans e

def loss (V : Type) [LinearOrder V] [Fintype V] (s : ℝ) :=
  (Fintype.card V : ℝ)*144*s^2 + (pairs V).card*10240*s^3

lemma derivative_bound {u t s : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (f h : ℕ → ℝ) (fp : ∀ k, 0 ≤ f k) (fm : Monotone f)
    (fu : ∀ k, f k ≤ 1) (hp : ∀ k, h k ^ 2 ≤ 36*s^2*f k)
    (err : ∀ k (a : Bool), |diff u f k - h (k+a.toNat)| ≤ 20*s^2)
    (low : ∀ i : V, mass V u t * (1/4) ≤ total u t (fun g => f (deg g i))) :
    0 ≤ (∑ e ∈ pairs V, changeW u t (block f univ) e) + loss V s * total u t (block f (univ : Finset V)) := by
  let Z (S : Finset V) := total u t (block f S)
  have zp : 0 ≤ Z univ := sum_nonneg fun g _ => mul_nonneg (wpos hu hu'.le ht ht' g) (prod_nonneg fun _ _ => fp _)
  have one (i : V) : Z (univ.erase i) ≤ 4*Z univ := by
    have a := add_vertex hu hu' ht ht' fp fm low univ i (mem_univ _)
    unfold Z; linarith
  have two (e : V × V) (he : e ∈ pairs V) : Z (del e) ≤ 16*Z univ := by
    have a := add_vertex hu hu' ht ht' fp fm low (univ.erase e.1) e.2 (mem_erase.mpr ⟨(mem_filter.mp he).2.ne',mem_univ _⟩)
    change (1/4)*Z (del e) ≤ Z (univ.erase e.1) at a; linarith [one e.1]
  have q : 0 ≤ (∑ i : V, 36*s^2*Z (univ.erase i)) + 2*∑ e ∈ pairs V, total u t (cross f h e) := by
    unfold Z total; simp only [mul_sum]
    rw [sum_comm,sum_comm (s := pairs V),← sum_add_distrib]
    apply sum_nonneg; intro g _
    have a := quadratic (fun i => f (deg g i)) (fun i => h (deg g i)) (36*s^2) (fun _ => fp _) (by positivity) (fun _ => hp _)
    have b := mul_nonneg (wpos hu hu'.le ht ht' g) a
    simpa only [mul_add,mul_sum,mul_left_comm,block,cross,del] using b
  have r : (∑ i : V, 36*s^2*Z (univ.erase i)) ≤ (Fintype.card V:ℝ)*144*s^2*Z univ := by
    apply le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (one i) (by positivity : 0 ≤ 36*s^2))
    rw [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring)
  have b (k : ℕ) : h k ^ 2 ≤ 36*s^2 := (hp k).trans (mul_le_of_le_one_right (by positivity) (fu k))
  have k (e : V × V) (he : e ∈ pairs V) : total u t (cross f h e) ≤
      (4*(1+t*u^2))*changeW u t (block f univ) e + 10240*s^3*Z univ := by
    have a := edge_lower hu hu'.le ht ht' hs hs' f h fp b err he
    have c := mul_le_mul_of_nonneg_left (two e he) (by positivity : 0 ≤ 640*s^3)
    unfold Z at *; linarith only [a,c]
  have d := sum_le_sum k
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at d
  have y : 0 ≤ loss V s * Z univ := by unfold loss; positivity
  apply (mul_le_mul_iff_right₀ (show 0 < 4*(1+t*u^2) by positivity)).mp
  change _ ≤ _ * (_ + loss V s * Z univ)
  have l := mul_nonneg (show 0 ≤ t*u^2 by positivity) y
  unfold loss at *
  have a : 0 ≤ (Fintype.card V:ℝ)*144*s^2*Z univ := by positivity
  have c : 0 ≤ ((pairs V).card:ℝ)*10240*s^3*Z univ := by positivity
  linarith only [q,r,d,l,a,c]

lemma interpolate {u s : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (f h : ℕ → ℝ) (fp : ∀ k, 0 ≤ f k) (fm : Monotone f) (fu : ∀ k, f k ≤ 1)
    (hp : ∀ k, h k ^ 2 ≤ 36*s^2*f k) (err : ∀ k (a : Bool), |diff u f k - h (k+a.toNat)| ≤ 20*s^2)
    (low : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i : V, mass V u t * (1/4) ≤ total u t (fun g => f (deg g i))) :
    total u 0 (block f (univ : Finset V)) ≤ Real.exp (loss V s) * total u 1 (block f (univ : Finset V)) := by
  let F := block f (univ : Finset V)
  have a (t : ℝ) := (((hasDerivAt_id' t).mul_const (loss V s)).exp).mul (derivative u t F)
  have e := compare (a := 0) (b := 1) zero_le_one a (fun x => hasDerivAt_const x (0:ℝ)) (by
    intro t ht ht'
    have b := derivative_bound hu hu' ht ht' hs hs' f h fp fm fu hp err (V := V) (low t ht ht')
    have c := mul_nonneg (Real.exp_pos (t*loss V s)).le b
    unfold F; linarith only [c])
  simpa [F] using e

lemma marginal {u t q : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (mode : q = 1/2 ∨ t = 0 ∧ q = (1+u)/2)
    (i : V) (S : Finset V) (hi : i ∉ S) (f : ℕ → ℝ) (fm : Monotone f) :
    mass V u t * B q S.card f ≤ total u t (fun g => f (row g i S)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [row,B,total,mass,sum_mul]
  | @insert j S hj ih =>
    obtain ⟨ne,ni⟩ := not_or.mp (mt mem_insert.mpr hi)
    let H (g : State V) := f (row g i (insert j S)) - ((1-q)*f (row g i S)+q*f (row g i S+1))
    have a (x y : ℝ) (xy : x ≤ y) : 0 ≤ (2*(1+u)-2*t*u*(1-u)-q*4*(1+t*u^2))*(y-x) := by
      apply mul_nonneg _ (sub_nonneg.mpr xy)
      rcases mode with e|⟨e,h⟩
      · rw [e]; nlinarith
      · rw [e,h]; exact le_of_eq (by ring)
    have b (g : State V) (e : V × V) (he : e ∈ pairs V) (or : e = (i,j) ∨ e = (j,i)) :
        0 ≤ ∑ x, ∑ y, P u t x y * H (put g e x y) := by
      have v := a _ _ (fm (Nat.le_succ (row g i S)))
      have r (x y : Bool) : row (put g e x y) i S = row g i S := by
        apply row_put <;> rcases or with rfl|rfl <;> simp [hj,ne]
      have l (x y : Bool) : H (put g e x y) = f (row g i S + (put g e x y (i,j)).toNat) -
          ((1-q)*f (row g i S)+q*f (row g i S+1)) := by
        unfold H; rw [row_ins _ _ j _ (mem_insert_self _ _),erase_insert hj,r]
      have z (x y : Bool) := ends g (mem_filter.mp he).2.ne x y
      rcases or with rfl|rfl
      · simp only [Fintype.sum_bool,l,fun x y => (z x y).1,Bool.toNat_true,Bool.toNat_false,add_zero];
        simp [P,A,D]; linarith only [v]
      · have d (x y : Bool) : put g (j,i) x y (i,j) = y := (z x y).2
        simp only [Fintype.sum_bool,l,d,Bool.toNat_true,Bool.toNat_false,add_zero]
        simp [P,A,D]; linarith only [v]
    obtain ⟨e,he,o⟩ : ∃ e ∈ pairs V, e = (i,j) ∨ e = (j,i) := by
      rcases lt_or_gt_of_ne (show i ≠ j from ne) with h|h
      · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,.inl rfl⟩
      · exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,h⟩,.inr rfl⟩
    have p : 0 ≤ total u t H := by
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<4)
      rw [resample _ _ _ he]; exact sum_nonneg fun g _ => mul_nonneg
        (prod_nonneg fun _ _ => ppos hu hu'.le ht ht' _ _) (b g e he o)
    have k := mul_le_mul_of_nonneg_left (ih ni f fm) (sub_nonneg.mpr hq')
    have l := mul_le_mul_of_nonneg_left (ih ni (fun n => f (n+1)) (fun _ _ h => fm (Nat.succ_le_succ h))) hq
    rw [card_insert_of_notMem hj,B]
    have z : total u t H = total u t (fun g => f (row g i (insert j S))) -
        ((1-q)*total u t (fun g => f (row g i S))+q*total u t (fun g => f (row g i S+1))) := by
      simp only [H,total,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_sum,mul_left_comm]
    rw [z] at p; linarith only [p,k,l]

lemma fair_raised (n t : ℕ) (x : ℝ) (hx : 10^6 ≤ x) (xs : x^2 = n)
    (ht : (t:ℝ) ≤ n+0.01003*x) : 1/4 ≤ B (1/2) (2*n+1) (tail t) := by
  have xp : 0 < x := by linarith
  have hn : 32 ≤ n := by exact_mod_cast (by nlinarith : (32:ℝ) ≤ n)
  have pp : p n ≤ 1/x := by
    apply (le_div_iff₀ xp).mpr; apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,xs]; nlinarith only [(central n hn).2,sq_nonneg (p n)]
  have z (j : ℕ) (hj : j ≤ 2*n+1) : ((2*n+1).choose j:ℝ)*(1/2:ℝ)^j*(1-1/2:ℝ)^(2*n+1-j) ≤ 1/x := by
    have a := Nat.choose_le_middle j (2*n+1)
    rw [show (2*n+1)/2=n by omega] at a
    have b := Nat.choose_symm (show n ≤ 2*n+1 by omega)
    rw [show 2*n+1-n=n+1 by omega,Nat.choose_succ_succ'] at b
    have cn : ((2*n+1).choose j:ℝ) ≤ 2*Nat.centralBinom n := by
      exact_mod_cast (by unfold Nat.centralBinom; have := Nat.choose_le_centralBinom (n+1) n; unfold Nat.centralBinom at this; omega : (2*n+1).choose j ≤ 2*Nat.centralBinom n)
    apply le_trans _ pp
    rw [show (1-1/2:ℝ)=1/2 by norm_num,mul_assoc,← pow_add,Nat.add_sub_of_le hj,pow_succ,div_pow,one_pow]
    unfold p; field_simp; linarith
  have e : B (1/2) (2*n+1) (tail (n+1)) - B (1/2) (2*n+1) (tail t) ≤ 0.01003*x*(1/x) := by
    rw [Bsum,Bsum,← sum_sub_distrib]
    let S := Ico (n+1) t
    apply le_trans (b := ∑ j ∈ range (2*n+1+1), if j ∈ S then 1/x else 0)
    · apply sum_le_sum; intro j hj
      have y : 0 ≤ ((2*n+1).choose j:ℝ)*(1/2:ℝ)^j*(1-1/2:ℝ)^(2*n+1-j) := by positivity
      have l := z j (Nat.le_of_lt_succ (mem_range.mp hj))
      simp only [S,mem_Ico,tail]; split_ifs <;> simp only [mul_zero,mul_one,sub_zero,sub_self] <;>
        first | omega | exact le_rfl | positivity | exact l | linarith
    · rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : ((range (2*n+1+1)).filter (· ∈ S)).card ≤ S.card := card_le_card (fun _ h => (mem_filter.mp h).2)
      apply (Nat.cast_le.mpr h).trans; unfold S; rw [Nat.card_Ico]
      by_cases e : n+1 ≤ t
      · rw [Nat.cast_sub e]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le (by omega : t ≤ n+1)]; simp; positivity
  rw [majority,show 0.01003*x*(1/x) = (0.01003:ℝ) by field_simp] at e; linarith

lemma pairs_card : (pairs V).card = (Fintype.card V).choose 2 := by
  simpa [pairs] using (card_product_filter_lt (s := (univ : Finset V)))

lemma initial (u : ℝ) : mass V u 0 = (2:ℝ)^(Fintype.card V * Fintype.card V) := by
  let R (S : Finset (V × V)) (g : State V) := ∏ z ∈ S, edgeW u 0 g z
  have m (S : Finset (V × V)) (h : S ⊆ pairs V) : (∑ g, R S g) = (2:ℝ)^(Fintype.card V * Fintype.card V) := by
    induction S using Finset.induction_on with
    | empty => simp [R,State,Fintype.card_fun]
    | @insert e S he ih =>
      have l := h (mem_insert_self _ _)
      have k := (mem_filter.mp l).2
      have s := ih (fun _ hz => h (mem_insert_of_mem hz))
      have r (g : State V) (a b : Bool) : R S (put g e a b) = R S g := by
        apply prod_congr rfl; intro z hz
        have lt := (mem_filter.mp (h (mem_insert_of_mem hz))).2
        have ne : z ≠ e := by rintro rfl; contradiction
        have n : z ≠ e.swap := by intro p; rw [p] at lt; exact k.asymm lt
        have m : z.swap ≠ e := by intro p; exact n (by rw [← p,Prod.swap_swap])
        have p : z.swap ≠ e.swap := by simpa using ne
        simp [edgeW,put,Function.update_of_ne,ne,n,m,p]
      rw [← s]; apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
      rw [← splitEdge e,mul_sum]; apply sum_congr rfl; intro g _
      have a (x y : Bool) : R (insert e S) (put g e x y) = P u 0 x y * R S g := by
        obtain ⟨p,q⟩ := ends g k.ne x y
        rw [← r g x y]; unfold R; rw [prod_insert he,edgeW,p,q]
      simp [a,P,A]; ring
  exact m _ (Subset.refl _)

def graph (g : State V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ g (i,j) = true ∧ g (j,i) = true
  symm := ⟨fun i j h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

lemma consistent (u : ℝ) {g : State V} (nz : W u 1 g ≠ 0) (i j : V) : g (i,j) = g (j,i) := by
  have h (e : V × V) (he : e ∈ pairs V) : g e = g e.swap := by
    by_contra n
    apply nz; apply prod_eq_zero he
    unfold edgeW; cases a : g e <;> cases b : g e.swap <;> simp [a,b] at n <;> simp [P,A,D] <;> ring
  rcases lt_trichotomy i j with l|l|l
  · exact h (i,j) (mem_filter.mpr ⟨mem_univ _,l⟩)
  · rw [l]
  · exact (h (j,i) (mem_filter.mpr ⟨mem_univ _,l⟩)).symm

lemma graph_deg (u : ℝ) {g : State V} (nz : W u 1 g ≠ 0) (i : V) : (graph g).degree i = deg g i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter,card_filter]
  unfold deg row
  rw [← sum_erase_add _ _ (mem_univ i),if_neg ((graph g).loopless.irrefl i),add_zero]
  apply sum_congr rfl; intro j hj
  have ne := (mem_erase.mp hj).1.symm
  have h : (graph g).Adj i j ↔ g (i,j) = true := by simp [graph,ne,consistent u nz j i]
  simp only [h]; cases g (i,j) <;> simp

def good (V : Type) [LinearOrder V] [Fintype V] (r : ℝ) :=
  univ.filter (fun G : SimpleGraph V => ∀ i, r ≤ (G.degree i : ℝ))

lemma finish_upper (u r : ℝ) (f : ℕ → ℝ) (fp : ∀ k, 0 ≤ f k) (fu : ∀ k, f k ≤ 1)
    (cut : ∀ k : ℕ, f k ≠ 0 → r ≤ (k:ℝ)) :
    total u 1 (block f (univ : Finset V)) ≤
      ((good V r).card:ℝ) * 2^(Fintype.card V) * (2*(1+u^2))^((Fintype.card V).choose 2) := by
  let F (g : State V) := W u 1 g * block f univ g
  let S := univ.filter (fun g : State V => F g ≠ 0)
  have nz (g : State V) (hg : g ∈ S) : W u 1 g ≠ 0 ∧ block f univ g ≠ 0 := mul_ne_zero_iff.mp (mem_filter.mp hg).2
  have c : S.card ≤ (good V r ×ˢ (univ : Finset (V → Bool))).card := by
    apply card_le_card_of_injOn (fun g => (graph g,fun i => g (i,i)))
    · intro g hg; refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩,mem_univ _⟩
      rw [graph_deg u (nz g hg).1]; apply cut; intro h
      exact (nz g hg).2 (prod_eq_zero (mem_univ i) h)
    · intro g hg k hk e
      have a : graph g = graph k := congrArg Prod.fst e
      funext p; obtain ⟨i,j⟩ := p
      by_cases h : i = j
      · subst j; exact congrFun (congrArg Prod.snd e) i
      have b : (graph g).Adj i j ↔ (graph k).Adj i j := by rw [a]
      simp [graph,h,consistent u (nz g hg).1 j i,consistent u (nz k hk).1 j i] at b
      exact b
  simp only [card_product,card_univ,Fintype.card_fun,Fintype.card_bool] at c
  change ∑ g, F g ≤ _
  have eq : ∑ g, F g = ∑ g ∈ S, F g := by
    apply Eq.symm; apply sum_subset (subset_univ _); intro g _ h; by_contra n; exact h (mem_filter.mpr ⟨mem_univ _,n⟩)
  rw [eq]
  apply le_trans (b := ∑ _g ∈ S, (2*(1+u^2))^((Fintype.card V).choose 2))
  · apply sum_le_sum; intro g hg
    have w : W u 1 g = (2*(1+u^2))^((Fintype.card V).choose 2) := by
      rw [← pairs_card (V := V),← prod_const]; apply prod_congr rfl; intro e _
      have x : g e = g e.swap := consistent u (nz g hg).1 e.1 e.2
      rw [edgeW,x]; cases g e.swap <;> simp [P,A,D] <;> ring
    unfold F; rw [w]; apply mul_le_of_le_one_right (by positivity)
    exact prod_le_one (fun _ _ => fp _) (fun _ _ => fu _)
  · rw [sum_const,nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast c

lemma smooth_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (ab : a ≤ b) : smooth a ≤ smooth b := by
  have t : 0 ≤ 3*(a+b)-2*(a^2+a*b+b^2) := by
    nlinarith [sq_nonneg (a-b)]
  unfold smooth; linarith [mul_nonneg (sub_nonneg.mpr ab) t]

lemma raw (n r w : ℕ) (x R : ℝ) (hx : 10^6 ≤ x) (xs : x^2 = n) (hw : 0 < w)
    (hs : 0.36/x ≤ 1/(w:ℝ)) (hr : R ≤ r) (ht : ((r+w:ℕ):ℝ) ≤ n+0.01003*x)
    (hv : Fintype.card V = 2*(n+1)) :
    let u := 0.36/x
    let s := 1/(w:ℝ)
    let N := Fintype.card V
    (2:ℝ)^(N*N)*0.68951^N ≤ Real.exp (loss V s)*(((good V R).card:ℝ)*2^N*(2*(1+u^2))^(N.choose 2)) := by
  intro u s N
  have xp : 0 < x := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u < 1 := by unfold u; field_simp; linarith
  have sp : 0 ≤ s := by unfold s; positivity
  have sl : s ≤ 1 := (div_le_one (by positivity : (0:ℝ)<w)).mpr (by exact_mod_cast hw)
  let f (k : ℕ) := smooth (ramp r w k)
  let h (k : ℕ) := score s u (ramp r w k)
  have a (k : ℕ) := ramp_spec r w k hw
  have b (k : ℕ) := smooth_spec (a k).1 (a k).2.1
  have fp : ∀ k, 0 ≤ f k := fun k => (sq_nonneg _).trans (b k).1
  have fu : ∀ k, f k ≤ 1 := fun k => (b k).2.1
  have fm : Monotone f := by
    intro i j hij; apply smooth_mono (a i).1 (a j).2.1
    unfold ramp; gcongr
  have hp (k : ℕ) : h k ^ 2 ≤ 36*s^2*f k := score_sq (a k).1 (a k).2.1 hu hs sl
  have err (k : ℕ) (d : Bool) : |diff u f k - h (k+d.toNat)| ≤ 20*s^2 := by
    have z := score_err (a k).1 (a (k+1)).2.1 hu hs sl (a k).2.2
    cases d; exact z.1; exact z.2
  have cut (k : ℕ) (ne : f k ≠ 0) : R ≤ k := by
    apply hr.trans; apply Nat.cast_le.mpr; by_contra! l
    simp [f,smooth,ramp,Nat.sub_eq_zero_of_le l.le] at ne
  have low (t q c : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
      (mode : q = 1/2 ∨ t = 0 ∧ q = (1+u)/2) (hc : c ≤ B q (2*n+1) (tail (r+w)))
      (i : V) : mass V u t*c ≤ total u t (fun g => f (deg g i)) := by
    have z := marginal hu hu' ht0 ht1 hq hq1 mode i (univ.erase i) (notMem_erase _ _) f fm
    rw [card_erase_of_mem (mem_univ _),card_univ,hv,show 2*(n+1)-1=2*n+1 by omega] at z
    apply le_trans _ z; apply mul_le_mul_of_nonneg_left _ (mass_pos hu hu' ht0 ht1).le
    apply hc.trans; rw [Bsum,Bsum]; apply sum_le_sum; intro j _
    have : 0 ≤ 1-q := by linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold tail; split
    · have l : w ≤ j-r := by omega
      unfold f ramp; rw [min_eq_left l,div_self (by positivity : (w:ℝ) ≠ 0)]; norm_num [smooth]
    · exact fp j
  have start := start_lower hu hu' (by norm_num : (0:ℝ) ≤ 0.68951) fp fm
    (low 0 ((1+u)/2) _ le_rfl zero_le_one (by positivity) (by linarith) (.inr ⟨rfl,rfl⟩) (raised n (r+w) x hx xs ht)) univ
  rw [initial,card_univ] at start
  have mid := interpolate hu hu' sp sl f h fp fm fu hp err (V := V) (fun t t0 t1 =>
    low t (1/2) _ t0 t1 (by norm_num) (by norm_num) (.inl rfl) (fair_raised n (r+w) x hx xs ht))
  exact start.trans (mid.trans (mul_le_mul_of_nonneg_left (finish_upper u R f fp fu cut) (Real.exp_pos _).le))

lemma price (m : ℕ) (x s : ℝ) (hx : 10^30 ≤ x) (hm : (m:ℝ) = x^2+1)
    (hs : 0 ≤ s) (sl : s ≤ 200000/x) :
    loss (Fin (2*m)) s + (( (2*m).choose 2 : ℕ):ℝ)*(0.36/x)^2 ≤ 0.2594*m := by
  have xp : 0 < x := by linarith
  have xs : (10:ℝ)^60 ≤ x^2 := by nlinarith
  have ec : (((2*m).choose 2:ℕ):ℝ) ≤ 2*(m:ℝ)^2 := by
    have h : (2*m).choose 2 ≤ 2*m^2 := by
      rw [Nat.choose_two_right]; exact Nat.div_le_of_le_mul (by nlinarith [Nat.mul_le_mul_left (2*m) (Nat.sub_le (2*m) 1)])
    exact_mod_cast h
  unfold loss; rw [pairs_card,Fintype.card_fin]; push_cast
  calc
    _ ≤ 2*(m:ℝ)*144*(200000/x)^2 + 2*(m:ℝ)^2*10240*(200000/x)^3 + 2*(m:ℝ)^2*(0.36/x)^2 := by gcongr
    _ = (m:ℝ)*(288*(200000/x)^2+2*(x^2+1)*10240*(200000/x)^3+2*(x^2+1)*(0.36/x)^2) := by rw [hm]; ring
    _ ≤ _ := by
      rw [mul_comm 0.2594]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x),xs,xp,mul_le_mul_of_nonneg_right xs xp.le]

lemma numerical : Real.exp (-0.3718) ≤ 0.68951 := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have a := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.3718) 7
  norm_num [sum_range_succ,Nat.factorial] at a; linarith

lemma conclude (m : ℕ) (L u C : ℝ) (hc : 0 ≤ C)
    (p : L + (((2*m).choose 2:ℕ):ℝ)*u^2 ≤ 0.2594*m)
    (h : (2:ℝ)^(2*m*(2*m))*0.68951^(2*m) ≤ Real.exp L*(C*2^(2*m)*(2*(1+u^2))^((2*m).choose 2))) :
    Real.exp (-(1003/1000:ℝ)*m)*2^((2*m).choose 2) ≤ C := by
  let E := (2*m).choose 2
  have e : 2*m*(2*m) = 2*m + E + E := by
    unfold E; rw [Nat.choose_two_right]; have k : 2*m*(2*m-1)=2*(m*(2*m-1)) := by ring
    rw [k,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    cases m with
    | zero => norm_num
    | succ j => rw [show 2*(j+1)-1 = 2*j+1 by omega]; ring
  have u1 : (1+u^2)^E ≤ Real.exp ((E:ℝ)*u^2) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u^2)]) _
  have a : Real.exp (-(1003/1000:ℝ)*m) * Real.exp L * Real.exp ((E:ℝ)*u^2) ≤ 0.68951^(2*m) := by
    rw [← Real.exp_add,← Real.exp_add]; apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le numerical (2*m))
    rw [← Real.exp_nat_mul,Real.exp_le_exp]; push_cast; unfold E; linarith
  change Real.exp _ * 2^E ≤ C
  apply (mul_le_mul_iff_left₀ (show 0 < Real.exp L*2^(2*m)*(2:ℝ)^E*Real.exp ((E:ℝ)*u^2) by positivity)).mp
  calc
    _ = (2:ℝ)^(2*m*(2*m))*(Real.exp (-(1003/1000:ℝ)*m)*Real.exp L*Real.exp ((E:ℝ)*u^2)) := by rw [e,pow_add,pow_add]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^(2*m*(2*m)))).trans (h.trans (by
      rw [mul_pow]; unfold E at *
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u1
        (by positivity : (0:ℝ) ≤ 2^((2*m).choose 2))) (by positivity : (0:ℝ) ≤ C*2^(2*m))) (Real.exp_pos L).le)
      exact le_of_eq (by ring)))

lemma result (m : ℕ) (hm : 10^60+1 ≤ m) :
    Real.exp (-(1003/1000:ℝ)*m)*2^((2*m).choose 2) ≤
      ((good (Fin (2*m)) ((m:ℝ)+(1/100:ℝ)*Real.sqrt m)).card:ℝ) := by
  let n := m-1
  have mn : m = n+1 := by unfold n; omega
  let x := Real.sqrt n
  have xs : x^2 = n := Real.sq_sqrt (by positivity)
  have hx : 10^30 ≤ x := by
    have l : (10:ℝ)^60 ≤ n := by exact_mod_cast (show 10^60 ≤ n by omega)
    have : 0 ≤ x := Real.sqrt_nonneg _; nlinarith
  have xp : 0 < x := by linarith
  have e : (m:ℝ) = x^2+1 := by rw [xs,mn,Nat.cast_add,Nat.cast_one]
  have y : Real.sqrt m ≤ x+1 := by nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)]
  let R := (m:ℝ)+(1/100:ℝ)*Real.sqrt m
  let r := ⌈R⌉₊
  let w := ⌊x/100000⌋₊
  have w₁ : (w:ℝ) ≤ x/100000 := Nat.floor_le (by positivity)
  have w₂ : x/100000 < (w:ℝ)+1 := Nat.lt_floor_add_one _
  have hw : 0 < w := by exact_mod_cast (by linarith : (0:ℝ) < w)
  have ht : ((r+w:ℕ):ℝ) ≤ n+0.01003*x := by
    have h : (r:ℝ) < R+1 := Nat.ceil_lt_add_one (by unfold R; positivity)
    unfold R at h; rw [Nat.cast_add]; linarith
  have hs : 0.36/x ≤ 1/(w:ℝ) := by field_simp; linarith
  have sl : 1/(w:ℝ) ≤ 200000/x := by field_simp; linarith
  have h := raw n r w x R (by linarith) xs hw hs (Nat.le_ceil _) ht (V := Fin (2*m)) (by rw [Fintype.card_fin,mn])
  simp only [Fintype.card_fin] at h
  apply conclude m (loss (Fin (2*m)) (1/(w:ℝ))) (0.36/x) _ (Nat.cast_nonneg _)
  · exact price m x (1/(w:ℝ)) hx e (by positivity) sl
  · exact h

end
end Sharp

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1.H1 := by
  refine Filter.eventually_atTop.2 ⟨10^60+1, fun m hm => ?_⟩
  have h := Sharp.result m hm
  unfold Sharp.good at h
  convert! h using 1 <;> congr! <;> exact Subsingleton.elim _ _

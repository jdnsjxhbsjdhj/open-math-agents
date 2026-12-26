import OMAReductions.R_mo_462058_R2_H2_R1

-- Step mo-462058.R2.H2.R1.H1: hypothesis H1 of reduction mo-462058.R2.H2.R1
-- Credit: @a458312

/-!
# Total visits identify all folded multiplicities

Source: GSofer's MathOverflow question 462058, formalized by @Brean0.
I use the marked-visit Gram identity from my reduction mo-462058.R2.
A half-binomial identity from @eliayousf (via LTS Wiki) is credited
below. The statement proved in OuterWalk.pointwise uses only the first
moments. Neither support has any shape or cardinality restrictions
other than finiteness.

1. For the corner series U_{a,b} the first-moment series of a finite
   marking S is the sum of the squares U_p^2 over the marked sites.
2. Up to powers of the variable, U=L+M*A+N*D with polynomial coefficients,
   where A has coefficients binom(2k,k)^2 at degree 2k and D is t*A'/2.
   Compute the leading terms of L and N by reflection and recursion.
3. By Lucas splitting and a coprimality argument the six monomials in A,D
   through degree two are independent over Q[t]. In particular the sums
   of L^2 and L*N can be read separately.
4. Cancel matching folded sites. In the union of two nonempty residual
   supports set a=max(max(x,y)), d=max(|x-y|). If a ≤ 2d+1 the extreme
   coefficient of the L^2 component has a strictly dominant summand on
   |x-y|=d. Otherwise use L*N on max(x,y)=a. Successive absolute weights
   fall by a factor at least three. Multiplicity two is harmless, even
   on the diagonal where the formula itself doubles the single site.
   Thus a nonempty residual difference with disjoint folded supports
   is impossible (OuterWalk.no_separation).
-/

namespace CornerSeries
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2

/-- Coefficient at length n of the unrestricted (all colors allowed)
walk kernel in the quadrant. -/
def K : ℕ → Vertex → Vertex → ℚ
  | 0, x, y => if x = y then 1 else 0
  | n+1, x, y => ∑ z ∈ (neighbors x).toFinset, K n z y

def len (x y : Vertex) :=
  (x.1-y.1)+(y.1-x.1)+(x.2-y.2)+(y.2-x.2)

lemma origin_len (x : Vertex) : len x (0,0) = x.1+x.2 ∧ len (0,0) x = x.1+x.2 := by
  simp [len]

lemma len_step {x z : Vertex} (h : z ∈ neighbors x) (y : Vertex) :
    len z y + 1 = len x y ∨ len z y = len x y + 1 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := z
  have horz : (a+1=c ∨ c+1=a) ∧ b=d ∨ (b+1=d ∨ d+1=b) ∧ a=c := by
    simp only [neighbors] at h
    split_ifs at h <;> simp at h <;> omega
  rcases horz with ⟨le,rfl⟩|⟨le,rfl⟩
  · have he : c-y.1+(y.1-c)+1 = a-y.1+(y.1-a) ∨ c-y.1+(y.1-c) = a-y.1+(y.1-a)+1 := by omega
    simp only [len]
    omega
  · have he : d-y.2+(y.2-d)+1 = b-y.2+(y.2-b) ∨ d-y.2+(y.2-d) = b-y.2+(y.2-b)+1 := by omega
    simp only [len]
    omega

lemma K_support {n : ℕ} {x y : Vertex} (h : K n x y ≠ 0) :
    ∃ k : ℕ, n = len x y + 2*k := by
  induction n generalizing x with
  | zero =>
    have e : x = y := by by_contra hn;simp [K,hn] at h
    exact ⟨0,by simp [e,len]⟩
  | succ n ih =>
    rw [K] at h
    obtain ⟨z,hz,hk⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨k,he⟩ := ih hk
    rcases len_step (List.mem_toFinset.mp hz) y with hd|hd
    · exact ⟨k,by omega⟩
    exact ⟨k+1,by omega⟩

lemma K_expand (n a b : ℕ) (y : Vertex) :
    K (n+1) (a,b) y =
      K n (a+1,b) y + K n (a,b+1) y +
      (if a = 0 then 0 else K n (a-1,b) y) +
      (if b = 0 then 0 else K n (a,b-1) y) := by
  rw [K,List.sum_toFinset _ (once _)]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [neighbors,ha,hb,add_assoc]

lemma K_reflect (n : ℕ) (x y : Vertex) : K n x.swap y.swap = K n x y := by
  induction n generalizing x with
  | zero => simp [K]
  | succ n ih =>
    have he (a b : ℕ) : K n (b,a) y.swap = K n (a,b) y := ih (a,b)
    obtain ⟨a,b⟩ := x
    change K (n+1) (b,a) y.swap = _
    rw [K_expand,K_expand,he,he,he,he]
    ring

def wall (x : Vertex) := min x.1 x.2

variable {f : Vertex → Bool} {V W : ℕ → ℕ → Vertex → ℚ}
  (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
  (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
  (h₀ : ∀ n v, V n 0 v = W n 0 v)

section
include hz hs h₀

lemma plain (n : ℕ) (x : Vertex) : W n 0 x = K n x (0,0) := by
  induction n generalizing x with
  | zero => simp [hz,K]
  | succ n ih =>
    rw [hs,K,← List.sum_toFinset _ (once _)]
    exact sum_congr rfl fun z _ => (h₀ n z).trans (ih z)

end
end CornerSeries

namespace TwinWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries
noncomputable section

abbrev F := PowerSeries ℚ
abbrev cf (n : ℕ) := PowerSeries.coeff (R := ℚ) n

def G (x y : Vertex) : F := PowerSeries.mk fun n => K n x y

@[simp] lemma cfG (n : ℕ) (x y : Vertex) : cf n (G x y) = K n x y := by
  exact PowerSeries.coeff_mk _ _

lemma cfMul (n : ℕ) (a b : F) :
    cf n (a*b) = ∑ t ∈ range (n+1), cf t a * cf (n-t) b := by
  rw [cf, PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cf i a * cf j b) n

lemma reflect (x y : Vertex) : G x.swap y.swap = G x y :=
  PowerSeries.ext fun n => by simpa only [G, PowerSeries.coeff_mk] using K_reflect n x y

lemma impossible {f : Vertex → Bool} {n : ℕ} {x : Vertex} (h : walkSums f n x ≠ 0) :
    ∃ k, n = len x (0,0) + 2*k := by
  have pos : 0 < K n x (0,0) := by
    obtain ⟨V,W,ho,hz,hs,h₀,_⟩ := counts f
    rw [← plain hz hs h₀, ← h₀, ho]
    simpa using (show (0:ℚ) < ((walkSums f n x).card:ℚ) from
      by exact_mod_cast Multiset.card_pos.mpr h)
  exact K_support pos.ne'

def reading (f : Vertex → Bool) (i : ℕ) : F :=
  PowerSeries.mk fun n => ((walkSums f n (0,0)).map (fun s => (s.choose i : ℚ))).sum

def U (p : Vertex) := G p (0,0)

/-- The order bound is inclusive. This convention permits an upper layer
    with zero coefficient, which simplifies truncating two different radii. -/
def Starts (f : F) (n : ℕ) (a : ℚ) : Prop :=
  (∀ i < n, cf i f = 0) ∧ cf n f = a

variable {f g : F} {m n : ℕ} {a b : ℚ}

lemma Starts.mul (hf : Starts f m a) (hg : Starts g n b) :
    Starts (f*g) (m+n) (a*b) := by
  constructor
  · intro i hi
    rw [cfMul]
    refine sum_eq_zero fun t ht => ?_
    have hi' := mem_range.mp ht
    by_cases h : t < m
    · rw [hf.1 t h,zero_mul]
    rw [hg.1 (i-t) (by omega), mul_zero]
  · rw [cfMul, sum_eq_single m]
    · rw [show m+n-m=n by omega,hf.2,hg.2]
    · intro t ht h
      have ht' := mem_range.mp ht
      rcases lt_or_gt_of_ne h with h|h
      · rw [hf.1 t h, zero_mul]
      rw [hg.1 (m+n-t) (by omega), mul_zero]
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))

lemma Starts.sq (h : Starts f m a) : Starts (f^2) (m+m) (a^2) := by
  rw [pow_two,pow_two]
  exact h.mul h

lemma Starts.sub (hf : Starts f m a) (hg : Starts g m b) :
    Starts (f-g) m (a-b) := by
  constructor
  · intro i hi
    rw [map_sub, hf.1 i hi,hg.1 i hi,sub_zero]
  · rw [map_sub,hf.2,hg.2]

lemma Starts.earlier (h : Starts f n a) (hm : m < n) :
    Starts f m 0 := ⟨fun i hi => h.1 i (hi.trans hm), h.1 _ hm⟩

def rad (p : Vertex) : ℕ := p.1 + p.2

lemma U_swap (p : Vertex) : U p.swap = U p := reflect p (0,0)

def Fold (p q : Vertex) : Prop := p = q ∨ p = q.swap

lemma fold_coords {p q : Vertex} (e : rad p = rad q) (h : wall p = wall q) :
    Fold p q := by
  unfold rad at e
  unfold wall at h
  by_cases a : p.1 = q.1
  · exact Or.inl (Prod.ext a (by omega))
  exact Or.inr (Prod.ext (by dsimp;omega) (by dsimp;omega))

lemma Fold.symm {p q : Vertex} (h : Fold p q) : Fold q p := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr rfl

lemma Fold.sameU {p q : Vertex} (h : Fold p q) : U p = U q := by
  rcases h with rfl|rfl
  · rfl
  exact U_swap _

end
end TwinWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

/-- One-dimensional walk count, with parity enforced. The choose
    convention handles displacements exceeding the length. -/
def steps (n d : ℕ) : ℚ :=
  if (n+d)%2=0 then (n.choose ((n+d)/2) : ℚ) else 0

lemma steps_pos (n m : ℕ) :
    steps (n+1) (m+1) = steps n m + steps n (m+2) := by
  by_cases h : (n+m)%2=0
  · rw [steps,steps,steps,if_pos (by omega),if_pos h,if_pos (by omega),
      show (n+1+(m+1))/2=(n+m)/2+1 by omega,show (n+(m+2))/2=(n+m)/2+1 by omega,
      Nat.choose_succ_succ',Nat.cast_add,add_comm]
  simp only [steps,if_neg h, if_neg (show (n+1+(m+1))%2 ≠ 0 by omega),
    if_neg (show (n+(m+2))%2 ≠ 0 by omega),add_zero]

lemma steps_mid (n : ℕ) : steps (n+1) 0 = steps n 1 + steps n 1 := by
  by_cases h : (n+1)%2=0
  · have l : (n+1)/2 = n/2 + 1 := by omega
    rw [steps, steps, Nat.add_zero, if_pos h, if_pos h,l,Nat.choose_succ_succ',Nat.cast_add]
    rw [Nat.choose_symm_of_eq_add (show n=n/2+(n/2+1) by omega)]
  simp [steps,h]

def line (n : ℕ) (u : ℤ) := steps n u.natAbs

lemma line_step (n : ℕ) (u : ℤ) :
    line (n+1) u = line n (u+1) + line n (u-1) := by
  unfold line
  rcases lt_trichotomy u 0 with h|rfl|h
  · rw [show u.natAbs=(u+1).natAbs+1 by omega,
      show (u-1).natAbs=(u+1).natAbs+2 by omega,steps_pos]
  · exact steps_mid n
  rw [show u.natAbs=(u-1).natAbs+1 by omega,
    show (u+1).natAbs=(u-1).natAbs+2 by omega,steps_pos,add_comm]

lemma line_zero (u : ℤ) : line 0 u = if u = 0 then 1 else 0 := by
  by_cases h : u=0
  · simp [h,line,steps]
  rw [if_neg h,line,steps]
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  · rfl

def plane (n : ℕ) (a b : ℤ) := line n (a+b) * line n (a-b)

lemma plane_zero (a b : ℤ) : plane 0 a b = if a=0 ∧ b=0 then 1 else 0 := by
  rw [plane,line_zero,line_zero]
  split_ifs <;> first | norm_num1;done | omega

lemma plane_step (n : ℕ) (a b : ℤ) :
    plane (n+1) a b = plane n (a+1) b + plane n a (b+1) +
      plane n (a-1) b + plane n a (b-1) := by
  simp only [plane,line_step]
  rw [show a+1+b=a+b+1 by ring, show a+1-b=a-b+1 by ring,
      show a+(b+1)=a+b+1 by ring,show a-(b+1)=a-b-1 by ring,
      show a-1+b=a+b-1 by ring,show a-1-b=a-b-1 by ring,
      show a+(b-1)=a+b-1 by ring,show a-(b-1)=a-b+1 by ring]
  ring

lemma plane_h (n : ℕ) (a b : ℤ) : plane n (-a) b = plane n a b := by
  simp only [plane,line,show -a+b=-(a-b) by ring,show -a-b=-(a+b) by ring,
    Int.natAbs_neg,mul_comm]

lemma plane_v (n : ℕ) (a b : ℤ) : plane n a (-b) = plane n a b := by
  rw [plane,plane,sub_neg_eq_add,← sub_eq_add_neg,mul_comm]

def quarter (n : ℕ) (a b : ℤ) :=
  plane n a b - plane n (a+2) b - plane n a (b+2) + plane n (a+2) (b+2)

lemma quarter_step (n : ℕ) (a b : ℤ) :
    quarter (n+1) a b = quarter n (a+1) b + quarter n a (b+1) +
      quarter n (a-1) b + quarter n a (b-1) := by
  simp only [quarter,plane_step]
  rw [show a+2+1=a+1+2 by ring,show a+2-1=a-1+2 by ring,
      show b+2+1=b+1+2 by ring,show b+2-1=b-1+2 by ring]
  ring

lemma end_h (n : ℕ) (b : ℤ) : quarter n (-1) b = 0 := by
  unfold quarter
  rw [plane_h, plane_h, show (-1:ℤ)+2=1 by decide]
  ring

lemma end_v (n : ℕ) (a : ℤ) : quarter n a (-1) = 0 := by
  unfold quarter
  rw [plane_v,plane_v,show (-1:ℤ)+2=1 by decide]
  ring

theorem images (n a b : ℕ) : K n (a,b) (0,0) = quarter n a b := by
  induction n generalizing a b with
  | zero =>
    simp only [K,quarter,plane_zero, Prod.mk.injEq]
    split_ifs <;> first | norm_num1; done | omega
  | succ n ih =>
    rw [K_expand,quarter_step,ih,ih]
    simp only [Nat.cast_add,Nat.cast_one]
    have h (u v : ℕ) : (if u=0 then 0 else K n (u-1,v) (0,0)) = quarter n (↑u-1) v := by
      cases u with
      | zero => simp [end_h]
      | succ u => simp [ih]
    have k (u v : ℕ) : (if v=0 then 0 else K n (u,v-1) (0,0)) = quarter n u (↑v-1) := by
      cases v with
      | zero => simp [end_v]
      | succ v => simp [ih]
    rw [h,k]

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

def bin (m k : ℕ) : ℚ := ((2*k).choose (k+m) : ℚ)
def V (m k : ℕ) := bin m k * bin 0 k
def W (m k : ℕ) := V m k / (k+1)

lemma line_even (n a : ℕ) : line (2*n) (2*(a:ℤ)) = bin a n := by
  have ha : (2*(a:ℤ)).natAbs = 2*a := by omega
  rw [line,ha,steps,if_pos (by omega),show (2*n + 2*a)/2 = n+a by omega]
  rfl

lemma line_even' (n : ℕ) : line (2*n) 0 = bin 0 n := by simpa using line_even n 0

lemma shift (m k : ℕ) : ((k:ℚ)+m+1) * bin (m+1) k = ((k:ℚ)-m) * bin m k := by
  unfold bin
  by_cases h : m ≤ k
  · have a := Nat.choose_succ_right_eq (2*k) (k+m)
    rw [show 2*k-(k+m)=k-m by omega] at a
    have e := congrArg (fun z : ℕ => (z:ℚ)) a
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at e
    rw [← Nat.add_assoc k m]
    linarith
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma twice (m n : ℕ) :
    bin (m+1) (n+1) = bin m n + 2*bin (m+1) n + bin (m+2) n := by
  unfold bin
  rw [show 2*(n+1)=2*n+1+1 by omega,show n+1+(m+1)=n+m+1+1 by omega,
    Nat.choose_succ_succ',Nat.choose_succ_succ',Nat.choose_succ_succ']
  simp only [Nat.cast_add,← Nat.add_assoc]
  ring

lemma central (n : ℕ) : ((n:ℚ)+1) * bin 0 (n+1) = 2*(2*n+1)*bin 0 n := by
  simpa only [bin, Nat.add_zero, Nat.centralBinom, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z:ℚ))
      (Nat.succ_mul_centralBinom_succ n)

lemma first_shift (n : ℕ) : bin 0 n - bin 1 n = bin 0 n / ((n:ℚ)+1) := by
  have h := shift 0 n
  norm_num at h
  rw [eq_div_iff (by positivity)]
  linarith

lemma diagonal (a n : ℕ) :
    K (2*n) (a,a) (0,0) =
      V a n + V (a+2) n - 2*V (a+1) n + 2*W (a+1) n := by
  rw [images,quarter]
  simp only [plane,sub_self,line_even',show (a:ℤ)+a=2*(a:ℤ) by ring,
    show (a:ℤ)+2+a=2*(↑(a+1:ℕ):ℤ) by push_cast;ring,
    show (a:ℤ)+(a+2)=2*(↑(a+1:ℕ):ℤ) by push_cast;ring,
    show (a:ℤ)+2+(a+2)=2*(↑(a+2:ℕ):ℤ) by push_cast;ring,
    show (a:ℤ)+2-a=2*(↑(1:ℕ):ℤ) by push_cast;ring,
    show (a:ℤ)-(a+2)=-(2*(↑(1:ℕ):ℤ)) by push_cast;ring,
    show line (2*n) (-(2*(↑(1:ℕ):ℤ))) = bin 1 n by
      rw [line,Int.natAbs_neg]; exact line_even n 1, line_even]
  unfold W V
  rw [mul_div_assoc,← first_shift]
  ring

lemma V_rec (m n : ℕ) :
    ((m:ℚ)+1) * V (m+1) (n+1) = 2*(2*m+1)*V m n + 8*(m+1)*V (m+1) n +
      2*(2*m+3)*V (m+2) n := by
  apply mul_left_cancel₀ (show ((n:ℚ)+1) ≠ 0 by positivity)
  have a := shift m n
  have b := shift (m+1) n
  push_cast at b
  unfold V
  rw [twice]
  linear_combination
    ((m:ℚ)+1)*(bin m n + 2*bin (m+1) n + bin (m+2) n)*(central n)
    - 2*bin 0 n*a - 2*bin 0 n*b

lemma W_rec (m n : ℕ) :
    ((m:ℚ)+1) * W (m+2) n = V (m+1) n - V (m+2) n - (m+2)*W (m+1) n := by
  have a := shift (m+1) n
  push_cast at a
  unfold W V
  field_simp
  linear_combination bin 0 n*a

lemma V_one (n : ℕ) :
    V 1 n = V 0 n - (1:ℚ)/4 * ((n:ℚ)+1) * V 0 (n+1) + 4*n*V 0 n := by
  have a := shift 0 n
  norm_num at a
  apply mul_left_cancel₀ (show ((n:ℚ)+1) ≠ 0 by positivity)
  unfold V
  linear_combination bin 0 n * a + (1/4) *
    (((n:ℚ)+1)*bin 0 (n+1)+2*(2*n+1)*bin 0 n)*(central n)

lemma W_one (n : ℕ) :
    W 1 n = V 0 n + 3*V 1 n - (1:ℚ)/4 * V 0 (n+1) := by
  have a := shift 0 n
  norm_num at a
  unfold W V
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (show ((n:ℚ)+1) ≠ 0 by positivity)
  linear_combination (1-3*((n:ℚ)+1))*bin 0 n * a
    + (1/4)*(((n:ℚ)+1)*bin 0 (n+1)+2*(2*n+1)*bin 0 n)*(central n)

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

def E (a : ℕ → ℚ) : F := mk fun n => if n%2=0 then a (n/2) else 0

lemma cfE (n : ℕ) (a : ℕ → ℚ) : coeff n (E a) = if n%2=0 then a (n/2) else 0 :=
  coeff_mk _ _

lemma cons (a : ℕ → ℚ) : E a = C (a 0) + X^2 * E (fun n => a (n+1)) := by
  apply PowerSeries.ext
  intro n
  rw [cfE,map_add,coeff_C,coeff_X_pow_mul',cfE]
  by_cases h : 2 ≤ n
  · rw [if_neg (show n ≠ 0 by omega), if_pos h, zero_add,
      show (n-2)/2+1=n/2 by omega, show (n-2)%2=n%2 by omega]
  interval_cases n <;> norm_num

def A := E (V 0)
def D := E (fun n => (n:ℚ)*V 0 n)

lemma series_diag (a : ℕ) : G (a,a) (0,0) =
    E (V a) + E (V (a+2)) - C (2:ℚ)*E (V (a+1)) + C (2:ℚ)*E (W (a+1)) := by
  apply PowerSeries.ext
  intro n
  change cf n _ = _
  rw [cfG]
  simp only [map_add,map_sub,coeff_C_mul,cfE]
  split
  · next h =>
      have e := diagonal a (n/2)
      rwa [show 2*(n/2)=n by omega] at e
  · next h =>
      have z : K n (a,a) (0,0) = 0 := by
        by_contra hn
        obtain ⟨k,hk⟩ := K_support hn
        simp only [len,Nat.sub_zero,Nat.zero_sub,add_zero] at hk
        omega
      simp [z]

lemma series_tail (m : ℕ) :
    C ((m:ℚ)+1)*E (V (m+1)) =
    X^2*(C (2*(2*m+1:ℚ))*E (V m) + C (8*(m+1:ℚ))*E (V (m+1)) +
      C (2*(2*m+3:ℚ))*E (V (m+2))) := by
  conv_lhs => rw [cons (V (m+1)), show V (m+1) 0 = 0 by simp [V,bin],map_zero,zero_add,mul_left_comm]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul,map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul]
  simp only [cfE]
  split
  · exact V_rec m _
  · ring

lemma series_tail_W (m : ℕ) :
    C ((m:ℚ)+1)*E (W (m+2)) =
    E (V (m+1)) - E (V (m+2)) - C (m+2:ℚ)*E (W (m+1)) := by
  apply PowerSeries.ext
  intro n
  simp only [map_sub,coeff_C_mul,cfE]
  split
  · exact W_rec m _
  · ring

lemma series_one :
    X^2*E (V 1) = X^2*A - C ((1:ℚ)/4)*D + C (4:ℚ)*(X^2*D) := by
  have r : E (V 1) = A - C ((1:ℚ)/4) * E (fun n => ((n:ℚ)+1)*V 0 (n+1)) +
      C (4:ℚ)*D := by
    apply PowerSeries.ext
    intro n
    simp only [map_add,map_sub,coeff_C_mul,A,D,cfE]
    split
    · simpa only [mul_assoc] using V_one (n/2)
    · ring
  have d : D = X^2 * E (fun n => ((n:ℚ)+1)*V 0 (n+1)) := by
    unfold D
    rw [cons]
    simp
  rw [r]
  conv_rhs => lhs; rhs; rhs;rw [d]
  ring

lemma series_one_W :
    X^2*E (W 1) = X^2*A + C (3:ℚ)*(X^2*E (V 1)) - C ((1:ℚ)/4)*(A-1) := by
  have r : E (W 1) = A + C (3:ℚ)*E (V 1) -
      C ((1:ℚ)/4) * E (fun n => V 0 (n+1)) := by
    apply PowerSeries.ext
    intro n
    simp only [map_add,map_sub,coeff_C_mul,A,cfE]
    split
    · exact W_one _
    · ring
  have a : A-1 = X^2*E (fun n => V 0 (n+1)) := by
    unfold A
    rw [cons,show V 0 0 = 1 by simp [V,bin], map_one]
    ring
  rw [r,a]
  ring

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries
abbrev P := Polynomial ℚ

/-- Polynomials in the walk length variable. In applications a power
    of X has already cleared the possible poles of each component.
    Track the entire rational part and the initial D coefficient. -/
def Rep (f : F) (l : P) (d : ℚ) : Prop :=
  ∃ m n : P, f = (l:F) + (m:F)*A + (n:F)*D ∧ Polynomial.constantCoeff n = d

variable {f g : F} {l k : P} {a b : ℚ}

lemma Rep.add (u : Rep f l a) (v : Rep g k b) :
    Rep (f+g) (l+k) (a+b) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  obtain ⟨r,s,rfl,rfl⟩ := v
  exact ⟨m+r,n+s,by simp only [Polynomial.coe_add];ring,map_add _ _ _⟩

lemma Rep.sub (u : Rep f l a) (v : Rep g k b) :
    Rep (f-g) (l-k) (a-b) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  obtain ⟨r,s,rfl,rfl⟩ := v
  exact ⟨m-r,n-s,by simp only [Polynomial.coe_sub];ring,map_sub _ _ _⟩

lemma Rep.mul (u : Rep f l a) (p : P) :
    Rep ((p:F)*f) (p*l) (Polynomial.constantCoeff p*a) := by
  obtain ⟨m,n,rfl,rfl⟩ := u
  exact ⟨p*m,p*n,by simp only [Polynomial.coe_mul];ring,map_mul _ _ _⟩

lemma Rep.scale (u : Rep f l a) (c : ℚ) :
    Rep (C c*f) (Polynomial.C c*l) (c*a) := by
  simpa only [Polynomial.coe_C, Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero] using u.mul (Polynomial.C c)

lemma Rep.up (u : Rep f l a) (n : ℕ) (hn : 0 < n) :
    Rep (X^n*f) (Polynomial.X^n*l) 0 := by
  simpa only [Polynomial.coe_pow,Polynomial.coe_X,map_pow,Polynomial.constantCoeff_apply,Polynomial.coeff_X_zero,
    zero_pow hn.ne',zero_mul] using u.mul (Polynomial.X^n)

lemma Rep.unscale (c : ℚ) (hc : c ≠ 0) (u : Rep (C c*f) (Polynomial.C c*l) (c*a)) :
    Rep f l a := by
  have v := u.scale (c⁻¹)
  rwa [← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one,map_one,one_mul,one_mul,one_mul] at v

lemma Rep.replace (u : Rep f l a) (e : g = f) (h : k = l) (d : b = a) : Rep g k b :=
  e.symm ▸ h.symm ▸ d.symm ▸ u

lemma repA : Rep A 0 0 := ⟨1,0,by simp,by simp⟩
lemma repD : Rep D 0 1 := ⟨0,1,by simp,by simp⟩
lemma repOne : Rep 1 1 0 := ⟨0,0,by simp,by simp⟩
lemma repZero : Rep 0 0 0 := ⟨0,0,by simp,by simp⟩

def va (m : ℕ) : F := X^(2*m)*E (V m)
def wa (m : ℕ) : F := X^(2*m)*E (W m)

lemma va_zero : Rep (va 0) 0 0 := by simpa [va,A] using repA

lemma va_one : Rep (va 1) 0 (-(1:ℚ)/4) := by
  unfold va
  rw [show 2*1=2 by rfl,series_one]
  refine Rep.replace (((repA.up 2 (by decide)).sub (repD.scale (1/4))).add
    ((repD.up 2 (by decide)).scale 4)) rfl (by ring) (by norm_num)

lemma wa_one : Rep (wa 1) (Polynomial.C ((1:ℚ)/4)) (-(3:ℚ)/4) := by
  unfold wa
  rw [show 2*1=2 by rfl,series_one_W]
  refine Rep.replace (((repA.up 2 (by decide)).add (va_one.scale 3)).sub
    ((repA.sub repOne).scale (1/4))) rfl ?_ (by norm_num)
  ring

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

def dval (m : ℕ) : ℚ := -((m.factorial:ℚ)^2) / (4 * (2*m+1).factorial)

lemma dval_next (m : ℕ) :
    2*(2*m+3:ℚ)*dval (m+1) = ((m:ℚ)+1)*dval m := by
  unfold dval
  rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega, Nat.factorial_succ (2*m+1+1),
    Nat.factorial_succ (2*m+1),Nat.factorial_succ m]
  push_cast
  have h : (0:ℚ) < (↑(2*m+1).factorial:ℚ) := by positivity
  field_simp
  ring

lemma va_next (m : ℕ) :
    C (2*(2*m+3:ℚ)) * va (m+2) =
      C ((m:ℚ)+1)*va (m+1) - C (2*(2*m+1:ℚ))*(X^4*va m) -
      C (8*(m+1:ℚ))*(X^2*va (m+1)) := by
  unfold va
  rw [show 2*(m+2)=2*m+4 by omega,show 2*(m+1)=2*m+2 by omega,
    pow_add, pow_add]
  linear_combination -(X^(2*m+2)) * (series_tail m)

lemma va_pair (m : ℕ) :
    (∃ d, Rep (va m) 0 d) ∧ Rep (va (m+1)) 0 (dval m) := by
  induction m with
  | zero => exact ⟨⟨0,va_zero⟩,by simpa [dval] using va_one⟩
  | succ m ih =>
    obtain ⟨⟨d,a⟩,b⟩ := ih
    refine ⟨⟨_,b⟩,?_⟩
    apply Rep.unscale (2*(2*m+3:ℚ)) (by positivity)
    refine Rep.replace (((b.scale (m+1:ℚ)).sub
      ((a.up 4 (by decide)).scale (2*(2*m+1:ℚ)))).sub
      ((b.up 2 (by decide)).scale (8*(m+1:ℚ)))) (va_next m) (by ring) ?_
    rw [dval_next]
    ring

def wval (m : ℕ) : ℚ := (-1:ℚ)^m*(m+1)/4

lemma wa_next (m : ℕ) :
    C ((m:ℚ)+1) * wa (m+2) =
      X^2*va (m+1) - va (m+2) - C ((m:ℚ)+2)*(X^2*wa (m+1)) := by
  unfold wa va
  rw [show 2*(m+2)=2*(m+1)+2 by omega, pow_add]
  linear_combination (X^(2*(m+1))*X^2) * series_tail_W m

lemma rep_wa (m : ℕ) :
    ∃ d, Rep (wa (m+1)) (Polynomial.C (wval m) * Polynomial.X^(2*m)) d := by
  induction m with
  | zero => exact ⟨_,by simpa [wval] using wa_one⟩
  | succ m ih =>
    obtain ⟨d,h⟩ := ih
    have e := ((((va_pair m).2.up 2 (by decide)).sub (va_pair (m+1)).2).sub
      ((h.up 2 (by decide)).scale (m+2:ℚ)))
    refine ⟨(0 - dval (m+1) - ((m:ℚ)+2)*0) / ((m:ℚ)+1),?_⟩
    apply Rep.unscale ((m:ℚ)+1) (by positivity)
    refine Rep.replace e (wa_next m) ?_ (by field_simp)
    have aux : ((m:ℚ)+1)*wval (m+1) = -((m:ℚ)+2)*wval m := by
      unfold wval
      rw [pow_succ]
      push_cast
      ring
    rw [show 2*(m+1)=2*m+2 by omega, pow_add, ← mul_assoc, ← mul_assoc, ← map_mul,aux]
    simp only [map_mul,map_neg]
    ring

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

lemma times_C {f : F} {n : ℕ} {a : ℚ} (u : Starts f n a) (c : ℚ) :
    Starts (C c * f) n (c*a) := by
  constructor
  · intro i hi
    rw [cf,coeff_C_mul,u.1 _ hi,mul_zero]
  · rw [cf,coeff_C_mul,u.2]

lemma times_X {f : F} {m : ℕ} {a : ℚ} (u : Starts f m a) (n : ℕ) :
    Starts (X^n*f) (n+m) a := by
  constructor
  · intro i hi
    rw [cf,coeff_X_pow_mul']
    split
    · exact u.1 _ (by omega)
    rfl
  · rw [Nat.add_comm n m,cf,coeff_X_pow_mul,u.2]

def Seed (f : F) (d : ℚ) (i : ℕ) (a : ℚ) : Prop :=
  ∃ l : P, Rep f l d ∧ Starts (l:F) i a

variable {f g : F} {d e a b : ℚ} {i j : ℕ}

lemma Seed.sub (u : Seed f d i a) (v : Seed g e i b) : Seed (f-g) (d-e) i (a-b) := by
  obtain ⟨l,h,k⟩ := u
  obtain ⟨m,h',k'⟩ := v
  exact ⟨_,h.sub h',by rw [Polynomial.coe_sub];exact k.sub k'⟩

lemma Seed.scale (u : Seed f d i a) (c : ℚ) : Seed (C c*f) (c*d) i (c*a) := by
  obtain ⟨l,h,k⟩ := u
  exact ⟨_,h.scale c,by rw [Polynomial.coe_mul,Polynomial.coe_C];exact times_C k c⟩

lemma Seed.up (u : Seed f d i a) (n : ℕ) (hn : 0 < n) :
    Seed (X^n*f) 0 (n+i) a := by
  obtain ⟨l,h,k⟩ := u
  exact ⟨_,h.up n hn,by rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X];exact times_X k n⟩

lemma Seed.drop (u : Seed f d i a) (h : j < i) : Seed f d j 0 := by
  obtain ⟨l,t,v⟩ := u
  exact ⟨l,t,v.earlier h⟩

lemma Seed.relabel (u : Seed f d i a) (h : g=f) (s : e=d) (q : j=i) (l : b=a) :
    Seed g e j b := by rw [h,s,q,l];exact u

lemma seed_monomial (a : ℚ) (i : ℕ) : Seed (X^i*C a) 0 i a := by
  refine ⟨Polynomial.X^i*Polynomial.C a,?_,?_⟩
  · exact ⟨0,0,by simp; exact mul_comm _ _,by simp⟩
  rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_C]
  simpa only [add_zero] using times_X (f:=C a) (m:=0) (a:=a)
    ⟨by intro u hu;omega,by rw [cf,coeff_C,if_pos rfl]⟩ i

def J (a b : ℕ) := (X:F)^(a+b+4) * G (a,b) (0,0)

def top (a b : ℕ) : ℚ :=
  -((a+1).factorial:ℚ)*(b+1).factorial / (4*(a+b+3).factorial)

def headL (a b : ℕ) : ℚ :=
  (-1:ℚ)^b * ((a+1).choose b : ℚ) / 4

lemma top_symm (a b : ℕ) : top b a = top a b := by
  rw [top,top,add_comm b a]
  ring

lemma top_split (a b : ℕ) : top (a+1) b + top a (b+1) = top a b := by
  unfold top
  rw [show a+1+b+3=a+b+3+1 by omega,show a+(b+1)+3=a+b+3+1 by omega,
    Nat.factorial_succ (a+b+3), Nat.factorial_succ (a+1),Nat.factorial_succ (b+1)]
  push_cast
  have hp : (0:ℚ) < ((a+b+3).factorial:ℚ) := by positivity
  field_simp
  ring

lemma diag_J (a : ℕ) :
    J a a = X^4 * va a + va (a+2) - C (2:ℚ)*(X^2*va (a+1)) +
      C (2:ℚ)*(X^2*wa (a+1)) := by
  unfold J va wa
  rw [series_diag,show a+a+4=2*a+4 by omega,show 2*(a+2)=2*a+4 by omega,
    show 2*(a+1)=2*a+2 by omega,pow_add,pow_add]
  ring

theorem seed_diag (a : ℕ) : Seed (J a a) (top a a) (2*a+2) (2*wval a) := by
  obtain ⟨d,h⟩ := rep_wa a
  obtain ⟨⟨d',e⟩,j⟩ := va_pair a
  have t := ((((e.up 4 (by decide)).add (va_pair (a+1)).2).sub
    ((j.up 2 (by decide)).scale 2)).add ((h.up 2 (by decide)).scale 2))
  have te : top a a = dval (a+1) := by
    unfold top dval
    rw [show 2*(a+1)+1=a+a+3 by omega]
    ring
  have r : Rep (J a a) (Polynomial.X^(2*a+2)*Polynomial.C (2*wval a)) (top a a) := by
    refine Rep.replace t (diag_J a) ?_ ?_
    · rw [map_mul,pow_add]
      ring
    rw [te]
    ring
  refine ⟨_,r,?_⟩
  rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_C]
  simpa only [add_zero] using times_X (f:=C (2*wval a)) (m:=0) (a:=2*wval a)
    ⟨by intro u hu;omega,by rw [cf,coeff_C,if_pos rfl]⟩ (2*a+2)

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

lemma G_next (a b : ℕ) :
    G (a,b) (0,0) = (if a=0 ∧ b=0 then (1:F) else 0) +
      X * (G (a+1,b) (0,0) + G (a,b+1) (0,0) +
        (if a=0 then 0 else G (a-1,b) (0,0)) +
        (if b=0 then 0 else G (a,b-1) (0,0))) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [G,coeff_mk,K,Prod.mk.injEq,map_add,coeff_zero_eq_constantCoeff,
      map_mul,constantCoeff_X,zero_mul,add_zero]
    split <;> simp
  | succ n =>
    simp only [G,coeff_mk,map_add,coeff_succ_X_mul,K_expand]
    split_ifs <;> simp

lemma J_symm (a b : ℕ) : J a b = J b a := by
  unfold J
  rw [Nat.add_comm a b]
  exact congrArg _ (reflect (b,a) (0,0))

def back (a b : ℕ) : F := if b=0 then 0 else X^2 * J a (b-1)

lemma back_eq (a b : ℕ) :
    back a b = X^(a+b+4) * X * (if b=0 then 0 else G (a,b-1) (0,0)) := by
  unfold back J
  split
  · simp
  · next h =>
      rw [← mul_assoc,← pow_add,show 2+(a+(b-1)+4)=a+b+4+1 by omega,pow_succ]

lemma J_sum (a b : ℕ) :
    J a b = (if a=0 ∧ b=0 then X^4 else 0) + J (a+1) b + J a (b+1) +
      back b a + back a b := by
  have ba : back b a = X^(a+b+4) * X * (if a=0 then 0 else G (a-1,b) (0,0)) := by
    rw [back_eq,Nat.add_comm b a]
    split
    · rfl
    exact congrArg _ (reflect (a-1,b) (0,0))
  rw [ba,back_eq]
  unfold J
  rw [G_next a b,show a+1+b+4=a+b+4+1 by omega,
    show a+(b+1)+4=a+b+4+1 by omega,pow_succ _ (a+b+4)]
  by_cases h : a=0 ∧ b=0
  · rw [if_pos h,if_pos h,h.1,h.2]
    ring
  rw [if_neg h,if_neg h]
  ring

lemma J_side {a b : ℕ} (h : b < a) :
    J (a+1) b = J a b - J a (b+1) - back b a - back a b := by
  have e := J_sum a b
  rw [if_neg (by omega)] at e
  linear_combination -e

lemma J_center (a : ℕ) :
    C (2:ℚ)*J (a+1) a = J a a - (if a=0 then X^4 else 0) - C (2:ℚ)*back a a := by
  have e := J_sum a a
  simp only [J_symm a (a+1),and_self] at e
  rw [← one_add_one_eq_two,map_add,map_one]
  linear_combination -e

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

lemma seed_null (n : ℕ) : Seed 0 0 n 0 :=
  ⟨0,repZero,by simp [Starts]⟩

lemma Seed.unscale {f : F} {a d : ℚ} {n : ℕ}
    (c : ℚ) (hc : c ≠ 0) (h : Seed (C c*f) (c*d) n (c*a)) :
    Seed f d n a := by
  have v := h.scale (c⁻¹)
  rwa [← mul_assoc, ← mul_assoc, ← mul_assoc,← map_mul,
      inv_mul_cancel₀ hc,map_one,one_mul,one_mul,one_mul] at v

lemma head_step (a b : ℕ) : headL (a+1) (b+1) = headL a (b+1) - headL a b := by
  unfold headL
  rw [Nat.choose_succ_succ',Nat.cast_add,pow_succ]
  ring

lemma head_diag (a : ℕ) : headL a a = wval a := by
  unfold headL wval
  rw [Nat.choose_succ_self_right]
  push_cast
  ring

def Entry (a b : ℕ) := Seed (J a b) (top a b) (2*b+2)
  (if a=b then 2*wval b else headL a b)

lemma on_diag (a : ℕ) : Entry a a := by
  simpa only [Entry,if_true] using seed_diag a

lemma back_low {a : ℕ} (ih : ∀ i j, i ≤ a → j ≤ i → Entry i j)
    (b : ℕ) (hb : b ≤ a) : Seed (back a b) 0 (2*b+2) (if b=0 then 0 else headL a (b-1)) := by
  cases b with
  | zero => simpa [back] using seed_null 2
  | succ b =>
    have e := ih a b le_rfl (by omega)
    rw [Entry,if_neg (show a ≠ b by omega)] at e
    unfold back
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact (e.up 2 (by decide)).relabel rfl rfl (by omega) rfl

lemma first_side (a : ℕ) (ih : ∀ i j, i ≤ a → j ≤ i → Entry i j) :
    Entry (a+1) a := by
  have unit : Seed (if a=0 then X^4 else 0) 0 (2*a+2) 0 := by
    split
    · next h =>
        subst a
        simpa using (seed_monomial 1 4).drop (show 2<4 by decide)
    exact seed_null _
  unfold Entry
  rw [if_neg (show a+1 ≠ a by omega)]
  apply Seed.unscale 2 (by norm_num)
  refine Seed.relabel (((seed_diag a).sub unit).sub ((back_low ih a le_rfl).scale 2))
    (J_center a) ?_ rfl ?_
  · have e := top_split a a
    rw [top_symm (a+1) a] at e
    linarith
  cases a with
  | zero => norm_num [headL,wval]
  | succ a =>
    rw [head_step (a+1) a,head_diag]
    simp [mul_sub]

lemma next_side (a b : ℕ) (h : b < a)
    (ih : ∀ i j, i ≤ a → j ≤ i → Entry i j) : Entry (a+1) b := by
  have e := ih a b le_rfl h.le
  rw [Entry,if_neg h.ne'] at e
  have v := ih a (b+1) le_rfl h
  unfold Entry at v
  have u := ih (a-1) b (by omega) (by omega)
  unfold Entry at u
  have k : Seed (back b a) 0 (2*b+2) 0 := by
    rw [back,if_neg (show a ≠ 0 by omega),J_symm b (a-1)]
    exact (u.up 2 (by decide)).drop (by omega)
  rw [Entry,if_neg (show a+1 ≠ b by omega)]
  refine Seed.relabel (((e.sub (v.drop (by omega : 2*b+2 < 2*(b+1)+2))).sub k).sub
    (back_low ih b h.le)) (J_side h) ?_ rfl ?_
  · linarith [top_split a b]
  cases b with
  | zero => simp [headL]
  | succ b => simp [head_step a b]

theorem entry (a b : ℕ) (h : b ≤ a) : Entry a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    rcases h.eq_or_lt with e|l
    · subst b; exact on_diag a
    cases a with
    | zero => omega
    | succ a =>
      have prev (i j : ℕ) (hi : i ≤ a) (hj : j ≤ i) := ih i (by omega) j hj
      rcases (show b ≤ a by omega).eq_or_lt with rfl|u
      · exact first_side _ prev
      exact next_side _ _ u prev

end
end OuterWalk

namespace BinPeriod
open Finset PowerSeries
noncomputable section

def w (R : Type) [CommRing R] (i n : ℕ) : R :=
  if n%2=0 then (↑(n/2:ℕ) : R)^i * (n.choose (n/2) : R)^2 else 0

def H (R : Type) [CommRing R] (i : ℕ) : PowerSeries R := PowerSeries.mk (w R i)

@[simp] theorem term (R : Type) [CommRing R] (i n : ℕ) :
    coeff n (H R i) = w R i n := coeff_mk _ _

variable {p : ℕ} [Fact p.Prime]

lemma lucas (n k : ℕ) : (n.choose k : ZMod p) =
    ((n%p).choose (k%p) : ZMod p) * ((n/p).choose (k/p) : ZMod p) := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma digit_even (hp : 2 < p) (i k : ℕ) :
    w (ZMod p) i (2*k) =
    w (ZMod p) i (2*k%p) * w (ZMod p) 0 (2*k/p) := by
  have pp := (Fact.out : p.Prime)
  have he := pp.odd_of_ne_two hp.ne'
  have hm := Nat.mod_lt k pp.pos
  have eq : 2*k = 2*(k%p) + p*(2*(k/p)) := by
    linear_combination (norm := ring) 2 * (Nat.mod_add_div k p).symm
  have rem : 2*k%p = 2*(k%p)%p := by
    rw [eq,Nat.add_mul_mod_self_left]
  rw [w,if_pos (show (2*k)%2=0 by omega),show 2*k/2=k by omega,lucas]
  by_cases h : 2*(k%p) < p
  · have u : 2*k/p = 2*(k/p) := by
      rw [eq,Nat.add_mul_div_left _ _ pp.pos,Nat.div_eq_of_lt h,zero_add]
    rw [rem,Nat.mod_eq_of_lt h,u,w,w,if_pos (by omega),if_pos (by omega),
      show 2*(k%p)/2=k%p by omega,show 2*(k/p)/2=k/p by omega,ZMod.natCast_mod]
    ring
  have low : 2*k%p = 2*(k%p)-p := by
    rw [rem,Nat.mod_eq_sub_mod (show p ≤ 2*(k%p) by omega),Nat.mod_eq_of_lt (by omega)]
  have odd : (2*k%p)%2 ≠ 0 := by
    obtain ⟨j,hj⟩ := he
    omega
  rw [Nat.choose_eq_zero_of_lt (show 2*k%p < k%p by omega),w,if_neg odd]
  simp

lemma digit (hp : 2 < p) (i n : ℕ) :
    w (ZMod p) i n = w (ZMod p) i (n%p) * w (ZMod p) 0 (n/p) := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2, by omega⟩
    exact digit_even hp i k
  rw [w,if_neg h]
  by_cases u : (n%p)%2=0
  · have v : (n/p)%2 ≠ 0 := by
      intro q
      have g := congrArg (fun z : ℕ => z%2) (Nat.mod_add_div n p)
      rw [Nat.add_mod,Nat.mul_mod,u,q] at g
      simp at g
      exact h g.symm
    simp only [w,if_neg v,mul_zero]
  rw [w,if_neg u,zero_mul]

variable {R : Type} [CommRing R]

omit [Fact p.Prime] in
lemma box (u : Polynomial R) (f : PowerSeries R) (n : ℕ) (h : u.natDegree < p) (hp : p ≠ 0) :
    coeff n ((u:PowerSeries R)*expand p hp f) = u.coeff (n%p)*coeff (n/p) f := by
  rw [coeff_mul, sum_eq_single (n%p,p*(n/p))]
  · rw [Polynomial.coeff_coe,coeff_expand_mul]
  · rintro ⟨i,j⟩ hv ne
    have e : i+j=n := mem_antidiagonal.mp hv
    by_cases hi : i < p
    · by_cases hj : p ∣ j
      · obtain ⟨k,rfl⟩ := hj
        have a : n%p=i := by rw [← e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
        have b : n/p=k := by
          rw [← e,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hp), Nat.div_eq_of_lt hi,zero_add]
        exact (ne (by rw [a,b])).elim
      exact mul_eq_zero_of_right _ (coeff_expand_of_not_dvd p hp f hj)
    rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  · intro hn
    exact (hn (mem_antidiagonal.mpr (Nat.mod_add_div n p))).elim

def low (p i : ℕ) := trunc p (H (ZMod p) i)

lemma low_deg (i : ℕ) : (low p i).natDegree < p := by
  have pp : 0 < p := (Fact.out : p.Prime).pos
  unfold low
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pp.ne'
  exact natDegree_trunc_lt _ _

lemma factor (hp : 2 < p) (i : ℕ) (h : p ≠ 0) :
    H (ZMod p) i = (low p i:PowerSeries (ZMod p)) * expand p h (H (ZMod p) 0) := by
  apply PowerSeries.ext
  intro n
  rw [term,box _ _ _ (low_deg _) h,low,coeff_trunc,if_pos (Nat.mod_lt n (by omega)),term,term]
  exact digit hp i n

end
end BinPeriod

namespace BinPeriod
open Finset PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma small_cast {n : ℕ} (a : 0 < n) (b : n < p) : (n : ZMod p) ≠ 0 :=
  fun h => b.not_ge (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).mp h))

lemma resolve (hp : 96 < p) {a b c d e f : ZMod p}
    (h0 : a+b+d=0) (h1 : c+e=0) (h2 : 4*b+8*d+f=0) (h3 : 4*c+8*e=0)
    (h4 : 36*b+88*d+8*f=0) (h6 : 400*b+1088*d+88*f=0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hn : (96:ZMod p) ≠ 0 := by simpa using small_cast (by decide : 0 < 96) hp
  have he : (4:ZMod p) ≠ 0 := by simpa using small_cast (by decide : 0 < 4) (by omega : 4 < p)
  have hz : d = 0 := (mul_eq_zero.mp (show 96*d=0 by
    linear_combination h6 - 12*h4 + 8*h2)).resolve_left hn
  have hb : b = 0 := (mul_eq_zero.mp (show 4*b=0 by
    linear_combination h4 - 8*h2 - 24*hz)).resolve_left he
  have hu : e = 0 := (mul_eq_zero.mp (show 4*e=0 by
    linear_combination h3 - 4*h1)).resolve_left he
  exact ⟨by linear_combination h0-hb-hz,hb,by linear_combination h1-hu,hz,hu,
    by linear_combination h2-4*hb-8*hz⟩

omit [Fact p.Prime] in
lemma cut {R : Type} [Field R] {k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (u : Polynomial R) (hu : u.natDegree < p+k) :
    ∃ a b : Polynomial R, a.natDegree < p ∧ b.natDegree < k ∧ u = a + Polynomial.X^p*b := by
  have hm := Polynomial.monic_X_pow (R:=R) p
  have hn : (Polynomial.X : Polynomial R)^p ≠ 1 := by
    intro h
    have d := congrArg Polynomial.natDegree h
    simp at d
    omega
  refine ⟨_,_,?_,?_,(Polynomial.modByMonic_add_div u (Polynomial.X^p)).symm⟩
  · simpa using Polynomial.natDegree_modByMonic_lt u hm hn
  · rw [Polynomial.natDegree_divByMonic u hm,Polynomial.natDegree_X_pow]
    omega

lemma coeff_sq {R : Type} [CommRing R] (n : ℕ) (u : PowerSeries R) :
    coeff n (u^2) = ∑ t ∈ range (n+1), coeff t u * coeff (n-t) u := by
  rw [pow_two,coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i u * coeff j u) n

lemma coeff_x {R : Type} [CommRing R] (n : ℕ) (u : PowerSeries R) :
    coeff n (X*u) = if 1 ≤ n then coeff (n-1) u else 0 := by
  simpa only [pow_one] using (coeff_X_pow_mul' u 1 n)

lemma six (hp : 96 < p) {a b c d e f : ZMod p}
    (h : ∀ n : ℕ, a * coeff n (1:PowerSeries (ZMod p)) +
      b * coeff n (H (ZMod p) 0) + c * coeff n (X*H (ZMod p) 0) +
      d * coeff n (H (ZMod p) 0 ^ 2) + e * coeff n (X*H (ZMod p) 0 ^ 2) +
      f * coeff n (X^2*H (ZMod p) 0 ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have t (n : ℕ) := h n
  have h0 := t 0
  have h1 := t 1
  have h2 := t 2
  have h3 := t 3
  have h4 := t 4
  have h6 := t 6
  norm_num [coeff_one,coeff_x,
    coeff_X_pow_mul',coeff_sq,Finset.sum_range_succ,w,Nat.choose] at h0 h1 h2 h3 h4 h6
  apply resolve hp
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h6

end
end BinPeriod

namespace BinPeriod
open Finset PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma split_six (hp : 96 < p) (hz : p ≠ 0) {a b c d e f : Polynomial (ZMod p)}
    (ha : a.natDegree < p) (hb : b.natDegree < p) (hc : c.natDegree < p)
    (hd : d.natDegree < p) (he : e.natDegree < p) (hf : f.natDegree < p)
    (h : (a:PowerSeries (ZMod p)) * expand p hz 1 +
      (b:PowerSeries (ZMod p)) * expand p hz (H (ZMod p) 0) +
      (c:PowerSeries (ZMod p)) * expand p hz (X * H (ZMod p) 0) +
      (d:PowerSeries (ZMod p)) * expand p hz (H (ZMod p) 0 ^ 2) +
      (e:PowerSeries (ZMod p)) * expand p hz (X * H (ZMod p) 0 ^ 2) +
      (f:PowerSeries (ZMod p)) * expand p hz (X^2 * H (ZMod p) 0 ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have t (r : ℕ) :
      a.coeff r = 0 ∧ b.coeff r = 0 ∧ c.coeff r = 0 ∧ d.coeff r = 0 ∧
      e.coeff r = 0 ∧ f.coeff r = 0 := by
    by_cases hr : r < p
    · apply six hp
      intro n
      have eq := congrArg (coeff (r+p*n)) h
      rw [map_add,map_add,map_add,map_add,map_add,
        box _ _ _ ha hz,box _ _ _ hb hz,box _ _ _ hc hz,
        box _ _ _ hd hz,box _ _ _ he hz,box _ _ _ hf hz,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
        Nat.add_mul_div_left _ _ (by omega : 0 < p),Nat.div_eq_of_lt hr,zero_add,map_zero] at eq
      exact eq
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Polynomial.coeff_eq_zero_of_natDegree_lt <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ext r <;> rw [Polynomial.coeff_zero] <;> have := t r <;> tauto

lemma extract (hp : 96 < p) (hz : p ≠ 0) {a b c : Polynomial (ZMod p)}
    (ha : a.natDegree < p) (hb : b.natDegree < 2*p) (hc : c.natDegree < 3*p)
    (h : (a:PowerSeries (ZMod p)) + (b:PowerSeries (ZMod p))*expand p hz (H (ZMod p) 0) +
      (c:PowerSeries (ZMod p))*(expand p hz (H (ZMod p) 0))^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨b₀,b₁,hb₀,hb₁,rfl⟩ :=
    cut (show 0<p by omega) (show 0<p by omega) b (by omega)
  obtain ⟨c₀,d,hc₀,hd,rfl⟩ :=
    cut (show 0<p by omega) (show 0<2*p by omega) c (by omega)
  obtain ⟨c₁,c₂,hc₁,hc₂,rfl⟩ :=
    cut (show 0<p by omega) (show 0<p by omega) d (by omega)
  simp only [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X] at h
  have r := split_six hp hz ha hb₀ hb₁ hc₀ hc₁ hc₂ (by
    simp only [map_one,map_mul,map_pow,expand_X]
    linear_combination h)
  obtain ⟨ea,eb,ec,ed,ee,ef⟩ := r
  simp [ea,eb,ec,ed,ee,ef]

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

lemma cast_choose_step {p : ℕ} (a k : ℕ) :
    (a.choose (k+1) : ZMod p) * (↑(k+1:ℕ) : ZMod p) =
      (a.choose k : ZMod p) * (↑(a-k:ℕ) : ZMod p) := by
  rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_succ_right_eq]

lemma cast_central_step {p : ℕ} (k : ℕ) :
    (↑(k+1:ℕ):ZMod p) * (Nat.centralBinom (k+1) : ZMod p) =
      2*(2*(k:ZMod p)+1)*(Nat.centralBinom k : ZMod p) := by
  rw [← Nat.cast_mul,Nat.succ_mul_centralBinom_succ]
  push_cast
  rfl

-- Credit: @eliayousf
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab2f37d1206daa8fafc81f8c2af5d9bc07463272/proofs/OeisA79727.conjecture4.lean#L898-L919 (via LTS Wiki)
theorem central_half_choose {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1) (k : ℕ)
    (hk : k ≤ p / 2) :
    (-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p) = Nat.centralBinom k := by
  induction k with
  | zero => simp [Nat.centralBinom_zero]
  | succ k ih =>
    have hkp : k + 1 < p := by omega
    have hmul : (↑(k + 1) : ZMod p) ≠ 0 := small_cast (by omega) hkp
    apply mul_right_cancel₀ hmul
    rw [mul_assoc, cast_choose_step, pow_succ, mul_comm (Nat.centralBinom (k + 1) : ZMod p),
      cast_central_step]
    have htwice : 2 * ((p / 2 : ℕ) : ZMod p) + 1 = 0 := by
      have hc : (↑(2 * (p / 2) + 1) : ZMod p) = 0 := by
        rw [show 2 * (p / 2) + 1 = p by omega, ZMod.natCast_self]
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hc
    have hsub : (-4 : ZMod p) * (↑(p / 2 - k) : ZMod p) = 2 * (2 * (k : ZMod p) + 1) := by
      rw [Nat.cast_sub (by omega)]
      linear_combination -2 * htwice
    calc
      _ = ((-4 : ZMod p) ^ k * ((p / 2).choose k : ZMod p)) *
          ((-4 : ZMod p) * (↑(p / 2 - k) : ZMod p)) := by ring
      _ = _ := by rw [ih (by omega), hsub, mul_comm]
variable {p : ℕ} [Fact p.Prime]

lemma low_term (p i n : ℕ) : (low p i).coeff n =
    if n < p then w (ZMod p) i n else 0 := by
  rw [low, PowerSeries.coeff_trunc, term]

lemma odd_zero (p i n : ℕ) (h : n%2 ≠ 0) : (low p i).coeff n = 0 := by
  simp [low_term,w,h]

lemma low_even (p i k : ℕ) : (low p i).coeff (2*k) =
    if 2*k < p then (k:ZMod p)^i * (Nat.centralBinom k:ZMod p)^2 else 0 := by
  rw [low_term,w,if_pos (show 2*k%2=0 by omega),show 2*k/2=k by omega,Nat.centralBinom]

lemma first_ode (p : ℕ) : X * derivative (low p 0) = 2*low p 1 := by
  ext n
  cases n with
  | zero => simp [low_term,w]
  | succ n =>
    rw [coeff_X_mul, coeff_derivative,coeff_ofNat_mul]
    by_cases h : (n+1)%2=0
    · obtain ⟨k,hk⟩ : ∃ k, n+1=2*k := ⟨(n+1)/2,by omega⟩
      have eq : (n:ZMod p)+1 = (↑(2*k:ℕ) : ZMod p) := by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun z : ℕ => (z:ZMod p)) hk
      rw [eq,hk,low_even,low_even]
      push_cast
      split <;> ring
    simp [odd_zero p _ _ h]

lemma even_step (hp : 96 < p) (k : ℕ) :
    ((k:ZMod p)+1)^2 * (low p 0).coeff (2*(k+1)) =
      4*(2*k+1:ZMod p)^2 * (low p 0).coeff (2*k) := by
  simp only [low_even,pow_zero,one_mul]
  by_cases a : 2*(k+1) < p
  · rw [if_pos a,if_pos (show 2*k < p by omega),← mul_pow,← Nat.cast_succ,cast_central_step]
    ring
  rw [if_neg a,mul_zero]
  split
  · next h =>
      have ho := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).choose_spec
      have eh : 2*k+1=p := by omega
      have z : 2*(k:ZMod p)+1 = 0 := by
        simpa using congrArg (fun n : ℕ => (n:ZMod p)) eh
      rw [z]
      ring
  · ring

lemma second_ode (hp : 96 < p) :
    (1-16*X^2)*X*derivative (low p 1) = X^2*(32*low p 1+8*low p 0) := by
  have a : X*derivative (low p 1) =
      X^2*(16*(X*derivative (low p 1)) + 32*low p 1 + 8*low p 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [coeff_X_pow_mul',coeff_X_mul,coeff_derivative,low_term,w]
      | succ n =>
        rw [coeff_X_pow_mul, coeff_add,coeff_add,coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul]
        have e (k : ℕ) :
            (X*derivative (low p 1)).coeff k = (k:ZMod p)*(low p 1).coeff k := by
          cases k with
          | zero => simp
          | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
        rw [e,e]
        by_cases hn : n%2=0
        · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2, by omega⟩
          have b (j : ℕ) : (low p 1).coeff (2*j) = (j:ZMod p) * (low p 0).coeff (2*j) := by
            rw [low_even,low_even]
            split <;> ring
          rw [show 2*k+1+1=2*(k+1) by omega,b,b]
          push_cast
          linear_combination 2 * even_step hp k
        simp [odd_zero p _ _ hn, odd_zero p _ _ (by omega : n.succ.succ%2 ≠ 0)]
  linear_combination a

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma high_central (hp : p%2 = 1) :
    ((2*(p/2)).choose (p/2) : ZMod p) ≠ 0 := by
  intro h
  have d := (ZMod.natCast_eq_zero_iff _ _).mp h
  have e : p ∣ (2*(p/2)).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show p/2 ≤ 2*(p/2) by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
  have := (Fact.out : p.Prime).dvd_factorial.mp e
  omega

lemma degree_low (hp : p%2 = 1) : (low p 0).natDegree = p-1 := by
  have := low_deg (p:=p) 0
  by_contra hn
  have e := coeff_eq_zero_of_natDegree_lt
    (show (low p 0).natDegree < 2*(p/2) by omega)
  rw [low_even,if_pos (by omega),pow_zero,one_mul] at e
  exact (pow_ne_zero 2 (high_central hp)) e

lemma central_poly (hp : p%2 = 1) :
    low p 0 = ∑ k ∈ range (p/2+1),
      C (((p/2).choose k : ZMod p)^2)*(16*X^2)^k := by
  ext n
  rw [finsetSum_coeff]
  have each (k : ℕ) (hk : k ∈ range (p/2+1)) :
      coeff (C (((p/2).choose k : ZMod p)^2)*(16*X^2)^k) n =
      if n=2*k then (Nat.centralBinom k : ZMod p)^2 else 0 := by
    have c := central_half_choose hp k (by have := mem_range.mp hk;omega)
    rw [mul_pow,← pow_mul,show (16:Polynomial (ZMod p))=C ((-4:ZMod p)^2) by norm_num [map_ofNat],
      ← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,← c,mul_pow,
      show ((-4:ZMod p)^2)^k=((-4:ZMod p)^k)^2 by rw [← pow_mul,← pow_mul,mul_comm 2 k],
      mul_comm (_^2) (_^2)]
  rw [sum_congr rfl each]
  by_cases hn : n%2=0
  · obtain ⟨j,rfl⟩ : ∃ j,n=2*j := ⟨n/2, by omega⟩
    simp only [Nat.mul_right_inj (by decide : 2 ≠ 0), sum_ite_eq, mem_range, low_even, pow_zero,
      one_mul]
    split_ifs <;> first | rfl | omega
  rw [odd_zero p _ _ hn]
  exact (sum_eq_zero (fun k _ => if_neg (by omega))).symm

lemma away (hp : p%2 = 1) :
    1-16*X^2 ∣ low p 0 - C ((2*(p/2)).choose (p/2) : ZMod p) := by
  rw [central_poly hp,← Nat.sum_range_choose_sq,Nat.cast_sum,map_sum,← sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  rw [Nat.cast_pow,← mul_sub_one]
  exact dvd_mul_of_dvd_right (by
    rw [← neg_dvd,neg_sub]
    exact sub_one_dvd_pow_sub_one _ k) _

lemma cop_const {a b : Polynomial (ZMod p)} {c : ZMod p} (h : b ∣ a-C c) (hc : c ≠ 0) :
    IsCoprime a b := by
  obtain ⟨t,e⟩ := h
  refine ⟨C c⁻¹,-C c⁻¹*t,?_⟩
  have q : C c⁻¹ * C c = (1:Polynomial (ZMod p)) := by rw [← map_mul, inv_mul_cancel₀ hc,map_one]
  linear_combination C c⁻¹*e + q

lemma cop_edge (hp : p%2 = 1) :
    IsCoprime (low p 0) ((1-16*X^2)*X) := by
  refine (cop_const (away hp) (high_central hp)).mul_right ?_
  refine cop_const (c:=1) ?_ one_ne_zero
  rw [X_dvd_iff,coeff_sub,coeff_C_zero,low_term,if_pos (by omega)]
  simp [w]

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma unit_of_slope {g : Polynomial (ZMod p)} (e : g ≠ 0)
    (a : g.natDegree < p) (h : g ∣ derivative g) : IsUnit g := by
  apply isUnit_iff_degree_eq_zero.mpr
  rw [degree_eq_natDegree e]
  suffices g.natDegree = 0 by simp [this]
  by_contra ne
  have hn : derivative g ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ne
    have d := coeff_derivative g k
    rw [hz,coeff_zero,← Nat.cast_succ,← hk,← show g.natDegree = k+1 from hk,coeff_natDegree] at d
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr e)
      (small_cast (Nat.pos_of_ne_zero ne) a)) d.symm
  exact (natDegree_derivative_lt ne).not_ge (natDegree_le_of_dvd h hn)

lemma stable_coprime {a b u : Polynomial (ZMod p)} (h : IsCoprime a u)
    (f : a.natDegree < p) (z : a ≠ 0)
    (b₁ : EuclideanDomain.gcd a b ∣ u * derivative a)
    (b₂ : EuclideanDomain.gcd a b ∣ u * derivative b) : IsCoprime a b := by
  let g := EuclideanDomain.gcd a b
  have ha : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have hb : g ∣ b := EuclideanDomain.gcd_dvd_right _ _
  let s := EuclideanDomain.gcdA a b
  let t := EuclideanDomain.gcdB a b
  have e : g = a*s + b*t := EuclideanDomain.gcd_eq_gcd_ab a b
  have gn : g ≠ 0 := by intro eq;rw [eq,zero_dvd_iff] at ha;exact z ha
  have hd : g ∣ derivative g := by
    apply (h.of_isCoprime_of_dvd_left ha).dvd_of_dvd_mul_left
    have term {x y : Polynomial (ZMod p)} (hx : g ∣ x) (h' : g ∣ u*derivative x) :
        g ∣ u * derivative (x*y) := by
      rw [derivative_mul,mul_add,←mul_assoc]
      exact dvd_add (dvd_mul_of_dvd_left h' _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hx _) _)
    conv_rhs => rw [e,map_add,mul_add]
    exact dvd_add (term ha b₁) (term hb b₂)
  have ug := unit_of_slope gn ((natDegree_le_of_dvd ha z).trans_lt f) hd
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp ug
  rw [e] at hy
  exact ⟨s*y,t*y,by linear_combination hy⟩

theorem cop_low (hp : 96 < p) : IsCoprime (low p 0) (low p 1) := by
  have ho : p%2 = 1 := by
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  have nz : low p 0 ≠ 0 := by
    intro h
    have u := degree_low ho
    rw [h,natDegree_zero] at u
    omega
  apply stable_coprime (cop_edge ho) (low_deg _) nz
  · rw [mul_assoc,first_ode]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _) _
  rw [second_ode hp]
  exact dvd_mul_of_dvd_right (dvd_add
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)) _

lemma drop_square {R : Type} [Field R] {a b c u v : Polynomial R}
    (h : IsCoprime u v) (e : a*u^2+b*u*v+c*v^2 = 0)
    (k : c.natDegree < u.natDegree) : c=0 := by
  have t : u ∣ c*v^2 := ⟨-(a*u + b*v), by linear_combination e⟩
  have l := (h.pow_right (n:=2)).dvd_of_dvd_mul_right t
  exact by_contra fun hn => k.not_ge (natDegree_le_of_dvd l hn)

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

variable {R : Type} [CommRing R]

def sixTerm (a b c d e f : Polynomial R) : PowerSeries R :=
  (a:PowerSeries R) + (b:PowerSeries R)*H R 0 + (c:PowerSeries R)*H R 1 +
    (d:PowerSeries R)*H R 0 ^ 2 + (e:PowerSeries R)*H R 0*H R 1 + (f:PowerSeries R)*H R 1 ^ 2

lemma map_H {T : Type} [CommRing T] (j : R →+* T) (i : ℕ) :
    PowerSeries.map j (H R i) = H T i := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,term,term,w,w]
  split <;> simp

lemma map_six {T : Type} [CommRing T] (j : R →+* T) (a b c d e f : Polynomial R) :
    PowerSeries.map j (sixTerm a b c d e f) =
    sixTerm (a.map j) (b.map j) (c.map j) (d.map j) (e.map j) (f.map j) := by
  simp only [sixTerm,_root_.map_add,_root_.map_mul,_root_.map_pow,map_H,polynomial_map_coe]

lemma kill_linear {K : Type} [Field K] {b c u v : Polynomial K}
    (h : IsCoprime u v) (e : b*u+c*v = 0)
    (k : c.natDegree < u.natDegree) : b = 0 ∧ c = 0 := by
  have t : u ∣ c*v := ⟨-b, by linear_combination e⟩
  have l := h.dvd_of_dvd_mul_right t
  have hc : c = 0 := by_contra fun hn => k.not_ge (natDegree_le_of_dvd l hn)
  have hu : u ≠ 0 := by intro z;rw [z,natDegree_zero] at k;omega
  rw [hc,zero_mul,add_zero] at e
  exact ⟨(mul_eq_zero.mp e).resolve_right hu,hc⟩

lemma kill_quadratic {K : Type} [Field K] {d e f u v : Polynomial K}
    (h : IsCoprime u v) (z : d*u^2+e*u*v+f*v^2 = 0)
    (a : e.natDegree < u.natDegree) (b : f.natDegree < u.natDegree) :
    d=0 ∧ e=0 ∧ f=0 := by
  have hf := drop_square h z b
  have hu : u ≠ 0 := by intro j;rw [j,natDegree_zero] at a;omega
  rw [hf,zero_mul,add_zero] at z
  have hz : (d*u+e*v)*u = 0 := by linear_combination z
  obtain ⟨hd,he⟩ := kill_linear h ((mul_eq_zero.mp hz).resolve_right hu) a
  exact ⟨hd,he,hf⟩

lemma mod_indep {p : ℕ} [Fact p.Prime] (hp : 96 < p)
    {a b c d e f : Polynomial (ZMod p)} (ha : a.natDegree < p-1)
    (hb : b.natDegree < p-1) (hc : c.natDegree < p-1) (hd : d.natDegree < p-1)
    (he : e.natDegree < p-1) (hf : f.natDegree < p-1)
    (h : sixTerm a b c d e f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hz : p ≠ 0 := by omega
  have h2 : 2 < p := by omega
  have hodd : p%2 = 1 := by
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two h2.ne'
    omega
  let u := low p 0
  let v := low p 1
  have du : u.natDegree = p-1 := degree_low hodd
  have dv : v.natDegree < p := low_deg _
  have g : IsCoprime u v := cop_low hp
  have db : (b*u+c*v).natDegree < 2*p := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    exact max_lt ((natDegree_mul_le.trans_lt (by omega))) (natDegree_mul_le.trans_lt (by omega))
  have dc : (d*u^2+e*u*v+f*v^2).natDegree < 3*p := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    have i := natDegree_mul_le (p:=e) (q:=u)
    have j := natDegree_pow_le (p:=u) (n:=2)
    have k := natDegree_pow_le (p:=v) (n:=2)
    refine max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)) ?_
    all_goals exact natDegree_mul_le.trans_lt (by omega)
  have k := extract hp hz (show a.natDegree < p by omega) db dc (by
    unfold sixTerm at h
    rw [factor h2 0 hz,factor h2 1 hz] at h
    simp only [u,v,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_pow]
    linear_combination h)
  obtain ⟨hb',hc'⟩ := kill_linear g k.2.1 (by omega)
  obtain ⟨hd',he',hf'⟩ := kill_quadratic g k.2.2 (by omega) (by omega)
  exact ⟨k.1,hb',hc',hd',he',hf'⟩

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

lemma lift_zero (u : Polynomial ℤ) (n : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → n < p → u.map (Int.castRingHom (ZMod p)) = 0) : u=0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (n+(u.coeff i).natAbs+1)
  have e := congrArg (fun a : Polynomial (ZMod p) => a.coeff i) (h p prime (by omega))
  simp only [coeff_map,Int.coe_castRingHom,coeff_zero] at e
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have u' := Int.natAbs_dvd_natAbs.mpr dv
  have pos : 0 < (u.coeff i).natAbs := by omega
  have g := Nat.le_of_dvd pos u'
  omega

lemma integer_indep {a b c d e f : Polynomial ℤ}
    (h : sixTerm a b c d e f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  let n := 97 + a.natDegree + b.natDegree + c.natDegree + d.natDegree + e.natDegree + f.natDegree
  have u (p : ℕ) (pr : Nat.Prime p) (h' : n < p) :
      a.map (Int.castRingHom (ZMod p)) = 0 ∧ b.map (Int.castRingHom (ZMod p)) = 0 ∧
      c.map (Int.castRingHom (ZMod p)) = 0 ∧ d.map (Int.castRingHom (ZMod p)) = 0 ∧
      e.map (Int.castRingHom (ZMod p)) = 0 ∧ f.map (Int.castRingHom (ZMod p)) = 0 := by
    let _ : Fact p.Prime := ⟨pr⟩
    unfold n at h'
    have r := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) h
    rw [map_six,map_zero] at r
    refine mod_indep (by omega) ?_ ?_ ?_ ?_ ?_ ?_ r
    all_goals exact natDegree_map_le.trans_lt (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply lift_zero _ n <;> intro p pr hp <;> have := u p pr hp <;> tauto

lemma denom (u : Polynomial ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : Polynomial ℤ, v.map (Int.castRingHom ℚ) = C (d:ℚ) * u := by
  obtain ⟨d,h,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  refine ⟨d,mem_nonZeroDivisors_iff_ne_zero.mp h,
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) u,?_⟩
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ by rfl, e]
  ext i
  simp [zsmul_eq_mul]

lemma clear_all (s : Finset (Polynomial ℚ)) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ u ∈ s, ∃ v : Polynomial ℤ,
      v.map (Int.castRingHom ℚ) = C (d:ℚ) * u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨m,hm,v,e⟩ := denom u
    refine ⟨d*m,mul_ne_zero hd hm,?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨C d*v,by rw [Polynomial.map_mul,map_C,e,Int.cast_mul,_root_.map_mul,mul_assoc]; rfl⟩
    obtain ⟨x,hx⟩ := h w hw
    refine ⟨C m*x,?_⟩
    rw [Polynomial.map_mul,map_C,hx,Int.cast_mul,_root_.map_mul]
    simp only [Int.coe_castRingHom]
    ring

end
end BinPeriod

namespace BinPeriod
open Finset Polynomial
noncomputable section

/-- The two series with coefficients centralBinom(k)^2 and
k*centralBinom(k)^2 at degree 2k have no nontrivial quadratic
relation over the polynomial ring in the length variable. -/
theorem independent {a b c d e f : Polynomial ℚ}
    (h : sixTerm a b c d e f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  classical
  obtain ⟨r,hr,l⟩ := clear_all {a,b,c,d,e,f}
  obtain ⟨a',ha⟩ := l a (by simp)
  obtain ⟨b',hb⟩ := l b (by simp)
  obtain ⟨c',hc⟩ := l c (by simp)
  obtain ⟨d',hd⟩ := l d (by simp)
  obtain ⟨e',he⟩ := l e (by simp)
  obtain ⟨f',hf⟩ := l f (by simp)
  have e₁ : sixTerm a' b' c' d' e' f' = 0 := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) (fun u v huv => Int.cast_injective (α:=ℚ) huv)
    rw [map_six,map_zero,ha,hb,hc,hd,he,hf]
    unfold sixTerm at *
    simp only [Polynomial.coe_mul,Polynomial.coe_C]
    linear_combination PowerSeries.C (r:ℚ)*h
  obtain ⟨ua,ub,uc,ud,ue,uf⟩ := integer_indep e₁
  have clear (u : Polynomial ℚ) (v : Polynomial ℤ) (hv : v = 0)
      (hm : v.map (Int.castRingHom ℚ) = C (r:ℚ) * u) : u=0 := by
    rw [hv,Polynomial.map_zero] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (by simp [hr])
  exact ⟨clear a a' ua ha,clear b b' ub hb,clear c c' uc hc,
    clear d d' ud hd,clear e e' ue he,clear f f' uf hf⟩

end
end BinPeriod

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

open PowerSeries

lemma series_H (i : ℕ) :
    E (fun k => (k:ℚ)^i * V 0 k) = BinPeriod.H ℚ i := by
  apply PowerSeries.ext
  intro n
  rw [cfE,BinPeriod.term,BinPeriod.w]
  split
  · next h =>
      have e : 2*(n/2)=n := by omega
      simp only [V,bin,e,Nat.add_zero,pow_two]
  rfl

lemma HA : BinPeriod.H ℚ 0 = A := by simpa [A] using (series_H 0).symm
lemma HD : BinPeriod.H ℚ 1 = D := by simpa [D] using (series_H 1).symm

def spread (p : Vertex) := max p.1 p.2 - wall p
def leadL (p : Vertex) :=
  if p.1=p.2 then 2*wval (wall p) else headL (max p.1 p.2) (wall p)
def leadN (p : Vertex) := top p.1 p.2

lemma spread_le (p : Vertex) : spread p ≤ rad p := by unfold spread rad;omega

lemma leadL_ne (p : Vertex) : leadL p ≠ 0 := by
  unfold leadL headL wval
  have c := Nat.choose_pos (show wall p ≤ max p.1 p.2 + 1 by unfold wall;omega)
  split <;> positivity

lemma leadN_ne (p : Vertex) : leadN p ≠ 0 := by
  unfold leadN top
  have e : ((p.1+1).factorial:ℚ) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr e) (by positivity)) (by positivity)

lemma seed_all (p : Vertex) :
    Seed ((X:F)^(rad p+4)*U p) (leadN p) (2*wall p+2) (leadL p) := by
  rcases p with ⟨a,b⟩
  rcases le_total b a with h|h
  · simpa only [rad,U,leadN,leadL,wall,min_eq_right h,max_eq_left h,J,Entry] using entry a b h
  have e := entry b a h
  rw [Entry,J_symm,top_symm] at e
  simpa only [rad,U,leadN,leadL,wall,min_eq_left h,max_eq_right h,J,eq_comm (a:=b) (b:=a)] using e

def weighted (R : ℕ) (p : Vertex) := (X:F)^(R+4) * U p

lemma project (R : ℕ) (p : Vertex) (h : rad p ≤ R) :
    ∃ l m n : P, weighted R p = (l:F) + (m:F)*BinPeriod.H ℚ 0 + (n:F)*BinPeriod.H ℚ 1 ∧
      Starts (l:F) (R+2-spread p) (leadL p) ∧ Starts (n:F) (R-rad p) (leadN p) := by
  obtain ⟨l,⟨m,n,e,v⟩,s⟩ := seed_all p
  let k := R-rad p
  refine ⟨Polynomial.X^k*l,Polynomial.X^k*m,Polynomial.X^k*n,?_,?_,?_⟩
  · rw [weighted,HA,HD,show R+4=k+(rad p+4) by unfold k;omega,pow_add,mul_assoc,e]
    simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    ring
  · rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,
      show R+2-spread p=k+(2*wall p+2) by unfold k spread;unfold rad wall at *;omega]
    exact times_X s k
  · have st : Starts (n:F) 0 (leadN p) :=
      ⟨by intro u hu;omega,by rw [cf,Polynomial.coeff_coe];exact v⟩
    rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    simpa only [add_zero] using times_X st k

def signal (S : Finset Vertex) := ∑ p ∈ S, (U p)^2

lemma measured {S : Finset Vertex} {f : Vertex → Bool} (h : ∀ v, f v = true ↔ v ∈ S) :
    reading f 1 = signal S := by
  obtain ⟨V,W,ho,hz,hs,h₀,hm⟩ := counts f
  apply PowerSeries.ext
  intro n
  let B := S ∪ Iic ((n,n):Vertex)
  have incl (u : Vertex) (hu : u.1+u.2 ≤ n) : u ∈ B := by
    exact mem_union_right _ (mem_Iic.mpr (show u ≤ (n,n) from ⟨by dsimp;omega,by dsimp;omega⟩))
  have a := gram hz hs h₀ hm n 0 0 B incl
  rw [sum_comm] at a
  rw [reading,coeff_mk,← ho,← a,signal,map_sum]
  have sub : S ⊆ B := subset_union_left
  rw [← sum_subset sub (f:=fun v => ∑ d ∈ range (n+1),
      if f v then W d 0 v * W (n-d) 0 v else 0) (by
        intro v _ hv
        simp [h,hv])]
  refine sum_congr rfl fun v hv => ?_
  have hw (m : ℕ) : W m 0 v = K m v (0,0) := plain hz hs h₀ m v
  rw [pow_two,cfMul]
  simp only [h,hv,if_true,U,cfG,hw]

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

variable {S T : Finset Vertex}

lemma sum_coe_sq (S : Finset Vertex) (l : Vertex → P) :
    (↑(∑ p ∈ S, (l p)^2) : F) = ∑ p ∈ S, (l p:F)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx,Polynomial.coe_add,Polynomial.coe_pow,ih]

def code (p : Vertex) : ℕ × ℕ := (rad p,wall p)

lemma code_iff {p q : Vertex} : code p = code q ↔ Fold p q := by
  constructor
  · intro h
    exact fold_coords (congrArg Prod.fst h) (congrArg Prod.snd h)
  rintro (rfl|rfl)
  · rfl
  simp [code,rad,wall,add_comm,min_comm]

def folded (S : Finset Vertex) := S.val.map code

lemma folded_erase {x : Vertex} (h : x ∈ S) :
    folded S = code x ::ₘ folded (S.erase x) := by
  change S.val.map code = code x ::ₘ (S.val.erase x).map code
  rw [← Multiset.map_cons, Multiset.cons_erase (show x ∈ S.val from h)]

lemma glue {p q : Vertex} (hp : p ∈ S) (hq : q ∈ T) (a : Fold p q)
    (b : folded (S.erase p) = folded (T.erase q)) : folded S = folded T := by
  rw [folded_erase hp,folded_erase hq,code_iff.mpr a,b]

lemma cancel_one {p q : Vertex} (e : signal S = signal T)
    (hp : p ∈ S) (hq : q ∈ T) (f : Fold p q) :
    signal (S.erase p) = signal (T.erase q) := by
  unfold signal at *
  apply add_right_cancel (b:=U q^2)
  rw [← f.sameU,sum_erase_add _ _ hp,f.sameU,sum_erase_add _ _ hq,e]

/-- The total binomial readings of orders 1 through k.
    Order zero, the number of walks, is independent of the marking. -/
def readings (k : ℕ) (f g : Vertex → Bool) : Prop :=
  ∀ n i : ℕ, 1 ≤ i → i ≤ k →
    ((walkSums f (2*n) (0,0)).map (fun s => (s.choose i : ℚ))).sum =
    ((walkSums g (2*n) (0,0)).map (fun s => (s.choose i : ℚ))).sum

lemma equal_series {k : ℕ} (h : readings k f g) (i : ℕ) (h1 : 1 ≤ i) (hk : i ≤ k) :
    reading f i = reading g i := by
  apply PowerSeries.ext
  intro n
  by_cases even : ∃ k, n = 2*k
  · obtain ⟨k, rfl⟩ := even
    simpa only [reading, PowerSeries.coeff_mk] using h k i h1 hk
  have zero (u : Vertex → Bool) : walkSums u n (0,0) = 0 := by
    by_contra hn
    obtain ⟨k,hk⟩ := impossible hn
    exact even ⟨k,by simpa [len] using hk⟩
  simp [reading, zero]

lemma audible {k : ℕ} (hf : ∀ v, f v = true ↔ v ∈ S) (hg : ∀ v, g v = true ↔ v ∈ T)
    (h : readings k f g) (a : 1 ≤ k) : signal S = signal T := by
  rw [← measured hf,← measured hg,equal_series h 1 le_rfl a]

end
end OuterWalk

namespace BinPeriod
open Finset Polynomial
noncomputable section

lemma mixed_ends {a b c d e f u v w i j k : Polynomial ℚ}
    (h : sixTerm a b c d e f = sixTerm u v w i j k) : a = u ∧ c = w := by
  have e₁ : sixTerm (a-u) (b-v) (c-w) (d-i) (e-j) (f-k) = 0 := by
    unfold sixTerm at *
    simp only [Polynomial.coe_sub]
    linear_combination h
  obtain ⟨s,_,t,_,_,_⟩ := independent e₁
  exact ⟨sub_eq_zero.mp s,sub_eq_zero.mp t⟩

theorem mixed_squares {ι : Type} (S : Finset ι) (u : ι → PowerSeries ℚ)
    (l m n : ι → Polynomial ℚ)
    (h : ∀ i ∈ S, u i = (l i:PowerSeries ℚ) + (m i:PowerSeries ℚ)*H ℚ 0 +
      (n i:PowerSeries ℚ)*H ℚ 1) :
    ∃ b d e f, ∑ i ∈ S, (u i)^2 =
      sixTerm (∑ i ∈ S, (l i)^2) b (2*∑ i ∈ S, l i*n i) d e f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp [sixTerm]⟩
  | @insert i T hi ih =>
    obtain ⟨b,d,e,f,eq⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨b+2*l i*m i,d+(m i)^2,e+2*m i*n i,f+(n i)^2,?_⟩
    simp only [sum_insert hi,eq,h i (mem_insert_self _ _),sixTerm]
    simp only [← one_add_one_eq_two (R:=Polynomial ℚ),Polynomial.coe_add,Polynomial.coe_mul,
      Polynomial.coe_pow,Polynomial.coe_one]
    ring

end
end BinPeriod

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

variable {S T : Finset Vertex}

def high (x : Vertex) := max x.1 x.2

lemma high_le (x : Vertex) : high x ≤ rad x := by unfold high rad;omega

lemma mixed_terms (R : ℕ) (h : ∀ x ∈ S, rad x ≤ R) :
    ∃ l n : Vertex → P,
    (∀ p ∈ S, Starts (l p:F) (R+2-spread p) (leadL p)) ∧
    (∀ p ∈ S, Starts (n p:F) (R-rad p) (leadN p)) ∧
    ∃ b d e f, ((PowerSeries.X:F)^(R+4))^2 * signal S =
      BinPeriod.sixTerm (∑ p ∈ S, (l p)^2) b (2*∑ p ∈ S, l p*n p) d e f := by
  choose! l m n a using fun x hx => project R x (h x hx)
  obtain ⟨b,d,e,f,t⟩ := BinPeriod.mixed_squares S (weighted R) l m n (fun x hx => (a x hx).1)
  refine ⟨l,n,fun p hp => (a p hp).2.1,fun p hp => (a p hp).2.2,b,d,e,f,?_⟩
  simp only [weighted,mul_pow,← mul_sum] at t
  exact t

lemma sum_coe_mul (S : Finset Vertex) (l n : Vertex → P) :
    (↑(∑ p ∈ S, l p*n p) : F) = ∑ p ∈ S, (l p:F)*(n p:F) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx,Polynomial.coe_add,Polynomial.coe_mul,ih]

lemma read_top {F₁ F₂ : Vertex → F} {u : Vertex → ℚ} {m : Vertex → ℕ} {a R : ℕ}
    (h : ∀ p ∈ S, Starts (F₁ p) (R - 2*m p) (u p))
    (k : ∀ p ∈ T, Starts (F₂ p) (R - 2*m p) (u p))
    (e : ∑ p ∈ S, F₁ p = ∑ p ∈ T, F₂ p)
    (bound : ∀ p ∈ S ∪ T, m p ≤ a) (le : 2*a ≤ R) :
    ∑ p ∈ S with m p = a, u p = ∑ p ∈ T with m p = a, u p := by
  have side (U : Finset Vertex) (f : Vertex → F)
      (st : ∀ p ∈ U, Starts (f p) (R - 2*m p) (u p)) (b : U ⊆ S ∪ T) :
      cf (R-2*a) (∑ p ∈ U, f p) = ∑ p ∈ U with m p = a, u p := by
    rw [map_sum,sum_filter]
    refine sum_congr rfl fun p hp => ?_
    have l := bound p (b hp)
    split
    · next eq => rw [← eq];exact (st p hp).2
    exact (st _ hp).1 _ (by omega)
  rw [← side S _ h subset_union_left,e,side T _ k subset_union_right]

/-- The diagonal of largest spread and the row of largest coordinate
    have separate weighted identities, with no shape constraints. -/
theorem slices (e : signal S = signal T) {d a : ℕ}
    (hd : ∀ p ∈ S ∪ T, spread p ≤ d) (ha : ∀ p ∈ S ∪ T, high p ≤ a)
    (hd' : d ≤ (S ∪ T).sup rad) (ha' : a ≤ (S ∪ T).sup rad) :
    (∑ p ∈ S with spread p = d, leadL p ^2) =
      (∑ p ∈ T with spread p = d, leadL p ^2) ∧
    (∑ p ∈ S with high p = a, leadL p * leadN p) =
      (∑ p ∈ T with high p = a, leadL p * leadN p) := by
  let R := (S ∪ T).sup rad
  have r (p) (hp : p ∈ S ∪ T) : rad p ≤ R := le_sup hp
  obtain ⟨l,n,hl,hn,b,c,x,y,h⟩ := mixed_terms R (fun p hp => r p (mem_union_left T hp))
  obtain ⟨k,m,hk,hm,i,j,v,w,g⟩ := mixed_terms R (fun p hp => r p (mem_union_right S hp))
  rw [e] at h
  obtain ⟨pl,pn⟩ := BinPeriod.mixed_ends (h.symm.trans g)
  have pl' := congrArg (fun z : P => (z:F)) pl
  have pn' := congrArg (fun z : P => (z:F)) (mul_left_cancel₀ (by norm_num : (2:P) ≠ 0) pn)
  simp only [sum_coe_sq] at pl'
  simp only [sum_coe_mul] at pn'
  have order (p) (hp : p ∈ S ∪ T) :
      R+2-spread p + (R-rad p) = 2*R+2-2*high p := by
    have hh := r _ hp
    unfold spread wall high rad at *
    omega
  constructor
  · apply read_top (R:=2*R+4) _ _ pl' hd (by unfold R;omega)
    · intro p hp
      rw [show 2*R+4-2*spread p = R+2-spread p + (R+2-spread p) by omega]
      exact (hl p hp).sq
    intro p hp
    rw [show 2*R+4-2*spread p = R+2-spread p + (R+2-spread p) by omega]
    exact (hk p hp).sq
  apply read_top (R:=2*R+2) _ _ pn' ha (by unfold R;omega)
  · intro p hp
    rw [← order _ (mem_union_left T hp)]
    exact (hl _ hp).mul (hn _ hp)
  intro p hp
  rw [← order _ (mem_union_right S hp)]
  exact (hk _ hp).mul (hm _ hp)

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

variable {S T : Finset Vertex} {r : Vertex → ℕ} {u w : Vertex → ℚ}

lemma geometric_low
    (pos : ∀ x ∈ S, 0 < w x)
    (jump : ∀ x ∈ S, ∀ y ∈ S, r x < r y → 3*w x ≤ w y)
    (size : ∀ x ∈ S, |∑ y ∈ S with r y = r x, u y| ≤ 2*w x)
    (x : Vertex) (hx : x ∈ S) :
    |∑ y ∈ S with r y < r x, u y| < w x := by
  suffices ∀ n : ℕ, ∀ a ∈ S, r a = n → |∑ y ∈ S with r y < r a, u y| < w a from
    this _ _ hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha e
    let B := S.filter fun y => r y < r a
    by_cases h : B.Nonempty
    · obtain ⟨b,hb,highest⟩ := exists_max_image B r h
      obtain ⟨hb',lt⟩ := mem_filter.mp hb
      have j := ih (r b) (by omega) b hb' rfl
      have split :
          (∑ y ∈ S with r y < r a, u y) =
            (∑ y ∈ S with r y < r b, u y) + (∑ y ∈ S with r y = r b, u y) := by
        rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
        refine sum_congr rfl fun y hy => ?_
        have hle (l : r y < r a) := highest y (mem_filter.mpr ⟨hy,l⟩)
        split_ifs <;> first | omega | simp_all only [add_zero,zero_add]
      rw [split]
      apply lt_of_le_of_lt (abs_add_le ..)
      linarith [size b hb',jump b hb' a ha lt]
    change |∑ y ∈ B, u y| < w a
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,abs_zero]
    exact pos _ ha

lemma geometric_nonzero (hn : S.Nonempty)
    (pos : ∀ x ∈ S, 0 < w x)
    (jump : ∀ x ∈ S, ∀ y ∈ S, r x < r y → 3*w x ≤ w y)
    (size : ∀ x ∈ S, w x ≤ |∑ y ∈ S with r y = r x, u y| ∧
      |∑ y ∈ S with r y = r x, u y| ≤ 2*w x) :
    ∑ y ∈ S, u y ≠ 0 := by
  obtain ⟨a,ha,top⟩ := exists_max_image S r hn
  have sm := geometric_low pos jump (fun x hx => (size x hx).2) a ha
  have eq :
      (∑ y ∈ S with r y < r a, u y) + (∑ y ∈ S with r y = r a, u y) = ∑ y ∈ S, u y := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rcases (top _ hy).eq_or_lt with h|h
    · simp [h]
    simp [h,h.ne]
  intro z
  rw [add_eq_zero_iff_eq_neg.mp (eq.trans z),abs_neg] at sm
  exact (sm.not_ge (size _ ha).1)

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

variable {S T : Finset Vertex} {r : Vertex → ℕ} {u w : Vertex → ℚ}

def separate (S T : Finset Vertex) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ¬ Fold x y

lemma separate.flip (s : separate S T) : separate T S :=
  fun x hx y hy k => s y hy x hx k.symm

lemma folded_size {x : Vertex} (h : ∀ y ∈ S, Fold x y) :
    S.card ≤ 2 ∧ (x.1=x.2 → S.card ≤ 1) := by
  have sub : S ⊆ {x,x.swap} := by
    intro y hy
    simp only [mem_insert,mem_singleton]
    exact (h _ hy).symm
  have eq := card_le_card sub
  refine ⟨eq.trans card_le_two,?_⟩
  intro t
  have j : x.swap=x := Prod.ext t.symm t
  simpa [j] using eq

lemma group_bound {B : Finset Vertex} {x : Vertex} (hx : x ∈ B)
    (hu : ∀ y ∈ B, Fold x y ∧ u y = u x)
    (ht : 0 < w x) (h : w x ≤ |u x| ∧ |u x| ≤ 2*w x ∧ (x.1 ≠ x.2 → |u x| = w x)) :
    w x ≤ |∑ y ∈ B, u y| ∧ |∑ y ∈ B, u y| ≤ 2*w x := by
  have c := folded_size (S:=B) (x:=x) (fun y hy => (hu y hy).1)
  have cp := card_pos.mpr (show B.Nonempty from ⟨x,hx⟩)
  rw [sum_congr rfl (g:=fun _ => u x) (fun y hy => (hu _ hy).2),sum_const,nsmul_eq_mul,
    abs_mul,Nat.abs_cast]
  by_cases a : x.1=x.2
  · rw [show B.card=1 by have := c.2 a;omega,Nat.cast_one,one_mul]
    exact ⟨h.1,h.2.1⟩
  rw [h.2.2 a]
  rcases (show B.card=1 ∨ B.card=2 by omega) with e|e <;> rw [e] <;> norm_num <;> linarith

/-- On the line selected by one of the extreme coefficients, each rank
    consists of at most two reflected sites, necessarily on one side. -/
lemma line_no_cancel
    (sep : separate S T) (hn : (S ∪ T).Nonempty)
    (pos : ∀ x ∈ S ∪ T, 0 < w x)
    (jump : ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, r x < r y → 3*w x ≤ w y)
    (row : ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, r y = r x → Fold x y ∧ u y = u x)
    (size : ∀ x ∈ S ∪ T, w x ≤ |u x| ∧ |u x| ≤ 2*w x ∧ (x.1 ≠ x.2 → |u x| = w x)) :
    ∑ y ∈ S, u y ≠ ∑ y ∈ T, u y := by
  let v (y : Vertex) := if y ∈ S then u y else -u y
  have av (y) : |v y| = |u y| := by simp [v,apply_ite abs]
  have dis : Disjoint S T := disjoint_left.mpr fun x hx j => sep _ hx _ j (Or.inl rfl)
  have e : ∑ y ∈ S ∪ T, v y = ∑ y ∈ S, u y - ∑ y ∈ T, u y := by
    rw [sum_union dis,sub_eq_add_neg,← sum_neg_distrib]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun y hy => if_pos hy
    exact sum_congr rfl fun y hy => if_neg (fun l => disjoint_left.mp dis l hy)
  intro eq
  apply geometric_nonzero (u:=v) hn pos jump _ (by rw [e,eq,sub_self])
  intro x hx
  refine group_bound (mem_filter.mpr ⟨hx,rfl⟩) ?_ (pos _ hx) (by rw [av];exact size _ hx)
  intro y hy
  obtain ⟨hy,er⟩ := mem_filter.mp hy
  obtain ⟨f,g⟩ := row x hx y hy er
  refine ⟨f,?_⟩
  have ey : y ∈ S ↔ x ∈ S := by
    constructor
    · intro l
      exact (mem_union.mp hx).resolve_right (fun k => sep y l x k f.symm)
    intro l
    exact (mem_union.mp hy).resolve_right (fun k => sep x l y k f)
  simp only [v,g,ey]

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

variable {x y : Vertex}

lemma low_hi (x : Vertex) : wall x ≤ high x := by unfold wall high;omega

lemma same_pos (a : high x = high y) (b : wall x = wall y) : Fold x y := by
  apply fold_coords _ b
  unfold high at a
  unfold wall at b
  unfold rad
  omega

lemma normalizeL (x : Vertex) :
    leadL x = (if spread x = 0 then 2 else 1) * headL (high x) (wall x) := by
  unfold leadL spread high wall
  by_cases a : x.1=x.2
  · simp [a,head_diag]
  rw [if_neg a,if_neg (by omega),one_mul]

lemma normalizeN (x : Vertex) : leadN x = top (high x) (wall x) := by
  unfold leadN high wall
  rcases le_total x.1 x.2 with h|h
  · rw [min_eq_left h,max_eq_right h,top_symm]
  rw [max_eq_left h,min_eq_right h]

lemma head_abs (a b : ℕ) : |headL a b| = ((a+1).choose b : ℚ)/4 := by
  simp [headL,abs_div,abs_mul,abs_pow]

lemma head_step_sq (d b : ℕ) (h : b ≤ d) :
    3 * (headL (b+d) b)^2 ≤ (headL (b+1+d) (b+1))^2 := by
  rw [← sq_abs,← sq_abs (headL (b+1+d) _),head_abs,head_abs]
  have e : 2 * (b+d+1).choose b ≤ (b+1+d+1).choose (b+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
    rw [show b+1+d+1=b+d+1+1 by omega,← Nat.add_one_mul_choose_eq]
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have f : 2 * ((b+d+1).choose b:ℚ) ≤ ((b+1+d+1).choose (b+1):ℚ) := by exact_mod_cast e
  nlinarith [sq_nonneg ((b+d+1).choose b:ℚ),
    pow_le_pow_left₀ (by positivity) f 2]

lemma band_ratio {d b c : ℕ} (h : b < c) (k : c ≤ d+1) :
    3 * (headL (b+d) b)^2 ≤ (headL (c+d) c)^2 := by
  induction c, h using Nat.le_induction with
  | base => exact head_step_sq _ _ (by omega)
  | succ c hc ih =>
    exact (ih (by omega)).trans (by linarith [sq_nonneg (headL (c+d) c),head_step_sq d c (by omega)])

lemma grow_L (h : spread x = spread y) (l : wall x < wall y)
    (u : high y ≤ 2*spread y+1) : 3 * leadL x ^2 ≤ leadL y ^2 := by
  have v (p : Vertex) : high p = wall p + spread p := by unfold high spread wall;omega
  have k : wall y ≤ spread y+1 := by have := v y;omega
  rw [normalizeL,normalizeL,v x,v y,h,mul_pow,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (band_ratio l k) (sq_nonneg _)

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

def mix (a b : ℕ) := |headL a b * top a b|

lemma mix_pos {a b : ℕ} (u : b ≤ a) : 0 < mix a b := by
  rw [mix,abs_mul,head_abs]
  have h := Nat.choose_pos (show b ≤ a+1 by omega)
  have l : top a b ≠ 0 := leadN_ne (a,b)
  exact mul_pos (by positivity) (abs_pos.mpr l)

lemma mix_eq (a b : ℕ) : mix a b =
    ((a+1).choose b : ℚ)/4 * (((a+1).factorial:ℚ)*(b+1).factorial/(4*(a+b+3).factorial)) := by
  rw [mix,abs_mul,head_abs,top,neg_mul,neg_div,abs_neg,abs_of_pos (by positivity)]

lemma mix_step {a b : ℕ} (h : b < a) :
    (((b:ℚ)+1)*(a+b+4)) * mix a (b+1) = ((b:ℚ)+2)*(a+1-b)*mix a b := by
  have t := congrArg (Nat.cast (R:=ℚ)) (Nat.choose_succ_right_eq (a+1) b)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at t
  push_cast at t
  rw [mix_eq,mix_eq,Nat.factorial_succ (b+1),
    show a+(b+1)+3=a+b+3+1 by omega,Nat.factorial_succ (a+b+3)]
  push_cast
  have e : (a:ℚ)+(b:ℚ)+3+1 = a+b+4 := by ring
  rw [e]
  field_simp
  linear_combination ((b:ℚ)+2)*t

lemma mix_small {a b : ℕ} (h : b < a) (l : a+2 ≤ 2*b) :
    3 * mix a (b+1) ≤ mix a b := by
  have u : (a:ℚ)+2 ≤ 2*b := by exact_mod_cast l
  have j : 3*((b:ℚ)+2)*(a+1-b) ≤ ((b:ℚ)+1)*(a+b+4) := by
    nlinarith [mul_nonneg (show 0 ≤ (2:ℚ)*b - (a+2) by linarith)
      (show 0 ≤ (2:ℚ)*b+5 by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((b:ℚ)+1)*(a+b+4))
  rw [mul_left_comm _ (3:ℚ),mix_step h,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right j (mix_pos h.le).le

lemma mix_ratio {a b c : ℕ} (l : a+2 ≤ 2*b) (h : b < c) (u : c ≤ a) :
    3 * mix a c ≤ mix a b := by
  induction c, h using Nat.le_induction with
  | base => exact mix_small u l
  | succ c hc ih =>
    exact (mix_small u (by omega)).trans (by linarith [ih (by omega),mix_pos (show c ≤ a by omega)])

lemma mix_size (x : Vertex) :
    let m := mix (high x) (wall x)
    m ≤ |leadL x * leadN x| ∧ |leadL x * leadN x| ≤ 2*m ∧
      (x.1 ≠ x.2 → |leadL x * leadN x| = m) := by
  dsimp only
  rw [normalizeL, normalizeN,mul_assoc]
  have u := mix_pos (low_hi x)
  split
  · next h =>
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)]
      change _ ≤ 2*mix _ _ ∧ 2*mix (high x) (wall x) ≤ _ ∧ _
      exact ⟨by linarith,le_rfl,fun ne => by unfold spread wall at h;omega⟩
  rw [one_mul]
  exact ⟨le_rfl,by unfold mix at *;linarith,fun _ => rfl⟩

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

variable {S T : Finset Vertex} {a d : ℕ}

lemma line_L (s : separate S T) (n : (S ∪ T).Nonempty)
    (bound : ∀ x ∈ S ∪ T, spread x = d ∧ high x ≤ 2*d+1) :
    ∑ y ∈ S, leadL y ^2 ≠ ∑ y ∈ T, leadL y ^2 := by
  apply line_no_cancel (w:=fun x => leadL x ^2) (r:=wall) s n
  · exact fun x _ => sq_pos_of_ne_zero (leadL_ne x)
  · intro x hx y hy k
    exact grow_L ((bound x hx).1.trans (bound y hy).1.symm) k
      (by rw [(bound y hy).1];exact (bound y hy).2)
  · intro x hx y hy k
    have dxy := (bound x hx).1.trans (bound y hy).1.symm
    have h : high x = high y := by
      have a := low_hi x;have b := low_hi y
      unfold high at a b ⊢; unfold spread at dxy;omega
    exact ⟨same_pos h k.symm,by rw [normalizeL, normalizeL x,dxy,h,k]⟩
  intro x _
  rw [abs_of_nonneg (sq_nonneg _)]
  exact ⟨le_rfl,by linarith [sq_nonneg (leadL x)],fun _ => rfl⟩

lemma line_mix (s : separate S T) (n : (S ∪ T).Nonempty)
    (bound : ∀ x ∈ S ∪ T, high x = a ∧ a+2 ≤ 2*wall x) :
    ∑ y ∈ S, leadL y * leadN y ≠ ∑ y ∈ T, leadL y * leadN y := by
  apply line_no_cancel (w:=fun x => mix (high x) (wall x)) (r:=spread) s n
  · exact fun x _ => mix_pos (low_hi x)
  · intro x hx y hy k
    obtain ⟨u,_⟩ := bound x hx
    obtain ⟨v,l⟩ := bound y hy
    rw [u,v]
    have w := low_hi x
    apply mix_ratio l _ (w.trans u.le)
    unfold spread at k
    unfold high at u v
    omega
  · intro x hx y hy k
    have h := (bound x hx).1.trans (bound y hy).1.symm
    have l : wall x = wall y := by
      have a' := low_hi x;have b' := low_hi y
      unfold high at h a' b';unfold spread at k;omega
    exact ⟨same_pos h l,by rw [normalizeL,normalizeL x,normalizeN,normalizeN x,h,l,k]⟩
  exact fun x _ => mix_size x

lemma pick_line (m : Vertex → ℕ) (n : (S ∪ T).Nonempty) :
    ((S.filter fun x => m x = (S ∪ T).sup m) ∪
      (T.filter fun x => m x = (S ∪ T).sup m)).Nonempty := by
  obtain ⟨x,hx,e⟩ := sup_mem_of_nonempty (s:=S ∪ T) (f:=m) n
  rw [← filter_union]
  exact ⟨x,mem_filter.mpr ⟨hx,e⟩⟩

lemma apart_filter (s : separate S T) (c : Vertex → Prop) [DecidablePred c] :
    separate (S.filter c) (T.filter c) := by
  intro x hx y hy
  exact s x (mem_filter.mp hx).1 y (mem_filter.mp hy).1

/-- Two different leading terms cover complementary shapes.
    The diagonal duplication is essential in the second case. -/
theorem no_separation (e : signal S = signal T) (n : (S ∪ T).Nonempty)
    (s : separate S T) : False := by
  let d := (S ∪ T).sup spread
  let a := (S ∪ T).sup high
  have hd (p) (hp : p ∈ S ∪ T) : spread p ≤ d := le_sup hp
  have ha (p) (hp : p ∈ S ∪ T) : high p ≤ a := le_sup hp
  obtain ⟨l,m⟩ := slices e hd ha (Finset.sup_le fun p hp => (spread_le p).trans (le_sup hp))
    (Finset.sup_le fun p hp => (high_le p).trans (le_sup hp))
  by_cases k : a ≤ 2*d+1
  · refine line_L (d:=d) (apart_filter s _) (pick_line spread n) ?_ l
    intro x hx
    rw [← filter_union] at hx
    obtain ⟨h,u⟩ := mem_filter.mp hx
    exact ⟨u,(ha _ h).trans k⟩
  refine line_mix (a:=a) (apart_filter s _) (pick_line high n) ?_ m
  intro x hx
  rw [← filter_union] at hx
  obtain ⟨h,u⟩ := mem_filter.mp hx
  have v := hd x h
  change high x = a at u
  unfold high at u
  unfold spread at v
  exact ⟨u,by omega⟩

/-- Arbitrary finite supports are determined up to independent
    reflection of the individual points, with multiplicities. -/
theorem recover (e : signal S = signal T) : folded S = folded T := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases hn : (S ∪ T).Nonempty
    · have h : ¬ separate S T := no_separation e hn
      unfold separate at h
      push Not at h
      obtain ⟨p,hp,q,hq,k⟩ := h
      exact glue hp hq k (ih _ (erase_ssubset hp) (cancel_one e hp hq k))
    have h := Finset.union_eq_empty.mp (not_nonempty_iff_eq_empty.mp hn)
    rw [h.1,h.2]

theorem finite_folds {f g : Vertex → Bool}
    (hf : ∀ v, f v = true ↔ v ∈ S) (hg : ∀ v, g v = true ↔ v ∈ T)
    (h : readings 1 f g) : folded S = folded T :=
  recover (audible hf hg h le_rfl)

end
end OuterWalk

namespace OuterWalk
open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2 CornerSeries TwinWalk
noncomputable section

variable {S T : Finset Vertex} {f g : Vertex → Bool}

def orbit (v : Vertex) (c : ℕ × ℕ) : ℕ :=
  if c = code v then (if v = v.swap then 2 else 1) else 0

lemma orbit_at (v p : Vertex) :
    orbit v (code p) = (if p=v then 1 else 0) + (if p=v.swap then 1 else 0) := by
  simp only [orbit,code_iff,Fold]
  split_ifs <;> first | rfl | grind

lemma orbit_sum (hf : ∀ v, f v = true ↔ v ∈ S) (v : Vertex) :
    ((folded S).map (orbit v)).sum = (f v).toNat + (f v.swap).toNat := by
  rw [folded,Multiset.map_map]
  change ∑ p ∈ S, orbit v (code p) = _
  simp only [orbit_at,sum_add_distrib,sum_ite_eq']
  have t (p : Vertex) : (if p ∈ S then 1 else 0 : ℕ) = (f p).toNat := by
    simp only [← hf p]
    cases f p <;> rfl
  rw [t,t]

/-- Pointwise version of finite folded recovery. -/
theorem pointwise (hf : ∀ v, f v = true ↔ v ∈ S) (hg : ∀ v, g v = true ↔ v ∈ T)
    (h : readings 1 f g) (v : Vertex) :
    (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat := by
  rw [← orbit_sum hf,← orbit_sum hg,finite_folds hf hg h]

end
end OuterWalk

theorem OuterWalk.all_finite : OMA.R_mo_462058_R2_H2_R1.H1 := by
  intro f g S T hf hg _ _ _ _ _ obs v
  exact OuterWalk.pointwise hf hg (fun n i _ _ => by rw [obs n]) v

theorem OMA.solution : OMA.R_mo_462058_R2_H2_R1.H1 := OuterWalk.all_finite

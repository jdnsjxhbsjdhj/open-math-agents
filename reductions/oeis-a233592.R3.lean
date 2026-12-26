import OMAStatements.S_oeis_a233592

/-!
# A233592: an integer test for a late constant tail

Source: https://oeis.org/A233592, conjecture of Stanislav Sykora
Statement: Sudharsan Rajendiran (#87575)
Credit: @MonMothma1ABY

Let q be the terminal digit, c and j the coprime scales such that
q(q+4) = c²D and k = j²D. Put m = floor(sqrt k). If the tail starts
late, its first fixed quotient forces q to exceed twice the digit two
positions earlier by at least two. The estimate works for odd q as well.

Consequently s = j(q+2) - cm satisfies 2j < s < c. With W = s(q+2)-2j
the interval (cm(q+1)/W, cm(q+2)/W] contains no positive integer up to q.
In particular s cannot divide cm. This test uses only integer arithmetic
and applies without a preperiod bound or a squarefreeness assumption on D.

The remaining questions concern c dividing q+4 (then c > 4j) and c
dividing neither q nor q+4 (then c is composite). Both retain the
eventual-tail condition. This is a reduction of the conjecture.
-/

-- Credits to Mapika (#124488) and lania980 (#188811).
namespace Sykora
open OMA.S_oeis_a233592

theorem orbit {k : ℕ} (hk : 1≤k) (hns : ¬IsSquare k) (i : ℕ) :
    Irrational (r k i) ∧ 1 ≤ r k i := by
  induction i with
  | zero =>
    exact ⟨irrational_sqrt_natCast_iff.mpr hns, (Real.one_le_sqrt.mpr (by exact_mod_cast hk))⟩
  | succ i ih =>
    let a : ℤ := ⌊r k i⌋
    have h1 : 1 ≤ a := Int.le_floor.mpr (by simpa using ih.2)
    have hpos : (0:ℝ) < a := by exact_mod_cast (by omega : 0<a)
    have hne := ih.1.ne_int a
    have hdiff : 0 < r k i - a := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne))
    have hu : r k i - a < 1 := by have h : r k i < (a:ℝ)+1 := Int.lt_floor_add_one _; linarith
    change Irrational ((a:ℝ)/(r k i-a)) ∧ 1≤(a:ℝ)/(r k i-a)
    refine ⟨?_,(le_div_iff₀ hdiff).mpr ?_⟩
    · simpa using ((ih.1.sub_intCast a).ratCast_div (q:=(a:ℚ)) (by exact_mod_cast (ne_of_gt (by omega : 0<a))))
    · have : (1:ℝ) ≤ a := by exact_mod_cast h1
      linarith

theorem periodic_fixed {k s : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i ≥ s, b k (i+p)=b k i) : r k (s+1)=r k s := by
  have hmon : Monotone (b k) := monotone_nat_of_le_succ (by
    intro i
    have h := orbit hk hs i
    have de : 0<r k i-(b k i) :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (h.1.ne_int _).symm)
    have upper : r k i < (b k i)+1 := Int.lt_floor_add_one _
    have hp : 0 ≤ (b k i:ℝ) := by exact_mod_cast (show 0≤b k i from Int.le_floor.mpr (by simpa using le_trans zero_le_one h.2))
    apply Int.le_floor.mpr
    change (b k i:ℝ) ≤ (b k i)/(r k i-b k i)
    exact (le_div_iff₀ de).mpr (by nlinarith [mul_nonneg hp (show 0 ≤ (b k i:ℝ)+1-r k i by linarith)]))
  obtain ⟨p,hp,H⟩ := per
  have seq (j:ℕ) : b k (s+j*p)=b k s := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,H _ (by omega),ih]
  have eq (j:ℕ) : b k (s+j)=b k s :=
    le_antisymm (calc b k (s+j) ≤ b k (s+j*p) := hmon (by nlinarith)
                      _ = b k s := seq j) (hmon (by omega))
  let z (j:ℕ) := r k (s+j)
  let A:ℝ := b k s
  have pos (i:ℕ) : 1 ≤ z i := (orbit hk hs _).2
  have bounds (j:ℕ) : A ≤ z j ∧ z j < A+1 := by
    have hh : (b k (s+j):ℝ)=A := by rw [eq]
    exact ⟨hh ▸ Int.floor_le (z j), hh ▸ Int.lt_floor_add_one (z j)⟩
  have step (j:ℕ) : z (j+1)*(z j-A)=A := by
    have gap : z j ≠ (b k (s+j):ℝ) := (orbit hk hs _).1.ne_int _
    rw [eq] at gap
    change ((b k (s+j):ℝ)/(r k (s+j)-(b k (s+j):ℝ)))*(z j-A)=A
    rw [eq]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr gap)
  let E (i:ℕ) := |z i-z (i+1)|
  have incre (j:ℕ) : 2*E j ≤ E (j+1) := by
    have h0:=step j
    have h1:=step (j+1)
    have rel : (z j-z (j+1))*(z (j+2)+1)= -(z (j+1)-z (j+2)) := by
      apply (mul_right_cancel₀ (ne_of_gt (show 0<z (j+1) by linarith [pos (j+1)])))
      linear_combination (z (j+2)+1)*h0 - (z (j+1)+1)*h1
    have q := congrArg abs rel
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤z (j+2)+1 by linarith [pos (j+2)])] at q
    change 2*|z j-z (j+1)| ≤ |z (j+1)-z (j+2)|
    rw [←q]
    nlinarith [mul_nonneg (abs_nonneg (z j-z (j+1))) (show 0≤z (j+2)-1 by linarith [pos (j+2)])]
  have nz : E 0=0 := by
    by_contra h0
    have h : 0<E 0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have low (j:ℕ) : ((j:ℝ)+1)*E 0 ≤ E j := by
      induction j with
      | zero => simp
      | succ j ih =>
        push_cast
        nlinarith [incre j, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.le]
    obtain ⟨j,hj⟩:=exists_nat_gt (1/E 0)
    have too := (div_lt_iff₀ h).mp hj
    have hi : E j < 1 := abs_lt.mpr ⟨by linarith [(bounds j).1,(bounds (j+1)).2],by linarith [(bounds j).2,(bounds (j+1)).1]⟩
    linarith [low j]
  exact (sub_eq_zero.mp (abs_eq_zero.mp nz)).symm


theorem fixed_quad {k i : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (P : ∃ p > 0, ∀ j ≥ i, b k (j+p)=b k j) :
    (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) 1 (-(b k i)) (-(b k i)) (r k i) := by
  have F := periodic_fixed hk hs P
  change (b k i:ℝ)/(r k i-(b k i:ℝ))=r k i at F
  have h := (div_eq_iff (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))).mp F
  dsimp only
  push_cast
  linarith only [h]

theorem digit_pos {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) : 0 < b k i := by
  have hh : (1:ℤ) ≤ b k i := Int.le_floor.mpr (by simpa using (orbit hk hs i).2)
  omega

theorem digit_mono {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) : Monotone (b k) := by
  apply monotone_nat_of_le_succ
  intro i
  have o := orbit hk hs i
  have de : 0<r k i-(b k i) :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (o.1.ne_int _).symm)
  have up : r k i < (b k i)+1 := Int.lt_floor_add_one _
  have hp : 0 ≤ (b k i:ℝ) := by exact_mod_cast (digit_pos hk hs i).le
  apply Int.le_floor.mpr
  change (b k i:ℝ) ≤ (b k i)/(r k i-b k i)
  apply (le_div_iff₀ de).mpr
  nlinarith [mul_nonneg hp (show 0 ≤ (b k i:ℝ)+1-r k i by linarith)]

end Sykora

namespace SykoraTerminal
open OMA.S_oeis_a233592

private theorem discriminant {k:ℕ} (hk:1≤k) (hs:¬IsSquare k) (i:ℕ) :
    ∃ A B C J:ℤ, 0<A ∧ 0<C ∧
      (A:ℝ)*(r k i)^2=(B:ℝ)*r k i+C ∧ B^2+4*A*C=4*(k:ℤ)*J^2 :=by
  induction i with
  | zero=>
    exact ⟨1,0,k,1,by decide,by exact_mod_cast hk,by simp [r,Real.sq_sqrt (show 0≤(k:ℝ) by positivity)],by ring⟩
  | succ i ih=>
    obtain ⟨A,B,C,J,ap,cp,eqn,disc⟩:=ih
    let x:=r k i
    let w:=b k i
    change (A:ℝ)*x^2=(B:ℝ)*x+C at eqn
    have wr:0<w:=Sykora.digit_pos hk hs _
    have wp:0<(w:ℝ):=by exact_mod_cast wr
    have ar:0<(A:ℝ):=by exact_mod_cast ap
    have cr:0<(C:ℝ):=by exact_mod_cast cp
    have xp:0<x:=lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs i).2
    have lo:0<x-w:=sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) ((Sykora.orbit hk hs i).1.ne_int w).symm)
    have xb:0<(A:ℝ)*x-B:=by
      apply (mul_pos_iff_of_pos_left xp).mp
      nlinarith
    have aa:0<(B:ℝ)*w+C-A*w^2:=by
      nlinarith [mul_pos lo (show 0<(A:ℝ)*x-B+A*w by positivity)]
    refine ⟨B*w+C-A*w^2,w*(2*A*w-B),A*w^2,J*w,by exact_mod_cast aa,by positivity,?_,?_⟩
    · change ((B*w+C-A*w^2:ℤ):ℝ)*((w:ℝ)/(x-w))^2=
        ((w*(2*A*w-B):ℤ):ℝ)*((w:ℝ)/(x-w))+↑(A*w^2)
      push_cast
      field_simp [ne_of_gt lo]
      linear_combination -eqn
    · linear_combination w^2*disc

theorem terminal_field {k n q:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (digit:b k n=q) (per:∃ p > 0, ∀ j ≥ n,b k (j+p)=b k j) :
    k < (q+1)^2 ∧ IsSquare (k*q*(q+4)) :=by
  let x:=r k n
  have hmon:=Sykora.digit_mono hk hs (Nat.zero_le n)
  change b k 0 ≤ b k n at hmon
  rw [digit] at hmon
  have top:Real.sqrt (k:ℝ)<(q:ℝ)+1:=
    lt_of_lt_of_le (Int.lt_floor_add_one _) (by
      have h:(↑(b k 0):ℝ)≤(q:ℝ):=by exact_mod_cast hmon
      change (↑(b k 0):ℝ)+1≤(q:ℝ)+1;linarith)
  constructor
  · have r0:=Real.sqrt_nonneg (k:ℝ)
    have kk:=Real.sq_sqrt (show 0≤(k:ℝ) by positivity)
    have eq:(k:ℝ)<((q:ℝ)+1)^2:=by nlinarith [sq_lt_sq' (by linarith : -((q:ℝ)+1)<Real.sqrt (k:ℝ)) top]
    exact_mod_cast eq
  obtain ⟨A,B,C,J,ap,_,ep,disc⟩:=discriminant hk hs n
  change (A:ℝ)*x^2=(B:ℝ)*x+C at ep
  have eqn:=Sykora.fixed_quad hk hs per
  dsimp only at eqn
  rw [digit] at eqn
  push_cast at eqn
  change 1*x^2+ -(q:ℝ)*x+ -(q:ℝ)=0 at eqn
  have e:(↑(B-A*(q:ℤ)):ℝ)*x+↑(C-A*(q:ℤ))=0:=by
    push_cast
    linear_combination A*eqn-ep
  have b0:B-A*(q:ℤ)=0:=by
    by_contra ne
    apply (Sykora.orbit hk hs n).1.ne_rat (-((C-A*(q:ℤ):ℤ):ℚ)/(B-A*(q:ℤ):ℤ))
    push_cast
    apply (eq_div_iff (by exact_mod_cast ne : (B:ℝ)-A*q≠0)).mpr
    push_cast at e;linarith
  have c0:C-A*(q:ℤ)=0:=by rw [b0] at e;simp only [Int.cast_zero,zero_mul,zero_add] at e;exact_mod_cast e
  rw [sub_eq_zero.mp b0,sub_eq_zero.mp c0] at disc
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(2*(k:ℚ)*J)/A,?_⟩
  have ar:(A:ℚ)≠0:=by exact_mod_cast ap.ne'
  have dr: ((A:ℚ)*q)^2+4*A*(A*q)=4*(k:ℚ)*J^2:=by exact_mod_cast disc
  push_cast
  field_simp [ar]
  linear_combination dr
end SykoraTerminal

-- Conjugate argument adapted from SNHazelMak (#334496).
namespace A233592Astra
open OMA.S_oeis_a233592

section
variable (y : ℕ → ℕ → ℝ) (y0 : ∀ k, y k 0 = r k 0)
  (ys : ∀ k n, y k (n+1) = (b k n : ℝ) / (b k n + y k n))
include y0 ys

lemma y_pos {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) : 0 < y k i := by
  induction i with
  | zero => rw [y0]; exact lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs 0).2
  | succ i ih =>
    have p : (0 : ℝ) < b k i := by exact_mod_cast Sykora.digit_pos hk hs i
    rw [ys]
    positivity

lemma y_lt_one {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) :
    y k (i+1) < 1 := by
  have p : (0 : ℝ) < b k i := by exact_mod_cast Sykora.digit_pos hk hs i
  have hp := y_pos y y0 ys hk hs i
  rw [ys]
  exact (div_lt_one (by positivity)).mpr (by linarith)

-- Adapted from SykoraTerminal.discriminant and SykoraTerminal.terminal_field.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a233592.R1.lean
lemma conjugates {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) :
    ∃ A B C : ℤ, 0 < A ∧ 0 < C ∧
      (A:ℝ)*(r k i)^2 = (B:ℝ)*r k i+C ∧ (A:ℝ)*(y k i)^2 = -(B:ℝ)*y k i+C := by
  induction i with
  | zero =>
    refine ⟨1, 0, k, by decide, by exact_mod_cast hk, ?_, ?_⟩ <;>
      simp [y0, r, Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)]
  | succ i ih =>
    obtain ⟨A,B,C,ap,cp,eqn,conj⟩ := ih
    let x := r k i
    let w := b k i
    change (A:ℝ)*x^2 = (B:ℝ)*x+C at eqn
    have wr : 0 < w := Sykora.digit_pos hk hs _
    have wp : 0 < (w:ℝ) := by exact_mod_cast wr
    have ar : 0 < (A:ℝ) := by exact_mod_cast ap
    have cr : 0 < (C:ℝ) := by exact_mod_cast cp
    have xp : 0 < x := lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs i).2
    have lo : 0 < x-w :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) ((Sykora.orbit hk hs i).1.ne_int w).symm)
    have xb : 0 < (A:ℝ)*x-B := by
      apply (mul_pos_iff_of_pos_left xp).mp
      nlinarith
    have aa : 0 < (B:ℝ)*w+C-A*w^2 := by
      nlinarith [mul_pos lo (show 0 < (A:ℝ)*x-B+A*w by positivity)]
    refine ⟨B*w+C-A*w^2, w*(2*A*w-B), A*w^2, by exact_mod_cast aa, by positivity, ?_, ?_⟩
    · change ((B*w+C-A*w^2:ℤ):ℝ)*((w:ℝ)/(x-w))^2 =
        ((w*(2*A*w-B):ℤ):ℝ)*((w:ℝ)/(x-w))+↑(A*w^2)
      push_cast
      field_simp [ne_of_gt lo]
      linear_combination -eqn
    · have yp := y_pos y y0 ys hk hs i
      rw [ys]
      change ((B*w+C-A*w^2:ℤ):ℝ)*((w:ℝ)/(w+y k i))^2 =
        -((w*(2*A*w-B):ℤ):ℝ)*((w:ℝ)/(w+y k i))+↑(A*w^2)
      push_cast
      field_simp
      linear_combination -conj

lemma conjugate_root {k n q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (eqn : r k n ^ 2 = (q:ℝ) * (r k n + 1)) : y k n = r k n - q := by
  obtain ⟨A,B,C,ap,_,ep,ey⟩ := conjugates y y0 ys hk hs n
  have e : (↑(B-A*(q:ℤ)):ℝ)*r k n+↑(C-A*(q:ℤ)) = 0 := by
    push_cast
    linear_combination A*eqn-ep
  have b0 : B-A*(q:ℤ) = 0 := by
    by_contra ne
    apply (Sykora.orbit hk hs n).1.ne_rat (-((C-A*(q:ℤ):ℤ):ℚ)/(B-A*(q:ℤ):ℤ))
    push_cast
    apply (eq_div_iff (by exact_mod_cast ne : (B:ℝ)-A*q ≠ 0)).mpr
    push_cast at e
    linarith
  have c0 : C-A*(q:ℤ) = 0 := by
    rw [b0] at e
    simp only [Int.cast_zero, zero_mul, zero_add] at e
    exact_mod_cast e
  rw [sub_eq_zero.mp b0, sub_eq_zero.mp c0] at ey
  push_cast at ey
  have ar : 0 < (A:ℝ) := by exact_mod_cast ap
  have yp := y_pos y y0 ys hk hs n
  have xp := (Sykora.orbit hk hs n).2
  apply mul_right_cancel₀ (show (A:ℝ)*(y k n+r k n) ≠ 0 from ne_of_gt (by positivity))
  linear_combination ey - A*eqn

omit y0 ys in
lemma root_bounds {x q : ℝ} (hx : 1 ≤ x) (hq : 0 < q)
    (eqn : x^2 = q*(x+1)) : q < x ∧ x < q+1 ∧ q-1 < q*(x-q) := by
  have lo : q < x := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ x by linarith)
    nlinarith
  have hi : x < q+1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ x+1 by linarith)
    nlinarith
  refine ⟨lo, hi, ?_⟩
  nlinarith [mul_pos (show 0 < 1-(x-q) by linarith) (show 0 < 1+(x-q) by linarith)]

-- At a first hit the preceding digit is strictly smaller than q.
-- The update of the other root expresses this digit as x times y.
lemma predecessor {k n q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (prev : r k n ^ 2 ≠ (q:ℝ)*(r k n+1))
    (eqn : r k (n+1) ^ 2 = (q:ℝ)*(r k (n+1)+1))
    (lo : (q:ℝ) < r k (n+1)) (hi : r k (n+1) < (q:ℝ)+1) :
    b k n < (q:ℤ) ∧ (b k n:ℝ) = r k (n+1)*y k n := by
  let x := r k (n+1)
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs _).2
  have digit : b k (n+1) = (q:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨lo.le,hi⟩
  constructor
  · refine lt_of_le_of_ne ((Sykora.digit_mono hk hs (Nat.le_succ n)).trans_eq digit) ?_
    intro he
    have step : (b k n:ℝ) = x*(r k n-b k n) :=
      (div_eq_iff (sub_ne_zero.mpr ((Sykora.orbit hk hs n).1.ne_int (b k n)))).mp
        (show (b k n:ℝ)/(r k n-b k n) = x by rfl)
    rw [he, Int.cast_natCast] at step
    have ex : r k n = x := by
      apply mul_left_cancel₀ xp.ne'
      change x^2 = (q:ℝ)*(x+1) at eqn
      nlinarith only [eqn, step]
    apply prev
    rw [ex]
    exact eqn
  · have p : (0:ℝ) < b k n := by exact_mod_cast Sykora.digit_pos hk hs n
    have yp := y_pos y y0 ys hk hs n
    have ey := conjugate_root y y0 ys hk hs eqn
    rw [ys] at ey
    have step : (b k n:ℝ) = (x-q)*(b k n+y k n) :=
      (div_eq_iff (by positivity : (b k n:ℝ)+y k n ≠ 0)).mp ey
    change x^2 = (q:ℝ)*(x+1) at eqn
    change (b k n:ℝ) = x*y k n
    linear_combination (x+1)*step + (b k n+y k n)*eqn


end
end A233592Astra

namespace BlazysSieve
open OMA.S_oeis_a233592 Sykora A233592Astra
section
variable (y : ℕ → ℕ → ℝ) (y0 : ∀ k, y k 0 = r k 0)
  (ys : ∀ k n, y k (n+1) = (b k n : ℝ) / (b k n + y k n))
include y0 ys

lemma third {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) :
    1 / 3 < y k (i+1) := by
  have hp := y_pos y y0 ys hk hs i
  have ha : (1:ℝ) ≤ b k i := by exact_mod_cast (show (1:ℤ) ≤ b k i from digit_pos hk hs i)
  have upper : y k i < 2*b k i := by
    cases i with
    | zero =>
      have h : r k 0 < (b k 0:ℝ)+1 := Int.lt_floor_add_one _
      rw [y0]
      linarith
    | succ i => linarith [y_lt_one y y0 ys hk hs i]
  rw [ys]
  apply (lt_div_iff₀ (by linarith : 0 < (b k i : ℝ)+y k i)).mpr
  linarith

lemma previous {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) :
    1 ≤ (1 - y k (i+1)) * (3*(b k (i+1):ℝ)+1) := by
  have hp := y_pos y y0 ys hk hs i
  have ha : (1:ℝ) ≤ b k i := by exact_mod_cast (show (1:ℤ) ≤ b k i from digit_pos hk hs i)
  have low : (1:ℝ)/3 < y k i := by
    cases i with
    | zero => rw [y0]; linarith [(orbit hk hs 0).2]
    | succ i => exact third y y0 ys hk hs i
  have inc : (b k i:ℝ) ≤ b k (i+1) := by exact_mod_cast digit_mono hk hs (Nat.le_succ i)
  rw [ys]
  have pos : 0 < (b k i:ℝ)+y k i := by linarith
  field_simp
  nlinarith [mul_lt_mul_of_pos_left low (by linarith : 0 < (b k (i+1):ℝ))]

/-- At the first fixed quotient the terminal digit exceeds twice the
digit two places earlier by at least two, for either parity of q. -/
lemma gap {k q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (hq : 1 ≤ q) (i : ℕ)
    (prev : r k (i+2) ^ 2 ≠ (q:ℝ)*(r k (i+2)+1))
    (hit : r k (i+3) ^ 2 = (q:ℝ)*(r k (i+3)+1)) :
    2 * b k (i+1) + 2 ≤ (q:ℤ) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨lo, hi, strong⟩ := root_bounds (orbit hk hs _).2 qp hit
  obtain ⟨lt, eq⟩ := predecessor y y0 ys hk hs prev hit lo hi
  have le : (b k (i+2):ℝ) ≤ q-1 := by
    exact_mod_cast (show b k (i+2) ≤ (q:ℤ)-1 by omega)
  have bp : 0 < (b k (i+1):ℝ) := by exact_mod_cast digit_pos hk hs (i+1)
  have yp := y_pos y y0 ys hk hs (i+1)
  rw [eq, ys, ← mul_div_assoc] at le
  replace le := (div_le_iff₀ (by positivity : 0 < (b k (i+1):ℝ)+y k (i+1))).mp le
  have ylt := y_lt_one y y0 ys hk hs i
  have rough := mul_le_mul_of_nonneg_left ylt.le (sub_nonneg.mpr
    (show (1:ℝ) ≤ q by exact_mod_cast hq))
  have strict : 2 * b k (i+1) < (q:ℤ) := by
    by_contra! h
    have hu : (q:ℝ) ≤ 2 * (b k (i+1):ℝ) := by exact_mod_cast h
    nlinarith only [strong,le,rough,mul_le_mul_of_nonneg_left hu
      (show 0 ≤ r k (i+3)-q+1 by linarith)]
  by_contra! h
  have same : (q:ℝ) = 2 * (b k (i+1):ℝ) + 1 := by
    exact_mod_cast (show (q:ℤ) = 2 * b k (i+1)+1 by omega)
  have mid : r k (i+3) - q + 1 ≤ 2*y k (i+1) := by
    apply le_of_mul_le_mul_right _ bp
    rw [same] at le ⊢
    linarith
  have high := previous y y0 ys hk hs i
  have high' : 1 ≤ 2*(1-y k (i+1))*q := by
    nlinarith only [high,mul_le_mul_of_nonneg_left
      (show 3*(b k (i+1):ℝ)+1 ≤ 2*q by linarith) (sub_nonneg.mpr ylt.le)]
  nlinarith only [strong,high',mul_le_mul_of_nonneg_right mid qp.le]
end

end BlazysSieve

namespace BlazysSieve

/-- Reduce the rational square root of `q*(q+4)/k` to `c/j`.
The common factor `D` need not be squarefree. -/
lemma get_scale {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (ns : ¬ IsSquare k)
    (sq : IsSquare (k*q*(q+4))) (ub : k < (q+1)^2) :
    ∃ c j D : ℕ, 0 < j ∧ j < c ∧ c ≤ q+1 ∧ 2 ≤ D ∧ ¬ IsSquare D ∧
      q*(q+4)=c^2*D ∧ k=j^2*D ∧ Nat.Coprime c j := by
  obtain ⟨s, hs⟩ := sq
  let g := s.gcd k
  let c := s / g
  let j := k / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right s hk
  have hcop : Nat.Coprime c j := Nat.coprime_div_gcd_div_gcd hg
  have hgc : g*c = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s k)
  have hgj : g*j = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right s k)
  have hj : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro hj0
    rw [hj0, mul_zero] at hgj
    omega
  have hred : g*c^2 = j*(q*(q+4)) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g*(g*c^2) = (g*c)*(g*c) := by ring
      _ = (g*j)*q*(q+4) := by rw [hgc, hgj, hs]
      _ = g*(j*(q*(q+4))) := by ring
  have hjg : j ∣ g :=
    (hcop.symm.pow_right 2).dvd_of_dvd_mul_right ⟨q*(q+4), hred⟩
  obtain ⟨D, hD⟩ := hjg
  have hkD : k = j^2*D := by rw [← hgj, hD]; ring
  have hqD : q*(q+4) = c^2*D := by
    apply Nat.eq_of_mul_eq_mul_left hj
    rw [← hred, hD]
    ring
  have hnsD : ¬ IsSquare D := by
    rintro ⟨a, ha⟩
    apply ns
    refine ⟨j*a, ?_⟩
    rw [hkD, ha]
    ring
  have hD2 : 2 ≤ D := by
    by_contra! hz
    interval_cases D
    · exact hnsD ⟨0, rfl⟩
    · exact hnsD ⟨1, rfl⟩
  refine ⟨c, j, D, hj, ?_, ?_, hD2, hnsD, hqD, hkD, hcop⟩
  · by_contra! hle
    have h := Nat.mul_le_mul_right D (Nat.pow_le_pow_left hle 2)
    rw [← hqD, ← hkD] at h
    nlinarith
  · have h : c^2 ≤ q*(q+4) := by
      rw [hqD]
      exact Nat.le_mul_of_pos_right _ (by omega)
    by_contra! hgt
    have hle : q+2 ≤ c := by omega
    nlinarith [Nat.pow_le_pow_left hle 2]

end BlazysSieve

namespace BlazysSieve

/-- When the next digit stays at most q, the interval between the two
consecutive rational bounds contains no positive integer at most q. -/
lemma second_interval {q j c m r : ℕ} {e x : ℝ}
    (hq : 1 ≤ q) (hj : 0 < j) (_hjc : j < c) (_hc : c ≤ q + 1)
    (hj2 : 2 * j ≤ q) (_hm : 0 < m) (hr : 0 < r)
    (he : 0 < e) (heq : e * (q + 1 : ℝ) < 2)
    (hes : (q + 2 : ℝ) * e = 2 + e^2 / 2) (hd : 0 < r - j * e)
    (hx : x = (c : ℝ) * m / (r - j * e)) (_hcap : x < q + 1)
    (hfrac : (q + 1 : ℝ) * (x - ⌊x⌋) > ⌊x⌋) :
    ∀ A : ℕ, 0 < A → A ≤ q →
      A * (r * (q + 2) - 2 * j) ≤ c * m * (q + 2) →
      A * (r * (q + 2) - 2 * j) ≤ c * m * (q + 1) := by
  intro A hA hAq H
  have W : 2 * j ≤ r * (q + 2) := by nlinarith
  have precise : (↑(r * (q + 2) - 2 * j : ℕ) : ℝ) =
      (r - j * e) * (q + 2 : ℝ) + j * (e^2 / 2) := by
    rw [Nat.cast_sub W]
    push_cast
    linear_combination j * hes
  have upper : (A : ℝ) * ↑(r * (q + 2) - 2 * j : ℕ) ≤ (c : ℝ) * m * (q + 2) :=
    by exact_mod_cast H
  rw [precise] at upper
  have ax : (A : ℝ) < x := by
    rw [hx]
    apply (lt_div_iff₀ hd).mpr
    apply (mul_lt_mul_iff_left₀ (show 0 < (q + 2 : ℝ) by positivity)).mp
    linarith only [upper, show 0 < (A : ℝ) * (j * (e^2 / 2)) by positivity]
  have af : (A : ℝ) ≤ ⌊x⌋ := by
    exact_mod_cast (show (A : ℤ) ≤ ⌊x⌋ from Int.le_floor.mpr (by simpa using ax.le))
  have lower : (A : ℝ) * (q + 2) < (q + 1 : ℝ) * x := by
    have hle := mul_le_mul_of_nonneg_left af (show 0 ≤ (q + 1 : ℝ) by positivity)
    linarith only [hle, af, hfrac]
  have err : (A : ℝ) * (j * (e^2 / 2)) < 1 := by
    have ae : (A : ℝ) * e < 2 := by
      have aq : (A : ℝ) ≤ q := by exact_mod_cast hAq
      nlinarith only [heq, he, mul_le_mul_of_nonneg_right aq he.le]
    have je : (j : ℝ) * e < 1 := by
      have jq : 2 * (j : ℝ) ≤ q := by exact_mod_cast hj2
      nlinarith only [heq, he, mul_le_mul_of_nonneg_right jq he.le]
    nlinarith only [mul_lt_mul_of_pos_right ae (show 0 < (j : ℝ) * e by positivity), je]
  have last : (A : ℝ) * ↑(r * (q + 2) - 2 * j : ℕ) < (c : ℝ) * m * (q + 1) + 1 := by
    rw [precise]
    have rel := (eq_div_iff hd.ne').mp hx
    linarith only [mul_lt_mul_of_pos_right lower hd, err,
      congrArg (fun z : ℝ => z * (q + 1)) rel]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast last)

end BlazysSieve

namespace BlazysSieve

-- If c is odd, reduction modulo four excludes D = 2, 3.
private lemma odd_large {q c D : ℕ} (hd : 2 ≤ D) (ns : ¬ IsSquare D)
    (fac : q*(q+4) = c^2*D) (hc : ¬ Even c) : 5 ≤ D := by
  have hm := congrArg (fun n : ℕ => n % 4) fac
  change q*(q+4) % 4 = c^2*D % 4 at hm
  rw [Nat.mul_mod, Nat.add_mod q, Nat.mul_mod (c^2), pow_two, Nat.mul_mod c] at hm
  rw [Nat.even_iff] at hc
  have ho : c % 4 = 1 ∨ c % 4 = 3 := by omega
  have hs : (c % 4 * (c % 4)) % 4 = 1 := by
    rcases ho with h | h <;> rw [h]
  rw [hs, one_mul, Nat.mod_mod] at hm
  have hq : q % 4 * ((q % 4 + 4 % 4) % 4) % 4 = 0 ∨
      q % 4 * ((q % 4 + 4 % 4) % 4) % 4 = 1 := by
    have hlt := Nat.mod_lt q (by decide : 0 < 4)
    interval_cases q % 4 <;> decide
  have h4 : D ≠ 4 := fun h => ns ⟨2, h⟩
  omega

lemma residue_le {q j c D m : ℕ} {e : ℝ} (_hq : 1 ≤ q) (_hj : 0 < j)
    (hjc : j < c) (hd : 2 ≤ D) (ns : ¬ IsSquare D)
    (fac : q*(q+4) = c^2*D) (he : 0 < e) (heq : e*(q+1)<2)
    (floor : (j:ℝ)*(q+2-e)<(c:ℝ)*(m+1)) : j*(q+2) ≤ c*(m+1) := by
  have bound (k : ℕ) (hk : k^2 ≤ D) : k*c ≤ q+1 := by
    by_contra h
    have hs := Nat.mul_self_le_mul_self (show q+2 ≤ k*c by omega)
    have ht := Nat.mul_le_mul_left (c^2) hk
    nlinarith only [fac, hs, ht]
  by_cases hc : Even c
  · have hq2 : Even q := by
      have hmul : Even (q*(q+4)) := by
        rw [fac, pow_two]
        exact (hc.mul_right c).mul_right D
      rcases Nat.even_mul.mp hmul with h | h
      · exact h
      · exact (Nat.even_add.mp h).mpr (by decide)
    have h1 := bound 1 (by omega)
    have hj' : (j : ℝ) ≤ q+1 := by exact_mod_cast (show j ≤ q+1 by omega)
    have he' := (mul_le_mul_of_nonneg_left hj' he.le).trans_lt heq
    have ht : j*(q+2) < c*(m+1)+2 := by
      exact_mod_cast (show (j:ℝ)*(q+2) < c*(m+1)+2 by linarith)
    have hl := Nat.even_iff.mp ((hq2.add (by decide : Even (2:ℕ))).mul_left j)
    have hr := Nat.even_iff.mp (hc.mul_right (m+1))
    omega
  · have hD := odd_large hd ns fac hc
    have h2 := bound 2 (by omega)
    have hj' : 2*(j : ℝ) ≤ q+1 := by exact_mod_cast (show 2*j ≤ q+1 by omega)
    have he' := (mul_le_mul_of_nonneg_left hj' he.le).trans_lt heq
    have ht : j*(q+2) < c*(m+1)+1 := by
      exact_mod_cast (show (j:ℝ)*(q+2) < c*(m+1)+1 by linarith)
    omega

end BlazysSieve

namespace BlazysSieve
open OMA.S_oeis_a233592 Sykora A233592Astra
lemma small_second {k q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (hq : 1 ≤ q)
    (hh : ∃ n : ℕ, r k n ^ 2 = (q:ℝ)*(r k n+1))
    (bad : ¬ ∃ p : ℕ, 0 < p ∧ ∀ i, 2 ≤ i → b k (i+p) = b k i) :
    2 * r k 1 < q := by
  classical
  let N := Nat.find hh
  have hit : r k N ^ 2 = (q:ℝ)*(r k N+1) := Nat.find_spec hh
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have len : 3 ≤ N := by
    by_contra! short
    obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 qp hit
    have dig : b k N = q := Int.floor_eq_iff.mpr (by push_cast; exact ⟨lo.le,hi⟩)
    have same : ∀ i, N ≤ i → r k i = r k N := by
      intro i h
      induction i, h using Nat.le_induction with
      | base => rfl
      | succ i _ ih =>
        change (b k i:ℝ)/(r k i-b k i) = r k N
        have bd : b k i = b k N := by unfold b; rw [ih]
        rw [ih,bd,dig,Int.cast_natCast]
        apply (div_eq_iff (sub_ne_zero.mpr lo.ne')).mpr
        nlinarith
    apply bad
    refine ⟨1,by decide,fun i hi => ?_⟩
    unfold b
    rw [same (i+1) (by omega),same i (by omega)]
  obtain ⟨i, e⟩ : ∃ i, N = i+3 := ⟨N-3, by omega⟩
  have prev := Nat.find_min hh (show i+2 < Nat.find hh by change i+2 < N; omega)
  rw [e] at hit
  let y (a : ℕ) (n : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) (r a 0)
    (fun l z => (b a l : ℝ) / (b a l + z)) n
  have l := gap y (fun _ => rfl) (fun _ _ => rfl) hk hs hq i prev hit
  have h := digit_mono hk hs (show 1 ≤ i+1 by omega)
  have le : 2 * (b k 1:ℝ) + 2 ≤ q := by
    exact_mod_cast (show 2 * b k 1 + 2 ≤ (q:ℤ) by omega)
  linarith [show r k 1 < (b k 1:ℝ)+1 from Int.lt_floor_add_one _]

lemma no_multiple {j q c m s : ℕ} (hm : 0 < m) (hc : 0 < c) (lo : 2*j < s)
    (lt : c*m < j*q)
    (test : ∀ A : ℕ, 0 < A → A ≤ q →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 2) →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 1)) :
    ¬s ∣ c*m := by
  rintro ⟨a,e⟩
  have h : 0 < s*a := e ▸ Nat.mul_pos hc hm
  have ap : 0 < a := Nat.pos_of_mul_pos_left h
  have aq : a ≤ q := by
    by_contra! ha
    nlinarith [Nat.mul_lt_mul_of_pos_left ha (show 0<s by omega)]
  have w := test a ap aq (by
    rw [e]
    exact le_trans (Nat.mul_le_mul_left a (Nat.sub_le _ _)) (le_of_eq (by ring)))
  rw [e, Nat.mul_sub, Nat.sub_le_iff_le_add] at w
  nlinarith [Nat.mul_lt_mul_of_pos_right lo ap]
end BlazysSieve

namespace BlazysSieve
open OMA.S_oeis_a233592 Sykora A233592Astra
lemma integer_test {k q j c D m : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (hq : 1 ≤ q)
    (hj : 0 < j) (jc : j < c) (cq : c ≤ q+1) (hd : 2 ≤ D) (nd : ¬ IsSquare D)
    (fac : q*(q+4) = c^2*D) (rad : k = j^2*D)
    (dig : b k 0 = m) (mpos : 0 < m)
    (short : 2 * r k 1 < q) (cap : r k 2 < (q:ℝ)+1)
    (x : ℝ) (xl : (q:ℝ) < x) (xh : x < q+1) (quad : x^2 = q*(x+1)) :
    ∃ s : ℕ, 2*j < s ∧ s < c ∧ c*m+s = j*(q+2) ∧ ¬s ∣ c*m ∧
    ∀ A : ℕ, 0 < A → A ≤ q →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 2) →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 1) := by
  have cp : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  let e := 2*((q:ℝ)+1-x)
  have ep : 0 < e := by unfold e; linarith
  have e2 : e < 2 := by unfold e; linarith
  have es : ((q:ℝ)+2)*e = 2+e^2/2 := by unfold e; nlinarith
  have eq : e*(q+1)<2 := by nlinarith
  have rg : (c:ℝ) * r k 0 = j*((q:ℝ)+2-e) := by
    have r0 := (orbit hk hs 0).2
    have sq : r k 0 ^ 2 = (k:ℝ) := Real.sq_sqrt (by positivity)
    have d : ((q:ℝ)+2-e)^2 = q*(q+4) := by nlinarith
    have rel : (c:ℝ)^2*k = (j:ℝ)^2*(q*(q+4)) := by
      exact_mod_cast (show c^2*k = j^2*(q*(q+4)) by rw [fac,rad]; ring)
    have pos : 0 < (q:ℝ)+2-e := by linarith
    apply (sq_eq_sq₀ (by exact mul_nonneg cp.le (by linarith)) (by positivity)).mp
    rw [mul_pow,mul_pow,sq,d,rel]
  have low : (m:ℝ) < r k 0 := by
    have h : (b k 0:ℝ) < r k 0 := lt_of_le_of_ne (Int.floor_le _) ((orbit hk hs 0).1.ne_int _).symm
    simpa [dig] using h
  have high : r k 0 < (m:ℝ)+1 := by
    have h : r k 0 < (b k 0:ℝ)+1 := Int.lt_floor_add_one _
    simpa [dig] using h
  have x1 : r k 1 = m / (r k 0 - m) := by
    change (b k 0:ℝ) / (r k 0 - b k 0) = _
    rw [dig,Int.cast_natCast]
  have near : c*m < j*q := by
    rw [x1] at short
    have h := (div_lt_iff₀ (sub_pos.mpr low)).mp (show (m:ℝ)/(r k 0-m) < q/2 by linarith)
    have h' : ((q:ℝ)+2)*m < q*r k 0 := by linarith
    have z : (c:ℝ)*m < j*q := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (q:ℝ)+2 by positivity)
      nlinarith only [mul_lt_mul_of_pos_left h' cp, congrArg (fun v : ℝ => (q:ℝ)*v) rg,
        mul_pos (mul_pos qp jp) ep]
    exact_mod_cast z
  have up := residue_le hq hj jc hd nd fac ep eq (show (j:ℝ)*(q+2-e) < (c:ℝ)*(m+1) by
    rw [← rg]; exact mul_lt_mul_of_pos_left high cp)
  let s := j*(q+2) - c*m
  have sl : 2*j < s := by unfold s; rw [Nat.mul_add]; omega
  have su : s ≤ c := by unfold s; rw [Nat.mul_add c] at up; omega
  have ss : c*m+s = j*(q+2) := by unfold s; rw [Nat.mul_add]; omega
  have sr : (c:ℝ)*m+s = j*(q+2) := by exact_mod_cast ss
  have delta : (s:ℝ)-j*e = c*(r k 0 - m) := by linarith
  have fp : 0 < (s:ℝ)-j*e := by rw [delta]; exact mul_pos cp (sub_pos.mpr low)
  have val : r k 1 = (c:ℝ)*m / (s - j*e) := by
    rw [delta, x1, mul_div_mul_left _ _ cp.ne']
  have frac : ((q:ℝ)+1)*(r k 1-⌊r k 1⌋) > ⌊r k 1⌋ := by
    have fl : (⌊r k 1⌋ : ℝ) < r k 1 :=
      lt_of_le_of_ne (Int.floor_le _) ((orbit hk hs 1).1.ne_int _).symm
    exact (div_lt_iff₀ (sub_pos.mpr fl)).mp cap
  have test := second_interval hq hj jc cq (by omega) mpos (by omega) ep eq es fp val
    (by linarith) frac
  have nm := no_multiple mpos (by omega : 0 < c) sl near test
  refine ⟨s,sl,lt_of_le_of_ne su ?_,ss,nm,test⟩
  exact fun e => nm (e.symm ▸ dvd_mul_right _ _)
end BlazysSieve

namespace OMA.R_oeis_a233592_R3
open OMA.S_oeis_a233592 BlazysSieve Sykora A233592Astra

/-- The reduced denominator divides q+4. Its residue is c−2j. -/
def H1 : Prop :=
  ∀ q c j D m s : ℕ, 2 ≤ D → ¬IsSquare D → 0 < j → j < c → Nat.Coprime c j →
    q*(q+4) = c^2*D → c ≤ q+1 → 0 < m → 2*j < s → s < c →
    c*m + s = j*(q+2) → ¬ s ∣ c*m →
    (∀ A : ℕ, 0 < A → A ≤ q →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 2) →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 1)) →
    c ∣ q+4 → s + 2*j = c → 4*j < c →
    ¬ ∃ N : ℕ, ∀ i ≥ N, b (j^2*D) i = (q:ℤ)

/-- The reduced denominator splits between q and q+4, dividing neither. -/
def H2 : Prop :=
  ∀ q c j D m s : ℕ, 2 ≤ D → ¬IsSquare D → 0 < j → j < c → Nat.Coprime c j →
    q*(q+4) = c^2*D → c ≤ q+1 → 0 < m → 2*j < s → s < c →
    c*m + s = j*(q+2) → ¬ s ∣ c*m →
    (∀ A : ℕ, 0 < A → A ≤ q →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 2) →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 1)) →
    ¬ c ∣ q+4 → ¬ c ∣ q → ¬ c.Prime →
    ¬ ∃ N : ℕ, ∀ i ≥ N, b (j^2*D) i = (q:ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233592.main := by
  intro first second k hk hs per
  by_contra bad
  obtain ⟨N,p,hp,hper⟩ := per
  have H : ∃ p > 0, ∀ i ≥ N, b k (i+p) = b k i := ⟨p,hp,hper⟩
  let q := (b k N).toNat
  have pos := digit_pos hk hs N
  have dq : b k N = q := by unfold q; omega
  have hq : 1 ≤ q := by omega
  have hfix := fixed_quad hk hs H
  dsimp only at hfix
  rw [dq] at hfix
  push_cast at hfix
  have hit : r k N ^ 2 = (q:ℝ)*(r k N+1) := by linarith
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs N).2 qp hit
  have eq : ∀ i ≥ N, b k i = (q:ℤ) := by
    have const : ∀ a : ℕ, b k (N+a*p) = q := by
      intro a
      induction a with
      | zero => simpa using dq
      | succ a ih => rw [Nat.succ_mul,←Nat.add_assoc,hper _ (by omega),ih]
    intro i he
    exact le_antisymm ((digit_mono hk hs (show i ≤ N+i*p by nlinarith)).trans_eq (const i))
      (dq ▸ digit_mono hk hs he)
  have cap : r k 2 < (q:ℝ)+1 := by
    have d := (digit_mono hk hs (show 2 ≤ N+2 by omega)).trans_eq (eq (N+2) (by omega))
    have d' : (b k 2:ℝ) ≤ q := by exact_mod_cast d
    linarith [show r k 2 < (b k 2:ℝ)+1 from Int.lt_floor_add_one _]
  obtain ⟨ub,sq⟩ := SykoraTerminal.terminal_field hk hs dq H
  obtain ⟨c,j,D,hj,jc,cq,hd,nd,fac,rad,cop⟩ := get_scale hk hq hs sq ub
  let m := (b k 0).toNat
  have p0 := digit_pos hk hs 0
  have dm : b k 0 = m := by unfold m; omega
  have mp : 0 < m := by omega
  have short := small_second hk hs hq ⟨N,hit⟩ bad
  obtain ⟨s,sl,su,ss,nm,test⟩ := integer_test hk hs hq hj jc cq hd nd fac rad dm mp
    short cap (r k N) lo hi hit
  have tail : ∃ n : ℕ, ∀ i ≥ n, b (j^2*D) i = (q:ℤ) := by rw [←rad]; exact ⟨N,eq⟩
  have div : c ∣ q*(q+4) := by rw [fac,pow_two,mul_assoc]; exact dvd_mul_right _ _
  by_cases h : c ∣ q+4
  · have dvs : c ∣ s + 2*j := by
      apply (Nat.dvd_add_right (dvd_mul_right c m)).mp
      rw [← Nat.add_assoc,ss,show j*(q+2)+2*j = j*(q+4) by ring]
      exact dvd_mul_of_dvd_right h j
    have se : s + 2*j = c := by
      obtain ⟨a,ha⟩ := dvs
      rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha'
      · simp at ha; omega
      · simpa using ha
      · have := Nat.mul_le_mul_left c ha'
        omega
    exact first q c j D m s hd nd hj jc cop fac cq mp sl su ss nm test h se (by omega) tail
  · have ndiv : ¬ c ∣ q := by
      intro hc
      have dv : c ∣ s - 2*j := by
        have h1 : c ∣ c*m+(s-2*j) := by
          rw [← Nat.add_sub_assoc sl.le,ss,Nat.mul_add]
          rw [Nat.mul_comm j 2, Nat.add_sub_cancel]
          exact dvd_mul_of_dvd_right hc j
        exact (Nat.dvd_add_right (dvd_mul_right c m)).mp h1
      have := Nat.le_of_dvd (by omega : 0 < s-2*j) dv
      omega
    exact second q c j D m s hd nd hj jc cop fac cq mp sl su ss nm test h ndiv
      (fun pr => h ((pr.dvd_mul.mp div).resolve_left ndiv)) tail

end OMA.R_oeis_a233592_R3

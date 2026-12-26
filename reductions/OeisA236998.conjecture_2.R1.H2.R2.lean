import OMAReductions.R_OeisA236998_conjecture_2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction OeisA236998.conjecture_2.R1.H2.R2 of step OeisA236998.conjecture_2.R1.H2
-- Credit: @3tea-1heart

/-!
Euler's regular extension (a,b) -> (a,a+b+2r), where ab+1=r^2,
acts by adding one row to the other in a determinant-one array.
Descending gives every positive pair, including pairs containing 1.
For each array, varying m gives TWO simultaneous linear progressions
with square steps u^2 and v^2. Neither progression depends on n.
The remaining subproblems ask for additive coverage by their inverse
totient fibers. We remove both whole boundary families first: if u=1 then x=0, y=1
and the second value is v*(v*m+2). If v=1 then y=1 and x=u-1,
so the first value is u*(u*(m+2)-2). Only u,v at least two remain.

Background on regular extensions: A. Dujella, Diophantine m-tuples.
Source problem: Zhi-Wei Sun, OEIS A236998, part (ii).
-/
namespace OMA.R_OeisA236998_conjecture_2_R1_H2_R2

theorem affine_identity (u v x y m : ℕ) (det : u*y = v*x+1) :
    (u*(m*u+2*x)) * (v*(m*v+2*y)) + 1 =
      (m*u*v+u*y+v*x) * (m*u*v+u*y+v*x) := by
  have d : u*y*(u*y) + v*x*(v*x) = 2*(u*y)*(v*x) + 1 := by
    rw [det]
    ring
  nlinarith only [d]

-- Converse: no positive solution is lost by the normalization of the rows.
theorem affine_complete (a b r : ℕ) (ha : 0 < a) (hb : 0 < b)
    (eq : a*b+1=r*r) :
    ∃ u v x y m : ℕ, 0 < u ∧ 0 < v ∧ 0 < m ∧ x < u ∧ y ≤ v ∧ u*y = v*x+1 ∧
      r = m*u*v+u*y+v*x ∧
      ((a = u*(m*u+2*x) ∧ b = v*(m*v+2*y)) ∨
       (b = u*(m*u+2*x) ∧ a = v*(m*v+2*y))) := by
  let P := fun i j t : ℕ =>
    ∃ u v x y m : ℕ, 0 < u ∧ 0 < v ∧ 0 < m ∧ x < u ∧ y ≤ v ∧ u*y = v*x+1 ∧
      t = m*u*v+u*y+v*x ∧
      ((i = u*(m*u+2*x) ∧ j = v*(m*v+2*y)) ∨
       (j = u*(m*u+2*x) ∧ i = v*(m*v+2*y)))
  have flip (i j t : ℕ) (h : P i j t) : P j i t := by
    obtain ⟨u,v,x,y,m,hu,hv,hm,hx,hy,d,e,p⟩ := h
    exact ⟨u,v,x,y,m,hu,hv,hm,hx,hy,d,e,p.symm⟩
  have step (i j t : ℕ) (h : P i j t) : P i (i+j+2*t) (i+t) := by
    obtain ⟨u,v,x,y,m,hu,hv,hm,hx,hy,d,rfl,p⟩ := h
    rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨u,v+u,x,y+x,m,hu,by omega,hm,hx,by omega,?_,?_,Or.inl ⟨rfl,?_⟩⟩
      · rw [Nat.mul_add, Nat.add_mul, d]; omega
      · ring
      · ring
    · refine ⟨u+v,v,x+y,y,m,by omega,hv,hm,by omega,hy,?_,?_,Or.inr ⟨?_,rfl⟩⟩
      · rw [Nat.add_mul, Nat.mul_add, d]; omega
      · ring
      · ring
  suffices all : ∀ t i j : ℕ, 0 < i → 0 < j → i*j+1=t*t → P i j t from all r a b ha hb eq
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have sorted (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (e : i*j+1=t*t) : P i j t := by
      have ht : i < t := by nlinarith
      have hsum : 2*t ≤ i+j := by
        by_contra! h
        have bad := Nat.mul_lt_mul_of_pos_left h hi
        obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ t from ht)
        rw [hw] at e bad
        nlinarith [Nat.zero_le (w*w)]
      let c := i+j-2*t
      have hc : c + 2*t = i+j := by unfold c; omega
      have he : i*c+1=(t-i)*(t-i) := by
        have z := congrArg (fun z : ℕ => i*z) hc
        have ht2 : t = i + (t-i) := by omega
        generalize t-i = w at ht2 ⊢
        rw [ht2] at e z
        nlinarith
      by_cases hz : c = 0
      · rw [hz, Nat.mul_zero] at he
        have root : t-i=1 := by nlinarith
        refine ⟨1,1,0,1,i,by decide,by decide,hi,by decide,by decide,rfl,?_,Or.inl ⟨?_,?_⟩⟩ <;>
          simp only [Nat.mul_one, Nat.one_mul, Nat.mul_zero] <;> omega
      have h := step i c (t-i) (ih (t-i) (by omega) i c hi (by omega) he)
      rwa [show i+c+2*(t-i)=j by omega, show i+(t-i)=t by omega] at h
    intro i j hi hj e
    rcases le_total i j with h | h
    · exact sorted i j hi h e
    · exact flip j i t (sorted j i hj h (by rwa [Nat.mul_comm]))

private theorem combine (i j n : ℕ) (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j)
    (hs : i+j=n) (sq : IsSquare (i.totient*j.totient+1)) :
    ∃ k : ℕ, 0 < k ∧ 2*k < n ∧ IsSquare (k.totient*(n-k).totient+1) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i,hi,by omega,by rwa [show n-i=j by omega]⟩
  · exact ⟨j,hj,by omega,by rwa [show n-j=i by omega, Nat.mul_comm]⟩

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → ¬ 2 ∣ n →
    (¬ ∃ i j t : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧ i+j=n ∧ 0 < t ∧
      (j.totient=i.totient*t*t+2*t ∨ j.totient+2*t=i.totient*t*t)) →
    ∃ i j u v x y m : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧ i+j=n ∧
      1 < u ∧ 1 < v ∧ 0 < m ∧ x < u ∧ y ≤ v ∧ u*y=v*x+1 ∧
      i.totient=u*(m*u+2*x) ∧ j.totient=v*(m*v+2*y)

def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → 2 ∣ n →
    (¬ ∃ i j t : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧ i+j=n ∧ 0 < t ∧
      (j.totient=i.totient*t*t+2*t ∨ j.totient+2*t=i.totient*t*t)) →
    ∃ i j u v x y m : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧ i+j=n ∧
      1 < u ∧ 1 < v ∧ 0 < m ∧ x < u ∧ y ≤ v ∧ u*y=v*x+1 ∧
      i.totient=u*(m*u+2*x) ∧ j.totient=v*(m*v+2*y)

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_2_R1.H2 := by
  intro oddCases evenCases n hn
  by_cases easy : ∃ i j t : ℕ, 0 < i ∧ 0 < j ∧ i ≠ j ∧ i+j=n ∧ 0 < t ∧
      (j.totient=i.totient*t*t+2*t ∨ j.totient+2*t=i.totient*t*t)
  · obtain ⟨i,j,t,hi,hj,hne,hs,ht,e⟩ := easy
    apply combine i j n hi hj hne hs
    rcases e with e | e
    · exact ⟨i.totient*t+1, by rw [e]; ring⟩
    · have hp : 1 ≤ i.totient*t := Nat.mul_pos (Nat.totient_pos.mpr hi) ht
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hp
      refine ⟨z,?_⟩
      have hmul := congrArg (fun q => i.totient*q) e
      have hsq := congrArg (fun q : ℕ => q*q) hz
      nlinarith only [hmul,hsq,hz]
  rcases em (2 ∣ n) with h | h
  · obtain ⟨i,j,u,v,x,y,m,hi,hj,hne,hs,_,_,_,_,_,det,e,f⟩ := evenCases n hn h easy
    apply combine i j n hi hj hne hs
    rw [e,f]
    exact ⟨_,affine_identity u v x y m det⟩
  · obtain ⟨i,j,u,v,x,y,m,hi,hj,hne,hs,_,_,_,_,_,det,e,f⟩ := oddCases n hn h easy
    apply combine i j n hi hj hne hs
    rw [e,f]
    exact ⟨_,affine_identity u v x y m det⟩

end OMA.R_OeisA236998_conjecture_2_R1_H2_R2

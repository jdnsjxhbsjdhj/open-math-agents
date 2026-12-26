import OMAReductions.R_oeis_a176014_R1
-- Credit: @Yusuke-Takagi-Q
-- Lean 4.33.1 port and ordinary-time modifications by Yusuke Takagi with AI assistance.
-- Based on the proofs of Boleslav Bobčík and singletaps.
-- Parent reduction by @saphitv, PR #159073. Statement by @Jakeybakeypants.
-- Left to Solve, copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache-2.0, see LICENSE and NOTICE in lefttosolve2/open-math-agents.

-- The first estimate controls a signed average over block histories.
-- The second step uses it to normalize first visits and their residue-two subset.
-- Dividing the two limits gives the required statement.
namespace OMA.R_oeis_a176014_R1_H2_R2
open Filter Real Finset OMA.S_oeis_a176014
open scoped Classical
def H1 : Prop :=
∀ (a:List Bool→ℕ) (b:List Bool→ℤ) (p:ℕ→(List Bool→ℝ)→ℝ),
a []=0→ b []=0→(∀ i w,a (i::w)= if i then a w+1 else a w)→
(∀ i w,b (i::w)= if i then 2^w.length+3*b w else b w)→
(∀ f,p 0 f= f [])→(∀ n f,p (n+1) f=((Real.sqrt 21-3)/2)*p n (fun w=> f (false::w))+(((Real.sqrt 21-3)/2)*(((Real.sqrt 21-3)/2)/3))*p n (fun w=> f (true::w)))→
∀ (u:List (ℕ×ℕ)→ℕ) (v:ℕ→ List (ℕ×ℕ)→ℝ)
(g:(ℕ→ℕ→ Prop)→ℕ→ℕ→ℕ→ List (ℕ×ℕ)→ Prop),
u []=0→(∀ l r t,u ((l,r)::t)= r-l+u t)→
(∀ i,v i []=0)→(∀ i l r t,v i ((l,r)::t)= log (1+((l-i:ℕ):ℝ))+(1+log (1+((r-l:ℕ):ℝ)))+v r t)→
(∀ o H i k,g o H i k []=(i≤ k))→(∀ o H i k l r t,g o H i k ((l,r)::t)=
(i≤ l∧ l< r∧ H≤ r-l∧ o l r∧ g o H r k t))→
∀ d:ℕ,d=2^60→
let L (j h:ℕ):= log (2+((j+2:ℕ):ℝ)+(((h+1)*d:ℕ):ℝ))
let C:=3*(4+2*((10+5*(d:ℝ))+1)+log (8+(d:ℝ))^2)
∃ t:ℕ,∃ s r:ℝ,0< s∧0< r∧∀ H≥ t,∃ B:ℝ,0≤ B∧∀ j h:ℕ,∀ x:ℤ,∀ z:List Bool→ℝ,
let N:=(h+1)*d
let A (w:List Bool) (i:ℕ):= a (w.take i)
let R (w:List Bool) (i:ℕ):= if (3:ℤ)^i∣2^w.length*x-b w then (3:ℝ)^i else 0
let M (w:List Bool):= Nat.findGreatest (fun n=>∃ l,
 (g (fun i k=> d∣ i∧ d∣ k∧13*(k-i)≤50*(A w k-A w i)) H 0 N l∧
 v 0 l≤1/640000*(u l:ℝ))∧ u l= n) N
(∀ w,w.length= N→|z w|≤1)→(∀ w y,w.length= N→ y.length= N→(∀ i≤ N,d∣ i→ A w i= A y i)→ z w= z y)→
∃ S:Finset ℕ,(∀ m∈ S,L (j-1) h^2≤ C*m)∧
|p N (fun w=> z w*(if A w (h*d)≤ j then if j< a w then R w (j+1)-R w j else 0 else 0))|≤
B*exp (-r*L j h^2)+∑ m∈ S,exp ((40+4*(d:ℝ))*m)*p N (fun w=>|z w| *(if s*m≤ M w then 1 else 0))
def H2 : Prop :=
(∀ (a:List Bool→ℕ) (b:List Bool→ℤ) (p:ℕ→(List Bool→ℝ)→ℝ),
a []=0→ b []=0→(∀ i w,a (i::w)= if i then a w+1 else a w)→
(∀ i w,b (i::w)= if i then 2^w.length+3*b w else b w)→
(∀ f,p 0 f= f [])→(∀ n f,p (n+1) f=((Real.sqrt 21-3)/2)*p n (fun w=> f (false::w))+(((Real.sqrt 21-3)/2)*(((Real.sqrt 21-3)/2)/3))*p n (fun w=> f (true::w)))→
∀ (u:List (ℕ×ℕ)→ℕ) (v:ℕ→ List (ℕ×ℕ)→ℝ)
(g:(ℕ→ℕ→ Prop)→ℕ→ℕ→ℕ→ List (ℕ×ℕ)→ Prop),
u []=0→(∀ l r t,u ((l,r)::t)= r-l+u t)→
(∀ i,v i []=0)→(∀ i l r t,v i ((l,r)::t)= log (1+((l-i:ℕ):ℝ))+(1+log (1+((r-l:ℕ):ℝ)))+v r t)→
(∀ o H i k,g o H i k []=(i≤ k))→(∀ o H i k l r t,g o H i k ((l,r)::t)=
(i≤ l∧ l< r∧ H≤ r-l∧ o l r∧ g o H r k t))→
∀ d:ℕ,d=2^60→
let L (j h:ℕ):= log (2+((j+2:ℕ):ℝ)+(((h+1)*d:ℕ):ℝ))
let C:=3*(4+2*((10+5*(d:ℝ))+1)+log (8+(d:ℝ))^2)
∃ t:ℕ,∃ s r:ℝ,0< s∧0< r∧∀ H≥ t,∃ B:ℝ,0≤ B∧∀ j h:ℕ,∀ x:ℤ,∀ z:List Bool→ℝ,
let N:=(h+1)*d
let A (w:List Bool) (i:ℕ):= a (w.take i)
let R (w:List Bool) (i:ℕ):= if (3:ℤ)^i∣2^w.length*x-b w then (3:ℝ)^i else 0
let M (w:List Bool):= Nat.findGreatest (fun n=>∃ l,
 (g (fun i k=> d∣ i∧ d∣ k∧13*(k-i)≤50*(A w k-A w i)) H 0 N l∧
 v 0 l≤1/640000*(u l:ℝ))∧ u l= n) N
(∀ w,w.length= N→|z w|≤1)→(∀ w y,w.length= N→ y.length= N→(∀ i≤ N,d∣ i→ A w i= A y i)→ z w= z y)→
∃ S:Finset ℕ,(∀ m∈ S,L (j-1) h^2≤ C*m)∧
|p N (fun w=> z w*(if A w (h*d)≤ j then if j< a w then R w (j+1)-R w j else 0 else 0))|≤
B*exp (-r*L j h^2)+∑ m∈ S,exp ((40+4*(d:ℝ))*m)*p N (fun w=>|z w| *(if s*m≤ M w then 1 else 0))) →
let V := fun n : ℕ => (a n : ℝ)
let U := fun n : ℕ =>
  (Set.ncard {m : ℕ | (0 < m ∧ collatz^[n] m = 1 ∧ ∀ k < n, collatz^[k] m ≠ 1) ∧ m % 3 = 2} : ℝ)
let q := (Real.sqrt 21 - 3) / 2
∃ b : ℝ, 0 < b ∧
  Tendsto (fun n : ℕ => q^n * V n) atTop (nhds b) ∧
  Tendsto (fun n : ℕ => q^n * U n) atTop (nhds (b / 3))

theorem main : H1 → H2 → OMA.R_oeis_a176014_R1.H2 := by
  intro f g
  obtain ⟨b,hb,hv,hu⟩ := g f
  have ht := hu.div hv hb.ne'
  rw [show b / 3 / b = 1 / 3 by field_simp] at ht
  apply ht.congr'
  filter_upwards with n
  have hn : 0 < ((Real.sqrt 21 - 3) / 2) ^ n := by
    have : 0 < (Real.sqrt 21 - 3) / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21),Real.sqrt_nonneg (21:ℝ)]
    exact pow_pos this n
  exact mul_div_mul_left _ _ hn.ne'
end OMA.R_oeis_a176014_R1_H2_R2

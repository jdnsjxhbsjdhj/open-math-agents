import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Erdős–Oler, one circle fewer: three points of degree 7

The step is divided on the finite triangulated disk. First the penalty gives a
weighted degree budget for every test function on the points. Next that budget
brings the three points of degree 7 close together, with the points of degree
below 6 next to them. A finite list of closed tours then leaves one arrangement:
a triangle of degree 7 with a point of degree 5 on each side. Last, the penalty
excludes this triangle.

Mathematical source: drdedge/erdos-oler-lean, following Wang, Yue and Zeng,
arXiv:2612.21789v1 (withdrawn). Prepared with AI assistance (Claude Code).
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
open Real Finset
open Complex (exp I)

def H1 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2;let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180;let B x y z:=100*(√(4*y*z-(y+z-x)^2)/√3-1);∃p:ℝ→ℝ→ℝ,let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a;∀u v z m n e:ℝ,V u v z m n e→|p u m|≤45*min 1 (max (u-2) 0)∧(∀r t f g h,V r t u f g h→m+h≤180→0≤p u m+p u h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W u m i j k+W v n j k i+W z e k i j≤B u v z))→∀(f:Fin n→ℝ)(E:Finset (_×_)),(∀x y,(x,y)∈E→(y,x)∈E)→(∀x y z,G x y z→f x+f y-2*f z≤2)→(∀x y z t,G x y z→G y x t→(x,y)∉E→f x+f y-f z-f t≤1)→(∀i,|f (c i)-f (c (i+1))|≤12/5∧(u i≠0→2*f (c i)-f (c (i-1))-f (c (i+1))≤12/5))→60*∑v,f v*(w v-6:ℝ)<200+15*#E

def H2 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;let J x y:=∃z,G x y z∨G y x z;let K x y:=J x y∨∃m,J x m∧J m y;(∀v,4≤w v∧w v≤7)∧#{v|w v=7}=3∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(∀(f:Fin n→ℝ)(E:Finset (_×_)),(∀x y,(x,y)∈E→(y,x)∈E)→(∀x y z,G x y z→f x+f y-2*f z≤2)→(∀x y z t,G x y z→G y x t→(x,y)∉E→f x+f y-f z-f t≤1)→(∀i,|f (c i)-f (c (i+1))|≤12/5∧(u i≠0→2*f (c i)-f (c (i-1))-f (c (i+1))≤12/5))→60*∑v,f v*(w v-6:ℝ)<200+15*#E)→∃x y z,w x=7∧w y=7∧w z=7∧x≠y∧y≠z∧x≠z∧(∀v,w v<6→J x v∨J y v∨J z v∨J x y∧J y z∧w v=5∧∃m,J m v∧J m y∧(J m x∨J m z))∧(K x y∧K y z∨J y z∧∃m o,w o=6∧J x m∧J m o∧J o y∧J o z)

def H3 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;let J x y:=∃z,G x y z∨G y x z;let K x y:=J x y∨∃m,J x m∧J m y;(∀v,4≤w v∧w v≤7)∧#{v|w v=7}=3∧3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(∀(f:Fin n→ℝ)(E:Finset (_×_)),(∀x y,(x,y)∈E→(y,x)∈E)→(∀x y z,G x y z→f x+f y-2*f z≤2)→(∀x y z t,G x y z→G y x t→(x,y)∉E→f x+f y-f z-f t≤1)→(∀i,|f (c i)-f (c (i+1))|≤12/5∧(u i≠0→2*f (c i)-f (c (i-1))-f (c (i+1))≤12/5))→60*∑v,f v*(w v-6:ℝ)<200+15*#E)→(∃x y z,w x=7∧w y=7∧w z=7∧x≠y∧y≠z∧x≠z∧(∀v,w v<6→J x v∨J y v∨J z v∨J x y∧J y z∧w v=5∧∃m,J m v∧J m y∧(J m x∨J m z))∧(K x y∧K y z∨J y z∧∃m o,w o=6∧J x m∧J m o∧J o y∧J o z))→∃x y z a b d,w x=7∧w y=7∧w z=7∧w a=5∧w b=5∧w d=5∧a≠b∧b≠d∧d≠a∧#{v|w v≠6}=6∧G x y z∧G y x a∧G z y b∧G x z d

def H4 : Prop :=
 ∀(k n s:ℕ)[NeZero (s*k)](q:Fin n→ℂ)(c:ZMod (s*k)→Fin n)(r:ℂ)(o:ZMod (s*k)→ℂ)(u:ZMod (s*k)→ℝ)(F:Finset (Fin n×Fin n×Fin n)),let D (x y z:ℂ):=(star (y-x)*(z-x)).im;let T (t:Fin n×Fin n×Fin n):={p|0<D (q t.1) (q t.2.1) p∧0<D (q t.2.1) (q t.2.2) p∧0<D (q t.2.2) (q t.1) p};let j (i:ZMod (s*k)):=if s=3 then 2*(i.val/k) else [0,1,3,4].getD (i.val/k) 0;let e i:=r*exp (π/3*I)^j i;let N x y:=#{t∈F|(x,y)∈[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]};let M x y:=#{i|x=c i∧y=c (i+1)};let h i x:=(star (e i)*(x-q (c i))).re;let l i:=h i (q (c (i+1)));let w v:=#{t∈F|v=t.1∨v=t.2.1∨v=t.2.2}+∑i with c (i+1)=v,(3+(j (i+1)+6-j i)%6);let G x y z:=(x,y,z)∈F∨(y,z,x)∈F∨(z,x,y)∈F;3≤k∧(s=3∧2*n=k*(k+3)∨s=4∧n=k*(k+2))∧‖r‖=1∧c.Injective∧(∀x y,x≠y→1≤dist (q x) (q y))∧(∀i,let d x:=D (o i) (o i+e i) (q x);0≤u i∧u i<1/2∧(j (i+1)≠j i→u (i+1)=0)∧d (c i)=u i∧d (c (i+1))=u (i+1)∧0<l i∧dist (q (c i)) (q (c (i+1)))<√3∧∀x,0≤d x∧(x≠c i→x≠c (i+1)→h i (q x)≤0∨l i≤h i (q x)∨0<D (q (c i)) (q (c (i+1))) (q x)))∧∑i,l i≤ s*k∧∑i,(2/√3*(D 0 (q (c i)) (q (c (i+1)))+l i*(u i+u (i+1)))+l i)<2*n∧(∀t∈F,t.1<t.2.1∧t.1<t.2.2∧0<D (q t.1) (q t.2.1) (q t.2.2)∧∃z R,R<1∧dist (q t.1) z=R∧dist (q t.2.1) z=R∧dist (q t.2.2) z=R∧∀x,R≤dist (q x) z)∧(F:Set _).PairwiseDisjoint T∧(∀x y,N x y≤1∧N x y+M y x=N y x+M x y)∧(∀v,∃x y,G v x y)∧#F+s*k+2=2*n→(∃x y z a b d,w x=7∧w y=7∧w z=7∧w a=5∧w b=5∧w d=5∧a≠b∧b≠d∧d≠a∧#{v|w v≠6}=6∧G x y z∧G y x a∧G z y b∧G x z d)→¬(let L (x y z a:ℝ):=1≤x∧0<a∧x=y+z-2*√(y*z)*cos (a*π/180)∧x<4*sin (a*π/180)^2;let V x y z a b d:=L x y z a∧L y z x b∧L z x y d∧a+b+d=180;let B x y z:=100*(√(4*y*z-(y+z-x)^2)/√3-1);∃p:ℝ→ℝ→ℝ,let E x a r:=∃u v m n h,V u v x m n h∧a+h≤180∧r=4/3*(h-60)+p u m+p v n-B u v x;let W x a i j k:=i*(60-a)+(1-max (j+k-2*i) 0)*(15*min (x-1) 1)+p x a;∀x y z a b d:ℝ,V x y z a b d→|p x a|≤45*min 1 (max (x-2) 0)∧(∀u v m n h,V u v x m n h→a+h≤180→0≤p x a+p x h)∧(∀i j k:ℝ,j+k-2*i≤2→k+i-2*j≤2→i+j-2*k≤2→W x a i j k+W y b j k i+W z d k i j≤B x y z)∧∀h i j:ℝ,E x a h→E y b i→E z d j→h+i+j≤B x y z+40)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  rintro budget close shape excl ⟨k,n,s,inst,q,c,r,o,u,F,a9,a8,a7,a5,rng,h⟩ cert
  have ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,cover,euler⟩ := h
  have cover' : ∀ v, ∃ x y, (v,x,y)∈F∨(x,y,v)∈F∨(y,v,x)∈F := by
    intro v
    obtain ⟨⟨x,y,z⟩,ht,e⟩ := cover v
    rcases e with rfl|rfl|rfl
    · exact ⟨y,z,Or.inl ht⟩
    · exact ⟨z,x,Or.inr (Or.inr ht)⟩
    · exact ⟨x,y,Or.inr (Or.inl ht)⟩
  have h := And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h8 (And.intro h9 (And.intro h10 (And.intro h11 (And.intro cover' euler)))))))))))
  have cert' := cert
  obtain ⟨p,hp⟩ := cert
  have hb := budget k n s q c r o u F h
    ⟨p,fun x y z a b d t => ⟨(hp x y z a b d t).1,(hp x y z a b d t).2.1,(hp x y z a b d t).2.2.1⟩⟩
  have seven (P:Fin n→ℕ) (h9:#{v|P v=9}=0) (h8:#{v|P v=8}=0) (hP:∀v,4≤P v∧P v≤9) : ∀v,4≤P v∧P v≤7 := fun v => by
    have none (i:ℕ) (hi:#{v|P v=i}=0) : P v ≠ i := fun e => by
      have : v ∈ ({v|P v=i}:Finset (Fin n)) := by simpa using e
      rw [Finset.card_eq_zero.1 hi] at this; exact absurd this (Finset.notMem_empty v)
    have := hP v; have := none 9 h9; have := none 8 h8; omega
  have hc := And.intro (seven _ a9 a8 rng) (And.intro a7 h)
  exact excl k n s q c r o u F h (shape k n s q c r o u F hc hb (close k n s q c r o u F hc hb)) cert'

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1

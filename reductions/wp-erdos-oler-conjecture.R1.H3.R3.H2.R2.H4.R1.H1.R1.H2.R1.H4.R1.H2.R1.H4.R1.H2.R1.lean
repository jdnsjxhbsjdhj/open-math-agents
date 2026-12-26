import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# Excess four: the patterns of four vertices of degree seven

On a plane triangulated surface with the budget, four vertices of degree seven form an induced path or square, a path of
three vertices and a separate one, or two separate edges (`H1`); none of these occurs (`H2`, `H3`, `H4`).

Mathematical source: drdedge/erdos-oler-lean, following Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn). The plane
geometry also uses open-math-agents PR #269695. Prepared with AI assistance (Claude Code).
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
open Finset

/-- A star is impossible, and the four vertices form an induced path or square, a path of three and a point, or two edges. -/
def H1 : Prop :=
 ∀(V D:Type) (t:D→ V) (r f:Equiv.Perm D) (C:Finset V)(a b c d:V),
 let g:=fun v=> {d|t d=v}.ncard
 let A:=fun x y=> ∃d,t d=x∧t (r d)=y
 let m:=fun d=> t (f (f d))
 let z:=fun i:ZMod 6=> (![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]:Fin 6→ℤ×ℤ) i
 [a,b,c,d].Nodup∧(∀v∈[a,b,c,d],g v=7)∧(∀v,6<g v→ v∈[a,b,c,d])∧(∀d,r (r d)=d∧r d≠d∧f (f (f d))=d∧f d≠d∧t (f d)=t (r d)∧
  t d≠t (r d))∧(∀v,{d|t d=v}.Finite∧4≤g v∧(v∉C→ g v=6))∧∑v∈C,((g v:ℤ) - 6)=0∧(∀d e,t d=t e→(t (r d)=t (r e)→ d=e)∧
  ∃n:ℕ,(r∘f.symm)^[n] d=e)∧(∀x y w,A x y→ A y w→ A w x→∃d,t d=x∧(t (f d)=y∧m d=w∨t (f d)=w∧m d=y))∧(∀x y,
  Relation.ReflTransGen A x y)∧(∀c:D→ℤ,(Function.support c).Finite→(∀d,c (r d)=-c d)→(∀v,∑ᶠd∈{d|t d=v},c d=0)→∃p:D→ℤ,
  (Function.support p).Finite∧∀d,p (f d)=p d∧p (r d)=p d+c d)∧(∀(S:Finset D) (b:D→ ZMod 6),(∀d∈S,r d∉S)→(∀d,
  b (r d)=-b d)→(∀d,d∉S→ r d∉S→ b d=0)→(∀v,(g v:ZMod 6)=∑ᶠd∈{d|t d=v},b d)→∃k:D→ ZMod 6,(∀d,k (f d)=k d+2∧
  k (r d)=k d+3+b d)∧∑d∈S,(z (k d) - z (k d+b d))=0)∧(∀(S:Finset D) (p:D→(ℤ×ℤ)×ZMod 6),(∀d,p (f d)=((p d).1+z (p d).2,
  (p d).2+2))→(∀d,d∉S→ p (r d)=((p d).1+z (p d).2,(p d).2+3))→(∀d∈S,r d∈S)→(∀l,{d|p d=l}.Finite)∧
  ∃F:Finset ((ℤ×ℤ)×ZMod 6),(∀l,l∉F→{d|p d=l}.ncard=1)∧∀G,F⊆G→∑l∈G,{d|p d=l}.ncard+6=#G)∧(∀(a:V→ℝ) (F:Finset D),(∀d∈F,
  r d∈F)→(∀d,a (t d)+a (t (r d)) - 2*a (m d)≤2)→(∀d,d∉F→ a (t d)+a (t (r d)) - a (m d) - a (m (r d))≤1)→(∀d,
  a (t d) - a (t (r d))≤12/5∧2*a (t d) - a (t (r d)) - a (t (r ((r∘f.symm)^[3] d)))≤12/5)→60*∑v∈C,
  a v*((g v:ℝ) - 6)<200+15*(#F:ℝ))→∃a b c d,[a,b,c,d].Nodup∧(∀v∈[a,b,c,d],g v=7)∧(∀v,6<g v→ v∈[a,b,c,d])∧(A a b∧A b c∧
  A c d∧¬A a c∧¬A b d∨A a b∧A b c∧¬A a c∧¬A d a∧¬A d b∧¬A d c∨A a b∧A c d∧¬A a c∧¬A a d∧¬A b c∧¬A b d)

/-- No induced path or square. -/
def H2 : Prop :=
 ¬∃(V D:Type) (t:D→ V) (r f:Equiv.Perm D) (C:Finset V)(a b c d:V),
 let g:=fun v=> {d|t d=v}.ncard
 let A:=fun x y=> ∃d,t d=x∧t (r d)=y
 let m:=fun d=> t (f (f d))
 let z:=fun i:ZMod 6=> (![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]:Fin 6→ℤ×ℤ) i
 [a,b,c,d].Nodup∧(∀v∈[a,b,c,d],g v=7)∧(∀v,6<g v→ v∈[a,b,c,d])∧A a b∧A b c∧A c d∧¬A a c∧¬A b d∧(∀d,r (r d)=d∧r d≠d∧
  f (f (f d))=d∧f d≠d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀v,{d|t d=v}.Finite∧4≤g v∧(v∉C→ g v=6))∧∑v∈C,((g v:ℤ) - 6)=0∧
  (∀d e,t d=t e→(t (r d)=t (r e)→ d=e)∧∃n:ℕ,(r∘f.symm)^[n] d=e)∧(∀x y w,A x y→ A y w→ A w x→∃d,t d=x∧(t (f d)=y∧
  m d=w∨t (f d)=w∧m d=y))∧(∀x y,Relation.ReflTransGen A x y)∧(∀c:D→ℤ,(Function.support c).Finite→(∀d,c (r d)=-c d)→
  (∀v,∑ᶠd∈{d|t d=v},c d=0)→∃p:D→ℤ,(Function.support p).Finite∧∀d,p (f d)=p d∧p (r d)=p d+c d)∧(∀(S:Finset D) (b:D→
  ZMod 6),(∀d∈S,r d∉S)→(∀d,b (r d)=-b d)→(∀d,d∉S→ r d∉S→ b d=0)→(∀v,(g v:ZMod 6)=∑ᶠd∈{d|t d=v},b d)→∃k:D→ ZMod 6,(∀d,
  k (f d)=k d+2∧k (r d)=k d+3+b d)∧∑d∈S,(z (k d) - z (k d+b d))=0)∧(∀(S:Finset D) (p:D→(ℤ×ℤ)×ZMod 6),(∀d,
  p (f d)=((p d).1+z (p d).2,(p d).2+2))→(∀d,d∉S→ p (r d)=((p d).1+z (p d).2,(p d).2+3))→(∀d∈S,r d∈S)→(∀l,
  {d|p d=l}.Finite)∧∃F:Finset ((ℤ×ℤ)×ZMod 6),(∀l,l∉F→{d|p d=l}.ncard=1)∧∀G,F⊆G→∑l∈G,{d|p d=l}.ncard+6=#G)∧(∀(a:V→
  ℝ) (F:Finset D),(∀d∈F,r d∈F)→(∀d,a (t d)+a (t (r d)) - 2*a (m d)≤2)→(∀d,d∉F→
  a (t d)+a (t (r d)) - a (m d) - a (m (r d))≤1)→(∀d,a (t d) - a (t (r d))≤12/5∧
  2*a (t d) - a (t (r d)) - a (t (r ((r∘f.symm)^[3] d)))≤12/5)→60*∑v∈C,a v*((g v:ℝ) - 6)<200+15*(#F:ℝ))

/-- No path of three with a separate vertex. -/
def H3 : Prop :=
 ¬∃(V D:Type) (t:D→ V) (r f:Equiv.Perm D) (C:Finset V)(a b c d:V),
 let g:=fun v=> {d|t d=v}.ncard
 let A:=fun x y=> ∃d,t d=x∧t (r d)=y
 let m:=fun d=> t (f (f d))
 let z:=fun i:ZMod 6=> (![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]:Fin 6→ℤ×ℤ) i
 [a,b,c,d].Nodup∧(∀v∈[a,b,c,d],g v=7)∧(∀v,6<g v→ v∈[a,b,c,d])∧A a b∧A b c∧¬A a c∧¬A d a∧¬A d b∧¬A d c∧(∀d,r (r d)=d∧
  r d≠d∧f (f (f d))=d∧f d≠d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀v,{d|t d=v}.Finite∧4≤g v∧(v∉C→ g v=6))∧∑v∈C,
  ((g v:ℤ) - 6)=0∧(∀d e,t d=t e→(t (r d)=t (r e)→ d=e)∧∃n:ℕ,(r∘f.symm)^[n] d=e)∧(∀x y w,A x y→ A y w→ A w x→∃d,t d=x∧
  (t (f d)=y∧m d=w∨t (f d)=w∧m d=y))∧(∀x y,Relation.ReflTransGen A x y)∧(∀c:D→ℤ,(Function.support c).Finite→(∀d,
  c (r d)=-c d)→(∀v,∑ᶠd∈{d|t d=v},c d=0)→∃p:D→ℤ,(Function.support p).Finite∧∀d,p (f d)=p d∧p (r d)=p d+c d)∧
  (∀(S:Finset D) (b:D→ ZMod 6),(∀d∈S,r d∉S)→(∀d,b (r d)=-b d)→(∀d,d∉S→ r d∉S→ b d=0)→(∀v,(g v:ZMod 6)=∑ᶠd∈{d|t d=v},
  b d)→∃k:D→ ZMod 6,(∀d,k (f d)=k d+2∧k (r d)=k d+3+b d)∧∑d∈S,(z (k d) - z (k d+b d))=0)∧(∀(S:Finset D) (p:D→
  (ℤ×ℤ)×ZMod 6),(∀d,p (f d)=((p d).1+z (p d).2,(p d).2+2))→(∀d,d∉S→ p (r d)=((p d).1+z (p d).2,(p d).2+3))→(∀d∈S,
  r d∈S)→(∀l,{d|p d=l}.Finite)∧∃F:Finset ((ℤ×ℤ)×ZMod 6),(∀l,l∉F→{d|p d=l}.ncard=1)∧∀G,F⊆G→∑l∈G,{d|p d=l}.ncard+6=#G)∧
  (∀(a:V→ℝ) (F:Finset D),(∀d∈F,r d∈F)→(∀d,a (t d)+a (t (r d)) - 2*a (m d)≤2)→(∀d,d∉F→
  a (t d)+a (t (r d)) - a (m d) - a (m (r d))≤1)→(∀d,a (t d) - a (t (r d))≤12/5∧
  2*a (t d) - a (t (r d)) - a (t (r ((r∘f.symm)^[3] d)))≤12/5)→60*∑v∈C,a v*((g v:ℝ) - 6)<200+15*(#F:ℝ))

/-- No two separate edges. -/
def H4 : Prop :=
 ¬∃(V D:Type) (t:D→ V) (r f:Equiv.Perm D) (C:Finset V)(a b c d:V),
 let g:=fun v=> {d|t d=v}.ncard
 let A:=fun x y=> ∃d,t d=x∧t (r d)=y
 let m:=fun d=> t (f (f d))
 let z:=fun i:ZMod 6=> (![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]:Fin 6→ℤ×ℤ) i
 [a,b,c,d].Nodup∧(∀v∈[a,b,c,d],g v=7)∧(∀v,6<g v→ v∈[a,b,c,d])∧A a b∧A c d∧¬A a c∧¬A a d∧¬A b c∧¬A b d∧(∀d,r (r d)=d∧
  r d≠d∧f (f (f d))=d∧f d≠d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀v,{d|t d=v}.Finite∧4≤g v∧(v∉C→ g v=6))∧∑v∈C,
  ((g v:ℤ) - 6)=0∧(∀d e,t d=t e→(t (r d)=t (r e)→ d=e)∧∃n:ℕ,(r∘f.symm)^[n] d=e)∧(∀x y w,A x y→ A y w→ A w x→∃d,t d=x∧
  (t (f d)=y∧m d=w∨t (f d)=w∧m d=y))∧(∀x y,Relation.ReflTransGen A x y)∧(∀c:D→ℤ,(Function.support c).Finite→(∀d,
  c (r d)=-c d)→(∀v,∑ᶠd∈{d|t d=v},c d=0)→∃p:D→ℤ,(Function.support p).Finite∧∀d,p (f d)=p d∧p (r d)=p d+c d)∧
  (∀(S:Finset D) (b:D→ ZMod 6),(∀d∈S,r d∉S)→(∀d,b (r d)=-b d)→(∀d,d∉S→ r d∉S→ b d=0)→(∀v,(g v:ZMod 6)=∑ᶠd∈{d|t d=v},
  b d)→∃k:D→ ZMod 6,(∀d,k (f d)=k d+2∧k (r d)=k d+3+b d)∧∑d∈S,(z (k d) - z (k d+b d))=0)∧(∀(S:Finset D) (p:D→
  (ℤ×ℤ)×ZMod 6),(∀d,p (f d)=((p d).1+z (p d).2,(p d).2+2))→(∀d,d∉S→ p (r d)=((p d).1+z (p d).2,(p d).2+3))→(∀d∈S,
  r d∈S)→(∀l,{d|p d=l}.Finite)∧∃F:Finset ((ℤ×ℤ)×ZMod 6),(∀l,l∉F→{d|p d=l}.ncard=1)∧∀G,F⊆G→∑l∈G,{d|p d=l}.ncard+6=#G)∧
  (∀(a:V→ℝ) (F:Finset D),(∀d∈F,r d∈F)→(∀d,a (t d)+a (t (r d)) - 2*a (m d)≤2)→(∀d,d∉F→
  a (t d)+a (t (r d)) - a (m d) - a (m (r d))≤1)→(∀d,a (t d) - a (t (r d))≤12/5∧
  2*a (t d) - a (t (r d)) - a (t (r ((r∘f.symm)^[3] d)))≤12/5)→60*∑v∈C,a v*((g v:ℝ) - 6)<200+15*(#F:ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  rintro shapes path cherry two ⟨V,D,t,r,f,C,a,b,c,d,h⟩
  obtain ⟨a,b,c,d,nd,e7,pos,sh⟩ := shapes V D t r f C a b c d h
  have hs := h.2.2.2
  rcases sh with ⟨ab,bc,cd,ac,bd⟩|⟨ab,bc,ac,da,db,dc⟩|⟨ab,cd,ac,ad,bc,bd⟩
  · exact path ⟨V,D,t,r,f,C,a,b,c,d,nd,e7,pos,ab,bc,cd,ac,bd,hs⟩
  · exact cherry ⟨V,D,t,r,f,C,a,b,c,d,nd,e7,pos,ab,bc,ac,da,db,dc,hs⟩
  · exact two ⟨V,D,t,r,f,C,a,b,c,d,nd,e7,pos,ab,cd,ac,ad,bc,bd,hs⟩

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

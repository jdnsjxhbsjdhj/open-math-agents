import OMAReductions.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1

open MeasureTheory ProbabilityTheory Real
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,521≤n→n≤579→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d)∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

def H2 : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,580≤n→n≤633→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d)∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

def H3 : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,634≤n→n≤680→200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d)∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

theorem main : H1 → H2 → H3 → OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1.H4 := by
  intro p1 p2 p3 n lower upper lo hi test
  by_cases h1 : n < 580
  · exact p1 n (by omega) (by omega) lo hi test
  by_cases h2 : n < 634
  · exact p2 n (by omega) (by omega) lo hi test
  exact p3 n (by omega) (by omega) lo hi test

end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H4_R1_H4_R1

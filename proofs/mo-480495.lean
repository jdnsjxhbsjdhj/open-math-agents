import OMAStatements.S_mo_480495
-- Earlier partial proof by: gemini-4-neon-xhigh
namespace OMA.S_mo_480495
open Filter Topology
universe u v
section Criterion
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma afi_ (x:ℕ→ E) (a:ℕ→ℝ) (n:ℕ):
  partialSum x a (n+1) - partialSum x a n=a n• x n:=by
 simp [partialSum,Finset.sum_range_succ]
lemma aid_ (x:ℕ→ E) (a:ℕ→ℝ) {m n:ℕ} (h:m≤ n):
  partialSum x a n - partialSum x a m=∑ i∈Finset.Ico m n,a i• x i:=by
 simp only [partialSum]
 rw [Finset.sum_Ico_eq_sub _ h]
lemma aie_ (x:ℕ→ E) (l:ℕ →₀ ℝ) (N:ℕ)
  (h:∀ i∈l.support,i< N):
  partialSum x l N=Finsupp.linearCombination ℝ x l:=by
 rw [Finsupp.linearCombination_apply,partialSum]
 exact (Finsupp.sum_of_support_subset l (fun i hi=>Finset.mem_range.2 (h i hi))
  (fun i c=>c• x i) (by simp)).symm
lemma ac6_ (x:ℕ→ E) (l:ℕ →₀ ℝ):
  ∃ N,∀ n,N≤ n→ partialSum x l n=Finsupp.linearCombination ℝ x l:=by
 refine ⟨l.support.sup id+1,fun n hn=>aie_ x l n ?_⟩
 intro i hi
 have:=Finset.le_sup (f:=id) hi
 simp only [id] at this
 omega
noncomputable def sumOp (g:ℕ→ StrongDual ℝ E) (x:ℕ→ E) (n:ℕ):E →L[ℝ] E:=
 ∑ i∈Finset.range n,(g i).smulRight (x i)
lemma afj_ (g:ℕ→ StrongDual ℝ E) (x:ℕ→ E) (n:ℕ) (z:E):
  sumOp g x n z=∑ i∈Finset.range n,g i z• x i:=by
 simp [sumOp]
lemma afk_ (x:ℕ→ E) (hx:∀ n,x n≠0) (K:ℝ)
  (hK:∀ (a:ℕ→ℝ) (m n:ℕ),m≤ n→‖partialSum x a m‖≤ K*‖partialSum x a n‖):
  ∃ g:ℕ→ StrongDual ℝ E,∀ (l:ℕ →₀ ℝ) (n:ℕ),
   g n (Finsupp.linearCombination ℝ x l)=l n:=by
 have hcoef:∀ (l:ℕ →₀ ℝ) (n:ℕ),
   |l n| *‖x n‖≤(2* K)*‖Finsupp.linearCombination ℝ x l‖:=by
  intro l n
  obtain ⟨N,hN⟩:=ac6_ x l
  have hs:=hN (max N (n+1)) (le_max_left _ _)
  have h1:=hK l (n+1) (max N (n+1)) (le_max_right _ _)
  have h2:=hK l n (max N (n+1)) ((Nat.le_succ n).trans (le_max_right _ _))
  rw [hs] at h1 h2
  have h3:|l n| *‖x n‖=‖partialSum x l (n+1) - partialSum x l n‖:=by
   rw [afi_,norm_smul,Real.norm_eq_abs]
  rw [h3]
  have:=norm_sub_le (partialSum x l (n+1)) (partialSum x l n)
  linarith
 have hli:LinearIndependent ℝ x:=by
  rw [linearIndependent_iff]
  intro l hl
  ext n
  have h:=hcoef l n
  rw [hl,norm_zero,mul_zero] at h
  have hpos:0<‖x n‖:=norm_pos_iff.2 (hx n)
  have h0:|l n|≤0:=by
   by_contra hc
   push Not at hc
   have:=mul_pos hc hpos
   linarith
  simpa using abs_nonpos_iff.1 h0
 have hext:∀ n,∃ g:StrongDual ℝ E,∀ l:ℕ →₀ ℝ,
   g (Finsupp.linearCombination ℝ x l)=l n:=by
  intro n
  have hpos:0<‖x n‖:=norm_pos_iff.2 (hx n)
  let f0:Submodule.span ℝ (Set.range x) →ₗ[ℝ] ℝ:=(Finsupp.lapply n) ∘ₗ hli.repr
  have hf0:∀ v:Submodule.span ℝ (Set.range x),‖f0 v‖≤(2* K/‖x n‖)*‖v‖:=by
   intro v
   have h:=hcoef (hli.repr v) n
   rw [hli.linearCombination_repr] at h
   rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
   exact h
  obtain ⟨g,hg,-⟩:=exists_extension_norm_eq _ (f0.mkContinuous _ hf0)
  refine ⟨g,fun l=>?_⟩
  have hmem:Finsupp.linearCombination ℝ x l∈Submodule.span ℝ (Set.range x):=by
   rw [← Finsupp.range_linearCombination]
   exact ⟨l,rfl⟩
  have h:=hg ⟨_,hmem⟩
  have hr:hli.repr ⟨_,hmem⟩=l:=hli.repr_eq rfl
  rw [h]
  change (hli.repr ⟨_,hmem⟩) n=l n
  rw [hr]
 choose g hg using hext
 exact ⟨g,fun l n=>hg n l⟩
lemma aif_ (x:ℕ→ E) (K:ℝ)
  (hK:∀ (a:ℕ→ℝ) (m n:ℕ),m≤ n→‖partialSum x a m‖≤ K*‖partialSum x a n‖)
  (g:ℕ→ StrongDual ℝ E)
  (hg:∀ (l:ℕ →₀ ℝ) (n:ℕ),g n (Finsupp.linearCombination ℝ x l)=l n)
  (z:E) (hz:z∈(Submodule.span ℝ (Set.range x)).topologicalClosure):
  Tendsto (fun n=>sumOp g x n z) atTop (𝓝 z):=by
 have hS:∀ (l:ℕ →₀ ℝ) (n:ℕ),
   sumOp g x n (Finsupp.linearCombination ℝ x l)=partialSum x l n:=by
  intro l n
  rw [afj_,partialSum]
  exact Finset.sum_congr rfl fun i _=>by rw [hg]
 have hspan:∀ v∈Submodule.span ℝ (Set.range x),∃ l:ℕ →₀ ℝ,
   Finsupp.linearCombination ℝ x l=v:=by
  intro v hv
  rw [← Finsupp.range_linearCombination] at hv
  exact hv
 have hbd:∀ n,∀ w∈(Submodule.span ℝ (Set.range x)).topologicalClosure,
   ‖sumOp g x n w‖≤ K*‖w‖:=by
  intro n w hw
  have hcl:IsClosed {w:E | ‖sumOp g x n w‖≤ K*‖w‖}:=
   isClosed_le (sumOp g x n).continuous.norm (continuous_const.mul continuous_norm)
  have hsub:((Submodule.span ℝ (Set.range x):Submodule ℝ E):Set E) ⊆
    {w:E | ‖sumOp g x n w‖≤ K*‖w‖}:=by
   intro v hv
   obtain ⟨l,rfl⟩:=hspan v hv
   obtain ⟨N,hN⟩:=ac6_ x l
   have h:=hK l n (max N n) (le_max_right _ _)
   rw [hN _ (le_max_left _ _)] at h
   change ‖sumOp g x n _‖≤_
   rw [hS]
   exact h
  exact closure_minimal hsub hcl hw
 rw [Metric.tendsto_atTop]
 intro ε hε
 have hK1:0< |K| +1:=by positivity
 have hz':z∈closure ((Submodule.span ℝ (Set.range x):Submodule ℝ E):Set E):=hz
 obtain ⟨v,hv,hzv⟩:=Metric.mem_closure_iff.1 hz' (ε/(|K| +1)) (div_pos hε hK1)
 obtain ⟨l,rfl⟩:=hspan v hv
 obtain ⟨N,hN⟩:=ac6_ x l
 refine ⟨N,fun n hn=>?_⟩
 set v:=Finsupp.linearCombination ℝ x l with hvdef
 have hvZ:v∈(Submodule.span ℝ (Set.range x)).topologicalClosure:=
  Submodule.le_topologicalClosure _ hv
 have h1:=hbd n (z - v) (Submodule.sub_mem _ hz hvZ)
 have h2:sumOp g x n v=v:=by rw [hvdef,hS,hN n hn]
 have h3:sumOp g x n z - z=sumOp g x n (z - v) - (z - v):=by
  rw [map_sub,h2]
  abel
 rw [dist_eq_norm] at hzv ⊢
 rw [h3]
 have h4:=norm_sub_le (sumOp g x n (z - v)) (z - v)
 have h5:K*‖z - v‖≤|K| *‖z - v‖:=
  mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
 rw [lt_div_iff₀ hK1] at hzv
 nlinarith
theorem aca_ (x:ℕ→ E) (hx:∀ n,x n≠0) (K:ℝ)
  (hK:∀ (a:ℕ→ℝ) (m n:ℕ),m≤ n→‖partialSum x a m‖≤ K*‖partialSum x a n‖):
  IsBasicSequence x:=by
 obtain ⟨g,hg⟩:=afk_ x hx K hK
 have hgx:∀ i j,g i (x j)=if j=i then 1 else 0:=by
  intro i j
  have h:=hg (Finsupp.single j 1) i
  rw [Finsupp.linearCombination_single,one_smul,Finsupp.single_apply] at h
  exact h
 have hmem:∀ n,x n∈(Submodule.span ℝ (Set.range x)).topologicalClosure:=fun n=>
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,rfl⟩)
 refine ⟨{ basis:=fun n=>⟨x n,hmem n⟩
           coord:=fun n=>(g n).comp
            (Submodule.span ℝ (Set.range x)).topologicalClosure.subtypeL
           ortho:=?_
           expansion:=?_ },fun n=>rfl⟩
 ·intro i j
  simp only [Pi.single_apply]
  change g i (x j)=_
  rw [hgx]
  by_cases h:i=j
  ·subst h
   simp
  ·rw [if_neg h,if_neg (Ne.symm h)]
 ·intro z
  rw [HasSum,SummationFilter.conditional_filter_eq_map_range,tendsto_map'_iff,
   tendsto_subtype_rng]
  refine (aif_ x K hK g hg z z.2).congr fun n=>?_
  rw [afj_]
  simp
theorem IsBasicSequence.exists_bound [CompleteSpace E] {x:ℕ→ E} (h:IsBasicSequence x):
  ∃ K:ℝ,1≤ K∧∀ (a:ℕ→ℝ) (m n:ℕ),m≤ n→
   ‖partialSum x a m‖≤ K*‖partialSum x a n‖:=by
 obtain ⟨b,hb⟩:=h
 have:CompleteSpace (Submodule.span ℝ (Set.range x)).topologicalClosure:=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
 obtain ⟨C,hC⟩:=SchauderBasis.exists_norm_proj_le b
 refine ⟨max C 1,le_max_right _ _,fun a m n hmn=>?_⟩
 have hp:∀ k,partialSum x a k=((∑ i∈Finset.range k,a i• b i:
   (Submodule.span ℝ (Set.range x)).topologicalClosure):E):=by
  intro k
  simp [partialSum,hb]
 have hproj:SchauderBasis.proj b m (∑ i∈Finset.range n,a i• b i)=
   ∑ i∈Finset.range m,a i• b i:=by
  rw [map_sum]
  simp only [map_smul,SchauderBasis.proj_apply_basis_mem,smul_ite,smul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega
 rw [hp,hp,← hproj]
 change ‖SchauderBasis.proj b m (∑ i∈Finset.range n,a i• b i)‖≤
  max C 1*‖(∑ i∈Finset.range n,a i• b i)‖
 exact (ContinuousLinearMap.le_opNorm _ _).trans
  (mul_le_mul_of_nonneg_right ((hC m).trans (le_max_left _ _)) (norm_nonneg _))
theorem IsBasicSequence.ne_zero {x:ℕ→ E} (h:IsBasicSequence x) (n:ℕ):x n≠0:=by
 obtain ⟨b,hb⟩:=h
 rw [← hb n]
 intro h0
 exact b.linearIndependent.ne_zero n (Subtype.ext h0)
end Criterion
section Transfer
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F:Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ac7_ (T:F →L[ℝ] E) (x:ℕ→ F) (a:ℕ→ℝ) (n:ℕ):
  partialSum (fun i=>T (x i)) a n=T (partialSum x a n):=by
 simp [partialSum]
theorem IsBasicSequence.map [CompleteSpace F] (T:F →L[ℝ] E) {c:ℝ} (hc:0< c)
  (hT:∀ w,c*‖w‖≤‖T w‖) {x:ℕ→ F} (h:IsBasicSequence x):
  IsBasicSequence (fun i=>T (x i)):=by
 obtain ⟨K,hK1,hK⟩:=h.exists_bound
 refine aca_ _ (fun n h0=>?_) (‖T‖* K/ c) (fun a m n hmn=>?_)
 ·have h1:=hT (x n)
  rw [h0,norm_zero] at h1
  have h2:=mul_pos hc (norm_pos_iff.2 (h.ne_zero n))
  linarith
 ·rw [ac7_,ac7_]
  have h1:‖partialSum x a n‖≤‖T (partialSum x a n)‖/ c:=by
   rw [le_div_iff₀ hc,mul_comm]
   exact hT _
  calc ‖T (partialSum x a m)‖≤‖T‖*‖partialSum x a m‖:=T.le_opNorm _
   _≤‖T‖*(K*(‖T (partialSum x a n)‖/ c)):=by
    refine mul_le_mul_of_nonneg_left ((hK a m n hmn).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
   _=‖T‖* K/ c*‖T (partialSum x a n)‖:=by ring
theorem IsBoundedlyComplete.map (T:F →L[ℝ] E) {c:ℝ} (hc:0< c)
  (hT:∀ w,c*‖w‖≤‖T w‖) {x:ℕ→ F} (h:IsBoundedlyComplete x):
  IsBoundedlyComplete (fun i=>T (x i)):=by
 rintro a ⟨C,hC⟩
 obtain ⟨y,hy⟩:=h a ⟨C/ c,fun n=>by
  rw [le_div_iff₀ hc,mul_comm]
  have:=hC n
  rw [ac7_] at this
  exact (hT _).trans this⟩
 refine ⟨T y,?_⟩
 have:=(T.continuous.tendsto y).comp hy
 exact this.congr fun n=>(ac7_ T x a n).symm
theorem HasBoundedlyCompleteBasicSequence.map [CompleteSpace F] (T:F →L[ℝ] E) {c:ℝ}
  (hc:0< c) (hT:∀ w,c*‖w‖≤‖T w‖) (h:HasBoundedlyCompleteBasicSequence F):
  HasBoundedlyCompleteBasicSequence E:=by
 obtain ⟨x,hx,hb⟩:=h
 exact ⟨fun i=>T (x i),hx.map T hc hT,hb.map T hc hT⟩
end Transfer
section Blocks
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
def IsBlockSequence (x y:ℕ→ E):Prop:=
 ∃ (p:ℕ→ℕ) (a:ℕ→ℝ),StrictMono p∧
  ∀ k,y k=∑ i∈Finset.Ico (p k) (p (k+1)),a i• x i
lemma ac8_ (p:ℕ→ℕ) (hp:StrictMono p) (c:ℕ→ℕ→ℝ):
  ∃ a:ℕ→ℝ,∀ k,∀ i∈Finset.Ico (p k) (p (k+1)),a i=c k i:=by
 refine ⟨fun i=>∑ j∈Finset.range (i+1),
  if i∈Finset.Ico (p j) (p (j+1)) then c j i else 0,fun k i hi=>?_⟩
 have hi':=Finset.mem_Ico.1 hi
 have hk:k∈Finset.range (i+1):=by
  have:=hp.le_apply (x:=k)
  rw [Finset.mem_range]
  omega
 change (∑ j∈Finset.range (i+1),
  if i∈Finset.Ico (p j) (p (j+1)) then c j i else 0)=c k i
 rw [Finset.sum_eq_single_of_mem k hk,if_pos hi]
 intro j _ hjk
 refine if_neg fun hj=>?_
 have hj':=Finset.mem_Ico.1 hj
 rcases Nat.lt_or_gt_of_ne hjk with h | h
 ·have:=hp.monotone (show j+1≤ k from h)
  omega
 ·have:=hp.monotone (show k+1≤ j from h)
  omega
theorem IsBlockSequence.of_finsupp (x y:ℕ→ E) (p:ℕ→ℕ) (hp:StrictMono p)
  (l:ℕ→ℕ →₀ ℝ) (hl:∀ k,∀ i∈(l k).support,p k≤ i∧i< p (k+1))
  (hy:∀ k,y k=Finsupp.linearCombination ℝ x (l k)):IsBlockSequence x y:=by
 obtain ⟨a,ha⟩:=ac8_ p hp fun k i=>l k i
 refine ⟨p,a,hp,fun k=>?_⟩
 have hsub:(l k).support⊆ Finset.Ico (p k) (p (k+1)):=fun i hi=>
  Finset.mem_Ico.2 (hl k i hi)
 rw [hy,Finsupp.linearCombination_apply,
  Finsupp.sum_of_support_subset _ hsub (fun i c=>c• x i) (by simp)]
 exact Finset.sum_congr rfl fun i hi=>by rw [ha k i hi]
lemma afl_ (x:ℕ→ E) (p:ℕ→ℕ) (hp:StrictMono p) (a:ℕ→ℝ) (n:ℕ):
  ∑ k∈Finset.range n,∑ i∈Finset.Ico (p k) (p (k+1)),a i• x i=
   partialSum x (fun i=>if i< p 0 then 0 else a i) (p n):=by
 induction n with
 | zero=>
   rw [Finset.sum_range_zero,partialSum]
   symm
   apply Finset.sum_eq_zero
   intro i hi
   simp [Finset.mem_range.1 hi]
 | succ n ih=>
   have h:=aid_ x (fun i=>if i< p 0 then 0 else a i)
    (hp (Nat.lt_succ_self n)).le
   have h':∑ i∈Finset.Ico (p n) (p (n+1)),a i• x i=
     ∑ i∈Finset.Ico (p n) (p (n+1)),(if i< p 0 then 0 else a i)• x i:=by
    refine Finset.sum_congr rfl fun i hi=>?_
    have h1:=hp.monotone (Nat.zero_le n)
    have h2:=(Finset.mem_Ico.1 hi).1
    rw [if_neg (by omega)]
   rw [Finset.sum_range_succ,ih,h',← h]
   abel
theorem IsBoundedlyComplete.tendsto_sum_blocks [CompleteSpace E] {x y:ℕ→ E}
  (hx:IsBasicSequence x) (hb:IsBoundedlyComplete x) (hy:IsBlockSequence x y)
  (hC:∃ C:ℝ,∀ n,‖∑ k∈Finset.range n,y k‖≤ C):
  ∃ z:E,Tendsto (fun n=>∑ k∈Finset.range n,y k) atTop (𝓝 z):=by
 obtain ⟨p,a,hp,hya⟩:=hy
 obtain ⟨C,hC⟩:=hC
 obtain ⟨K,hK1,hK⟩:=hx.exists_bound
 have hsum:∀ n,∑ k∈Finset.range n,y k=
   partialSum x (fun i=>if i< p 0 then 0 else a i) (p n):=by
  intro n
  rw [← afl_ x p hp a n]
  exact Finset.sum_congr rfl fun k _=>hya k
 obtain ⟨z,hz⟩:=hb (fun i=>if i< p 0 then 0 else a i) ⟨K* C,fun n=>by
  refine (hK _ n (p n) (hp.le_apply)).trans ?_
  rw [← hsum]
  exact mul_le_mul_of_nonneg_left (hC n) (by linarith)⟩
 exact ⟨z,(hz.comp hp.tendsto_atTop).congr fun n=>(hsum n).symm⟩
theorem IsBoundedlyComplete.tendsto_block_zero [CompleteSpace E] {x y:ℕ→ E}
  (hx:IsBasicSequence x) (hb:IsBoundedlyComplete x) (hy:IsBlockSequence x y)
  (hC:∃ C:ℝ,∀ n,‖∑ k∈Finset.range n,y k‖≤ C):
  Tendsto (fun k=>‖y k‖) atTop (𝓝 0):=by
 obtain ⟨z,h1⟩:=hb.tendsto_sum_blocks hx hy hC
 have h2:=((h1.comp (tendsto_add_atTop_nat 1)).sub h1).norm
 rw [sub_self,norm_zero] at h2
 refine h2.congr fun n=>?_
 simp [Finset.sum_range_succ]
lemma IsBlockSequence.smul {x y:ℕ→ E} (hy:IsBlockSequence x y) (b:ℕ→ℝ):
  IsBlockSequence x (fun k=>b k• y k):=by
 obtain ⟨p,a,hp,hya⟩:=hy
 obtain ⟨a',ha'⟩:=ac8_ p hp fun k i=>b k* a i
 refine ⟨p,a',hp,fun k=>?_⟩
 change b k• y k=_
 rw [hya,Finset.smul_sum]
 exact Finset.sum_congr rfl fun i hi=>by rw [ha' k i hi,mul_smul]
lemma IsBlockSequence.bound {x y:ℕ→ E} (hy:IsBlockSequence x y) {K:ℝ}
  (hK:∀ (a:ℕ→ℝ) (m n:ℕ),m≤ n→‖partialSum x a m‖≤ K*‖partialSum x a n‖)
  (b:ℕ→ℝ) (m n:ℕ) (hmn:m≤ n):
  ‖partialSum y b m‖≤ K*‖partialSum y b n‖:=by
 obtain ⟨p,a,hp,hya⟩:=hy
 obtain ⟨a',ha'⟩:=ac8_ p hp fun k i=>b k* a i
 have hsum:∀ n,partialSum y b n=
   partialSum x (fun i=>if i< p 0 then 0 else a' i) (p n):=by
  intro n
  rw [← afl_ x p hp a' n,partialSum]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [hya,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi=>by rw [ha' k i hi,mul_smul]
 rw [hsum,hsum]
 exact hK _ _ _ (hp.monotone hmn)
theorem IsBlockSequence.isBoundedlyComplete [CompleteSpace E] {x y:ℕ→ E}
 (hy:IsBlockSequence x y) (hx:IsBasicSequence x) (hb:IsBoundedlyComplete x):
 IsBoundedlyComplete y:=fun b hC=>hb.tendsto_sum_blocks hx (hy.smul b) hC
end Blocks
section Perturbation
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma afm_ (x:ℕ→ E) (hx:∀ n,‖x n‖=1) (K:ℝ) (hK0:0≤ K)
  (hK:∀ (a:ℕ→ℝ) (m n:ℕ),m≤ n→‖partialSum x a m‖≤ K*‖partialSum x a n‖):
  ∃ g:ℕ→ StrongDual ℝ E,(∀ i j,g i (x j)=if j=i then 1 else 0)∧
   ∀ n,‖g n‖≤2* K:=by
 have hx0:∀ n,x n≠0:=fun n h=>by
  have:=hx n
  rw [h,norm_zero] at this
  exact zero_ne_one this
 obtain ⟨g,hg⟩:=afk_ x hx0 K hK
 have hbd:∀ n,∀ v:Submodule.span ℝ (Set.range x),‖(g n).comp
   (Submodule.span ℝ (Set.range x)).subtypeL v‖≤2* K*‖v‖:=by
  intro n v
  obtain ⟨l,hl⟩:∃ l:ℕ →₀ ℝ,Finsupp.linearCombination ℝ x l=(v:E):=by
   have hv:(v:E)∈Submodule.span ℝ (Set.range x):=v.2
   have hr:=Finsupp.range_linearCombination (R:=ℝ) (v:=x)
   have hv':(v:E)∈LinearMap.range (Finsupp.linearCombination ℝ x):=by
    rw [hr]
    exact hv
   exact hv'
  obtain ⟨N,hN⟩:=ac6_ x l
  have h1:=hK l (n+1) (max N (n+1)) (le_max_right _ _)
  have h2:=hK l n (max N (n+1)) ((Nat.le_succ n).trans (le_max_right _ _))
  rw [hN _ (le_max_left _ _)] at h1 h2
  have h3:|l n|=‖partialSum x l (n+1) - partialSum x l n‖:=by
   rw [afi_,norm_smul,Real.norm_eq_abs,hx,mul_one]
  have h4:=norm_sub_le (partialSum x l (n+1)) (partialSum x l n)
  change ‖g n (v:E)‖≤2* K*‖(v:E)‖
  rw [← hl,hg,Real.norm_eq_abs,h3]
  linarith
 choose G hG hGn using fun n=>exists_extension_norm_eq (Submodule.span ℝ (Set.range x))
  ((g n).comp (Submodule.span ℝ (Set.range x)).subtypeL)
 refine ⟨G,fun i j=>?_,fun n=>?_⟩
 ·have h:=hG i ⟨x j,Submodule.subset_span ⟨j,rfl⟩⟩
  rw [h]
  change g i (x j)=_
  have h2:=hg (Finsupp.single j 1) i
  rwa [Finsupp.linearCombination_single,one_smul,Finsupp.single_apply] at h2
 ·rw [hGn]
  exact ContinuousLinearMap.opNorm_le_bound _ (by linarith) (hbd n)
theorem afn_ [CompleteSpace E] (S:Submodule ℝ E) (hS:IsClosed (S:Set E))
  (y:ℕ→ E) (hb:IsBoundedlyComplete y) (hn:∀ n,‖y n‖=1) (K:ℝ) (hK1:1≤ K)
  (hK:∀ (a:ℕ→ℝ) (m n:ℕ),m≤ n→‖partialSum y a m‖≤ K*‖partialSum y a n‖)
  (s:ℕ→ E) (hs:∀ n,s n∈S) (hsy:∀ n,‖s n - y n‖≤1/(8* K)*(1/2)^ n):
  HasBoundedlyCompleteBasicSequence S:=by
 have hK0:0< K:=by linarith
 obtain ⟨g,hg,hgn⟩:=afm_ y hn K hK0.le hK
 have hy0:∀ n,y n≠0:=fun n h=>by
  have:=hn n
  rw [h,norm_zero] at this
  exact zero_ne_one this
 have hyb:IsBasicSequence y:=aca_ y hy0 K hK
 let R:ℕ→ E →L[ℝ] E:=fun n=>(g n).smulRight (s n - y n)
 have hR:∀ n,‖R n‖≤1/4*(1/2)^ n:=by
  intro n
  have h1:‖R n‖=‖g n‖*‖s n - y n‖:=ContinuousLinearMap.norm_smulRight_apply _ _
  have h2:‖g n‖*‖s n - y n‖≤(2* K)*(1/(8* K)*(1/2)^ n):=
   mul_le_mul (hgn n) (hsy n) (norm_nonneg _) (by linarith)
  have h3:(2* K)*(1/(8* K)*(1/2:ℝ)^ n)=1/4*(1/2)^ n:=by
   field_simp
   norm_num
  rw [h1]
  linarith
 have hgeo:HasSum (fun n:ℕ=>1/4*(1/2:ℝ)^ n) (1/4*2):=
  hasSum_geometric_two.mul_left _
 have hsum:Summable R:=Summable.of_norm_bounded hgeo.summable hR
 have hV:‖∑' n,R n‖≤1/2:=by
  have:=tsum_of_norm_bounded hgeo hR
  linarith
 let U:E →L[ℝ] E:=ContinuousLinearMap.id ℝ E+∑' n,R n
 have hU:∀ w,(1/2)*‖w‖≤‖U w‖:=by
  intro w
  have h1:‖(∑' n,R n) w‖≤1/2*‖w‖:=
   (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have h2:w=U w - (∑' n,R n) w:=by simp [U]
  have h3:=norm_sub_le (U w) ((∑' n,R n) w)
  rw [← h2] at h3
  linarith
 have hUy:∀ j,U (y j)=s j:=by
  intro j
  have h1:(∑' n,R n) (y j)=∑' n,R n (y j):=
   ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ E (y j)) hsum
  have h2:∑' n,R n (y j)=s j - y j:=by
   rw [tsum_eq_single j]
   ·simp [R,hg]
   ·intro n hnj
    simp [R,hg,Ne.symm hnj]
  simp [U,h1,h2]
 have hsb:IsBasicSequence s:=by
  have:=hyb.map U (by norm_num) hU
  simpa only [hUy] using this
 have hsc:IsBoundedlyComplete s:=by
  have:=hb.map U (by norm_num) hU
  simpa only [hUy] using this
 let t:ℕ→ S:=fun n=>⟨s n,hs n⟩
 have ht:∀ a n,((partialSum t a n:S):E)=partialSum s a n:=by
  intro a n
  simp [partialSum,t]
 obtain ⟨L,hL1,hL⟩:=hsb.exists_bound
 refine ⟨t,aca_ t (fun n h=>hsb.ne_zero n (congrArg Subtype.val h)) L
  fun a m n hmn=>?_,?_⟩
 ·have:=hL a m n hmn
  rw [← ht,← ht] at this
  exact this
 ·rintro a ⟨C,hC⟩
  obtain ⟨z,hz⟩:=hsc a ⟨C,fun n=>by
   rw [← ht]
   exact hC n⟩
  have hzS:z∈S:=hS.mem_of_tendsto hz (Eventually.of_forall fun n=>by
   rw [← ht]
   exact (partialSum t a n).2)
  exact ⟨⟨z,hzS⟩,tendsto_subtype_rng.2 (hz.congr fun n=>(ht a n).symm)⟩
def StrictlySingular {F:Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] (T:E →L[ℝ] F):
  Prop:=
 ∀ M:Submodule ℝ E,IsClosed (M:Set E)→¬ FiniteDimensional ℝ M→
  ∀ c:ℝ,0< c→∃ x∈M,‖T x‖< c*‖x‖
lemma StrictlySingular.exists_tail {F:Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T:E →L[ℝ] F} (hT:StrictlySingular T) {x:ℕ→ E} (hx:LinearIndependent ℝ x)
  (N:ℕ) (ε:ℝ) (hε:0<ε):
  ∃ l:ℕ →₀ ℝ,(∀ i∈l.support,N≤ i)∧‖Finsupp.linearCombination ℝ x l‖=1∧
   ‖T (Finsupp.linearCombination ℝ x l)‖<ε:=by
 let A:=Submodule.span ℝ (Set.range fun i=>x (i+ N))
 have hinf:¬ FiniteDimensional ℝ A.topologicalClosure:=by
  intro hF
  let v:ℕ→ A.topologicalClosure:=fun i=>
   ⟨x (i+ N),Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)⟩
  have hv:LinearIndependent ℝ v:=LinearIndependent.of_comp A.topologicalClosure.subtype
   (hx.comp (fun i=>i+ N) (add_left_injective N))
  exact Module.Finite.not_linearIndependent_of_infinite v hv
 obtain ⟨w,hw,hTw⟩:=hT _ (Submodule.isClosed_topologicalClosure A) hinf ε hε
 have hopen:IsOpen {w:E | ‖T w‖<ε*‖w‖}:=
  isOpen_lt T.continuous.norm (continuous_const.mul continuous_norm)
 obtain ⟨u,hu,huA⟩:=mem_closure_iff.1 (show w∈closure (A:Set E) from hw) _ hopen hTw
 have hu0:0<‖u‖:=by
  by_contra h
  have h0:‖u‖=0:=le_antisymm (not_lt.1 h) (norm_nonneg _)
  have h1:‖T u‖<ε*‖u‖:=hu
  rw [h0,mul_zero] at h1
  exact absurd h1 (not_lt.2 (norm_nonneg _))
 obtain ⟨m,hm⟩:=(Finsupp.mem_span_range_iff_exists_finsupp).1 huA
 refine ⟨‖u‖⁻¹• m.mapDomain (fun i=>i+ N),?_,?_⟩
 ·intro i hi
  have h1:=Finsupp.support_smul hi
  have h2:=Finsupp.mapDomain_support h1
  obtain ⟨j,-,rfl⟩:=Finset.mem_image.1 h2
  omega
 ·have h1:Finsupp.linearCombination ℝ x (‖u‖⁻¹• m.mapDomain (fun i=>i+ N))=
    ‖u‖⁻¹• u:=by
   rw [map_smul,Finsupp.linearCombination_mapDomain,← hm]
   rfl
  rw [h1]
  refine ⟨by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hu0.ne'],?_⟩
  rw [map_smul,norm_smul,norm_inv,norm_norm,inv_mul_lt_iff₀ hu0,mul_comm]
  exact hu
theorem aig_ [CompleteSpace E] {F:Type v} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (T:E →L[ℝ] F) (hT:StrictlySingular T) (S:Submodule ℝ E)
  (hS:IsClosed (S:Set E))
  (hTS:∀ (w:E) (ε:ℝ),0<ε→‖T w‖<ε→∃ s∈S,‖s - w‖≤ε)
  (hfree:¬ HasBoundedlyCompleteBasicSequence S):
  ¬ HasBoundedlyCompleteBasicSequence E:=by
 rintro ⟨x,hx,hb⟩
 obtain ⟨K,hK1,hK⟩:=hx.exists_bound
 have hK0:0< K:=by linarith
 have hli:LinearIndependent ℝ x:=by
  obtain ⟨b,hbx⟩:=hx
  have h1:=b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have h2:(Submodule.subtype _ ∘ fun i=>b i)=x:=funext hbx
  rwa [h2] at h1
 choose l hl hl1 hlT using fun N (k:ℕ)=>
  hT.exists_tail hli N (1/(8* K)*(1/2)^ k) (by positivity)
 let p:ℕ→ℕ:=fun k=>Nat.rec 0 (fun k N=>max (N+1) ((l N k).support.sup id+1)) k
 have hps:∀ k,p (k+1)=max (p k+1) ((l (p k) k).support.sup id+1):=fun k=>rfl
 have hp:StrictMono p:=strictMono_nat_of_lt_succ fun k=>by
  rw [hps]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
 let y:ℕ→ E:=fun k=>Finsupp.linearCombination ℝ x (l (p k) k)
 have hy:IsBlockSequence x y:=IsBlockSequence.of_finsupp x y p hp (fun k=>l (p k) k)
  (fun k i hi=>⟨hl _ _ i hi,by
   rw [hps]
   have:=Finset.le_sup (f:=id) hi
   simp only [id] at this
   exact lt_of_lt_of_le (Nat.lt_succ_of_le this) (le_max_right _ _)⟩) (fun k=>rfl)
 choose s hsS hs using fun k=>hTS (y k) _ (by positivity) (hlT (p k) k)
 exact hfree (afn_ S hS y (hy.isBoundedlyComplete hx hb) (fun k=>hl1 _ _) K hK1
  (fun a m n hmn=>hy.bound hK a m n hmn) s hsS hs)
end Perturbation
section Criterion2
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem aih_ [CompleteSpace E]
  (y:ℕ→ E) (hb:IsBoundedlyComplete y) (hn:∀ n,‖y n‖=1) (K:ℝ) (hK1:1≤ K)
  (hK:∀ (a:ℕ→ℝ) (m n:ℕ),m≤ n→‖partialSum y a m‖≤ K*‖partialSum y a n‖)
  (s:ℕ→ E) (hsy:∀ n,‖s n - y n‖≤1/(8* K)*(1/2)^ n):
  HasBoundedlyCompleteBasicSequence (⊤ : Submodule ℝ E)∧
   IsBasicSequence s∧IsBoundedlyComplete s:=by
 have hK0:0< K:=by linarith
 obtain ⟨g,hg,hgn⟩:=afm_ y hn K hK0.le hK
 have hy0:∀ n,y n≠0:=fun n h=>by
  have:=hn n
  rw [h,norm_zero] at this
  exact zero_ne_one this
 have hyb:IsBasicSequence y:=aca_ y hy0 K hK
 let R:ℕ→ E →L[ℝ] E:=fun n=>(g n).smulRight (s n - y n)
 have hR:∀ n,‖R n‖≤1/4*(1/2)^ n:=by
  intro n
  have h1:‖R n‖=‖g n‖*‖s n - y n‖:=ContinuousLinearMap.norm_smulRight_apply _ _
  have h2:‖g n‖*‖s n - y n‖≤(2* K)*(1/(8* K)*(1/2)^ n):=
   mul_le_mul (hgn n) (hsy n) (norm_nonneg _) (by linarith)
  have h3:(2* K)*(1/(8* K)*(1/2:ℝ)^ n)=1/4*(1/2)^ n:=by
   field_simp
   norm_num
  rw [h1]
  linarith
 have hgeo:HasSum (fun n:ℕ=>1/4*(1/2:ℝ)^ n) (1/4*2):=
  hasSum_geometric_two.mul_left _
 have hsum:Summable R:=Summable.of_norm_bounded hgeo.summable hR
 have hV:‖∑' n,R n‖≤1/2:=by
  have:=tsum_of_norm_bounded hgeo hR
  linarith
 let U:E →L[ℝ] E:=ContinuousLinearMap.id ℝ E+∑' n,R n
 have hU:∀ w,(1/2)*‖w‖≤‖U w‖:=by
  intro w
  have h1:‖(∑' n,R n) w‖≤1/2*‖w‖:=
   (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have h2:w=U w - (∑' n,R n) w:=by simp [U]
  have h3:=norm_sub_le (U w) ((∑' n,R n) w)
  rw [← h2] at h3
  linarith
 have hUy:∀ j,U (y j)=s j:=by
  intro j
  have h1:(∑' n,R n) (y j)=∑' n,R n (y j):=
   ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ E (y j)) hsum
  have h2:∑' n,R n (y j)=s j - y j:=by
   rw [tsum_eq_single j]
   ·simp [R,hg]
   ·intro n hnj
    simp [R,hg,Ne.symm hnj]
  simp [U,h1,h2]
 refine ⟨afn_ ⊤ isClosed_univ y hb hn K hK1 hK s (fun _=>trivial) hsy,?_,?_⟩
 ·have:=hyb.map U (by norm_num) hU
  simpa only [hUy] using this
 ·have:=hb.map U (by norm_num) hU
  simpa only [hUy] using this
structure BasisProj (P:ℕ→ E →L[ℝ] E):Prop where
 finite:∀ n,FiniteDimensional ℝ (LinearMap.range (P n).toLinearMap)
 comp:∀ m n x,P m (P n x)=P (min m n) x
 tendsto:∀ x,Tendsto (fun n=>P n x) atTop (𝓝 x)
def IsBlocked (P:ℕ→ E →L[ℝ] E) (x:ℕ→ E):Prop:=
 ∃ p:ℕ→ℕ,StrictMono p∧∀ k,P (p k) (x k)=0∧P (p (k+1)) (x k)=x k
def BlockCondition (P:ℕ→ E →L[ℝ] E):Prop:=
 ∀ x:ℕ→ E,IsBlocked P x→(∀ k,1/2≤‖x k‖∧‖x k‖≤2)→
  ∃ y:ℕ→ E,IsBlockSequence x y∧(∃ c:ℝ,0< c∧∀ k,c≤‖y k‖)∧
   ∃ C:ℝ,∀ n,‖∑ k∈Finset.range n,y k‖≤ C
lemma aii_ {F:Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] (T:E →L[ℝ] F)
  (hT:FiniteDimensional ℝ (LinearMap.range T.toLinearMap)) {x:ℕ→ E}
  (hx:LinearIndependent ℝ x) (N:ℕ):
  ∃ l:ℕ →₀ ℝ,(∀ i∈l.support,N≤ i)∧‖Finsupp.linearCombination ℝ x l‖=1∧
   T (Finsupp.linearCombination ℝ x l)=0:=by
 have hxN:LinearIndependent ℝ fun i=>x (i+ N):=
  hx.comp (fun i=>i+ N) (add_left_injective N)
 let v:ℕ→ LinearMap.range T.toLinearMap:=fun i=>⟨T (x (i+ N)),⟨_,rfl⟩⟩
 have hnot:¬ LinearIndependent ℝ v:=Module.Finite.not_linearIndependent_of_infinite v
 rw [linearIndependent_iff] at hnot
 push Not at hnot
 obtain ⟨m,hm,hm0⟩:=hnot
 set u:=Finsupp.linearCombination ℝ (fun i=>x (i+ N)) m with hu
 have hu0:u≠0:=fun h=>hm0 (linearIndependent_iff.1 hxN m h)
 have hTu:T u=0:=by
  have h1:=congrArg (Submodule.subtype _) hm
  rw [Finsupp.apply_linearCombination,map_zero] at h1
  have h2:=Finsupp.apply_linearCombination ℝ T.toLinearMap (fun i=>x (i+ N)) m
  exact h2.trans h1
 have hpos:0<‖u‖:=norm_pos_iff.2 hu0
 refine ⟨‖u‖⁻¹• m.mapDomain (fun i=>i+ N),?_,?_⟩
 ·intro i hi
  obtain ⟨j,-,rfl⟩:=Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul hi))
  omega
 ·have h1:Finsupp.linearCombination ℝ x (‖u‖⁻¹• m.mapDomain (fun i=>i+ N))=
    ‖u‖⁻¹• u:=by
   rw [map_smul,Finsupp.linearCombination_mapDomain]
   rfl
  rw [h1]
  exact ⟨by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hpos.ne'],
   by rw [map_smul,hTu,smul_zero]⟩
theorem BlockCondition.not_has [CompleteSpace E] {P:ℕ→ E →L[ℝ] E} (hP:BasisProj P)
  (h:BlockCondition P):¬ HasBoundedlyCompleteBasicSequence E:=by
 rintro ⟨x,hx,hb⟩
 obtain ⟨K,hK1,hK⟩:=hx.exists_bound
 have hK0:0< K:=by linarith
 have hli:LinearIndependent ℝ x:=by
  obtain ⟨b,hbx⟩:=hx
  have h1:=b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have h2:(Submodule.subtype _ ∘ fun i=>b i)=x:=funext hbx
  rwa [h2] at h1
 choose l hl hl1 hl0 using fun N n=>aii_ (P n) (hP.finite n) hli N
 have hδ:∀ k:ℕ,0<1/(8* K)*(1/2:ℝ)^ k:=fun k=>by positivity
 have hnear:∀ (z:E) (k:ℕ),∃ n0,∀ n,n0≤ n→
   ‖P n z - z‖≤1/(8* K)*(1/2:ℝ)^ k:=by
  intro z k
  obtain ⟨n0,h0⟩:=(Metric.tendsto_atTop.1 (hP.tendsto z)) _ (hδ k)
  exact ⟨n0,fun n hn=>by
   rw [← dist_eq_norm]
   exact (h0 n hn).le⟩
 choose r hr using hnear
 let step:ℕ→ℕ × ℕ→ℕ × ℕ:=fun k q=>
  (max (q.1+1) ((l q.1 q.2).support.sup id+1),
   max (q.2+1) (r (Finsupp.linearCombination ℝ x (l q.1 q.2)) k))
 let q:ℕ→ℕ × ℕ:=fun k=>Nat.rec (0,0) step k
 have hqs:∀ k,q (k+1)=step k (q k):=fun k=>rfl
 let z:ℕ→ E:=fun k=>Finsupp.linearCombination ℝ x (l (q k).1 (q k).2)
 have hp:StrictMono fun k=>(q k).1:=strictMono_nat_of_lt_succ fun k=>by
  rw [hqs]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
 have hp2:StrictMono fun k=>(q k).2:=strictMono_nat_of_lt_succ fun k=>by
  rw [hqs]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
 have hz:IsBlockSequence x z:=IsBlockSequence.of_finsupp x z _ hp
  (fun k=>l (q k).1 (q k).2) (fun k i hi=>⟨hl _ _ i hi,by
   have:=Finset.le_sup (f:=id) hi
   simp only [id] at this
   rw [hqs]
   exact lt_of_lt_of_le (Nat.lt_succ_of_le this) (le_max_right _ _)⟩) (fun k=>rfl)
 let s:ℕ→ E:=fun k=>P (q (k+1)).2 (z k)
 have hs:∀ k,‖s k - z k‖≤1/(8* K)*(1/2)^ k:=fun k=>
  hr (z k) k _ (by rw [hqs]; exact le_max_right _ _)
 have hz1:∀ k,‖z k‖=1:=fun k=>hl1 _ _
 obtain ⟨-,hsb,hsc⟩:=aih_ z (hz.isBoundedlyComplete hx hb) hz1 K hK1
  (fun a m n hmn=>hz.bound hK a m n hmn) s hs
 have hsmall:∀ k,‖s k - z k‖≤1/2:=by
  intro k
  refine (hs k).trans ?_
  have h1:(1/2:ℝ)^ k≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have h2:1/(8* K)≤1/2:=one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3:0<1/(8* K):=by positivity
  nlinarith
 have hblk:IsBlocked P s:=by
  refine ⟨fun k=>(q k).2,hp2,fun k=>⟨?_,?_⟩⟩
  ·change P (q k).2 (P (q (k+1)).2 (z k))=0
   rw [hP.comp,min_eq_left (hp2.monotone (Nat.le_succ k))]
   exact hl0 _ _
  ·change P (q (k+1)).2 (P (q (k+1)).2 (z k))=P (q (k+1)).2 (z k)
   rw [hP.comp,min_self]
 obtain ⟨y,hy,⟨c,hc,hcy⟩,hC⟩:=h s hblk fun k=>by
  have h1:=hsmall k
  have h2:=hz1 k
  have h3:=norm_sub_norm_le (z k) (s k)
  have h4:=norm_sub_norm_le (s k) (z k)
  rw [norm_sub_rev] at h3
  constructor <;> linarith
 have h1:=hsc.tendsto_block_zero hsb hy hC
 exact absurd (ge_of_tendsto' h1 hcy) (not_le.2 hc)
end Criterion2
section EllOne
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem aij_ [CompleteSpace E] (x:ℕ→ E) (δ:ℝ) (hδ:0<δ) (hx:∀ n,‖x n‖≤1)
  (h:∀ (a:ℕ→ℝ) (n:ℕ),δ*∑ i∈Finset.range n,|a i|≤‖partialSum x a n‖):
  HasBoundedlyCompleteBasicSequence E:=by
 have hup:∀ (a:ℕ→ℝ) n,‖partialSum x a n‖≤∑ i∈Finset.range n,|a i|:=by
  intro a n
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i)
 refine ⟨x,aca_ x (fun n h0=>?_) δ⁻¹ (fun a m n hmn=>?_),?_⟩
 ·have h1:=h (fun i=>if i=n then 1 else 0) (n+1)
  have h2:partialSum x (fun i=>if i=n then 1 else 0) (n+1)=x n:=by
   simp [partialSum]
  rw [h2,h0,norm_zero,Finset.sum_range_succ] at h1
  simp only [if_true,abs_one] at h1
  have h3:0≤∑ i∈Finset.range n,|(if i=n then (1:ℝ) else 0)|:=
   Finset.sum_nonneg fun _ _=>abs_nonneg _
  nlinarith
 ·rw [le_inv_mul_iff₀ hδ]
  refine le_trans (mul_le_mul_of_nonneg_left ((hup a m).trans ?_) hδ.le) (h a n)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _=>abs_nonneg _
 ·rintro a ⟨C,hC⟩
  have hs:Summable fun i=>|a i|:=
   summable_of_sum_range_le (fun _=>abs_nonneg _) (c:=C/δ) fun n=>by
    rw [le_div_iff₀ hδ,mul_comm]
    exact (h a n).trans (hC n)
  have hs2:Summable fun i=>a i• x i:=Summable.of_norm_bounded hs fun i=>by
   rw [norm_smul,Real.norm_eq_abs]
   exact mul_le_of_le_one_right (abs_nonneg _) (hx i)
  exact ⟨_,hs2.hasSum.tendsto_sum_nat⟩
theorem aik_ [CompleteSpace E] (g:ℕ→ StrongDual ℝ E) (c C:ℝ) (hc:0< c)
  (hg:∀ k,c≤‖g k‖)
  (hC:∀ (F:Finset ℕ) (a:ℕ→ℝ),(∀ k,|a k|≤1)→‖∑ k∈F,a k• g k‖≤ C):
  HasBoundedlyCompleteBasicSequence E:=by
 have hC0:0≤ C:=(norm_nonneg _).trans (hC ∅ 0 (by simp))
 have habs:∀ (F:Finset ℕ) (w:E),∑ k∈F,|g k w|≤ C*‖w‖:=by
  intro F w
  have h1:=(∑ k∈F,(SignType.sign (g k w):ℝ)• g k).le_opNorm w
  have h2:(∑ k∈F,(SignType.sign (g k w):ℝ)• g k) w=∑ k∈F,|g k w|:=by
   rw [ContinuousLinearMap.sum_apply]
   refine Finset.sum_congr rfl fun k _=>?_
   change (SignType.sign (g k w):ℝ)* g k w=_
   exact sign_mul_self _
  rw [h2] at h1
  have h3:=hC F (fun k=>(SignType.sign (g k w):ℝ)) fun k=>by
   rcases lt_trichotomy (g k w) 0 with h | h | h
   ·simp [sign_neg h]
   ·simp [h]
   ·simp [sign_pos h]
  exact ((le_abs_self _).trans h1).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
 have hsum:∀ w:E,Summable fun k=>|g k w|:=fun w=>
  summable_of_sum_le (fun _=>abs_nonneg _) (fun F=>habs F w)
 have hzero:∀ w:E,Tendsto (fun k=>|g k w|) atTop (𝓝 0):=fun w=>
  (hsum w).tendsto_atTop_zero
 have hx:∀ k,∃ x:E,‖x‖≤1∧c/2≤ g k x:=by
  intro k
  by_contra hcon
  push Not at hcon
  have h1:‖g k‖≤ c/2:=by
   refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun w hw=>?_
   rw [Real.norm_eq_abs,abs_le]
   have h2:=hcon w hw.le
   have h3:=hcon (-w) (by rw [norm_neg]; exact hw.le)
   rw [map_neg] at h3
   constructor <;> linarith
  linarith [hg k]
 choose x hx1 hx2 using hx
 let Φ:ℕ→ℕ→ℝ:=fun l k=>g k (x l)
 have hcomp:IsCompact (Set.univ.pi fun _:ℕ=>Set.Icc (-C) C):=
  isCompact_univ_pi fun _=>isCompact_Icc
 have hΦ:∀ l,Φ l∈Set.univ.pi fun _:ℕ=>Set.Icc (-C) C:=by
  intro l k _
  have h1:=habs {k} (x l)
  rw [Finset.sum_singleton] at h1
  exact abs_le.1 (h1.trans (mul_le_of_le_one_right hC0 (hx1 l)))
 obtain ⟨t,-,ψ,hψ,ht⟩:=hcomp.tendsto_subseq hΦ
 have ht':∀ k,Tendsto (fun l=>g k (x (ψ l))) atTop (𝓝 (t k)):=fun k=>
  (tendsto_pi_nhds.1 ht) k
 let z:ℕ × ℕ × ℕ→ E:=fun q=>(1/2:ℝ)•(x (ψ q.2.2) - x (ψ q.2.1))
 let j:ℕ × ℕ × ℕ→ℕ:=fun q=>ψ q.2.2
 have hz1:∀ q,‖z q‖≤1:=by
  intro q
  have h1:=norm_sub_le (x (ψ q.2.2)) (x (ψ q.2.1))
  have h2:=hx1 (ψ q.2.2)
  have h3:=hx1 (ψ q.2.1)
  change ‖(1/2:ℝ)•(x (ψ q.2.2) - x (ψ q.2.1))‖≤1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
  linarith
 obtain ⟨f,hfP,hfr⟩:=exists_seq_of_forall_finset_exists
  (fun q:ℕ × ℕ × ℕ=>c/8≤ g (j q) (z q))
  (fun q r=>q.1< r.1∧j q< j r∧|g (j q) (z r)|≤ c/32*(1/2)^ q.1∧
   |g (j r) (z q)|≤ c/32*(1/2)^ r.1) (by
  intro s _
  let T:ℕ:=s.sup (fun q=>q.1)+1
  have hT:∀ q∈s,q.1< T:=fun q hq=>
   Nat.lt_succ_of_le (Finset.le_sup (f:=fun q:ℕ × ℕ × ℕ=>q.1) hq)
  have h1:∀ᶠ a in atTop,∀ q∈s,
    |g (j q) (x (ψ a)) - t (j q)| < c/32*(1/2)^ q.1:=by
   rw [Filter.eventually_all_finset]
   intro q _
   have:=(Metric.tendsto_nhds.1 (ht' (j q))) (c/32*(1/2)^ q.1) (by positivity)
   simpa only [Real.dist_eq] using this
  obtain ⟨a,ha⟩:=h1.exists
  have h2:∀ᶠ b in atTop,∀ q∈s,|g (ψ b) (z q)| < c/32*(1/2)^ T:=by
   rw [Filter.eventually_all_finset]
   intro q _
   have:=((hzero (z q)).comp hψ.tendsto_atTop).eventually
    (gt_mem_nhds (show (0:ℝ)< c/32*(1/2)^ T by positivity))
   exact this
  have h3:∀ᶠ b in atTop,|g (ψ b) (x (ψ a))| < c/4:=
   ((hzero (x (ψ a))).comp hψ.tendsto_atTop).eventually
     (gt_mem_nhds (show (0:ℝ)< c/4 by positivity))
  have h4:∀ᶠ b in atTop,∀ q∈s,j q<ψ b:=by
   rw [Filter.eventually_all_finset]
   intro q _
   exact hψ.tendsto_atTop.eventually_gt_atTop _
  obtain ⟨b,hb1,hb2,hb3,hb4⟩:=(h1.and (h2.and (h3.and h4))).exists
  refine ⟨(T,a,b),?_,fun q hq=>⟨hT q hq,hb4 q hq,?_,(hb2 q hq).le⟩⟩
  ·change c/8≤ g (ψ b) ((1/2:ℝ)•(x (ψ b) - x (ψ a)))
   rw [map_smul,map_sub,smul_eq_mul]
   have h5:=hx2 (ψ b)
   have h6:=(abs_lt.1 hb3).2
   linarith
  ·change |g (j q) ((1/2:ℝ)•(x (ψ b) - x (ψ a)))|≤_
   rw [map_smul,map_sub,smul_eq_mul,abs_le]
   have h5:=abs_lt.1 (ha q hq)
   have h6:=abs_lt.1 (hb1 q hq)
   constructor <;> linarith [h5.1,h5.2,h6.1,h6.2])
 have hCpos:0< C:=by
  have h1:=hC {0} (fun _=>1) (by simp)
  simp only [Finset.sum_singleton,one_smul] at h1
  linarith [hg 0]
 have htmono:StrictMono fun k=>(f k).1:=fun m n hmn=>(hfr m n hmn).1
 have hjmono:StrictMono fun k=>j (f k):=fun m n hmn=>(hfr m n hmn).2.1
 have hoff:∀ (n l:ℕ),∑ k∈(Finset.range n).erase l,|g (j (f k)) (z (f l))|≤ c/16:=by
  intro n l
  have h1:∀ k∈(Finset.range n).erase l,
    |g (j (f k)) (z (f l))|≤ c/32*(1/2)^ k:=by
   intro k hk
   have hkl:=(Finset.mem_erase.1 hk).1
   have h2:(1/2:ℝ)^(f k).1≤(1/2)^ k:=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (htmono.le_apply)
   have h3:|g (j (f k)) (z (f l))|≤ c/32*(1/2)^(f k).1:=by
    rcases Nat.lt_or_gt_of_ne hkl with h | h
    ·exact (hfr k l h).2.2.1
    ·exact (hfr l k h).2.2.2
   exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h4:∑ k∈(Finset.range n).erase l,(1/2:ℝ)^ k≤2:=by
   have:=summable_geometric_two.sum_le_tsum ((Finset.range n).erase l)
    (fun i _=>by positivity)
   rwa [tsum_geometric_two] at this
  nlinarith
 refine aij_ (fun k=>z (f k)) (c/16/ C) (by positivity) (fun n=>hz1 _)
  fun a n=>?_
 let A:ℕ→ℝ:=fun m=>(SignType.sign (a (Function.invFun (fun k=>j (f k)) m)):ℝ)
 have hA:∀ k,A (j (f k))=SignType.sign (a k):=by
  intro k
  have:=Function.leftInverse_invFun hjmono.injective k
  change (SignType.sign (a (Function.invFun (fun k=>j (f k)) (j (f k)))):ℝ)=_
  rw [this]
 have hsgn:∀ r:ℝ,|(SignType.sign r:ℝ)|≤1:=by
  intro r
  rcases lt_trichotomy r 0 with h | h | h
  ·simp [sign_neg h]
  ·simp [h]
  ·simp [sign_pos h]
 let S:StrongDual ℝ E:=∑ k∈Finset.range n,A (j (f k))• g (j (f k))
 have hS:‖S‖≤ C:=by
  have h1:=hC ((Finset.range n).image fun k=>j (f k)) A fun k=>hsgn _
  rwa [Finset.sum_image (fun p _ q _ h=>hjmono.injective h)] at h1
 have hSz:∀ l∈Finset.range n,c/16*|a l|≤ a l* S (z (f l)):=by
  intro l hl
  have h1:S (z (f l))=∑ k∈Finset.range n,A (j (f k))* g (j (f k)) (z (f l)):=by
   change (∑ k∈Finset.range n,A (j (f k))• g (j (f k))) (z (f l))=_
   rw [ContinuousLinearMap.sum_apply]
   rfl
  rw [h1,← Finset.add_sum_erase _ _ hl,hA,mul_add,← mul_assoc]
  have h2:a l*(SignType.sign (a l):ℝ)=|a l|:=by
   rw [mul_comm]
   exact sign_mul_self _
  rw [h2]
  have h3:|∑ k∈(Finset.range n).erase l,A (j (f k))* g (j (f k)) (z (f l))|≤ c/16:=by
   refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _=>?_)
    (hoff n l))
   rw [abs_mul]
   exact mul_le_of_le_one_left (abs_nonneg _) (hsgn _)
  have h4 : -(|a l| *(c/16))≤
    a l*∑ k∈(Finset.range n).erase l,A (j (f k))* g (j (f k)) (z (f l)):=by
   have h5:=neg_abs_le
    (a l*∑ k∈(Finset.range n).erase l,A (j (f k))* g (j (f k)) (z (f l)))
   rw [abs_mul] at h5
   have h6:=mul_le_mul_of_nonneg_left h3 (abs_nonneg (a l))
   linarith
  have h7:=mul_le_mul_of_nonneg_left (hfP l) (abs_nonneg (a l))
  linarith
 have h1:S (partialSum (fun k=>z (f k)) a n)=
   ∑ l∈Finset.range n,a l* S (z (f l)):=by
  simp only [partialSum,map_sum,map_smul,smul_eq_mul]
 have h2:c/16*∑ l∈Finset.range n,|a l|≤ C*‖partialSum (fun k=>z (f k)) a n‖:=by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hSz).trans ?_
  rw [← h1]
  exact ((le_abs_self _).trans (S.le_opNorm _)).trans
   (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
 rw [div_mul_eq_mul_div,div_le_iff₀ hCpos]
 linarith
end EllOne
section DualProj
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def dualProj (P:E →L[ℝ] E):StrongDual ℝ E →L[ℝ] StrongDual ℝ E:=
 (ContinuousLinearMap.compL ℝ E E ℝ).flip P
lemma ad8_ {P:E →L[ℝ] E} (hP:‖P‖≤1) (g:StrongDual ℝ E):
  ‖dualProj P g‖≤‖g‖:=
 (ContinuousLinearMap.opNorm_comp_le g P).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
noncomputable def coordDual (P:ℕ→ E →L[ℝ] E) (hP:∀ n,‖P n‖≤1):
  Submodule ℝ (StrongDual ℝ E) where
 carrier:={g | Tendsto (fun n=>dualProj (P n) g) atTop (𝓝 g)}
 add_mem':=by
  intro f g hf hg
  have:=hf.add hg
  simpa only [Set.mem_setOf_eq,map_add] using this
 zero_mem':=by simp
 smul_mem':=by
  intro r g hg
  have:=hg.const_smul r
  simpa only [Set.mem_setOf_eq,map_smul] using this
lemma ac9_ {P:ℕ→ E →L[ℝ] E} {hP:∀ n,‖P n‖≤1} {g:StrongDual ℝ E}:
 g∈coordDual P hP↔ Tendsto (fun n=>dualProj (P n) g) atTop (𝓝 g):=Iff.rfl
instance isClosed_coordDual (P:ℕ→ E →L[ℝ] E) (hP:∀ n,‖P n‖≤1):
  IsClosed (coordDual P hP:Set (StrongDual ℝ E)):=by
 rw [← closure_subset_iff_isClosed]
 intro g hg
 change Tendsto (fun n=>dualProj (P n) g) atTop (𝓝 g)
 rw [Metric.tendsto_atTop]
 intro ε hε
 obtain ⟨h,hh,hgh⟩:=Metric.mem_closure_iff.1 hg (ε/3) (by linarith)
 obtain ⟨N,hN⟩:=(Metric.tendsto_atTop.1 (ac9_.1 hh)) (ε/3) (by linarith)
 refine ⟨N,fun n hn=>?_⟩
 have h1:=hN n hn
 rw [dist_eq_norm] at h1 hgh ⊢
 have h2:dualProj (P n) g - g=
   dualProj (P n) (g - h)+(dualProj (P n) h - h) - (g - h):=by
  rw [map_sub]
  abel
 have h3:=ad8_ (hP n) (g - h)
 rw [h2]
 have h4:=norm_sub_le (dualProj (P n) (g - h)+(dualProj (P n) h - h)) (g - h)
 have h5:=norm_add_le (dualProj (P n) (g - h)) (dualProj (P n) h - h)
 linarith
lemma afo_ {P:ℕ→ E →L[ℝ] E} (hB:BasisProj P) (m n:ℕ) (g:StrongDual ℝ E):
  dualProj (P m) (dualProj (P n) g)=dualProj (P (min m n)) g:=by
 ext w
 change g (P n (P m w))=g (P (min m n) w)
 rw [hB.comp,min_comm]
lemma ada_ {P:ℕ→ E →L[ℝ] E} (hB:BasisProj P) (hP:∀ n,‖P n‖≤1) (n:ℕ)
  (g:StrongDual ℝ E):dualProj (P n) g∈coordDual P hP:=by
 rw [ac9_]
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [eventually_ge_atTop n] with m hm
 rw [afo_ hB,min_eq_right hm]
noncomputable def coordProj {P:ℕ→ E →L[ℝ] E} (hB:BasisProj P) (hP:∀ n,‖P n‖≤1)
  (n:ℕ):coordDual P hP →L[ℝ] coordDual P hP:=
 ((dualProj (P n)).comp (coordDual P hP).subtypeL).codRestrict _
   fun g=>ada_ hB hP n g
lemma ail_ {P:ℕ→ E →L[ℝ] E} (hB:BasisProj P) (hP:∀ n,‖P n‖≤1):
  BasisProj (E:=coordDual P hP) (coordProj hB hP) where
 finite n:=by
  let V:=LinearMap.range (P n).toLinearMap
  have:FiniteDimensional ℝ V:=hB.finite n
  let r:LinearMap.range (coordProj hB hP n).toLinearMap →ₗ[ℝ] (V →ₗ[ℝ] ℝ):=
   {toFun:=fun g=>(((g:coordDual P hP):StrongDual ℝ E):E →ₗ[ℝ] ℝ).comp V.subtype
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  refine FiniteDimensional.of_injective r ?_
  rintro ⟨g,hg⟩ ⟨h,hh⟩ hgh
  have key:∀ g:coordDual P hP,g∈LinearMap.range (coordProj hB hP n).toLinearMap→
    ∀ w,(g:StrongDual ℝ E) w=(g:StrongDual ℝ E) (P n w):=by
   rintro g ⟨g',rfl⟩ w
   change (g':StrongDual ℝ E) (P n w)=(g':StrongDual ℝ E) (P n (P n w))
   rw [hB.comp,min_self]
  apply Subtype.ext
  apply Subtype.ext
  ext w
  change (g:StrongDual ℝ E) w=(h:StrongDual ℝ E) w
  rw [key g hg,key h hh]
  exact LinearMap.congr_fun hgh ⟨P n w,⟨w,rfl⟩⟩
 comp m n g:=by
  apply Subtype.ext
  exact afo_ hB m n g
 tendsto g:=by
  rw [tendsto_subtype_rng]
  exact g.2
lemma aim_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  (g:StrongDual ℝ E) (ε:ℝ) (hε:‖(coordDual P hP).mkQL g‖<ε):
  ∃ s∈coordDual P hP,‖s - g‖≤ε:=by
 obtain ⟨m,hm,hmn⟩:=(QuotientAddGroup.norm_lt_iff).1 hε
 have h1:g - m∈coordDual P hP:=by
  have h2:(coordDual P hP).mkQ g=(coordDual P hP).mkQ m:=hm.symm
  rwa [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at h2
 refine ⟨g - m,h1,?_⟩
 have h3:g - m - g = -m:=by abel
 rw [h3,norm_neg]
 exact hmn.le
end DualProj
section Assembly
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
def DualBlockCondition (P:ℕ→ E →L[ℝ] E):Prop:=
 ∀ u:ℕ→ StrongDual ℝ E,
  (∃ p:ℕ→ℕ,StrictMono p∧∀ k,
   dualProj (P (p k)) (u k)=0∧dualProj (P (p (k+1))) (u k)=u k)→
  (∀ k,1/2≤‖u k‖∧‖u k‖≤2)→
  ∃ y:ℕ→ StrongDual ℝ E,IsBlockSequence u y∧(∃ c:ℝ,0< c∧∀ k,c≤‖y k‖)∧
   ∃ C:ℝ,∀ n,‖∑ k∈Finset.range n,y k‖≤ C
def TailCondition (P:ℕ→ E →L[ℝ] E):Prop:=
 ∀ M:Submodule ℝ (StrongDual ℝ E),IsClosed (M:Set (StrongDual ℝ E))→
  ¬ FiniteDimensional ℝ M→
  (∃ c:ℝ,0< c∧∀ g∈M,∀ n,c*‖g‖≤‖g - dualProj (P n) g‖)→
  ∃ (g:ℕ→ StrongDual ℝ E) (c C:ℝ),0< c∧(∀ k,c≤‖g k‖)∧
   ∀ (F:Finset ℕ) (a:ℕ→ℝ),(∀ k,|a k|≤1)→‖∑ k∈F,a k• g k‖≤ C
lemma ain_ {P:ℕ→ E →L[ℝ] E} (hB:BasisProj P) (hP:∀ n,‖P n‖≤1)
  (h:DualBlockCondition P):
  BlockCondition (E:=coordDual P hP) (coordProj hB hP):=by
 rintro u ⟨p,hp,hu⟩ hn
 obtain ⟨y,⟨q,a,hq,hya⟩,hc,C,hC⟩:=h (fun k=>(u k:StrongDual ℝ E))
  ⟨p,hp,fun k=>⟨congrArg Subtype.val (hu k).1,congrArg Subtype.val (hu k).2⟩⟩ hn
 let y':ℕ→ coordDual P hP:=fun k=>∑ i∈Finset.Ico (q k) (q (k+1)),a i• u i
 have hy':∀ k,((y' k:coordDual P hP):StrongDual ℝ E)=y k:=by
  intro k
  rw [hya]
  simp [y']
 refine ⟨y',⟨q,a,hq,fun k=>rfl⟩,?_,C,fun n=>?_⟩
 ·obtain ⟨c,hc0,hc⟩:=hc
  refine ⟨c,hc0,fun k=>?_⟩
  have:=hc k
  rw [← hy'] at this
  exact this
 ·have h1:=hC n
  have h2:((∑ k∈Finset.range n,y' k:coordDual P hP):StrongDual ℝ E)=
    ∑ k∈Finset.range n,y k:=by
   rw [AddSubmonoidClass.coe_finsetSum]
   exact Finset.sum_congr rfl fun k _=>hy' k
  rw [← h2] at h1
  exact h1
lemma aio_ {P:ℕ→ E →L[ℝ] E} [CompleteSpace E] (hB:BasisProj P)
  (hP:∀ n,‖P n‖≤1)
  (hT:TailCondition P) (hE:¬ HasBoundedlyCompleteBasicSequence E):
  StrictlySingular (E:=StrongDual ℝ E) (F:=StrongDual ℝ E ⧸ coordDual P hP)
   (coordDual P hP).mkQL:=by
 intro M hM hinf c hc
 by_contra hcon
 push Not at hcon
 have htail:∀ g∈M,∀ n,c*‖g‖≤‖g - dualProj (P n) g‖:=by
  intro g hg n
  refine (hcon g hg).trans ?_
  have h1:(coordDual P hP).mkQL g=(coordDual P hP).mkQL (g - dualProj (P n) g):=by
   rw [map_sub]
   have h2:(coordDual P hP).mkQL (dualProj (P n) g)=0:=
    (Submodule.Quotient.mk_eq_zero _).2 (ada_ hB hP n g)
   rw [h2,sub_zero]
  rw [h1]
  exact Submodule.Quotient.norm_mk_le _ _
 obtain ⟨g,d,C,hd,hg,hC⟩:=hT M hM hinf ⟨c,hc,htail⟩
 exact hE (aik_ g d C hd hg hC)
theorem aip_ (X:Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (hX:¬ FiniteDimensional ℝ X) (P:ℕ→ X →L[ℝ] X) (hB:BasisProj P)
  (hP:∀ n,‖P n‖≤1) (h2:BlockCondition P) (h1:DualBlockCondition P)
  (h3:TailCondition P):
  ∃ (X:Type) (_:NormedAddCommGroup X) (_:NormedSpace ℝ X) (_:CompleteSpace X),
   ¬ FiniteDimensional ℝ X∧
   ¬ HasBoundedlyCompleteBasicSequence X∧
   ¬ HasBoundedlyCompleteBasicSequence (StrongDual ℝ X):=by
 have hXfree:=h2.not_has hB
 have hcomp:CompleteSpace (coordDual P hP):=(isClosed_coordDual P hP).completeSpace_coe
 have hfree:¬ HasBoundedlyCompleteBasicSequence (coordDual P hP):=
  (ain_ hB hP h1).not_has (ail_ hB hP)
 refine ⟨X,inferInstance,inferInstance,inferInstance,hX,hXfree,?_⟩
 exact aig_ (E:=StrongDual ℝ X) (F:=StrongDual ℝ X ⧸ coordDual P hP)
  (coordDual P hP).mkQL (aio_ hB hP h3 hXfree) (coordDual P hP)
  (isClosed_coordDual P hP) (fun w ε _ hw=>aim_ hP w ε hw) hfree
end Assembly
section NormingSet
structure IsNorming (W:Set (ℕ →₀ ℝ)):Prop where
 coord:∀ i,Finsupp.single i 1∈W
 bound:∀ f∈W,∀ i,|f i|≤1
 crop:∀ f∈W,∀ n,f.filter (· < n)∈W
variable {W:Set (ℕ →₀ ℝ)}
noncomputable def basisVec (hW:IsNorming W) (i:ℕ):lp (fun _:W=>ℝ) ⊤:=
 ⟨fun f=>f.1 i,memℓp_infty ⟨1,by
  rintro _ ⟨f,rfl⟩
  exact hW.bound f.1 f.2 i⟩⟩
lemma afp_ (hW:IsNorming W) (i:ℕ) (f:W):basisVec hW i f=f.1 i:=rfl
noncomputable def normedBy (hW:IsNorming W):Submodule ℝ (lp (fun _:W=>ℝ) ⊤):=
 (Submodule.span ℝ (Set.range (basisVec hW))).topologicalClosure
noncomputable def cropMap (hW:IsNorming W) (n:ℕ):
  lp (fun _:W=>ℝ) ⊤ →L[ℝ] lp (fun _:W=>ℝ) ⊤:=
 LinearMap.mkContinuous
  {toFun:=fun z=>⟨fun f=>z ⟨f.1.filter (· < n),hW.crop f.1 f.2 n⟩,memℓp_infty ⟨‖z‖,by
    rintro _ ⟨f,rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl } 1 (by
  intro z
  rw [one_mul]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun f=>?_
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
lemma afq_ (hW:IsNorming W) (n:ℕ) (z:lp (fun _:W=>ℝ) ⊤) (f:W):
 cropMap hW n z f=z ⟨f.1.filter (· < n),hW.crop f.1 f.2 n⟩:=rfl
lemma afr_ (hW:IsNorming W) (n:ℕ):‖cropMap hW n‖≤1:=
 LinearMap.mkContinuous_norm_le _ zero_le_one _
lemma afs_ (hW:IsNorming W) (n i:ℕ):
  cropMap hW n (basisVec hW i)=if i< n then basisVec hW i else 0:=by
 apply lp.ext
 funext f
 rw [afq_,afp_]
 change (f.1.filter (· < n)) i=_
 by_cases h:i< n
 ·rw [if_pos h]
  exact Finsupp.filter_apply_pos (· < n) f.1 h
 ·rw [if_neg h]
  exact Finsupp.filter_apply_neg (· < n) f.1 h
lemma aiq_ (hW:IsNorming W) (m n:ℕ) (z:lp (fun _:W=>ℝ) ⊤):
  cropMap hW m (cropMap hW n z)=cropMap hW (min m n) z:=by
 apply lp.ext
 funext f
 have h:(⟨(f.1.filter (· < m)).filter (· < n),hW.crop _ (hW.crop f.1 f.2 m) n⟩:W)=
   ⟨f.1.filter (· < min m n),hW.crop f.1 f.2 _⟩:=by
  apply Subtype.ext
  ext i
  simp only [Finsupp.filter_apply,lt_min_iff]
  by_cases h1:i< m <;> by_cases h2:i< n <;> simp [h1,h2]
 exact congrArg (fun w:W=>z w) h
lemma ad9_ (hW:IsNorming W) (i:ℕ):basisVec hW i∈normedBy hW:=
 Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)
lemma aea_ (hW:IsNorming W) (n:ℕ) (z:lp (fun _:W=>ℝ) ⊤)
  (hz:z∈normedBy hW):
  cropMap hW n z∈Submodule.span ℝ (Set.range fun i:Fin n=>basisVec hW i):=by
 set V:=Submodule.span ℝ (Set.range fun i:Fin n=>basisVec hW i) with hV
 have:FiniteDimensional ℝ V:=FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
 have hcl:IsClosed (V:Set (lp (fun _:W=>ℝ) ⊤)):=V.closed_of_finiteDimensional
 have hpre:IsClosed ((cropMap hW n) ⁻¹' (V:Set (lp (fun _:W=>ℝ) ⊤))):=
  hcl.preimage (cropMap hW n).continuous
 have hsub:((Submodule.span ℝ (Set.range (basisVec hW)):
   Submodule ℝ (lp (fun _:W=>ℝ) ⊤)):Set (lp (fun _:W=>ℝ) ⊤)) ⊆
   (cropMap hW n) ⁻¹' (V:Set (lp (fun _:W=>ℝ) ⊤)):=by
  have h1:Submodule.span ℝ (Set.range (basisVec hW))≤
    V.comap (cropMap hW n).toLinearMap:=by
   rw [Submodule.span_le]
   rintro _ ⟨i,rfl⟩
   change cropMap hW n (basisVec hW i)∈V
   rw [afs_]
   split_ifs with h
   ·exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
   ·exact V.zero_mem
  exact h1
 exact closure_minimal hsub hpre hz
noncomputable def normingProj (hW:IsNorming W) (n:ℕ):
  normedBy hW →L[ℝ] normedBy hW:=
 ((cropMap hW n).comp (normedBy hW).subtypeL).codRestrict _ fun z=>
   Submodule.le_topologicalClosure _ (Submodule.span_mono (by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,rfl⟩) (aea_ hW n z z.2))
lemma air_ (hW:IsNorming W) (n:ℕ) (z:normedBy hW):
 ((normingProj hW n z:normedBy hW):lp (fun _:W=>ℝ) ⊤)=cropMap hW n z:=rfl
lemma abv_ (hW:IsNorming W) (n:ℕ):‖normingProj hW n‖≤1:=by
 refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z=>?_
 exact (ContinuousLinearMap.le_opNorm (cropMap hW n) (z:lp (fun _:W=>ℝ) ⊤)).trans
  (mul_le_mul_of_nonneg_right (afr_ hW n) (norm_nonneg _))
lemma acb_ (hW:IsNorming W):BasisProj (normingProj hW) where
 finite n:=by
  let V:=Submodule.span ℝ (Set.range fun i:Fin n=>basisVec hW i)
  have:FiniteDimensional ℝ V:=FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let r:LinearMap.range (normingProj hW n).toLinearMap →ₗ[ℝ] V:=
   ((normedBy hW).subtype.comp (Submodule.subtype _)).codRestrict V (by
     rintro ⟨_,⟨z,rfl⟩⟩
     exact aea_ hW n z z.2)
  refine FiniteDimensional.of_injective r fun a b hab=>?_
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun v:V=>(v:lp (fun _:W=>ℝ) ⊤)) hab
 comp m n z:=by
  apply Subtype.ext
  exact aiq_ hW m n z
 tendsto z:=by
  rw [tendsto_subtype_rng,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v,hv,hzv⟩:=Metric.mem_closure_iff.1
   (show (z:lp (fun _:W=>ℝ) ⊤)∈closure ((Submodule.span ℝ (Set.range (basisVec hW)):
    Submodule ℝ (lp (fun _:W=>ℝ) ⊤)):Set (lp (fun _:W=>ℝ) ⊤)) from z.2)
   (ε/2) (by linarith)
  obtain ⟨l,rfl⟩:=Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  refine ⟨l.support.sup id+1,fun n hn=>?_⟩
  have h1:cropMap hW n (l.sum fun i a=>a• basisVec hW i)=
    l.sum fun i a=>a• basisVec hW i:=by
   rw [Finsupp.sum,map_sum]
   refine Finset.sum_congr rfl fun i hi=>?_
   have h2:=Finset.le_sup (f:=id) hi
   simp only [id] at h2
   rw [map_smul,afs_,if_pos (by omega)]
  set v:=l.sum fun i a=>a• basisVec hW i
  change dist (cropMap hW n (z:lp (fun _:W=>ℝ) ⊤)) (z:lp (fun _:W=>ℝ) ⊤)<ε
  rw [dist_eq_norm] at hzv ⊢
  have h3:cropMap hW n (z:lp (fun _:W=>ℝ) ⊤) - (z:lp (fun _:W=>ℝ) ⊤)=
    cropMap hW n ((z:lp (fun _:W=>ℝ) ⊤) - v) - ((z:lp (fun _:W=>ℝ) ⊤) - v):=by
   rw [map_sub,h1]
   abel
  rw [h3]
  have h4:=norm_sub_le (cropMap hW n ((z:lp (fun _:W=>ℝ) ⊤) - v))
   ((z:lp (fun _:W=>ℝ) ⊤) - v)
  have h5:=(ContinuousLinearMap.le_opNorm (cropMap hW n)
   ((z:lp (fun _:W=>ℝ) ⊤) - v)).trans
   (mul_le_mul_of_nonneg_right (afr_ hW n) (norm_nonneg _))
  linarith
lemma ais_ (hW:IsNorming W):LinearIndependent ℝ (basisVec hW):=by
 rw [linearIndependent_iff]
 intro l hl
 ext i
 have h1:=congrArg (fun z:lp (fun _:W=>ℝ) ⊤=>z ⟨_,hW.coord i⟩) hl
 simp only [Finsupp.linearCombination_apply,Finsupp.sum,lp.coeFn_sum,Finset.sum_apply,
  lp.coeFn_smul,Pi.smul_apply,afp_,smul_eq_mul,lp.coeFn_zero,
  Pi.zero_apply] at h1
 have h2:∑ j∈l.support,l j*(Finsupp.single i (1:ℝ)) j=l i:=by
  rw [Finset.sum_eq_single i]
  ·simp
  ·intro j _ hj
   rw [Finsupp.single_eq_of_ne hj,mul_zero]
  ·intro h
   rw [Finsupp.notMem_support_iff.1 h,zero_mul]
 rw [h2] at h1
 simpa using h1
lemma ait_ (hW:IsNorming W):¬ FiniteDimensional ℝ (normedBy hW):=by
 intro hF
 let v:ℕ→ normedBy hW:=fun i=>⟨basisVec hW i,ad9_ hW i⟩
 have hv:LinearIndependent ℝ v:=
  LinearIndependent.of_comp (normedBy hW).subtype (ais_ hW)
 exact Module.Finite.not_linearIndependent_of_infinite v hv
theorem aiu_ (hW:IsNorming W) (h2:BlockCondition (normingProj hW))
  (h1:DualBlockCondition (normingProj hW)) (h3:TailCondition (normingProj hW)):
  ∃ (X:Type) (_:NormedAddCommGroup X) (_:NormedSpace ℝ X) (_:CompleteSpace X),
   ¬ FiniteDimensional ℝ X∧
   ¬ HasBoundedlyCompleteBasicSequence X∧
   ¬ HasBoundedlyCompleteBasicSequence (StrongDual ℝ X):=by
 have:CompleteSpace (normedBy hW):=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
 exact aip_ (normedBy hW) (ait_ hW) (normingProj hW)
  (acb_ hW) (abv_ hW) h2 h1 h3
end NormingSet
section Arrays
noncomputable def pair (f x:ℕ →₀ ℝ):ℝ:=f.sum fun i a=>a* x i
lemma aar_ {f:ℕ →₀ ℝ} (x:ℕ →₀ ℝ) {s:Finset ℕ} (h:f.support⊆ s):
  pair f x=∑ i∈s,f i* x i:=
 Finsupp.sum_of_support_subset f h _ fun _ _=>zero_mul _
lemma aab_ (f x:ℕ →₀ ℝ):pair f x=pair x f:=by
 classical
 rw [aar_ x (s:=f.support ∪ x.support) Finset.subset_union_left,
  aar_ f (s:=f.support ∪ x.support) Finset.subset_union_right]
 exact Finset.sum_congr rfl fun i _=>mul_comm _ _
noncomputable def pairLin (f:ℕ →₀ ℝ):(ℕ →₀ ℝ) →ₗ[ℝ] ℝ where
 toFun x:=pair f x
 map_add' x y:=by simp [pair,Finsupp.sum,mul_add,Finset.sum_add_distrib]
 map_smul' c x:=by simp [pair,Finsupp.sum,Finset.mul_sum,mul_left_comm]
lemma aap_ (f:ℕ →₀ ℝ):pair f 0=0:=(pairLin f).map_zero
lemma abp_ (f x y:ℕ →₀ ℝ):pair f (x+ y)=pair f x+ pair f y:=(pairLin f).map_add x y
lemma acc_ (f x y:ℕ →₀ ℝ):pair f (x - y)=pair f x - pair f y:=(pairLin f).map_sub x y
lemma acd_ (f x:ℕ →₀ ℝ):pair f (-x) = -pair f x:=(pairLin f).map_neg x
lemma aaf_ (f:ℕ →₀ ℝ) (c:ℝ) (x:ℕ →₀ ℝ):pair f (c• x)=c* pair f x:=
 (pairLin f).map_smul c x
lemma aai_ {ι:Type*} (f:ℕ →₀ ℝ) (s:Finset ι) (x:ι→ℕ →₀ ℝ):
 pair f (∑ j∈s,x j)=∑ j∈s,pair f (x j):=map_sum (pairLin f) x s
lemma aaz_ (i:ℕ) (a:ℝ) (x:ℕ →₀ ℝ):pair (Finsupp.single i a) x=a* x i:=
 Finsupp.sum_single_index (zero_mul _)
lemma aft_ (f:ℕ →₀ ℝ) (i:ℕ) (a:ℝ):pair f (Finsupp.single i a)=a* f i:=by
 rw [aab_,aaz_]
lemma aam_ (q:ℕ→ Prop) [DecidablePred q] (f x:ℕ →₀ ℝ):
  pair (f.filter q) x=pair f (x.filter q):=by
 have h:(f.filter q).support⊆ f.support:=by
  rw [Finsupp.support_filter]
  exact Finset.filter_subset _ _
 rw [aar_ x h,aar_ (x.filter q) (Finset.Subset.refl f.support)]
 refine Finset.sum_congr rfl fun i _=>?_
 simp only [Finsupp.filter_apply]
 split_ifs <;> simp
variable {W:Set (ℕ →₀ ℝ)}
noncomputable def vec (hW:IsNorming W):(ℕ →₀ ℝ) →ₗ[ℝ] normedBy hW:=
 Finsupp.linearCombination ℝ fun i=>(⟨basisVec hW i,ad9_ hW i⟩:normedBy hW)
lemma afu_ (hW:IsNorming W) (i:ℕ) (a:ℝ):
  vec hW (Finsupp.single i a)=a•(⟨basisVec hW i,ad9_ hW i⟩:normedBy hW):=
 Finsupp.linearCombination_single ℝ a i
lemma ace_ (hW:IsNorming W) (x:ℕ →₀ ℝ) (f:W):
  ((vec hW x:normedBy hW):lp (fun _:W=>ℝ) ⊤) f=pair f.1 x:=by
 induction x using Finsupp.induction_linear with
 | zero=>
   rw [map_zero,aap_]; rfl
 | add x y hx hy=>
   rw [map_add,abp_,← hx,← hy]; rfl
 | single i a=>
   rw [afu_,aft_]; rfl
lemma abi_ (hW:IsNorming W) (x:ℕ →₀ ℝ) {C:ℝ} (hC:0≤ C):
  ‖vec hW x‖≤ C↔∀ f∈W,|pair f x|≤ C:=by
 constructor
 ·intro h f hf
  have h1:=lp.norm_apply_le_norm ENNReal.top_ne_zero
   ((vec hW x:normedBy hW):lp (fun _:W=>ℝ) ⊤) ⟨f,hf⟩
  rw [ace_,Real.norm_eq_abs] at h1
  exact h1.trans h
 ·intro h
  refine lp.norm_le_of_forall_le (f:=((vec hW x:normedBy hW):lp (fun _:W=>ℝ) ⊤)) hC
   fun f=>?_
  rw [ace_,Real.norm_eq_abs]
  exact h f.1 f.2
lemma abw_ (hW:IsNorming W) (x:ℕ →₀ ℝ) {f:ℕ →₀ ℝ} (hf:f∈W):
  |pair f x|≤‖vec hW x‖:=
 (abi_ hW x (C:=‖vec hW x‖) (norm_nonneg _)).1 le_rfl f hf
lemma acf_ (hW:IsNorming W) (n:ℕ) (x:ℕ →₀ ℝ):
  normingProj hW n (vec hW x)=vec hW (x.filter (· < n)):=by
 apply Subtype.ext
 apply lp.ext
 funext f
 rw [air_,afq_,ace_,ace_]
 exact aam_ (· < n) f.1 x
noncomputable def coordFn (hW:IsNorming W) (i:ℕ):StrongDual ℝ (normedBy hW):=
 (lp.evalCLM ℝ (fun _:W=>ℝ) ⊤ ⟨Finsupp.single i 1,hW.coord i⟩).comp (normedBy hW).subtypeL
lemma acg_ (hW:IsNorming W) (i:ℕ) (x:ℕ →₀ ℝ):coordFn hW i (vec hW x)=x i:=by
 have h:((vec hW x:normedBy hW):lp (fun _:W=>ℝ) ⊤) ⟨Finsupp.single i 1,hW.coord i⟩=
  pair (Finsupp.single i 1) x:=ace_ hW x ⟨Finsupp.single i 1,hW.coord i⟩
 rw [aaz_,one_mul] at h
 exact h
lemma abx_ (hW:IsNorming W) (n:ℕ) (z:normedBy hW):
  ∃ x:ℕ →₀ ℝ,(∀ i,x i≠0→ i< n)∧vec hW x=normingProj hW n z:=by
 have h1:Submodule.span ℝ (Set.range fun i:Fin n=>basisVec hW i)≤
   LinearMap.range ((normedBy hW).subtype.comp (vec hW)):=by
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨Finsupp.single i 1,congrArg Subtype.val ((afu_ hW i 1).trans (one_smul ℝ _))⟩
 obtain ⟨x,hx⟩:=h1 (aea_ hW n z z.2)
 have h2:vec hW x=normingProj hW n z:=Subtype.ext hx
 refine ⟨x.filter (· < n),fun i hi=>?_,?_⟩
 ·by_contra h
  exact hi (Finsupp.filter_apply_neg (· < n) x h)
 ·rw [← acf_,h2,(acb_ hW).comp,min_self]
lemma aiv_ (hW:IsNorming W) {m n:ℕ} {u:normedBy hW}
  (h0:normingProj hW m u=0) (h1:normingProj hW n u=u):
  ∃ x:ℕ →₀ ℝ,x.support⊆ Finset.Ico m n∧vec hW x=u:=by
 obtain ⟨x,hx,hxu⟩:=abx_ hW n u
 rw [h1] at hxu
 refine ⟨x,fun i hi=>?_,hxu⟩
 have hi':=Finsupp.mem_support_iff.1 hi
 refine Finset.mem_Ico.2 ⟨?_,hx i hi'⟩
 by_contra h
 apply hi'
 rw [← hxu,acf_] at h0
 have h2:=acg_ hW i (x.filter (· < m))
 rw [h0,map_zero,Finsupp.filter_apply_pos (· < m) x (not_le.1 h)] at h2
 exact h2.symm
noncomputable def blockSum (x:ℕ→ℕ →₀ ℝ) (q:ℕ→ℕ) (a:ℕ→ℝ) (k:ℕ):ℕ →₀ ℝ:=
 ∑ i∈Finset.Ico (q k) (q (k+1)),a i• x i
def ArrayBlockCondition (W:Set (ℕ →₀ ℝ)):Prop:=
 ∀ (p:ℕ→ℕ) (x:ℕ→ℕ →₀ ℝ),StrictMono p→
  (∀ k,(x k).support⊆ Finset.Ico (p k) (p (k+1)))→
  (∀ k,∀ f∈W,|pair f (x k)|≤2)→
  (∀ k,∃ f∈W,1/4≤|pair f (x k)|)→
  ∃ (q:ℕ→ℕ) (a:ℕ→ℝ),StrictMono q∧
   (∃ c:ℝ,0< c∧∀ k,∃ f∈W,c≤|pair f (blockSum x q a k)|)∧
   ∃ C:ℝ,∀ n,∀ f∈W,|pair f (∑ k∈Finset.range n,blockSum x q a k)|≤ C
theorem aiw_ (hW:IsNorming W) (h:ArrayBlockCondition W):
  BlockCondition (normingProj hW):=by
 rintro u ⟨p,hp,hu⟩ hn
 choose x hx hxu using fun k=>aiv_ hW (hu k).1 (hu k).2
 obtain ⟨q,a,hq,⟨c,hc,hlow⟩,C,hC⟩:=h p x hp hx
  (fun k=>(abi_ hW (x k) zero_le_two).1 (by rw [hxu k]; exact (hn k).2)) (fun k=>by
   by_contra! hcon
   have h1:=(abi_ hW (x k) (by norm_num:(0:ℝ)≤1/4)).2
    fun f hf=>(hcon f hf).le
   rw [hxu k] at h1
   linarith [(hn k).1])
 refine ⟨fun k=>vec hW (blockSum x q a k),⟨q,a,hq,fun k=>?_⟩,⟨c,hc,fun k=>?_⟩,
  max C 0,fun n=>?_⟩
 ·simp only [blockSum,map_sum,map_smul,hxu]
 ·obtain ⟨f,hf,hcf⟩:=hlow k
  exact hcf.trans (abw_ hW _ hf)
 ·change ‖∑ k∈Finset.range n,vec hW (blockSum x q a k)‖≤_
  rw [← map_sum]
  exact (abi_ hW _ (le_max_right _ _)).2 fun f hf=>(hC n f hf).trans (le_max_left _ _)
def InBall (W:Set (ℕ →₀ ℝ)) (x:ℕ →₀ ℝ):Prop:=∀ f∈W,|pair f x|≤1
lemma abj_ (hW:IsNorming W) (z:normedBy hW):
  Tendsto (fun n=>normingProj hW n z) atTop (𝓝 z):=
 (acb_ hW).tendsto z
noncomputable def dvec (hW:IsNorming W):(ℕ →₀ ℝ) →ₗ[ℝ] StrongDual ℝ (normedBy hW):=
 Finsupp.linearCombination ℝ (coordFn hW)
lemma adb_ (hW:IsNorming W) (a x:ℕ →₀ ℝ):dvec hW a (vec hW x)=pair a x:=by
 induction a using Finsupp.induction_linear with
 | zero=>
   rw [map_zero,aab_,aap_]
   rfl
 | add a b ha hb=>
   rw [map_add,aab_,abp_,aab_ x a,aab_ x b,← ha,← hb]
   rfl
 | single i c=>
   rw [dvec,Finsupp.linearCombination_single,aaz_,← acg_ hW i x]
   rfl
lemma aeb_ (hW:IsNorming W) {g h:StrongDual ℝ (normedBy hW)}
  (H:∀ i,g (vec hW (Finsupp.single i 1))=h (vec hW (Finsupp.single i 1))):g=h:=by
 have h1:∀ x,g (vec hW x)=h (vec hW x):=by
  intro x
  induction x using Finsupp.induction_linear with
  | zero=>simp only [map_zero]
  | add x y hx hy=>simp only [map_add,hx,hy]
  | single i a=>
    have h2:(Finsupp.single i a:ℕ →₀ ℝ)=a• Finsupp.single i 1:=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [h2]
    simp only [map_smul,H]
 refine ContinuousLinearMap.ext fun z=>?_
 refine tendsto_nhds_unique ((g.continuous.tendsto z).comp (abj_ hW z)) ?_
 refine ((h.continuous.tendsto z).comp (abj_ hW z)).congr fun n=>?_
 obtain ⟨x,-,hx⟩:=abx_ hW n z
 simp only [Function.comp_apply]
 rw [← hx]
 exact (h1 x).symm
lemma aix_ (hW:IsNorming W) (a:ℕ →₀ ℝ) {C:ℝ} (hC:0≤ C)
  (h:∀ x,|pair a x|≤ C*‖vec hW x‖):‖dvec hW a‖≤ C:=by
 refine ContinuousLinearMap.opNorm_le_bound _ hC fun z=>?_
 refine le_of_tendsto_of_tendsto'
  (((dvec hW a).continuous.tendsto z).comp (abj_ hW z)).norm
  ((abj_ hW z).norm.const_mul C) fun n=>?_
 obtain ⟨x,-,hx⟩:=abx_ hW n z
 simp only [Function.comp_apply]
 rw [← hx,adb_,Real.norm_eq_abs]
 exact h x
lemma adc_ (hW:IsNorming W) (x:ℕ →₀ ℝ):InBall W x↔‖vec hW x‖≤1:=
 (abi_ hW x zero_le_one).symm
lemma aby_ (hW:IsNorming W) (a:ℕ →₀ ℝ) {C:ℝ} (hC:0≤ C):
  ‖dvec hW a‖≤ C↔∀ x,InBall W x→|pair a x|≤ C:=by
 constructor
 ·intro h x hx
  have h1:=(dvec hW a).le_opNorm (vec hW x)
  rw [adb_,Real.norm_eq_abs] at h1
  have h2:=mul_le_mul h ((adc_ hW x).1 hx) (norm_nonneg _) hC
  linarith
 ·intro h
  refine aix_ hW a hC fun x=>?_
  rcases (norm_nonneg (vec hW x)).eq_or_lt with h0 | h0
  ·have h1:x=0:=by
    ext i
    have h2:=acg_ hW i x
    rw [norm_eq_zero.1 h0.symm,map_zero] at h2
    simpa using h2.symm
   rw [h1,aap_,abs_zero]
   exact mul_nonneg hC (norm_nonneg _)
  ·have h2:‖vec hW (‖vec hW x‖⁻¹• x)‖=1:=by
    rw [map_smul,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h0.ne']
   have h1:=h (‖vec hW x‖⁻¹• x) ((adc_ hW _).2 h2.le)
   rw [aaf_,abs_mul,abs_inv,abs_norm,inv_mul_le_iff₀ h0] at h1
   linarith
lemma aec_ (hW:IsNorming W) (a:ℕ →₀ ℝ) {x:ℕ →₀ ℝ} (hx:InBall W x):
  |pair a x|≤‖dvec hW a‖:=
 (aby_ hW a (C:=‖dvec hW a‖) (norm_nonneg (dvec hW a))).1 le_rfl x hx
lemma afv_ (hW:IsNorming W) {m n:ℕ} (hmn:m≤ n) {a:ℕ →₀ ℝ}
  (ha:a.support⊆ Finset.Ico m n) {c:ℝ} (hc:0≤ c) (h:c<‖dvec hW a‖):
  ∃ x:ℕ →₀ ℝ,x.support⊆ Finset.Ico m n∧InBall W x∧c/2≤ pair a x:=by
 obtain ⟨x,hx,hax⟩:∃ x,InBall W x∧c< pair a x:=by
  by_contra! hcon
  refine absurd ((aby_ hW a hc).2 fun x hx=>abs_le.2 ⟨?_,hcon x hx⟩) (not_le.2 h)
  have h1:=hcon (-x) fun f hf=>by
   rw [acd_,abs_neg]
   exact hx f hf
  rw [acd_] at h1
  linarith
 have h1:x.filter (fun i=>m≤ i∧i< n)=x.filter (· < n) - x.filter (· < m):=by
  ext i
  simp only [Finsupp.filter_apply,Finsupp.sub_apply]
  by_cases h3:i< m
  ·have h4:¬(m≤ i∧i< n):=fun h=>absurd h.1 (not_le.2 h3)
   rw [if_neg h4,if_pos (lt_of_lt_of_le h3 hmn),if_pos h3,sub_self]
  ·by_cases h2:i< n
   ·rw [if_pos ⟨not_lt.1 h3,h2⟩,if_pos h2,if_neg h3,sub_zero]
   ·have h4:¬(m≤ i∧i< n):=fun h=>h2 h.2
    rw [if_neg h4,if_neg h2,if_neg h3,sub_zero]
 refine ⟨(1/2:ℝ)• x.filter (fun i=>m≤ i∧i< n),fun i hi=>?_,fun f hf=>?_,?_⟩
 ·by_contra h2
  refine Finsupp.mem_support_iff.1 hi ?_
  rw [Finsupp.smul_apply,Finsupp.filter_apply_neg (fun i=>m≤ i∧i< n) x
   (fun h=>h2 (Finset.mem_Ico.2 h)),smul_zero]
 ·have h3:=abs_le.1 (hx _ (hW.crop f hf n))
  have h4:=abs_le.1 (hx _ (hW.crop f hf m))
  rw [h1,aaf_,acc_,← aam_,← aam_]
  exact abs_le.2 ⟨by linarith [h3.1,h4.2],by linarith [h3.2,h4.1]⟩
 ·have h2:a.filter (fun i=>m≤ i∧i< n)=a:=
   (Finsupp.filter_eq_self_iff _ _).2 fun i hi=>
    Finset.mem_Ico.1 (ha (Finsupp.mem_support_iff.2 hi))
  rw [aaf_,← aam_,h2]
  linarith
lemma aed_ (hW:IsNorming W) (n:ℕ) (g:StrongDual ℝ (normedBy hW)) (z:normedBy hW):
 dualProj (normingProj hW n) g z=g (normingProj hW n z):=rfl
lemma add_ (hW:IsNorming W) (n i:ℕ):
  normingProj hW n (vec hW (Finsupp.single i 1))=
   if i< n then vec hW (Finsupp.single i 1) else 0:=by
 rw [acf_]
 split_ifs with h
 ·rw [Finsupp.filter_single_of_pos (a:=i) (· < n) h]
 ·rw [Finsupp.filter_single_of_neg (a:=i) (· < n) h,map_zero]
lemma aiy_ (hW:IsNorming W) {m n:ℕ} {g:StrongDual ℝ (normedBy hW)}
  (h0:dualProj (normingProj hW m) g=0) (h1:dualProj (normingProj hW n) g=g):
  ∃ a:ℕ →₀ ℝ,a.support⊆ Finset.Ico m n∧dvec hW a=g:=by
 have h2:∀ i,g (vec hW (Finsupp.single i 1))≠0→ i∈Finset.Ico m n:=by
  intro i hi
  rw [Finset.mem_Ico]
  constructor
  ·by_contra h
   apply hi
   have h3:=aed_ hW m g (vec hW (Finsupp.single i 1))
   rw [add_,if_pos (not_le.1 h),h0] at h3
   exact h3.symm
  ·by_contra h
   apply hi
   have h3:=aed_ hW n g (vec hW (Finsupp.single i 1))
   rw [add_,if_neg h,h1,map_zero] at h3
   exact h3
 refine ⟨Finsupp.onFinset (Finset.Ico m n) (fun i=>g (vec hW (Finsupp.single i 1))) h2,
  Finsupp.support_onFinset_subset,aeb_ hW fun i=>?_⟩
 exact (adb_ hW _ _).trans ((aft_ _ _ _).trans (one_mul _))
def ArrayDualBlockCondition (W:Set (ℕ →₀ ℝ)):Prop:=
 ∀ (p:ℕ→ℕ) (g:ℕ→ℕ →₀ ℝ),StrictMono p→
  (∀ k,(g k).support⊆ Finset.Ico (p k) (p (k+1)))→
  (∀ k x,InBall W x→|pair (g k) x|≤2)→
  (∀ k,∃ x:ℕ →₀ ℝ,x.support⊆ Finset.Ico (p k) (p (k+1))∧InBall W x∧
   1/8≤ pair (g k) x)→
  ∃ (q:ℕ→ℕ) (a:ℕ→ℝ),StrictMono q∧
   (∃ c:ℝ,0< c∧∀ k,∃ x,InBall W x∧c≤|pair (blockSum g q a k) x|)∧
   ∃ C:ℝ,∀ n x,InBall W x→|pair (∑ k∈Finset.range n,blockSum g q a k) x|≤ C
theorem aiz_ (hW:IsNorming W) (h:ArrayDualBlockCondition W):
  DualBlockCondition (normingProj hW):=by
 rintro u ⟨p,hp,hu⟩ hn
 choose g hg hgu using fun k=>aiy_ hW (hu k).1 (hu k).2
 obtain ⟨q,a,hq,⟨c,hc,hlow⟩,C,hC⟩:=h p g hp hg
  (fun k=>(aby_ hW (g k) zero_le_two).1 (by rw [hgu k]; exact (hn k).2)) (fun k=>by
   obtain ⟨x,hx,hxb,hxg⟩:=afv_ hW (hp.monotone k.le_succ) (hg k)
    (by norm_num:(0:ℝ)≤1/4) (by
     rw [hgu k]
     linarith [(hn k).1])
   exact ⟨x,hx,hxb,by linarith⟩)
 refine ⟨fun k=>dvec hW (blockSum g q a k),⟨q,a,hq,fun k=>?_⟩,⟨c,hc,fun k=>?_⟩,
  max C 0,fun n=>?_⟩
 ·simp only [blockSum,map_sum,map_smul,hgu]
 ·obtain ⟨x,hx,hcx⟩:=hlow k
  exact hcx.trans (aec_ hW _ hx)
 ·change ‖∑ k∈Finset.range n,dvec hW (blockSum g q a k)‖≤_
  rw [← map_sum]
  exact (aby_ hW _ (le_max_right _ _)).2 fun x hx=>(hC n x hx).trans (le_max_left _ _)
theorem ai0_ (hW:IsNorming W) (h2:ArrayBlockCondition W)
  (h1:ArrayDualBlockCondition W) (h3:TailCondition (normingProj hW)):
  ∃ (X:Type) (_:NormedAddCommGroup X) (_:NormedSpace ℝ X) (_:CompleteSpace X),
   ¬ FiniteDimensional ℝ X∧
   ¬ HasBoundedlyCompleteBasicSequence X∧
   ¬ HasBoundedlyCompleteBasicSequence (StrongDual ℝ X):=
 aiu_ hW (aiw_ hW h2) (aiz_ hW h1) h3
end Arrays
section TailQuotient
open Filter Topology
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ade_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  (c:ℝ) (y:StrongDual ℝ E ⧸ coordDual P hP):
  ‖c• y‖=|c| *‖y‖:=by
 let _:NormedSpace ℝ (StrongDual ℝ E ⧸ coordDual P hP):=
  Submodule.Quotient.normedSpace (coordDual P hP) ℝ
 rw [norm_smul,Real.norm_eq_abs]
lemma ai1_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  {ι:Type*} (s:Finset ι) (f:ι→ StrongDual ℝ E ⧸ coordDual P hP):
  ‖∑ i∈s,f i‖≤∑ i∈s,‖f i‖:=by
 classical
 induction s using Finset.induction_on with
 | empty=>
   rw [Finset.sum_empty,Finset.sum_empty]
   exact (norm_zero (E:=StrongDual ℝ E ⧸ coordDual P hP)).le
 | insert a s ha ih=>
   rw [Finset.sum_insert ha,Finset.sum_insert ha]
   have h1:=norm_add_le (f a) (∑ i∈s,f i)
   linarith
lemma afw_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  {Γ:Type*} (b:Γ→ StrongDual ℝ E)
  (hb:∀ (F:Finset Γ) (a:Γ→ℝ),(∀ γ∈F,|a γ|≤1)→
   ‖(coordDual P hP).mkQL (∑ γ∈F,a γ• b γ)‖≤1)
  (F:Finset Γ) (a:Γ→ℝ) {C:ℝ} (hC:0≤ C) (ha:∀ γ∈F,|a γ|≤ C):
  ‖(coordDual P hP).mkQL (∑ γ∈F,a γ• b γ)‖≤ C:=by
 rcases hC.eq_or_lt with rfl | hCpos
 ·have h0:∑ γ∈F,a γ• b γ=0:=Finset.sum_eq_zero fun γ hγ=>by
   have:=abs_nonpos_iff.1 (ha γ hγ)
   simp [this]
  rw [h0,map_zero]
  exact (norm_zero (E:=StrongDual ℝ E ⧸ coordDual P hP)).le
 ·have h1:∑ γ∈F,a γ• b γ=C•∑ γ∈F,(C⁻¹* a γ)• b γ:=by
   rw [Finset.smul_sum]
   refine Finset.sum_congr rfl fun γ _=>?_
   rw [smul_smul,mul_inv_cancel_left₀ hCpos.ne']
  rw [h1,map_smul,ade_ hP,abs_of_pos hCpos]
  have h2:‖(coordDual P hP).mkQL (∑ γ∈F,(C⁻¹* a γ)• b γ)‖≤1:=by
   refine hb F (fun γ=>C⁻¹* a γ) fun γ hγ=>?_
   rw [abs_mul,abs_inv,abs_of_pos hCpos,inv_mul_le_iff₀ hCpos,mul_one]
   exact ha γ hγ
  nlinarith
lemma ach_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  {Γ:Type*} (b:Γ→ StrongDual ℝ E)
  (hcon:∀ g:StrongDual ℝ E,‖g‖≤1→
   ∃ (F:Finset Γ) (a:Γ→ℝ),(∀ γ,|a γ|≤1)∧
    ‖(coordDual P hP).mkQL (g - ∑ γ∈F,a γ• b γ)‖≤1/2)
  (k:ℕ) (r:StrongDual ℝ E ⧸ coordDual P hP) (hr:‖r‖< (3/4:ℝ)^ k):
  ∃ (F:Finset Γ) (a:Γ→ℝ),
   (∀ γ,|a γ|≤1)∧(∀ γ,γ∉ F→ a γ=0)∧
   ‖r - (3/4:ℝ)^ k•(coordDual P hP).mkQL (∑ γ∈F,a γ• b γ)‖ <
    (3/4:ℝ)^(k+1):=by
 classical
 have hpos:(0:ℝ)< (3/4:ℝ)^ k:=by positivity
 have hinv:(0:ℝ)< (4/3:ℝ)^ k:=by positivity
 have hmul:(3/4:ℝ)^ k*(4/3:ℝ)^ k=1:=by
  rw [← mul_pow]; norm_num
 have hscaled:‖((4/3:ℝ)^ k)• r‖<1:=by
  rw [ade_ hP,abs_of_pos hinv]
  have h1:=mul_lt_mul_of_pos_left hr hinv
  rwa [mul_comm ((4/3:ℝ)^ k) ((3/4:ℝ)^ k),hmul] at h1
 have hε:0<1 - ‖((4/3:ℝ)^ k)• r‖:=sub_pos.2 hscaled
 obtain ⟨g,hgq,hgn⟩:=Submodule.Quotient.norm_mk_lt (((4/3:ℝ)^ k)• r) hε
 have hgn1:‖g‖≤1:=by linarith
 obtain ⟨F,a,ha,hrem⟩:=hcon g hgn1
 let a':Γ→ℝ:=fun γ=>if γ∈F then a γ else 0
 have ha':∀ γ,|a' γ|≤1:=fun γ=>by
  dsimp only [a']
  split_ifs
  ·exact ha γ
  ·norm_num
 have hsum:∑ γ∈F,a' γ• b γ=∑ γ∈F,a γ• b γ:=
  Finset.sum_congr rfl fun γ hγ=>by simp [a',hγ]
 refine ⟨F,a',ha',fun γ hγ=>by simp [a',hγ],?_⟩
 have hmk:(coordDual P hP).mkQL g=((4/3:ℝ)^ k)• r:=hgq
 have heq:r - (3/4:ℝ)^ k•(coordDual P hP).mkQL (∑ γ∈F,a' γ• b γ)=
   (3/4:ℝ)^ k•(coordDual P hP).mkQL (g - ∑ γ∈F,a γ• b γ):=by
  rw [map_sub,hmk,smul_sub,smul_smul,hmul,one_smul,hsum]
 rw [heq,ade_ hP,abs_of_pos hpos]
 have h1:(3/4:ℝ)^ k*‖(coordDual P hP).mkQL (g - ∑ γ∈F,a γ• b γ)‖≤
   (3/4:ℝ)^ k*(1/2):=
  mul_le_mul_of_nonneg_left hrem hpos.le
 have h2:(3/4:ℝ)^ k*(1/2:ℝ)< (3/4:ℝ)^(k+1):=by
  rw [pow_succ]; linarith
 exact h1.trans_lt h2
lemma ai2_ (a:ℕ→ℝ) (ha:∀ k,|a k|≤1) (n:ℕ):
  |(∑' k:ℕ,(3/4:ℝ)^ k* a k) - ∑ k∈Finset.range n,(3/4:ℝ)^ k* a k|≤
    4*(3/4:ℝ)^ n:=by
 have hsum_geom:Summable (fun k:ℕ=>(3/4:ℝ)^ k):=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)
 have hsum:Summable (fun k:ℕ=>(3/4:ℝ)^ k* a k):=by
  refine Summable.of_norm_bounded hsum_geom fun k=>?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (ha k)
 have hsplit:=hsum.sum_add_tsum_nat_add n
 have hdiff:(∑' k:ℕ,(3/4:ℝ)^ k* a k) - ∑ k∈Finset.range n,(3/4:ℝ)^ k* a k=
   ∑' k:ℕ,(3/4:ℝ)^(k+ n)* a (k+ n):=by
  linarith
 rw [hdiff]
 have htail_geom:Summable (fun k:ℕ=>(3/4:ℝ)^(k+ n)):=by
  simpa only [pow_add] using hsum_geom.mul_right ((3/4:ℝ)^ n)
 have htail:Summable (fun k:ℕ=>(3/4:ℝ)^(k+ n)* a (k+ n)):=by
  refine Summable.of_norm_bounded htail_geom fun k=>?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (ha (k+ n))
 calc
  |∑' k:ℕ,(3/4:ℝ)^(k+ n)* a (k+ n)|
   = ‖∑' k:ℕ,(3/4:ℝ)^(k+ n)* a (k+ n)‖:=(Real.norm_eq_abs _).symm
  _≤∑' k:ℕ,‖(3/4:ℝ)^(k+ n)* a (k+ n)‖:=norm_tsum_le_tsum_norm htail.norm
  _≤∑' k:ℕ,(3/4:ℝ)^(k+ n):=by
   refine htail.norm.tsum_le_tsum (fun k=>?_) htail_geom
   rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
   exact mul_le_of_le_one_right (by positivity) (ha (k+ n))
  _=(∑' k:ℕ,(3/4:ℝ)^ k)*(3/4:ℝ)^ n:=by
   simp only [pow_add,tsum_mul_right]
  _=4*(3/4:ℝ)^ n:=by
   rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
   norm_num
lemma ai3_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  {Γ:Type*} (b:Γ→ StrongDual ℝ E)
  (hb:∀ (F:Finset Γ) (a:Γ→ℝ),(∀ γ∈F,|a γ|≤1)→
   ‖(coordDual P hP).mkQL (∑ γ∈F,a γ• b γ)‖≤1)
  (hcon:∀ g:StrongDual ℝ E,‖g‖≤1→
   ∃ (F:Finset Γ) (a:Γ→ℝ),(∀ γ,|a γ|≤1)∧
    ‖(coordDual P hP).mkQL (g - ∑ γ∈F,a γ• b γ)‖≤1/2)
  (y:StrongDual ℝ E ⧸ coordDual P hP) (hy:‖y‖<1):
  ∃ (x:Γ→ℝ) (U:ℕ→ Finset Γ),
   (∀ γ,|x γ|≤4)∧
   (∀ γ,x γ≠0→∃ k,γ∈U k)∧
   (∀ k γ,γ∉ U k→|x γ|≤4*(3/4:ℝ)^ k)∧
   (∀ k (F:Finset Γ),U k⊆ F→
    ‖y - (coordDual P hP).mkQL (∑ γ∈F,x γ• b γ)‖≤5*(3/4:ℝ)^ k):=by
 classical
 let next:∀ k,{ r:StrongDual ℝ E ⧸ coordDual P hP // ‖r‖< (3/4:ℝ)^ k }→
   {r:StrongDual ℝ E ⧸ coordDual P hP // ‖r‖< (3/4:ℝ)^(k+1) }:=fun k r=>
  let h:=ach_ hP b hcon k r.1 r.2
  let F:=h.choose
  let a:=h.choose_spec.choose
  ⟨r.1 - (3/4:ℝ)^ k•(coordDual P hP).mkQL (∑ γ∈F,a γ• b γ),
   h.choose_spec.choose_spec.2.2⟩
 let R:∀ k,{ r:StrongDual ℝ E ⧸ coordDual P hP // ‖r‖< (3/4:ℝ)^ k }:=
  Nat.rec ⟨y,by simpa using hy⟩ next
 let Fk:ℕ→ Finset Γ:=fun k=>(ach_ hP b hcon k (R k).1 (R k).2).choose
 let ak:ℕ→Γ→ℝ:=fun k=>(ach_ hP b hcon k (R k).1 (R k).2).choose_spec.choose
 have hak_le:∀ k γ,|ak k γ|≤1:=fun k=>
  (ach_ hP b hcon k (R k).1 (R k).2).choose_spec.choose_spec.1
 have hak_zero:∀ k γ,γ∉ Fk k→ ak k γ=0:=fun k=>
  (ach_ hP b hcon k (R k).1 (R k).2).choose_spec.choose_spec.2.1
 have hR_succ:∀ k,(R (k+1)).1=
  (R k).1 - (3/4:ℝ)^ k•(coordDual P hP).mkQL (∑ γ∈Fk k,ak k γ• b γ):=fun _=>rfl
 have hR_sum:∀ n,y - (R n).1=
   ∑ k∈Finset.range n,(3/4:ℝ)^ k•(coordDual P hP).mkQL (∑ γ∈Fk k,ak k γ• b γ):=by
  intro n
  induction n with
  | zero=>simp [R]
  | succ n ih=>
    rw [Finset.sum_range_succ,← ih,hR_succ]
    abel
 let U:ℕ→ Finset Γ:=fun n=>(Finset.range n).biUnion Fk
 let x:Γ→ℝ:=fun γ=>∑' k:ℕ,(3/4:ℝ)^ k* ak k γ
 have htail:∀ n γ,|x γ - ∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ|≤4*(3/4:ℝ)^ n:=
  fun n γ=>ai2_ (fun k=>ak k γ) (fun k=>hak_le k γ) n
 have hU_bound:∀ n γ,γ∉ U n→|x γ|≤4*(3/4:ℝ)^ n:=by
  intro n γ hγ
  have h0:∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ=0:=by
   refine Finset.sum_eq_zero fun k hk=>?_
   have hnot:γ∉ Fk k:=fun hmem=>hγ (Finset.mem_biUnion.2 ⟨k,hk,hmem⟩)
   rw [hak_zero k γ hnot,mul_zero]
  have h1:=htail n γ
  rwa [h0,sub_zero] at h1
 refine ⟨x,U,?_,?_,hU_bound,?_⟩
 ·intro γ
  simpa using htail 0 γ
 ·intro γ hγ
  by_contra hnone
  push Not at hnone
  apply hγ
  have hle:∀ n,|x γ|≤4*(3/4:ℝ)^ n:=fun n=>hU_bound n γ (hnone n)
  have htend:Tendsto (fun n:ℕ=>4*(3/4:ℝ)^ n) atTop (𝓝 (4*0)):=
   (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 4
  rw [mul_zero] at htend
  have h0:|x γ|≤0:=ge_of_tendsto htend (Eventually.of_forall hle)
  exact abs_nonpos_iff.1 h0
 ·intro n F hUF
  have h1:∑ k∈Finset.range n,
    (3/4:ℝ)^ k•(coordDual P hP).mkQL (∑ γ∈Fk k,ak k γ• b γ)=
    (coordDual P hP).mkQL
     (∑ γ∈F,(∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ)• b γ):=by
   have hstep:∀ k∈Finset.range n,
     (3/4:ℝ)^ k•(coordDual P hP).mkQL (∑ γ∈Fk k,ak k γ• b γ)=
     (coordDual P hP).mkQL (∑ γ∈F,((3/4:ℝ)^ k* ak k γ)• b γ):=by
    intro k hk
    rw [← map_smul,Finset.smul_sum]
    congr 1
    have hsub:Fk k⊆ F:=(Finset.subset_biUnion_of_mem Fk hk).trans hUF
    rw [← Finset.sum_subset hsub]
    ·refine Finset.sum_congr rfl fun γ _=>?_
     rw [smul_smul]
    ·intro γ _ hγ
     rw [hak_zero k γ hγ,mul_zero,zero_smul]
   rw [Finset.sum_congr rfl hstep,← map_sum,Finset.sum_comm]
   congr 1
   refine Finset.sum_congr rfl fun γ _=>?_
   rw [Finset.sum_smul]
  have hdiff:y - (coordDual P hP).mkQL (∑ γ∈F,x γ• b γ)=
    (R n).1 - (coordDual P hP).mkQL
     (∑ γ∈F,(x γ - ∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ)• b γ):=by
   have h2:=hR_sum n
   rw [h1] at h2
   have h3:(coordDual P hP).mkQL (∑ γ∈F,x γ• b γ) -
     (coordDual P hP).mkQL
      (∑ γ∈F,(∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ)• b γ)=
     (coordDual P hP).mkQL
      (∑ γ∈F,(x γ - ∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ)• b γ):=by
    rw [← map_sub,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun γ _=>?_
    ext w; simp [sub_mul]
   rw [← h3]
   have h4:y=(R n).1+(coordDual P hP).mkQL
     (∑ γ∈F,(∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ)• b γ):=by
    rw [← h2]; abel
   nth_rw 1 [h4]
   abel
  rw [hdiff]
  have h4:=norm_sub_le (R n).1 ((coordDual P hP).mkQL
   (∑ γ∈F,(x γ - ∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ)• b γ))
  have h5:‖(coordDual P hP).mkQL
    (∑ γ∈F,(x γ - ∑ k∈Finset.range n,(3/4:ℝ)^ k* ak k γ)• b γ)‖≤
    4*(3/4:ℝ)^ n:=
   afw_ hP b hb F _ (by positivity) fun γ _=>htail n γ
  have h6:‖(R n).1‖≤(3/4:ℝ)^ n:=(R n).2.le
  linarith
lemma ai4_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  {Γ:Type*} (b:Γ→ StrongDual ℝ E)
  (hb:∀ (F:Finset Γ) (a:Γ→ℝ),(∀ γ∈F,|a γ|≤1)→
   ‖(coordDual P hP).mkQL (∑ γ∈F,a γ• b γ)‖≤1)
  (g:ℕ→ StrongDual ℝ E) (x:ℕ→Γ→ℝ) (U:ℕ→ℕ→ Finset Γ)
  (hrep:∀ i k (F:Finset Γ),U i k⊆ F→
   ‖(coordDual P hP).mkQL (g i) - (coordDual P hP).mkQL (∑ γ∈F,x i γ• b γ)‖≤
     10*(3/4:ℝ)^ k)
  (A:Finset ℕ) (c:ℕ→ℝ) {C:ℝ} (hC:0≤ C)
  (hsup:∀ γ,|∑ i∈A,c i* x i γ|≤ C):
  ‖(coordDual P hP).mkQL (∑ i∈A,c i• g i)‖≤ C:=by
 classical
 refine le_of_forall_pos_le_add fun ε hε=>?_
 let S:ℝ:=(∑ i∈A,|c i|)+1
 have hS:0< S:=by
  have:0≤∑ i∈A,|c i|:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  linarith
 have htend:Tendsto (fun k:ℕ=>S*(10*(3/4:ℝ)^ k)) atTop (𝓝 (S*(10*0))):=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 10).const_mul S
 rw [mul_zero,mul_zero] at htend
 obtain ⟨k,hk⟩:=Metric.tendsto_atTop.1 htend ε hε
 have hk':S*(10*(3/4:ℝ)^ k)<ε:=by
  have h1:=hk k le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h1
  exact h1
 let F:Finset Γ:=A.biUnion fun i=>U i k
 have happrox:‖(coordDual P hP).mkQL (∑ i∈A,c i• g i) -
   (coordDual P hP).mkQL (∑ γ∈F,(∑ i∈A,c i* x i γ)• b γ)‖≤
   (∑ i∈A,|c i|)*(10*(3/4:ℝ)^ k):=by
  have heq:(coordDual P hP).mkQL (∑ i∈A,c i• g i) -
    (coordDual P hP).mkQL (∑ γ∈F,(∑ i∈A,c i* x i γ)• b γ)=
    ∑ i∈A,c i•((coordDual P hP).mkQL (g i) -
     (coordDual P hP).mkQL (∑ γ∈F,x i γ• b γ)):=by
   rw [map_sum,Finset.sum_congr rfl fun i _=>map_smul _ _ _]
   have hsw:(coordDual P hP).mkQL (∑ γ∈F,(∑ i∈A,c i* x i γ)• b γ)=
     ∑ i∈A,c i•(coordDual P hP).mkQL (∑ γ∈F,x i γ• b γ):=by
    have h1:∑ γ∈F,(∑ i∈A,c i* x i γ)• b γ=
      ∑ i∈A,c i•∑ γ∈F,x i γ• b γ:=by
     simp_rw [Finset.sum_smul,Finset.smul_sum,mul_smul]
     exact Finset.sum_comm
    rw [h1,map_sum]
    exact Finset.sum_congr rfl fun i _=>map_smul _ _ _
   rw [hsw,← Finset.sum_sub_distrib]
   exact Finset.sum_congr rfl fun i _=>(smul_sub _ _ _).symm
  rw [heq]
  calc
   ‖∑ i∈A,c i•((coordDual P hP).mkQL (g i) -
    (coordDual P hP).mkQL (∑ γ∈F,x i γ• b γ))‖
    ≤ ∑ i∈A,‖c i•((coordDual P hP).mkQL (g i) -
     (coordDual P hP).mkQL (∑ γ∈F,x i γ• b γ))‖:=ai1_ hP A _
   _≤∑ i∈A,|c i| *(10*(3/4:ℝ)^ k):=by
    refine Finset.sum_le_sum fun i hi=>?_
    rw [ade_ hP]
    exact mul_le_mul_of_nonneg_left
     (hrep i k F (Finset.subset_biUnion_of_mem (fun i=>U i k) hi)) (abs_nonneg _)
   _=(∑ i∈A,|c i|)*(10*(3/4:ℝ)^ k):=(Finset.sum_mul _ _ _).symm
 have hmain:‖(coordDual P hP).mkQL (∑ γ∈F,(∑ i∈A,c i* x i γ)• b γ)‖≤ C:=
  afw_ hP b hb F _ hC fun γ _=>hsup γ
 have htri:=norm_le_norm_sub_add
  ((coordDual P hP).mkQL (∑ i∈A,c i• g i))
  ((coordDual P hP).mkQL (∑ γ∈F,(∑ i∈A,c i* x i γ)• b γ))
 have hpos10:0≤10*(3/4:ℝ)^ k:=by positivity
 have hS_le:(∑ i∈A,|c i|)*(10*(3/4:ℝ)^ k)≤ S*(10*(3/4:ℝ)^ k):=
  mul_le_mul_of_nonneg_right (by linarith) hpos10
 linarith
lemma ai5_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  {g:StrongDual ℝ E} {c:ℝ}
  (htail:∀ n,c*‖g‖≤‖g - dualProj (P n) g‖):
  (c/2)*‖g‖≤‖(coordDual P hP).mkQL g‖:=by
 have h2:c*‖g‖≤2*‖(coordDual P hP).mkQL g‖:=by
  refine le_of_forall_pos_le_add fun ε hε=>?_
  obtain ⟨m,hmq,hmn⟩:=Submodule.Quotient.norm_mk_lt ((coordDual P hP).mkQL g) (by linarith:0<ε/3)
  have hmem:g - m∈coordDual P hP:=by
   have h0:(coordDual P hP).mkQL (g - m)=0:=by
    rw [map_sub,sub_eq_zero]
    exact hmq.symm
   exact (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨n,hn⟩:=Metric.tendsto_atTop.1 (ac9_.1 hmem) (ε/3) (by linarith)
  have hn':‖dualProj (P n) (g - m) - (g - m)‖<ε/3:=by
   have:=hn n le_rfl
   rwa [dist_eq_norm] at this
  have hdecomp:g - dualProj (P n) g=
    m - dualProj (P n) m - (dualProj (P n) (g - m) - (g - m)):=by
   rw [map_sub]
   abel
  have h1:=htail n
  rw [hdecomp] at h1
  have h3:=norm_sub_le (m - dualProj (P n) m) (dualProj (P n) (g - m) - (g - m))
  have h4:=norm_sub_le m (dualProj (P n) m)
  have h5:=ad8_ (hP n) m
  linarith
 linarith
lemma ai6_ {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (M:Submodule ℝ F) (hinf:¬ FiniteDimensional ℝ M):
  ∃ h:ℕ→ F,(∀ k,h k∈M)∧(∀ k,‖h k‖=1/2)∧
   ∀ j k,j≠ k→1/4≤‖h j - h k‖:=by
 classical
 have step:∀ (s:Finset M),∃ v:M,‖v‖=1∧∀ u∈s,(1/2:ℝ)≤‖v - u‖:=by
  intro s
  let V:Subspace ℝ M:=Submodule.span ℝ (s:Set M)
  have hVfin:FiniteDimensional ℝ V:=FiniteDimensional.span_of_finite ℝ s.finite_toSet
  have hVcl:IsClosed (V:Set M):=V.closed_of_finiteDimensional
  have hVprop:∃ x:M,x∉ V:=by
   by_contra h
   push Not at h
   have htop:V = ⊤:=eq_top_iff.2 fun x _=>h x
   have:FiniteDimensional ℝ (⊤ : Submodule ℝ M):=htop ▸ hVfin
   exact hinf (FiniteDimensional.of_injective (Submodule.topEquiv (R:=ℝ) (M:=M)).symm.toLinearMap
    (Submodule.topEquiv (R:=ℝ) (M:=M)).symm.injective)
  obtain ⟨v,_,hvn,hvd⟩:=riesz_lemma_of_lt_one hVcl hVprop (by norm_num:(1/2:ℝ)<1)
  exact ⟨v,hvn,fun u hu=>hvd u (Submodule.subset_span hu)⟩
 let build:∀ n:ℕ,{ f:Fin n→ M // (∀ i,‖f i‖=1)∧
   ∀ i j:Fin n,i.1< j.1→(1/2:ℝ)≤‖f j - f i‖ }:=
  Nat.rec ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩ fun n prev=>
   let s:Finset M:=Finset.univ.image prev.1
   let v:=(step s).choose
   let hv:=(step s).choose_spec
   ⟨Fin.snoc (α:=fun _=>M) prev.1 v,fun i=>by
    refine Fin.lastCases ?_ (fun j=>?_) i
    ·rw [Fin.snoc_last]; exact hv.1
    ·rw [Fin.snoc_castSucc]; exact prev.2.1 j,
   fun i j hij=>by
    revert hij
    refine Fin.lastCases ?_ (fun j'=>?_) j
    ·intro hij
     have hi:i.1< n:=hij
     have h1:Fin.snoc (α:=fun _=>M) prev.1 v i=prev.1 ⟨i.1,hi⟩:=
      (congrArg (Fin.snoc (α:=fun _=>M) prev.1 v)
       (Fin.ext rfl:i=Fin.castSucc ⟨i.1,hi⟩)).trans
       (Fin.snoc_castSucc (α:=fun _=>M) v prev.1 ⟨i.1,hi⟩)
     rw [Fin.snoc_last,h1]
     exact hv.2 _ (Finset.mem_image.2 ⟨⟨i.1,hi⟩,Finset.mem_univ _,rfl⟩)
    ·intro hij
     have hi:i.1< n:=lt_trans hij j'.2
     have h1:Fin.snoc (α:=fun _=>M) prev.1 v i=prev.1 ⟨i.1,hi⟩:=
      (congrArg (Fin.snoc (α:=fun _=>M) prev.1 v)
       (Fin.ext rfl:i=Fin.castSucc ⟨i.1,hi⟩)).trans
       (Fin.snoc_castSucc (α:=fun _=>M) v prev.1 ⟨i.1,hi⟩)
     rw [Fin.snoc_castSucc,h1]
     exact prev.2.2 ⟨i.1,hi⟩ j' hij⟩
 have hbuild_ext:∀ n (i:Fin n),(build (n+1)).1 (Fin.castSucc i)=(build n).1 i:=by
  intro n i
  simp [build,Fin.snoc_castSucc]
 have hbuild_le:∀ m n (h:m≤ n) (i:Fin m),
   (build n).1 ⟨i.1,lt_of_lt_of_le i.2 h⟩=(build m).1 i:=by
  intro m n h
  induction h with
  | refl=>intro i; rfl
  | step h ih=>
    intro i
    exact (hbuild_ext _ ⟨i.1,lt_of_lt_of_le i.2 h⟩).trans (ih i)
 let e:ℕ→ M:=fun k=>(build (k+1)).1 ⟨k,Nat.lt_succ_self k⟩
 have he_norm:∀ k,‖e k‖=1:=fun k=>(build (k+1)).2.1 ⟨k,Nat.lt_succ_self k⟩
 have he_sep:∀ j k,j< k→(1/2:ℝ)≤‖e k - e j‖:=by
  intro j k hjk
  have h1:=(build (k+1)).2.2 ⟨j,by omega⟩ ⟨k,Nat.lt_succ_self k⟩ hjk
  have h2:(build (k+1)).1 ⟨j,by omega⟩=e j:=
   hbuild_le (j+1) (k+1) (by omega) ⟨j,Nat.lt_succ_self j⟩
  rwa [h2] at h1
 refine ⟨fun k=>(1/2:ℝ)•(e k:F),fun k=>M.smul_mem _ (e k).2,fun k=>?_,?_⟩
 ·rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  change (1/2:ℝ)*‖e k‖=1/2
  rw [he_norm,mul_one]
 ·intro j k hjk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  ·have h1:=he_sep j k hlt
   rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num),norm_sub_rev]
   have h2:‖(e k:F) - (e j:F)‖=‖e k - e j‖:=rfl
   linarith
  ·have h1:=he_sep k j hgt
   rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
   have h2:‖(e j:F) - (e k:F)‖=‖e j - e k‖:=rfl
   linarith
lemma afx_ (f:ℕ→ℕ→ℝ) (hf:∀ k n,|f k n|≤4):
  ∃ p:ℕ→ℕ,StrictMono p∧∀ n,∃ L:ℝ,Tendsto (fun k=>f (p k) n) atTop (𝓝 L):=by
 classical
 have step:∀ (n:ℕ) (q:ℕ→ℕ),StrictMono q→
   ∃ r:ℕ→ℕ,StrictMono r∧∃ L:ℝ,Tendsto (fun k=>f (q (r k)) n) atTop (𝓝 L):=by
  intro n q _
  obtain ⟨L,_,r,hr,hlim⟩:=tendsto_subseq_of_bounded
   (isCompact_Icc (a:=(-4:ℝ)) (b:=4)).isBounded
   (x:=fun k=>f (q k) n) fun k=>abs_le.1 (hf (q k) n)
  exact ⟨r,hr,L,hlim⟩
 let seq:ℕ→{ q:ℕ→ℕ // StrictMono q }:=
  Nat.rec ⟨id,strictMono_id⟩ fun n prev=>
   let r:=(step n prev.1 prev.2).choose
   let hr:=(step n prev.1 prev.2).choose_spec.1
   ⟨prev.1 ∘ r,prev.2.comp hr⟩
 have hseq_step:∀ n,∃ r:ℕ→ℕ,StrictMono r∧(seq (n+1)).1=(seq n).1 ∘ r:=fun n=>
  ⟨(step n (seq n).1 (seq n).2).choose,(step n (seq n).1 (seq n).2).choose_spec.1,rfl⟩
 have hseq_lim:∀ n,∃ L:ℝ,Tendsto (fun k=>f ((seq (n+1)).1 k) n) atTop (𝓝 L):=
  fun n=>(step n (seq n).1 (seq n).2).choose_spec.2
 have hseq_comp:∀ m n,m≤ n→∃ r:ℕ→ℕ,StrictMono r∧(seq n).1=(seq m).1 ∘ r:=by
  intro m n hmn
  induction hmn with
  | refl=>exact ⟨id,strictMono_id,rfl⟩
  | step h ih=>
    obtain ⟨r1,hr1,h1⟩:=ih
    obtain ⟨r2,hr2,h2⟩:=hseq_step _
    exact ⟨r1 ∘ r2,hr1.comp hr2,by rw [h2,h1]; rfl⟩
 let p:ℕ→ℕ:=fun k=>(seq k).1 k
 have hp_mono:StrictMono p:=by
  refine strictMono_nat_of_lt_succ fun k=>?_
  obtain ⟨r,hr,hreq⟩:=hseq_step k
  change (seq k).1 k< (seq (k+1)).1 (k+1)
  rw [hreq,Function.comp_apply]
  exact (seq k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hr.id_le (k+1)))
 refine ⟨p,hp_mono,fun n=>?_⟩
 obtain ⟨L,hL⟩:=hseq_lim n
 refine ⟨L,?_⟩
 rw [← tendsto_add_atTop_iff_nat (n+1)]
 have hsub:∃ t:ℕ→ℕ,StrictMono t∧∀ k,p (k+(n+1))=(seq (n+1)).1 (t k):=by
  have hex:∀ k,∃ m,p (k+(n+1))=(seq (n+1)).1 m:=by
   intro k
   obtain ⟨r,_,hreq⟩:=hseq_comp (n+1) (k+(n+1)) (by omega)
   exact ⟨r (k+(n+1)),by change (seq (k+(n+1))).1 _=_; rw [hreq]; rfl⟩
  choose t ht using hex
  refine ⟨t,?_,ht⟩
  intro a b hab
  have hlt:p (a+(n+1))< p (b+(n+1)):=hp_mono (Nat.add_lt_add_right hab (n+1))
  rw [ht a,ht b] at hlt
  exact (seq (n+1)).2.lt_iff_lt.1 hlt
 obtain ⟨t,ht,hpt⟩:=hsub
 have hcomp:=hL.comp ht.tendsto_atTop
 refine hcomp.congr fun k=>?_
 simp only [Function.comp_apply,hpt k]
lemma ai7_ {Γ:Type*} (d:ℕ→Γ→ℝ) (U:ℕ→ℕ→ Finset Γ)
  (hbd:∀ k γ,|d k γ|≤8)
  (htail:∀ k n γ,γ∉ U k n→|d k γ|≤8*(3/4:ℝ)^ n)
  (hnull:∀ γ,Tendsto (fun k=>d k γ) atTop (𝓝 0)):
  ∃ q:ℕ→ℕ,StrictMono q∧
   ∀ (A:Finset ℕ) (a:ℕ→ℝ),(∀ k,|a k|≤1)→
    ∀ γ,|∑ m∈A,a m* d (q m) γ|≤10:=by
 classical
 have hN:∀ m:ℕ,∃ n:ℕ,8*(3/4:ℝ)^ n≤(1/2:ℝ)^ m:=by
  intro m
  have htend:Tendsto (fun n:ℕ=>8*(3/4:ℝ)^ n) atTop (𝓝 (8*0)):=
   (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 8
  rw [mul_zero] at htend
  obtain ⟨n,hn⟩:=Metric.tendsto_atTop.1 htend ((1/2:ℝ)^ m) (by positivity)
  refine ⟨n,?_⟩
  have h1:=hn n le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h1
  exact h1.le
 choose n_of hn_of using hN
 have hstep:∀ (prev:Finset Γ) (bound m:ℕ),
   ∃ idx,bound< idx∧∀ γ∈prev,|d idx γ|≤(1/2:ℝ)^ m:=by
  intro prev bound m
  have h1:∀ γ∈prev,∃ K,∀ k ≥ K,|d k γ|≤(1/2:ℝ)^ m:=by
   intro γ _
   obtain ⟨K,hK⟩:=Metric.tendsto_atTop.1 (hnull γ) ((1/2:ℝ)^ m) (by positivity)
   refine ⟨K,fun k hk=>?_⟩
   have h2:=hK k hk
   rw [Real.dist_eq,sub_zero] at h2
   exact h2.le
  choose K hK using h1
  let idx:=max (bound+1) (prev.attach.sup fun γ=>K γ.1 γ.2)
  refine ⟨idx,by omega,fun γ hγ=>?_⟩
  refine hK γ hγ idx (le_trans ?_ (le_max_right _ _))
  exact Finset.le_sup (f:=fun x:{x // x∈prev}=>K x.1 x.2) (Finset.mem_attach prev ⟨γ,hγ⟩)
 let recState:ℕ→ℕ × Finset Γ × Finset Γ:=
  Nat.rec (0,U 0 (n_of 0),U 0 (n_of 0)) fun m st=>
   let prev:=st.2.2
   let idx:=(hstep prev st.1 (m+1)).choose
   let Fm:=U idx (n_of (m+1)) \ prev
   (idx,Fm,prev ∪ Fm)
 let q:ℕ→ℕ:=fun m=>(recState m).1
 let F:ℕ→ Finset Γ:=fun m=>(recState m).2.1
 let P:ℕ→ Finset Γ:=fun m=>(recState m).2.2
 have hq_mono:StrictMono q:=strictMono_nat_of_lt_succ fun m=>
  (hstep (P m) (q m) (m+1)).choose_spec.1
 have hP_sub:∀ m,F m⊆ P m:=by
  intro m
  cases m with
  | zero=>exact Finset.Subset.refl _
  | succ m=>exact Finset.subset_union_right
 have hP_mono:∀ m n,m≤ n→ P m⊆ P n:=by
  intro m n hmn
  induction hmn with
  | refl=>exact Finset.Subset.refl _
  | step _ ih=>exact ih.trans Finset.subset_union_left
 have hF_disj:∀ j k,j< k→ Disjoint (F j) (F k):=by
  intro j k hjk
  cases k with
  | zero=>omega
  | succ k=>
    have hsub:F j⊆ P k:=(hP_sub j).trans (hP_mono j k (by omega))
    exact Finset.disjoint_of_subset_left hsub Finset.sdiff_disjoint.symm
 have hpt:∀ m γ,|d (q m) γ|≤(if γ∈F m then (8:ℝ) else 0)+(1/2:ℝ)^ m:=by
  intro m γ
  by_cases hmem:γ∈F m
  ·rw [if_pos hmem]
   linarith [hbd (q m) γ,(show (0:ℝ)≤(1/2:ℝ)^ m by positivity)]
  ·rw [if_neg hmem,zero_add]
   cases m with
   | zero=>
     exact (htail 0 (n_of 0) γ hmem).trans (hn_of 0)
   | succ m=>
     by_cases hp:γ∈P m
     ·exact (hstep (P m) (q m) (m+1)).choose_spec.2 γ hp
     ·have hnotU:γ∉ U (q (m+1)) (n_of (m+1)):=fun hU=>
       hmem (Finset.mem_sdiff.2 ⟨hU,hp⟩)
      exact (htail (q (m+1)) (n_of (m+1)) γ hnotU).trans (hn_of (m+1))
 refine ⟨q,hq_mono,fun A a ha γ=>?_⟩
 have h1:|∑ m∈A,a m* d (q m) γ|≤∑ m∈A,|d (q m) γ|:=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _=>by
   rw [abs_mul]
   exact mul_le_of_le_one_left (abs_nonneg _) (ha m))
 have h2:∑ m∈A,|d (q m) γ|≤
   (∑ m∈A,if γ∈F m then (8:ℝ) else 0)+∑ m∈A,(1/2:ℝ)^ m:=by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _=>hpt m γ
 have h3:(∑ m∈A,if γ∈F m then (8:ℝ) else 0)≤8:=by
  by_cases hex:∃ m∈A,γ∈F m
  ·obtain ⟨m₀,hm₀A,hm₀F⟩:=hex
   rw [Finset.sum_eq_single m₀]
   ·simp [hm₀F]
   ·intro m _ hmne
    have hnot:γ∉ F m:=by
     rcases lt_or_gt_of_ne hmne with hlt | hgt
     ·exact fun h=>Finset.disjoint_left.1 (hF_disj m m₀ hlt) h hm₀F
     ·exact fun h=>Finset.disjoint_left.1 (hF_disj m₀ m hgt) hm₀F h
    simp [hnot]
   ·intro h; exact absurd hm₀A h
  ·push Not at hex
   rw [Finset.sum_eq_zero fun m hm=>by simp [hex m hm]]
   norm_num
 have h4:∑ m∈A,(1/2:ℝ)^ m≤2:=by
  have hsum:Summable (fun m:ℕ=>(1/2:ℝ)^ m):=
   summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hle:=hsum.sum_le_tsum A (fun m _=>by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  linarith
 linarith
theorem ai8_ {P:ℕ→ E →L[ℝ] E} (hP:∀ n,‖P n‖≤1)
  {Γ:Type*} (b:Γ→ StrongDual ℝ E)
  (hb:∀ (F:Finset Γ) (a:Γ→ℝ),(∀ γ∈F,|a γ|≤1)→
   ‖(coordDual P hP).mkQL (∑ γ∈F,a γ• b γ)‖≤1)
  (hcon:∀ g:StrongDual ℝ E,‖g‖≤1→
   ∃ (F:Finset Γ) (a:Γ→ℝ),(∀ γ,|a γ|≤1)∧
    ‖(coordDual P hP).mkQL (g - ∑ γ∈F,a γ• b γ)‖≤1/2):
  TailCondition P:=by
 classical
 intro M _ hinf ⟨c,hc,htail⟩
 obtain ⟨h,hhM,hhn,hhsep⟩:=ai6_ M hinf
 have hmk_lt:∀ k,‖(coordDual P hP).mkQL (h k)‖<1:=fun k=>
  (Submodule.Quotient.norm_mk_le _ _).trans_lt (by rw [hhn k]; norm_num)
 choose x U hx_le hx_supp hx_tail hx_rep using fun k=>
  ai3_ hP b hb hcon ((coordDual P hP).mkQL (h k)) (hmk_lt k)
 let S:Set Γ:=⋃ k:ℕ,⋃ n:ℕ,(U k n:Set Γ)
 have hS_cnt:S.Countable:=Set.countable_iUnion fun k=>
  Set.countable_iUnion fun n=>(U k n).countable_toSet
 have hx_S:∀ k γ,γ∉ S→ x k γ=0:=by
  intro k γ hγ
  by_contra hne
  obtain ⟨n,hn⟩:=hx_supp k γ hne
  exact hγ (Set.mem_iUnion.2 ⟨k,Set.mem_iUnion.2 ⟨n,hn⟩⟩)
 have hconv:∃ p:ℕ→ℕ,StrictMono p∧∀ γ:Γ,∃ L:ℝ,Tendsto (fun k=>x (p k) γ) atTop (𝓝 L):=by
  by_cases hne:S.Nonempty
  ·obtain ⟨e,he⟩:=hS_cnt.exists_eq_range hne
   obtain ⟨p,hp,hlim⟩:=afx_ (fun k n=>x k (e n)) fun k n=>hx_le k (e n)
   refine ⟨p,hp,fun γ=>?_⟩
   by_cases hγS:γ∈S
   ·rw [he] at hγS
    obtain ⟨n,rfl⟩:=hγS
    exact hlim n
   ·refine ⟨0,tendsto_const_nhds.congr fun k=>(hx_S (p k) γ hγS).symm⟩
  ·rw [Set.not_nonempty_iff_eq_empty] at hne
   refine ⟨id,strictMono_id,fun γ=>⟨0,tendsto_const_nhds.congr fun k=>?_⟩⟩
   exact (hx_S k γ (by rw [hne]; exact Set.notMem_empty γ)).symm
 obtain ⟨p,hp,hlim⟩:=hconv
 let g':ℕ→ StrongDual ℝ E:=fun k=>h (p (2* k)) - h (p (2* k+1))
 let d:ℕ→Γ→ℝ:=fun k γ=>x (p (2* k)) γ - x (p (2* k+1)) γ
 let V:ℕ→ℕ→ Finset Γ:=fun k n=>U (p (2* k)) n ∪ U (p (2* k+1)) n
 have hg'M:∀ k,g' k∈M:=fun k=>M.sub_mem (hhM _) (hhM _)
 have hg'_norm:∀ k,(1/4:ℝ)≤‖g' k‖:=fun k=>
  hhsep (p (2* k)) (p (2* k+1)) (hp.injective.ne (by omega))
 have hd_bd:∀ k γ,|d k γ|≤8:=fun k γ=>by
  have h1:=abs_sub (x (p (2* k)) γ) (x (p (2* k+1)) γ)
  linarith [hx_le (p (2* k)) γ,hx_le (p (2* k+1)) γ]
 have hd_tail:∀ k n γ,γ∉ V k n→|d k γ|≤8*(3/4:ℝ)^ n:=by
  intro k n γ hγ
  have h1:γ∉ U (p (2* k)) n:=fun h0=>hγ (Finset.mem_union_left _ h0)
  have h2:γ∉ U (p (2* k+1)) n:=fun h0=>hγ (Finset.mem_union_right _ h0)
  have h3:=abs_sub (x (p (2* k)) γ) (x (p (2* k+1)) γ)
  linarith [hx_tail (p (2* k)) n γ h1,hx_tail (p (2* k+1)) n γ h2]
 have hd_null:∀ γ,Tendsto (fun k=>d k γ) atTop (𝓝 0):=by
  intro γ
  obtain ⟨L,hL⟩:=hlim γ
  have heven:Tendsto (fun k=>x (p (2* k)) γ) atTop (𝓝 L):=
   hL.comp (strictMono_nat_of_lt_succ fun k=>by omega).tendsto_atTop
  have hodd:Tendsto (fun k=>x (p (2* k+1)) γ) atTop (𝓝 L):=
   hL.comp (strictMono_nat_of_lt_succ fun k=>by omega).tendsto_atTop
  simpa only [sub_self] using heven.sub hodd
 have hd_rep:∀ k n (F:Finset Γ),V k n⊆ F→
   ‖(coordDual P hP).mkQL (g' k) - (coordDual P hP).mkQL (∑ γ∈F,d k γ• b γ)‖≤
     10*(3/4:ℝ)^ n:=by
  intro k n F hVF
  have hsub1:U (p (2* k)) n⊆ F:=Finset.subset_union_left.trans hVF
  have hsub2:U (p (2* k+1)) n⊆ F:=Finset.subset_union_right.trans hVF
  have heq:(coordDual P hP).mkQL (g' k) - (coordDual P hP).mkQL (∑ γ∈F,d k γ• b γ)=
    ((coordDual P hP).mkQL (h (p (2* k))) -
      (coordDual P hP).mkQL (∑ γ∈F,x (p (2* k)) γ• b γ)) -
    ((coordDual P hP).mkQL (h (p (2* k+1))) -
      (coordDual P hP).mkQL (∑ γ∈F,x (p (2* k+1)) γ• b γ)):=by
   have hs:∑ γ∈F,d k γ• b γ=
     (∑ γ∈F,x (p (2* k)) γ• b γ) - (∑ γ∈F,x (p (2* k+1)) γ• b γ):=by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun γ _=>by
     ext w; simp [d,sub_mul]
   simp only [g',hs,map_sub]
   abel
  rw [heq]
  have htri:=norm_sub_le
   ((coordDual P hP).mkQL (h (p (2* k))) -
     (coordDual P hP).mkQL (∑ γ∈F,x (p (2* k)) γ• b γ))
   ((coordDual P hP).mkQL (h (p (2* k+1))) -
     (coordDual P hP).mkQL (∑ γ∈F,x (p (2* k+1)) γ• b γ))
  linarith [hx_rep (p (2* k)) n F hsub1,hx_rep (p (2* k+1)) n F hsub2]
 obtain ⟨q,_,hglid⟩:=ai7_ d V hd_bd hd_tail hd_null
 refine ⟨fun m=>g' (q m),1/4,20/ c,by norm_num,fun m=>hg'_norm (q m),?_⟩
 intro A a ha
 have hmemA:∑ m∈A,a m• g' (q m)∈M:=M.sum_mem fun m _=>M.smul_mem _ (hg'M (q m))
 have hlow:=ai5_ hP (htail _ hmemA)
 have hup:‖(coordDual P hP).mkQL (∑ m∈A,a m• g' (q m))‖≤10:=
  ai4_ hP b hb (fun m=>g' (q m)) (fun m=>d (q m)) (fun m=>V (q m))
   (fun m n F hF=>hd_rep (q m) n F hF) A a (by norm_num) fun γ=>hglid A a ha γ
 have hc2:0< c/2:=by linarith
 have hmul:(c/2)*‖∑ m∈A,a m• g' (q m)‖≤10:=hlow.trans hup
 rw [le_div_iff₀ hc]
 linarith
theorem ai9_ {P:ℕ→ E →L[ℝ] E} (hB:BasisProj P) (hP:∀ n,‖P n‖≤1)
  {Γ:Type*} (b:Γ→ StrongDual ℝ E)
  (hb:∀ (F:Finset Γ) (a:Γ→ℝ),(∀ γ∈F,|a γ|≤1)→
   ∃ n:ℕ,‖(∑ γ∈F,a γ• b γ) - dualProj (P n) (∑ γ∈F,a γ• b γ)‖≤1)
  (hcon:∀ g:StrongDual ℝ E,‖g‖≤1→
   ∃ (F:Finset Γ) (a:Γ→ℝ) (n:ℕ),(∀ γ,|a γ|≤1)∧
    ‖(g - ∑ γ∈F,a γ• b γ) - dualProj (P n) (g - ∑ γ∈F,a γ• b γ)‖≤1/2):
  TailCondition P:=by
 have hmk_le:∀ (f:StrongDual ℝ E) (n:ℕ),
   ‖(coordDual P hP).mkQL f‖≤‖f - dualProj (P n) f‖:=by
  intro f n
  have h1:(coordDual P hP).mkQL f=(coordDual P hP).mkQL (f - dualProj (P n) f):=by
   rw [map_sub]
   have h2:(coordDual P hP).mkQL (dualProj (P n) f)=0:=
    (Submodule.Quotient.mk_eq_zero _).2 (ada_ hB hP n f)
   rw [h2,sub_zero]
  rw [h1]
  exact Submodule.Quotient.norm_mk_le _ _
 refine ai8_ hP b (fun F a ha=>?_) (fun g hg=>?_)
 ·obtain ⟨n,hn⟩:=hb F a ha
  exact (hmk_le _ n).trans hn
 ·obtain ⟨F,a,n,ha,hn⟩:=hcon g hg
  exact ⟨F,a,ha,(hmk_le _ n).trans hn⟩
theorem aja_ {W:Set (ℕ →₀ ℝ)} (hW:IsNorming W)
  (h2:ArrayBlockCondition W) (h1:ArrayDualBlockCondition W)
  {Γ:Type*} (b:Γ→ StrongDual ℝ (normedBy hW))
  (hb:∀ (F:Finset Γ) (a:Γ→ℝ),(∀ γ∈F,|a γ|≤1)→
   ∃ n:ℕ,‖(∑ γ∈F,a γ• b γ) - dualProj (normingProj hW n) (∑ γ∈F,a γ• b γ)‖≤1)
  (hcon:∀ g:StrongDual ℝ (normedBy hW),‖g‖≤1→
   ∃ (F:Finset Γ) (a:Γ→ℝ) (n:ℕ),(∀ γ,|a γ|≤1)∧
    ‖(g - ∑ γ∈F,a γ• b γ) - dualProj (normingProj hW n) (g - ∑ γ∈F,a γ• b γ)‖≤1/2):
  ∃ (X:Type) (_:NormedAddCommGroup X) (_:NormedSpace ℝ X) (_:CompleteSpace X),
   ¬ FiniteDimensional ℝ X∧
   ¬ HasBoundedlyCompleteBasicSequence X∧
   ¬ HasBoundedlyCompleteBasicSequence (StrongDual ℝ X):=
 ai0_ hW h2 h1
  (ai9_ (acb_ hW) (abv_ hW) b hb hcon)
end TailQuotient
section ArrayTail
lemma ajb_ {W:Set (ℕ →₀ ℝ)} (hW:IsNorming W)
  (hWtail:∀ f∈W,∀ n:ℕ,f.filter (fun i=>n≤ i)∈W)
  (f:StrongDual ℝ (normedBy hW)) (n:ℕ) {C:ℝ} (hC:0≤ C)
  (harr:∀ x:ℕ →₀ ℝ,InBall W x→(∀ i∈x.support,n≤ i)→|f (vec hW x)|≤ C):
  ‖f - dualProj (normingProj hW n) f‖≤ C:=by
 have hvec:∀ x:ℕ →₀ ℝ,
   |(f - dualProj (normingProj hW n) f) (vec hW x)|≤ C*‖vec hW x‖:=by
  intro x
  let x':ℕ →₀ ℝ:=x.filter fun i=>n≤ i
  have hsplit:vec hW x - normingProj hW n (vec hW x)=vec hW x':=by
   rw [acf_ hW n x,← map_sub]
   congr 1
   ext i
   simp only [Finsupp.sub_apply,Finsupp.filter_apply,x']
   split_ifs with h1 h2
   ·omega
   ·simp
   ·simp
   ·omega
  have happly:(f - dualProj (normingProj hW n) f) (vec hW x)=f (vec hW x'):=by
   change f (vec hW x) - f (normingProj hW n (vec hW x))=f (vec hW x')
   rw [← map_sub,hsplit]
  rw [happly]
  have hx'supp:∀ i∈x'.support,n≤ i:=fun i hi=>by
   rw [Finsupp.support_filter] at hi
   exact (Finset.mem_filter.1 hi).2
  have hx'norm:‖vec hW x'‖≤‖vec hW x‖:=by
   refine (abi_ hW x' (norm_nonneg (vec hW x))).2 fun g hg=>?_
   dsimp only [x']
   rw [← aam_]
   exact abw_ hW x (hWtail g hg n)
  rcases (norm_nonneg (vec hW x)).eq_or_lt with h0 | hpos
  ·have hx'0:vec hW x'=0:=norm_eq_zero.1 (le_antisymm (hx'norm.trans h0.symm.le) (norm_nonneg _))
   rw [hx'0,map_zero,abs_zero]
   exact mul_nonneg hC (norm_nonneg _)
  ·let r:ℝ:=‖vec hW x‖
   have hr:0< r:=hpos
   have hin:InBall W (r⁻¹• x'):=by
    rw [adc_ hW,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    calc
     r⁻¹*‖vec hW x'‖≤ r⁻¹* r:=mul_le_mul_of_nonneg_left hx'norm (inv_nonneg.2 hr.le)
     _=1:=inv_mul_cancel₀ hr.ne'
   have hsupp':∀ i∈(r⁻¹• x').support,n≤ i:=fun i hi=>
    hx'supp i (Finsupp.support_smul hi)
   have h1:=harr (r⁻¹• x') hin hsupp'
   rw [map_smul,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.2 hr.le),
    inv_mul_le_iff₀ hr] at h1
   linarith
 refine ContinuousLinearMap.opNorm_le_bound _ hC fun z=>?_
 refine le_of_tendsto_of_tendsto'
  ((((f - dualProj (normingProj hW n) f).continuous.tendsto z).comp
    (abj_ hW z)).norm)
  ((abj_ hW z).norm.const_mul C) fun m=>?_
 obtain ⟨x,-,hx⟩:=abx_ hW m z
 simp only [Function.comp_apply]
 rw [← hx,Real.norm_eq_abs]
 exact hvec x
theorem ajc_ {W:Set (ℕ →₀ ℝ)} (hW:IsNorming W)
  (g:ℕ→ StrongDual ℝ (normedBy hW)) {C:ℝ} (hC:0≤ C) (hg:∀ k,‖g k‖≤ C):
  ∃ (p:ℕ→ℕ) (L:StrongDual ℝ (normedBy hW)),StrictMono p∧‖L‖≤ C∧
   ∀ z:normedBy hW,Tendsto (fun k=>g (p k) z) atTop (𝓝 (L z)):=by
 classical
 have hC1pos:0< C+1:=by linarith
 let scale:ℕ→ℝ:=fun i=>(C+1)*(‖vec hW (Finsupp.single i 1)‖+1)
 have hscale_pos:∀ i,0< scale i:=fun i=>
  mul_pos hC1pos (by linarith [norm_nonneg (vec hW (Finsupp.single i 1))])
 let seq:ℕ→ℕ→ℝ:=fun k i=>(scale i)⁻¹* g k (vec hW (Finsupp.single i 1))
 have hseq_bd:∀ k i,|seq k i|≤4:=fun k i=>by
  dsimp only [seq]
  rw [abs_mul,abs_of_nonneg (inv_nonneg.2 (hscale_pos i).le)]
  have h1:|g k (vec hW (Finsupp.single i 1))|≤ C*‖vec hW (Finsupp.single i 1)‖:=by
   have:=(g k).le_opNorm (vec hW (Finsupp.single i 1))
   rw [Real.norm_eq_abs] at this
   exact this.trans (mul_le_mul_of_nonneg_right (hg k) (norm_nonneg _))
  have h2:|g k (vec hW (Finsupp.single i 1))|≤ scale i:=by
   dsimp only [scale]; nlinarith [norm_nonneg (vec hW (Finsupp.single i 1))]
  have h3:(scale i)⁻¹*|g k (vec hW (Finsupp.single i 1))|≤1:=by
   rw [inv_mul_le_iff₀ (hscale_pos i),mul_one]; exact h2
  linarith
 obtain ⟨p,hp,hlim_s⟩:=afx_ seq hseq_bd
 have hlim_basis:∀ i,∃ l:ℝ,Tendsto (fun k=>g (p k) (vec hW (Finsupp.single i 1))) atTop (𝓝 l):=by
  intro i
  obtain ⟨l,hl⟩:=hlim_s i
  refine ⟨scale i* l,(hl.const_mul (scale i)).congr fun k=>?_⟩
  dsimp only [seq]
  rw [← mul_assoc,mul_inv_cancel₀ (hscale_pos i).ne',one_mul]
 have hlim_vec:∀ x:ℕ →₀ ℝ,∃ l:ℝ,Tendsto (fun k=>g (p k) (vec hW x)) atTop (𝓝 l):=by
  intro x
  induction x using Finsupp.induction_linear with
  | zero=>exact ⟨0,by simp⟩
  | add x y hx hy=>
    obtain ⟨lx,hlx⟩:=hx
    obtain ⟨ly,hly⟩:=hy
    exact ⟨lx+ ly,by simpa only [map_add] using hlx.add hly⟩
  | single i a=>
    obtain ⟨l,hl⟩:=hlim_basis i
    have h1:(Finsupp.single i a:ℕ →₀ ℝ)=a• Finsupp.single i 1:=by
     rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    refine ⟨a* l,?_⟩
    rw [h1]
    simpa only [map_smul,smul_eq_mul] using hl.const_mul a
 have hlim_all:∀ z:normedBy hW,∃ l:ℝ,Tendsto (fun k=>g (p k) z) atTop (𝓝 l):=by
  intro z
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε=>?_)
  have hδ:0<ε/(3*(C+1)):=div_pos hε (by positivity)
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.1 (abj_ hW z) (ε/(3*(C+1))) hδ
  have hNz:‖normingProj hW N z - z‖<ε/(3*(C+1)):=by
   have:=hN N le_rfl
   rwa [dist_eq_norm] at this
  obtain ⟨xN,-,hxN⟩:=abx_ hW N z
  obtain ⟨lN,hlN⟩:=hlim_vec xN
  obtain ⟨K,hK⟩:=Metric.cauchySeq_iff.1 hlN.cauchySeq (ε/3) (by linarith)
  refine ⟨K,fun m hm n hn=>?_⟩
  rw [Real.dist_eq]
  have h1:|g (p m) (vec hW xN) - g (p n) (vec hW xN)| <ε/3:=by
   simpa only [Real.dist_eq] using hK m hm n hn
  have h2:|g (p m) (z - normingProj hW N z)| <ε/3:=by
   have hb:=(g (p m)).le_opNorm (z - normingProj hW N z)
   rw [Real.norm_eq_abs,norm_sub_rev] at hb
   have hb':|g (p m) (z - normingProj hW N z)|≤(C+1)*‖normingProj hW N z - z‖:=
    hb.trans (mul_le_mul_of_nonneg_right (by linarith [hg (p m)]) (norm_nonneg _))
   have hmul:(C+1)*‖normingProj hW N z - z‖< (C+1)*(ε/(3*(C+1))):=
    mul_lt_mul_of_pos_left hNz hC1pos
   have hsimp:(C+1)*(ε/(3*(C+1)))=ε/3:=by field_simp [hC1pos.ne']
   linarith
  have h3:|g (p n) (z - normingProj hW N z)| <ε/3:=by
   have hb:=(g (p n)).le_opNorm (z - normingProj hW N z)
   rw [Real.norm_eq_abs,norm_sub_rev] at hb
   have hb':|g (p n) (z - normingProj hW N z)|≤(C+1)*‖normingProj hW N z - z‖:=
    hb.trans (mul_le_mul_of_nonneg_right (by linarith [hg (p n)]) (norm_nonneg _))
   have hmul:(C+1)*‖normingProj hW N z - z‖< (C+1)*(ε/(3*(C+1))):=
    mul_lt_mul_of_pos_left hNz hC1pos
   have hsimp:(C+1)*(ε/(3*(C+1)))=ε/3:=by field_simp [hC1pos.ne']
   linarith
  have hde:g (p m) z - g (p n) z=
    g (p m) (z - normingProj hW N z)+(g (p m) (vec hW xN) - g (p n) (vec hW xN)) -
    g (p n) (z - normingProj hW N z):=by
   rw [map_sub,map_sub,← hxN]
   ring
  rw [hde]
  have ha1:=abs_sub (g (p m) (z - normingProj hW N z) +
   (g (p m) (vec hW xN) - g (p n) (vec hW xN))) (g (p n) (z - normingProj hW N z))
  have ha2:=abs_add_le (g (p m) (z - normingProj hW N z))
   (g (p m) (vec hW xN) - g (p n) (vec hW xN))
  linarith
 choose Lfun hLfun using hlim_all
 let Llin:normedBy hW →ₗ[ℝ] ℝ:=
  {toFun:=Lfun
   map_add':=fun x y=>
    tendsto_nhds_unique (hLfun (x+ y))
     (by simpa only [map_add] using (hLfun x).add (hLfun y))
   map_smul':=fun c x=>
    tendsto_nhds_unique (hLfun (c• x))
     (by simpa only [map_smul,smul_eq_mul,RingHom.id_apply] using (hLfun x).const_mul c) }
 have hLbd:∀ z:normedBy hW,‖Llin z‖≤ C*‖z‖:=fun z=>by
  refine le_of_tendsto (hLfun z).norm (Eventually.of_forall fun k=>?_)
  exact ((g (p k)).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hg (p k)) (norm_nonneg _))
 let L:StrongDual ℝ (normedBy hW):=Llin.mkContinuous C hLbd
 exact ⟨p,L,hp,LinearMap.mkContinuous_norm_le Llin hC hLbd,hLfun⟩
end ArrayTail
section JamesAveraging
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma afy_ {M:Type*} [AddCommMonoid M] (k:ℕ) (f:ℕ→ M) {a b:ℕ}
  (h:a≤ b):
  ∑ t∈Finset.Ico a b,∑ e∈Finset.range k,f (t* k+ e)=
   ∑ i∈Finset.Ico (a* k) (b* k),f i:=by
 induction b,h using Nat.le_induction with
 | base=>simp
 | succ b hb ih=>
   have hk:(b+1)* k - b* k=k:=by rw [Nat.succ_mul,Nat.add_sub_cancel_left]
   rw [Finset.sum_Ico_succ_top hb,ih,
    ← Finset.sum_Ico_consecutive f (Nat.mul_le_mul_right k hb)
     (Nat.mul_le_mul_right k (Nat.le_succ b)),
    Finset.sum_Ico_eq_sum_range f (b* k),hk]
lemma afz_ {k s t:ℕ} (ht:t< k^ s):t* k+ k≤ k^(s+1):=
 calc t* k+ k=(t+1)* k:=(Nat.succ_mul t k).symm
  _≤ k^ s* k:=Nat.mul_le_mul_right k ht
  _=k^(s+1):=(pow_succ k s).symm
theorem ajd_ {k:ℕ} (hk:0< k) (s:ℕ):
  ∀ u:ℕ→ E,(∀ i< k^ s,‖u i‖≤1)→
   ((k:ℝ)/2)^ s<‖∑ i∈Finset.range (k^ s),u i‖→
   ∃ (p:ℕ→ℕ) (r:ℝ),StrictMono p∧p k≤ k^ s∧0< r∧
    (∀ e< k,‖r•∑ i∈Finset.Ico (p e) (p (e+1)),u i‖≤1)∧
    (k:ℝ)/2≤
     ‖∑ e∈Finset.range k,r•∑ i∈Finset.Ico (p e) (p (e+1)),u i‖:=by
 have hk0:(0:ℝ)< k:=Nat.cast_pos.2 hk
 induction s with
 | zero=>
   intro u h1 hu
   exfalso
   have h':=h1 0 (by simp)
   simp only [pow_zero,Finset.sum_range_one] at hu
   linarith
 | succ s ih=>
   intro u h1 hu
   by_cases hgood:∃ t< k^ s,(k:ℝ)/2≤‖∑ e∈Finset.range k,u (t* k+ e)‖
   ·obtain ⟨t,ht,hε⟩:=hgood
    have htk:=afz_ ht
    have key:∀ e,∑ i∈Finset.Ico (t* k+ e) (t* k+(e+1)),u i=
      u (t* k+ e):=by
     intro e
     rw [← add_assoc,Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,
      zero_add]
    refine ⟨fun e=>t* k+ e,1,fun a b hab=>Nat.add_lt_add_left hab _,htk,
     one_pos,?_,?_⟩
    ·intro e he
     simp only [key,one_smul]
     exact h1 _ (by omega)
    ·simp only [key,one_smul]
     exact hε
   ·push Not at hgood
    have hq:(0:ℝ)<2/ k:=by positivity
    have hqn:‖(2/ k:ℝ)‖=2/ k:=Real.norm_of_nonneg hq.le
    have hq1:(2/ k:ℝ)*(k/2)=1:=by field_simp
    obtain ⟨u',hu'⟩:∃ u':ℕ→ E,∀ t,
     u' t=(2/ k:ℝ)•∑ e∈Finset.range k,u (t* k+ e):=⟨_,fun _=>rfl⟩
    have key:∀ a b:ℕ,a≤ b→∑ t∈Finset.Ico a b,u' t=
      (2/ k:ℝ)•∑ i∈Finset.Ico (a* k) (b* k),u i:=by
     intro a b hab
     rw [← afy_ k _ hab,Finset.smul_sum]
     exact Finset.sum_congr rfl fun t _=>hu' t
    have hle:∀ t< k^ s,‖u' t‖≤1:=by
     intro t ht
     rw [hu',norm_smul,hqn,← hq1]
     exact mul_le_mul_of_nonneg_left (hgood t ht).le hq.le
    have hbig:((k:ℝ)/2)^ s<‖∑ t∈Finset.range (k^ s),u' t‖:=by
     rw [Finset.range_eq_Ico,pow_succ k s] at hu
     rw [Finset.range_eq_Ico,key 0 (k^ s) (Nat.zero_le _),zero_mul,norm_smul,hqn]
     calc ((k:ℝ)/2)^ s=2/ k*((k:ℝ)/2)^(s+1):=by
           rw [pow_succ,mul_comm (((k:ℝ)/2)^ s),← mul_assoc,hq1,one_mul]
      _<_:=mul_lt_mul_of_pos_left hu hq
    obtain ⟨p,r,hp,hpk,hr,hsmall,hlarge⟩:=ih u' hle hbig
    have hblock:∀ e,(r*(2/ k))•∑ i∈Finset.Ico (p e* k) (p (e+1)* k),u i=
      r•∑ t∈Finset.Ico (p e) (p (e+1)),u' t:=by
     intro e
     rw [key _ _ (hp.monotone (Nat.le_succ e)),smul_smul]
    refine ⟨fun e=>p e* k,r*(2/ k),
     fun a b hab=>Nat.mul_lt_mul_of_pos_right (hp hab) hk,?_,mul_pos hr hq,?_,?_⟩
    ·exact (Nat.mul_le_mul_right k hpk).trans (pow_succ k s).ge
    ·intro e he
     simp only [hblock]
     exact hsmall e he
    ·simp only [hblock]
     exact hlarge
theorem aje_ {k:ℕ} (hk:0< k) (s:ℕ) (u:ℕ→ E) (m:ℝ) (hm0:0< m)
  (hm:m<2^ s) (h1:∀ i< k^ s,‖u i‖≤1)
  (hu:(k:ℝ)^ s/ m≤‖∑ i∈Finset.range (k^ s),u i‖):
  ∃ (p:ℕ→ℕ) (r:ℝ),StrictMono p∧p k≤ k^ s∧0< r∧
   (∀ e< k,‖r•∑ i∈Finset.Ico (p e) (p (e+1)),u i‖≤1)∧
   (k:ℝ)/2≤
    ‖∑ e∈Finset.range k,r•∑ i∈Finset.Ico (p e) (p (e+1)),u i‖:=by
 have hk0:(0:ℝ)< k:=Nat.cast_pos.2 hk
 refine ajd_ hk s u h1 (lt_of_lt_of_le ?_ hu)
 rw [div_pow]
 exact div_lt_div_of_pos_left (pow_pos hk0 s) hm0 hm
end JamesAveraging
section LogWeight
noncomputable def phiLog (x:ℝ):ℝ:=1+ Real.logb 2 x
lemma ajf_ {t:ℝ} (ht:0< t):Real.logb 2 t≤ t:=by
 have h2:=Real.log_two_gt_d9
 have h3:=Real.log_two_lt_d9
 have h:=Real.log_le_sub_one_of_pos (half_pos ht)
 rw [Real.log_div ht.ne' two_ne_zero] at h
 rw [Real.logb,div_le_iff₀ (Real.log_pos one_lt_two)]
 nlinarith [mul_pos ht (by linarith:(0:ℝ)< Real.log 2 - 1/2)]
lemma aci_ {x:ℝ} (hx:1≤ x):1≤ phiLog x:=by
 have:=Real.logb_nonneg one_lt_two hx
 unfold phiLog
 linarith
lemma ajg_ {x n L:ℝ} (hx:1≤ x) (hn:0< n) (hL:1≤ L):
  x* phiLog n≤ phiLog L*((n/ L+ x)* phiLog x):=by
 have hx0:0< x:=by linarith
 have hL0:0< L:=by linarith
 have hθ:0< n/ L:=div_pos hn hL0
 have ha:=Real.logb_nonneg one_lt_two hx
 have hl:=Real.logb_nonneg one_lt_two hL
 have hlog:Real.logb 2 n=Real.logb 2 L+ Real.logb 2 x+ Real.logb 2 (n/ L/ x):=by
  rw [Real.logb_div hθ.ne' hx0.ne',Real.logb_div hn.ne' hL0.ne']
  ring
 have ht:x* Real.logb 2 (n/ L/ x)≤ n/ L:=by
  calc x* Real.logb 2 (n/ L/ x)≤ x*(n/ L/ x):=
        mul_le_mul_of_nonneg_left (ajf_ (div_pos hθ hx0)) hx0.le
   _=n/ L:=mul_div_cancel₀ _ hx0.ne'
 unfold phiLog
 rw [hlog]
 have e1:=mul_nonneg hl hθ.le
 have e2:=mul_nonneg (mul_nonneg hl hθ.le) ha
 have e3:=mul_nonneg hθ.le ha
 have e4:=mul_nonneg (mul_nonneg hl hx0.le) ha
 nlinarith
theorem ajh_ {ι κ:Type*} (D:Finset κ) (w:κ→ι→ℝ) (v:ι→ℝ)
  (C:ℝ) (hw:∀ d∈D,∀ B:Finset ι,phiLog B.card*∑ r∈B,|w d r|≤ C* B.card)
  (hv:∀ r,∃ d∈D,|v r|≤|w d r|) (B:Finset ι):
  phiLog B.card*∑ r∈B,|v r|≤2* phiLog D.card* C* B.card:=by
 classical
 rcases B.eq_empty_or_nonempty with rfl | hB
 ·simp
 choose g hgD hg using hv
 have hn:(1:ℝ)≤ B.card:=by exact_mod_cast hB.card_pos
 obtain ⟨r0,-⟩:=hB
 have hC:0≤ C:=by
  have h:=hw _ (hgD r0) {r0}
  have h':=abs_nonneg (w (g r0) r0)
  simp only [phiLog,Finset.card_singleton,Nat.cast_one,Real.logb_one,add_zero,one_mul,
   Finset.sum_singleton,mul_one] at h
  linarith
 have hL:(1:ℝ)≤ D.card:=by exact_mod_cast Finset.card_pos.2 ⟨_,hgD r0⟩
 have hφL:=aci_ hL
 have hφn:=aci_ hn
 have hsum:∑ r∈B,|v r|≤∑ d∈D,∑ r∈B with g r=d,|w d r|:=by
  rw [← Finset.sum_fiberwise_of_maps_to (fun r _=>hgD r) (fun r=>|v r|)]
  refine Finset.sum_le_sum fun d _=>Finset.sum_le_sum fun r hr=>?_
  rw [← (Finset.mem_filter.1 hr).2]
  exact hg r
 have hcard:∑ d∈D,(((B.filter fun r=>g r=d).card:ℕ):ℝ)=B.card:=by
  rw [Finset.card_eq_sum_card_fiberwise (f:=g) (s:=B) (t:=D) (fun r _=>hgD r)]
  push_cast
  rfl
 have hterm:∀ d∈D,phiLog B.card*∑ r∈B with g r=d,|w d r|≤
   phiLog D.card* C*(B.card/ D.card+(B.filter fun r=>g r=d).card):=by
  intro d hd
  have h:=hw d hd (B.filter fun r=>g r=d)
  have hS:0≤∑ r∈B with g r=d,|w d r|:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  rcases (B.filter fun r=>g r=d).eq_empty_or_nonempty with h0 | h0
  ·rw [h0,Finset.sum_empty,mul_zero]
   positivity
  ·have hx:(1:ℝ)≤(B.filter fun r=>g r=d).card:=by exact_mod_cast h0.card_pos
   generalize ((B.filter fun r=>g r=d).card:ℝ)=x at h hx ⊢
   generalize ∑ r∈B with g r=d,|w d r|=S at h hS ⊢
   have hkey:=ajg_ hx (by linarith:(0:ℝ)< B.card) hL
   have hx0:0< x:=by linarith
   have hθ:(0:ℝ)≤ B.card/ D.card+ x:=by positivity
   refine le_of_mul_le_mul_left ?_ hx0
   calc x*(phiLog B.card* S)=x* phiLog B.card* S:=by ring
    _≤ phiLog D.card*((B.card/ D.card+ x)* phiLog x)* S:=
         mul_le_mul_of_nonneg_right hkey hS
    _=phiLog D.card*(B.card/ D.card+ x)*(phiLog x* S):=by ring
    _≤ phiLog D.card*(B.card/ D.card+ x)*(C* x):=
         mul_le_mul_of_nonneg_left h (mul_nonneg (by linarith) hθ)
    _=x*(phiLog D.card* C*(B.card/ D.card+ x)):=by ring
 calc phiLog B.card*∑ r∈B,|v r|
   ≤ phiLog B.card*∑ d∈D,∑ r∈B with g r=d,|w d r|:=
       mul_le_mul_of_nonneg_left hsum (by linarith)
  _=∑ d∈D,phiLog B.card*∑ r∈B with g r=d,|w d r|:=Finset.mul_sum _ _ _
  _≤∑ d∈D,phiLog D.card* C*(B.card/ D.card+(B.filter fun r=>g r=d).card):=
       Finset.sum_le_sum hterm
  _=2* phiLog D.card* C* B.card:=by
       rw [← Finset.mul_sum,Finset.sum_add_distrib,hcard,Finset.sum_const,nsmul_eq_mul,
        mul_div_cancel₀ _ (by linarith:(D.card:ℝ)≠0)]
       ring
end LogWeight
section AveragesFromLegalSums
def LegalSums (W:Set (ℕ →₀ ℝ)) (m L:ℕ→ℕ):Prop:=
 ∀ (p:ℕ→ℕ) (g:ℕ→ℕ →₀ ℝ),StrictMono p→
  (∀ r,(g r).support⊆ Finset.Ico (p r) (p (r+1)))→(∀ r,g r∈W)→
  ∀ j,∃ r:ℕ→ℕ,StrictMono r∧∀ N≤ L j,
   ((m j:ℝ)⁻¹)•∑ d∈Finset.range N,(-1:ℝ)^ d• g (r d)∈W
lemma af0_ {m L:ℕ→ℕ} (hm:∀ j,0< m j)
  (hpar:∀ k ≥ 2,∃ j s,k^ s≤ L j∧m j<2^ s) {θ C:ℝ} (hθ:1<θ) (hC:0≤ C)
  {k:ℕ} (hk:2≤ k):∃ j s,k^ s≤ L j∧C* m j<θ^ s:=by
 obtain ⟨T,hT⟩:=pow_unbounded_of_one_lt (2*(C+1)) hθ
 have hT0:T≠0:=by
  rintro rfl
  rw [pow_zero] at hT
  linarith
 obtain ⟨j,s,hj,hs⟩:=hpar (k^ T) (hk.trans (Nat.le_self_pow hT0 k))
 have hs0:s≠0:=by
  rintro rfl
  have:=hm j
  rw [pow_zero] at hs
  omega
 refine ⟨j,T* s,by rwa [pow_mul],?_⟩
 have hs':(m j:ℝ)<2^ s:=by exact_mod_cast hs
 have h1:C+1≤(C+1)^ s:=le_self_pow₀ (by linarith) hs0
 have h2:(2*(C+1))^ s≤(θ^ T)^ s:=pow_le_pow_left₀ (by linarith) hT.le s
 have h0:(0:ℝ)≤ m j:=Nat.cast_nonneg _
 have hpos:(0:ℝ)<2^ s:=by positivity
 rw [pow_mul]
 refine lt_of_lt_of_le ?_ h2
 rw [mul_pow]
 nlinarith
lemma af1_ (x:ℕ→ℕ →₀ ℝ) {ρ p:ℕ→ℕ} (hρ:StrictMono ρ) (b:ℕ→ℝ):
  ∃ a:ℕ→ℝ,∀ e,blockSum x (fun e=>ρ (p e)) a e=
   ∑ i∈Finset.Ico (p e) (p (e+1)),b i• x (ρ i):=by
 refine ⟨Function.extend ρ b 0,fun e=>?_⟩
 have h:∑ i∈Finset.Ico (p e) (p (e+1)),b i• x (ρ i)=
   ∑ i∈(Finset.Ico (p e) (p (e+1))).image ρ,Function.extend ρ b 0 i• x i:=by
  rw [Finset.sum_image fun a _ b _ h=>hρ.injective h]
  exact Finset.sum_congr rfl fun i _=>by rw [hρ.injective.extend_apply]
 rw [h]
 symm
 refine Finset.sum_subset ?_ ?_
 ·intro i hi
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.1 hi
  rw [Finset.mem_Ico] at ht ⊢
  exact ⟨hρ.monotone ht.1,hρ ht.2⟩
 ·intro i hi hni
  have h0:Function.extend ρ b 0 i=0:=by
   rw [Function.extend_apply']
   ·rfl
   ·rintro ⟨t,rfl⟩
    rw [Finset.mem_Ico] at hi
    exact hni (Finset.mem_image_of_mem _
     (Finset.mem_Ico.2 ⟨hρ.le_iff_le.1 hi.1,hρ.lt_iff_lt.1 hi.2⟩))
  rw [h0,zero_smul]
lemma adf_ {p:ℕ→ℕ} (hp:StrictMono p) {f x:ℕ →₀ ℝ} {i j:ℕ}
  (hij:i≠ j) (hf:f.support⊆ Finset.Ico (p i) (p (i+1)))
  (hx:x.support⊆ Finset.Ico (p j) (p (j+1))):pair f x=0:=by
 rw [aar_ x hf]
 refine Finset.sum_eq_zero fun n hn=>?_
 have h0:x n=0:=by
  by_contra h
  have h2:=hx (Finsupp.mem_support_iff.2 h)
  rw [Finset.mem_Ico] at hn h2
  rcases lt_or_gt_of_ne hij with h3 | h3
  ·have:=hp.monotone (Nat.succ_le_of_lt h3)
   simp only [Nat.succ_eq_add_one] at this
   omega
  ·have:=hp.monotone (Nat.succ_le_of_lt h3)
   simp only [Nat.succ_eq_add_one] at this
   omega
 rw [h0,mul_zero]
lemma aee_ (S:Finset ℕ) (G X:ℕ→ℕ →₀ ℝ)
  (h:∀ i j,i≠ j→ pair (G i) (X j)=0):
  pair (∑ d∈S,(-1:ℝ)^ d• G d) (∑ d∈S,(-1:ℝ)^ d• X d)=
   ∑ d∈S,pair (G d) (X d):=by
 rw [aai_]
 refine Finset.sum_congr rfl fun d hd=>?_
 rw [aaf_,aab_,aai_,Finset.sum_eq_single d]
 ·rw [aaf_,aab_,← mul_assoc,← mul_pow]
  norm_num
 ·intro i _ hi
  rw [aaf_,aab_,h i d hi,mul_zero]
 ·exact fun h'=>absurd hd h'
variable {W:Set (ℕ →₀ ℝ)}
theorem aji_ (hW:IsNorming W) {m L:ℕ→ℕ} (hm:∀ j,0< m j)
  (hpar:∀ k ≥ 2,∃ j s,k^ s≤ L j∧m j<2^ s) (hleg:LegalSums W m L)
  {p:ℕ→ℕ} {x g:ℕ→ℕ →₀ ℝ} (hp:StrictMono p)
  (hx:∀ r,(x r).support⊆ Finset.Ico (p r) (p (r+1)))
  (hg:∀ r,(g r).support⊆ Finset.Ico (p r) (p (r+1))) (hgW:∀ r,g r∈W)
  (hx1:∀ r,‖vec hW (x r)‖≤1) (hgx:∀ r,1/2≤ pair (g r) (x r))
  {k:ℕ} (hk:2≤ k) (N:ℕ):
  ∃ (q:ℕ→ℕ) (a:ℕ→ℝ),StrictMono q∧N≤ q 0∧
   (∀ e< k,‖vec hW (blockSum x q a e)‖≤1)∧
   (k:ℝ)/2≤‖vec hW (∑ e∈Finset.range k,blockSum x q a e)‖:=by
 obtain ⟨j,s,hj,hs⟩:=af0_ hm hpar one_lt_two zero_le_two hk
 obtain ⟨r,hr,hrW⟩:=hleg (fun i=>p (i+ N)) (fun i=>g (i+ N))
  (fun a b hab=>hp (Nat.add_lt_add_right hab N))
  (fun i=>by simpa only [add_right_comm] using hg (i+ N)) (fun i=>hgW _) j
 obtain ⟨ρ,hρ⟩:∃ ρ:ℕ→ℕ,∀ d,ρ d=r d+ N:=⟨_,fun _=>rfl⟩
 have hρm:StrictMono ρ:=fun a b hab=>by
  rw [hρ,hρ]
  exact Nat.add_lt_add_right (hr hab) N
 have hF:=hrW (k^ s) hj
 simp only [← hρ] at hF
 have hmj:(0:ℝ)< m j:=Nat.cast_pos.2 (hm j)
 have hpair:=aee_ (Finset.range (k^ s)) (fun d=>g (ρ d)) (fun d=>x (ρ d))
  fun i j hij=>adf_ hp (hρm.injective.ne hij) (hg _) (hx _)
 have hlow:(k:ℝ)^ s/2≤∑ d∈Finset.range (k^ s),pair (g (ρ d)) (x (ρ d)):=by
  have:=Finset.card_nsmul_le_sum (Finset.range (k^ s))
   (fun d=>pair (g (ρ d)) (x (ρ d))) (1/2) fun d _=>hgx (ρ d)
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_pow] at this
  linarith
 obtain ⟨u,hu⟩:∃ u:ℕ→ normedBy hW,∀ d,u d=vec hW ((-1:ℝ)^ d• x (ρ d)):=
  ⟨_,fun _=>rfl⟩
 have hu1:∀ i< k^ s,‖u i‖≤1:=by
  intro i _
  rw [hu,map_smul,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact hx1 _
 have hbig:(k:ℝ)^ s/(2* m j)≤‖∑ i∈Finset.range (k^ s),u i‖:=by
  simp only [hu]
  rw [← map_sum]
  refine le_trans ?_ ((le_abs_self _).trans (abw_ hW _ hF))
  rw [aab_,aaf_,aab_,hpair,← div_div,div_eq_inv_mul _ (m j:ℝ)]
  exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.2 hmj.le)
 obtain ⟨t,c,ht,-,-,hsmall,hlarge⟩:=aje_ (by omega) s u (2* m j)
  (by positivity) hs hu1 hbig
 obtain ⟨a,ha⟩:=af1_ x (p:=t) hρm fun i=>c*(-1:ℝ)^ i
 have hblock:∀ e,c•∑ i∈Finset.Ico (t e) (t (e+1)),u i=
   vec hW (blockSum x (fun e=>ρ (t e)) a e):=by
  intro e
  simp only [ha,hu]
  rw [← map_sum,← map_smul,Finset.smul_sum]
  simp only [mul_smul]
 refine ⟨fun e=>ρ (t e),a,hρm.comp ht,?_,?_,?_⟩
 ·simp only [hρ]
  exact Nat.le_add_left _ _
 ·intro e he
  rw [← hblock]
  exact hsmall e he
 ·rw [map_sum]
  simp only [← hblock]
  exact hlarge
theorem ajj_ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k:ℕ}
  (hk:0< k) {θ:ℝ} (hθ:0<θ) (s:ℕ):
  ∀ u:ℕ→ E,(∀ i< k^ s,1≤‖u i‖)→‖∑ i∈Finset.range (k^ s),u i‖<θ^ s→
   ∃ (p:ℕ→ℕ) (r:ℝ),StrictMono p∧p k≤ k^ s∧0< r∧
    (∀ e< k,1≤‖r•∑ i∈Finset.Ico (p e) (p (e+1)),u i‖)∧
    ‖∑ e∈Finset.range k,r•∑ i∈Finset.Ico (p e) (p (e+1)),u i‖<θ:=by
 induction s with
 | zero=>
   intro u h1 hu
   exfalso
   have h':=h1 0 (by simp)
   simp only [pow_zero,Finset.sum_range_one] at hu
   linarith
 | succ s ih=>
   intro u h1 hu
   by_cases hgood:∃ t< k^ s,‖∑ e∈Finset.range k,u (t* k+ e)‖<θ
   ·obtain ⟨t,ht,hε⟩:=hgood
    have htk:=afz_ ht
    have key:∀ e,∑ i∈Finset.Ico (t* k+ e) (t* k+(e+1)),u i=
      u (t* k+ e):=by
     intro e
     rw [← add_assoc,Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,
      zero_add]
    refine ⟨fun e=>t* k+ e,1,fun a b hab=>Nat.add_lt_add_left hab _,htk,
     one_pos,?_,?_⟩
    ·intro e he
     simp only [key,one_smul]
     exact h1 _ (by omega)
    ·simp only [key,one_smul]
     exact hε
   ·push Not at hgood
    have hq:(0:ℝ)<θ⁻¹:=inv_pos.2 hθ
    have hqn:‖θ⁻¹‖=θ⁻¹:=Real.norm_of_nonneg hq.le
    have hq1:θ⁻¹*θ=1:=inv_mul_cancel₀ hθ.ne'
    obtain ⟨u',hu'⟩:∃ u':ℕ→ E,∀ t,
     u' t=θ⁻¹•∑ e∈Finset.range k,u (t* k+ e):=⟨_,fun _=>rfl⟩
    have key:∀ a b:ℕ,a≤ b→∑ t∈Finset.Ico a b,u' t=
      θ⁻¹•∑ i∈Finset.Ico (a* k) (b* k),u i:=by
     intro a b hab
     rw [← afy_ k _ hab,Finset.smul_sum]
     exact Finset.sum_congr rfl fun t _=>hu' t
    have hle:∀ t< k^ s,1≤‖u' t‖:=by
     intro t ht
     rw [hu',norm_smul,hqn,← hq1]
     exact mul_le_mul_of_nonneg_left (hgood t ht) hq.le
    have hsmall:‖∑ t∈Finset.range (k^ s),u' t‖<θ^ s:=by
     rw [Finset.range_eq_Ico,pow_succ k s] at hu
     rw [Finset.range_eq_Ico,key 0 (k^ s) (Nat.zero_le _),zero_mul,norm_smul,hqn]
     calc _<θ⁻¹*θ^(s+1):=mul_lt_mul_of_pos_left hu hq
      _=θ^ s:=by rw [pow_succ,mul_comm (θ^ s),← mul_assoc,hq1,one_mul]
    obtain ⟨p,r,hp,hpk,hr,hlow,hup⟩:=ih u' hle hsmall
    have hblock:∀ e,(r*θ⁻¹)•∑ i∈Finset.Ico (p e* k) (p (e+1)* k),u i=
      r•∑ t∈Finset.Ico (p e) (p (e+1)),u' t:=by
     intro e
     rw [key _ _ (hp.monotone (Nat.le_succ e)),smul_smul]
    refine ⟨fun e=>p e* k,r*θ⁻¹,
     fun a b hab=>Nat.mul_lt_mul_of_pos_right (hp hab) hk,?_,mul_pos hr hq,?_,?_⟩
    ·exact (Nat.mul_le_mul_right k hpk).trans (pow_succ k s).ge
    ·intro e he
     simp only [hblock]
     exact hlow e he
    ·simp only [hblock]
     exact hup
lemma ajk_ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c:ℝ)
  (f:StrongDual ℝ E):‖c• f‖=|c| *‖f‖:=by
 rw [norm_smul,Real.norm_eq_abs]
lemma acj_ (hW:IsNorming W) (c:ℝ) (a:ℕ →₀ ℝ):
  ‖dvec hW (c• a)‖=|c| *‖dvec hW a‖:=by
 rw [map_smul]
 exact ajk_ c (dvec hW a)
theorem ajl_ (hW:IsNorming W) {m L:ℕ→ℕ} (hm:∀ j,0< m j)
  (hpar:∀ k ≥ 2,∃ j s,k^ s≤ L j∧m j<2^ s) (hleg:LegalSums W m L)
  {p:ℕ→ℕ} {g:ℕ→ℕ →₀ ℝ} (hp:StrictMono p)
  (hg:∀ r,(g r).support⊆ Finset.Ico (p r) (p (r+1))) (hgW:∀ r,g r∈W)
  {c:ℝ} (hc:0< c) (hg1:∀ r,c≤‖dvec hW (g r)‖) {θ:ℝ} (hθ:1<θ)
  {k:ℕ} (hk:2≤ k) (N:ℕ):
  ∃ (q:ℕ→ℕ) (a:ℕ→ℝ),StrictMono q∧N≤ q 0∧
   (∀ e< k,1≤‖dvec hW (blockSum g q a e)‖)∧
   ‖dvec hW (∑ e∈Finset.range k,blockSum g q a e)‖<θ:=by
 have hc':(0:ℝ)< c⁻¹:=inv_pos.2 hc
 obtain ⟨j,s,hj,hs⟩:=af0_ hm hpar hθ hc'.le hk
 obtain ⟨r,hr,hrW⟩:=hleg (fun i=>p (i+ N)) (fun i=>g (i+ N))
  (fun a b hab=>hp (Nat.add_lt_add_right hab N))
  (fun i=>by simpa only [add_right_comm] using hg (i+ N)) (fun i=>hgW _) j
 obtain ⟨ρ,hρ⟩:∃ ρ:ℕ→ℕ,∀ d,ρ d=r d+ N:=⟨_,fun _=>rfl⟩
 have hρm:StrictMono ρ:=fun a b hab=>by
  rw [hρ,hρ]
  exact Nat.add_lt_add_right (hr hab) N
 have hF:=hrW (k^ s) hj
 simp only [← hρ] at hF
 have hmj:(0:ℝ)< m j:=Nat.cast_pos.2 (hm j)
 have hF1:‖dvec hW (((m j:ℝ)⁻¹)•
   ∑ d∈Finset.range (k^ s),(-1:ℝ)^ d• g (ρ d))‖≤1:=
  (aby_ hW _ zero_le_one).2 fun x hx=>hx _ hF
 rw [acj_,abs_of_pos (inv_pos.2 hmj),inv_mul_le_iff₀ hmj,mul_one] at hF1
 obtain ⟨u,hu⟩:∃ u:ℕ→ StrongDual ℝ (normedBy hW),
  ∀ d,u d=dvec hW ((c⁻¹*(-1:ℝ)^ d)• g (ρ d)):=⟨_,fun _=>rfl⟩
 have hu1:∀ i< k^ s,1≤‖u i‖:=by
  intro i _
  rw [hu,acj_,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
   abs_of_pos hc',← inv_mul_cancel₀ hc.ne']
  exact mul_le_mul_of_nonneg_left (hg1 _) hc'.le
 have hbig:‖∑ i∈Finset.range (k^ s),u i‖<θ^ s:=by
  refine lt_of_le_of_lt ?_ hs
  simp only [hu,mul_smul]
  rw [← map_sum,← Finset.smul_sum,acj_,abs_of_pos hc']
  exact mul_le_mul_of_nonneg_left hF1 hc'.le
 obtain ⟨t,b,ht,-,-,hlow,hup⟩:=ajj_ (by omega) (zero_lt_one.trans hθ) s u
  hu1 hbig
 obtain ⟨a,ha⟩:=af1_ g (p:=t) hρm fun i=>b*(c⁻¹*(-1:ℝ)^ i)
 have hblock:∀ e,b•∑ i∈Finset.Ico (t e) (t (e+1)),u i=
   dvec hW (blockSum g (fun e=>ρ (t e)) a e):=by
  intro e
  simp only [ha,hu]
  rw [← map_sum,← map_smul,Finset.smul_sum]
  simp only [mul_smul]
 refine ⟨fun e=>ρ (t e),a,hρm.comp ht,?_,?_,?_⟩
 ·simp only [hρ]
  exact Nat.le_add_left _ _
 ·intro e he
  rw [← hblock]
  exact hlow e he
 ·rw [map_sum]
  simp only [← hblock]
  exact hup
lemma af2_ {p:ℕ→ℕ} {x:ℕ→ℕ →₀ ℝ} (hp:StrictMono p)
  (hx:∀ r,(x r).support⊆ Finset.Ico (p r) (p (r+1))) (q:ℕ→ℕ) (a:ℕ→ℝ) (e:ℕ):
  (blockSum x q a e).support⊆ Finset.Ico (p (q e)) (p (q (e+1))):=by
 intro n hn
 by_contra hni
 refine Finsupp.mem_support_iff.1 hn ?_
 rw [blockSum,Finsupp.finsetSum_apply]
 refine Finset.sum_eq_zero fun i hi=>?_
 rw [Finsupp.smul_apply]
 have h0:x i n=0:=by
  by_contra h
  have h2:=hx i (Finsupp.mem_support_iff.2 h)
  rw [Finset.mem_Ico] at hi h2
  exact hni (Finset.mem_Ico.2 ⟨(hp.monotone hi.1).trans h2.1,
   h2.2.trans_le (hp.monotone (Nat.succ_le_of_lt hi.2))⟩)
 rw [h0,smul_zero]
theorem ajm_ (hW:IsNorming W) {m L:ℕ→ℕ} (hm:∀ j,0< m j)
  (hpar:∀ k ≥ 2,∃ j s,k^ s≤ L j∧m j<2^ s) (hleg:LegalSums W m L)
  {p:ℕ→ℕ} {g:ℕ→ℕ →₀ ℝ} (hp:StrictMono p)
  (hg:∀ r,(g r).support⊆ Finset.Ico (p r) (p (r+1))) (hgW:∀ r,g r∈W)
  {c:ℝ} (hc:0< c) (hg1:∀ r,c≤‖dvec hW (g r)‖) {k:ℕ} (hk:2≤ k) (N:ℕ):
  ∃ (q:ℕ→ℕ) (a:ℕ→ℝ) (y:ℕ→ℕ →₀ ℝ),StrictMono q∧N≤ q 0∧
   (∀ e< k,1/2≤‖dvec hW (blockSum g q a e)‖)∧
   ‖dvec hW (∑ e∈Finset.range k,blockSum g q a e)‖<1∧
   (∀ e,(y e).support⊆ Finset.Ico (p (q e)) (p (q (e+1))))∧(∀ e,InBall W (y e))∧
   1/3≤ pair (∑ e∈Finset.range k,blockSum g q a e)
    ((k:ℝ)⁻¹•∑ e∈Finset.range k,y e):=by
 obtain ⟨q,a,hq,hN,hlow,hup⟩:=ajl_ hW hm hpar hleg hp hg hgW hc hg1
  (θ:=4/3) (by norm_num) hk N
 obtain ⟨a',ha'⟩:∃ a':ℕ→ℝ,∀ i,a' i=3/4* a i:=⟨_,fun _=>rfl⟩
 have hs:∀ e,blockSum g q a' e=(3/4:ℝ)• blockSum g q a e:=by
  intro e
  simp only [blockSum,ha',mul_smul,Finset.smul_sum]
 have h34:|(3/4:ℝ)|=3/4:=abs_of_pos (by norm_num)
 have hlow':∀ e< k,3/4≤‖dvec hW (blockSum g q a' e)‖:=by
  intro e he
  rw [hs,acj_,h34]
  linarith [hlow e he]
 have hsupp:=af2_ hp hg q a'
 have hy:∀ e,∃ y:ℕ →₀ ℝ,y.support⊆ Finset.Ico (p (q e)) (p (q (e+1)))∧
   InBall W y∧(e< k→1/3≤ pair (blockSum g q a' e) y):=by
  intro e
  by_cases he:e< k
  ·obtain ⟨y,h1,h2,h3⟩:=afv_ hW (hp.monotone (hq.monotone (Nat.le_succ e)))
    (hsupp e) (c:=2/3) (by norm_num) (lt_of_lt_of_le (by norm_num) (hlow' e he))
   exact ⟨y,h1,h2,fun _=>le_trans (by norm_num) h3⟩
  ·refine ⟨0,by simp,fun f _=>?_,fun h=>absurd h he⟩
   rw [aap_,abs_zero]
   exact zero_le_one
 choose y hy1 hy2 hy3 using hy
 refine ⟨q,a',y,hq,hN,fun e he=>le_trans (by norm_num) (hlow' e he),?_,hy1,hy2,?_⟩
 ·simp only [hs]
  rw [← Finset.smul_sum,acj_,h34]
  linarith
 ·have hk0:(0:ℝ)< k:=Nat.cast_pos.2 (by omega)
  have hdiag:pair (∑ e∈Finset.range k,blockSum g q a' e) (∑ e∈Finset.range k,y e)=
    ∑ e∈Finset.range k,pair (blockSum g q a' e) (y e):=by
   rw [aai_]
   refine Finset.sum_congr rfl fun d hd=>?_
   rw [aab_,aai_,Finset.sum_eq_single d]
   ·exact aab_ _ _
   ·intro i _ hi
    rw [aab_]
    exact adf_ (hp.comp hq) hi (hsupp i) (hy1 d)
   ·exact fun h'=>absurd hd h'
  have hsum:=Finset.card_nsmul_le_sum (Finset.range k)
   (fun e=>pair (blockSum g q a' e) (y e)) (1/3)
   fun e he=>hy3 e (Finset.mem_range.1 he)
  rw [Finset.card_range,nsmul_eq_mul] at hsum
  rw [aaf_,hdiag,le_inv_mul_iff₀ hk0]
  exact hsum
end AveragesFromLegalSums
section Coding
variable {α:Type*} [Countable α]
noncomputable def codeAux (c:List α→ℕ) (B:List α→ℕ→ℕ) (r:ℕ) (k:List α):ℕ:=
 2* Nat.pair (c k) (∑ i:Fin k.length,B k (codeAux c B r (k.take i)))+ r
termination_by k.length
decreasing_by
 rw [List.length_take]
 exact lt_of_le_of_lt (min_le_left _ _) i.2
theorem af3_ (B:List α→ℕ→ℕ) (r:ℕ) (hr:r<2):
  ∃ s:List α→ℕ,Function.Injective s∧(∀ h,s h % 2=r)∧
   ∀ h k,h <+: k→ h≠ k→ B k (s h)≤ s k:=by
 obtain ⟨c,hc⟩:=exists_injective_nat (List α)
 refine ⟨codeAux c B r,fun h k hk=>?_,fun h=>?_,fun h k hpre hne=>?_⟩
 ·rw [codeAux,codeAux] at hk
  have h1:Nat.pair (c h) (∑ i:Fin h.length,B h (codeAux c B r (h.take i)))=
   Nat.pair (c k) (∑ i:Fin k.length,B k (codeAux c B r (k.take i))):=by omega
  exact hc (Nat.pair_eq_pair.1 h1).1
 ·rw [codeAux]
  omega
 ·have hlen:h.length< k.length:=by
   refine lt_of_le_of_ne hpre.length_le fun he=>hne (hpre.eq_of_length he)
  have htake:k.take h.length=h:=(List.prefix_iff_eq_take.1 hpre).symm
  have h1:B k (codeAux c B r (k.take ((⟨h.length,hlen⟩:Fin k.length):ℕ)))≤
    ∑ i:Fin k.length,B k (codeAux c B r (k.take i)):=
   Finset.single_le_sum (f:=fun i:Fin k.length=>B k (codeAux c B r (k.take i)))
    (fun _ _=>Nat.zero_le _) (Finset.mem_univ _)
  simp only [htake] at h1
  have h2:=Nat.right_le_pair (c k) (∑ i:Fin k.length,B k (codeAux c B r (k.take i)))
  conv_rhs=>rw [codeAux]
  omega
theorem ajn_ {β:Type*} [Countable β] (m:ℕ→ℕ) (hm:StrictMono m)
  (e:List α→ℕ) (e':List β→ℕ):
  ∃ (s:List α→ℕ) (s':List β→ℕ),Function.Injective s∧Function.Injective s'∧
   (∀ h k,s h≠ s' k)∧
   (∀ h k,h <+: k→ h≠ k→ s h< s k∧2^10* e k* m (s h)≤ m (s k))∧
   (∀ h k,h <+: k→ h≠ k→ s' h< s' k∧2^10* e' k* m (s' h)≤ m (s' k)):=by
 obtain ⟨s,hs,hs2,hsB⟩:=
  af3_ (fun k n=>n+1+2^10* e k* m n) 0 (by norm_num)
 obtain ⟨s',hs',hs2',hsB'⟩:=
  af3_ (fun k n=>n+1+2^10* e' k* m n) 1 (by norm_num)
 refine ⟨s,s',hs,hs',fun h k he=>?_,fun h k hp hne=>?_,fun h k hp hne=>?_⟩
 ·have h1:=hs2 h
  have h2:=hs2' k
  omega
 ·have h1:=hsB h k hp hne
  have h2:=hm.le_apply (x:=s k)
  constructor <;> omega
 ·have h1:=hsB' h k hp hne
  have h2:=hm.le_apply (x:=s' k)
  constructor <;> omega
end Coding
section Construction
abbrev Entry:=ℕ × (ℕ →₀ ℚ)
abbrev Hist:=List Entry
abbrev Arr:=ℕ →₀ ℝ
abbrev Mass:=Set Hist→ℝ
def endAt (t:Hist):ℕ→ℕ
 | 0=>0
 | k+1=>(t.getD k (0,0)).1
noncomputable def toR (z:ℕ →₀ ℚ):Arr:=z.mapRange (fun x:ℚ=>(x:ℝ)) Rat.cast_zero
noncomputable def vecAt (t:Hist) (k:ℕ):Arr:=toR (t.getD k (0,0)).2
noncomputable def cr (x y:ℕ) (f:Arr):Arr:=f.filter fun i=>x≤ i∧i< y
structure Par where
 m:ℕ→ℕ
 L:ℕ→ℕ
 a:ℕ→ℝ
 sV:Hist→ℕ
 sF:Hist→ℕ
 m_pow:∀ i,∃ e:ℕ,m i=2^ e
 m_zero:2^20≤ m 0
 m_succ:∀ i,m i^4≤ m (i+1)
 L_mono:StrictMono L
 m_le_L:∀ i,m i≤ L i
 a_pos:∀ i,0< a i
 a_le:∀ i,a i≤2/3
 L_a_small:∀ j i,j< i→(L j:ℝ)^ a i≤(m j:ℝ)^(1/2:ℝ)
 L_a_big:∀ i,(m i:ℝ)^2≤(L i:ℝ)^ a i
 sum_L:∀ s:Finset ℕ,256*∑ i∈s,phiLog (L i)/ m i≤1/4
 sum_m:∀ s:Finset ℕ,∑ i∈s,((m i:ℝ)^(1/2:ℝ))⁻¹≤1/16
 hpar:∀ k ≥ 2,∃ j s,k^ s≤ L j∧m j<2^ s
 sV_inj:Function.Injective sV
 sF_inj:Function.Injective sF
 disj:∀ h k,sV h≠ sF k
 sV_growth:∀ h k:Hist,h <+: k→ h≠ k→
  2^10*(2^ k.length*(endAt k k.length+1))* m (sV h)≤ m (sV k)
 sF_growth:∀ h k:Hist,h <+: k→ h≠ k→
  2^10*(2^ k.length*(endAt k k.length+1))* m (sF h)≤ m (sF k)
def Ends (t:Hist):Prop:=
 ∀ k< t.length,endAt t k< endAt t (k+1)∧
  ∀ i∈(vecAt t k).support,endAt t k≤ i∧i< endAt t (k+1)
def FNode (P:Par) (t:Hist):Prop:=
 Ends t∧∀ k< t.length,∀ i,|vecAt t k i|≤1∧
  ∃ z:ℤ,vecAt t k i*(4^ endAt t (k+1)* P.m (P.sF (t.take k)))=z
noncomputable def seg (t:Hist) (x y:ℕ):Arr:=∑ k∈Finset.Ico x y,vecAt t k
def segS (t:Hist) (x y:ℕ):Set Hist:={h | ∃ k,x≤ k∧k< y∧h=t.take k}
noncomputable def epsV (P:Par) (h:Hist):ℝ:=1/ P.m (P.sV h)
structure MassOK (ν:Mass):Prop where
 nonneg:∀ S,0≤ν S
 mono:∀ S S',S⊆ S'→ν S≤ν S'
 fin:∃ F:Finset Hist,∀ S,ν S=ν (S ∩ F)
 flat:∀ (B:Finset Hist) (S:Hist→ Set Hist),
  (∀ r∈B,∀ r'∈B,r≠ r'→ Disjoint (S r) (S r'))→
  phiLog B.card*∑ r∈B,ν (S r)≤2* B.card
noncomputable def supM:ℕ→(ℕ→ Mass)→ Mass
 | 0,_=>fun _=>0
 | N+1,νs=>fun S=>max (supM N νs S) (νs N S)
open Classical in
noncomputable def avgMass (P:Par) (j N:ℕ) (νs:ℕ→ Mass):Mass:=fun S=>
 (if ∃ h∈S,P.sV h=j then 1 else 0)+64/ P.m j* supM N νs S
def Legal (P:Par) (T:Set Hist) (f:Arr) (ν:Mass):Prop:=
 ∀ t∈T,∀ x y,x< y→ y≤ t.length→∀ u v,
  |pair f (cr u v (seg t x y))|≤1000*(ν (segS t x y)+ epsV P (t.take x))
noncomputable def pc (h:Hist) (φ:Arr) (c:ℕ):Arr:=if c< h.length then vecAt h c else φ
noncomputable def pathVal (h:Hist) (φ:Arr):Arr:=
 ∑ c∈Finset.range (h.length+1),(-1:ℝ)^ c• pc h φ c
structure PD where
 N:ℕ
 m0:ℕ
 a:ℕ→ℝ
 lo:ℕ→ℕ
 hi:ℕ→ℕ
 r:ℕ→ℕ
 h:ℕ→ Hist
 φ:ℕ→ Arr
 μ:ℕ→ℕ→ Mass
noncomputable def PD.val (D:PD):Arr:=
 ∑ b∈Finset.range D.N,D.a b• cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b))
noncomputable def PD.mass (D:PD):Mass:=fun S=>
 ∑ b∈Finset.range D.N,∑ c∈Finset.Icc (D.r b) (D.h b).length,|D.a b| * D.μ b c S
structure PD.Syn (P:Par) (D:PD):Prop where
 N_le:D.N≤ D.m0+1
 a_le:∀ b< D.N,|D.a b|≤1
 lo_ge:∀ b< D.N,D.m0≤ D.lo b
 node:∀ b< D.N,FNode P (D.h b)
 r_le:∀ b< D.N,D.r b≤(D.h b).length
 r_end:∀ b< D.N,endAt (D.h b) (D.r b)≤ D.m0
 inc:∀ b< D.N,∀ b'< D.N,b≠ b'→¬ (D.h b).take (D.r b) <+: (D.h b').take (D.r b')
 last:∀ b< D.N,∀ i∈(D.φ b).support,endAt (D.h b) (D.h b).length≤ i
inductive Step (P:Par) (n:ℕ) (T:Set Hist) (R:Option ℕ→ Arr→ Mass→ Prop):
  Option ℕ→ Arr→ Mass→ Prop
 | prev {w:Option ℕ} {f:Arr} {ν:Mass}:R w f ν→ Step P n T R w f ν
 | unit (i:ℕ) (e:ℝ) (ν:Mass):i< n→|e|≤1→ MassOK ν→
  Step P n T R none (Finsupp.single i e) ν
 | conv (N:ℕ) (c:ℕ→ℝ) (w:ℕ→ Option ℕ) (f:ℕ→ Arr) (νs:ℕ→ Mass) (ν:Mass):
  (∀ i< N,0≤ c i)→∑ i∈Finset.range N,c i≤1→
  (∀ i< N,Step P n T R (w i) (f i) (νs i))→ MassOK ν→
  (∀ S,∑ i∈Finset.range N,c i*νs i S≤ν S)→
  Step P n T R none (∑ i∈Finset.range N,c i• f i) ν
 | avg (j N:ℕ) (p:ℕ→ℕ) (w:ℕ→ Option ℕ) (f:ℕ→ Arr) (νs:ℕ→ Mass):
  N≤ P.L j→ Monotone p→(∀ d< N,Step P n T R (w d) (f d) (νs d))→
  (∀ d< N,∀ i∈(f d).support,p d≤ i∧i< p (d+1))→
  Legal P T ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs)→
  Step P n T R (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs)
 | paths (D:PD) (ν:Mass):D.Syn P→
  (∀ b< D.N,∀ c≤(D.h b).length,
   Step P n T R (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))→
  MassOK ν→(∀ S,D.mass S≤ν S)→ Step P n T R none D.val ν
def VT (P:Par) (R:Option ℕ→ Arr→ Mass→ Prop) (n:ℕ):Set Hist:=
 {t | Ends t∧endAt t t.length≤ n∧∀ k< t.length,∀ w f ν,R w f ν→
  |pair f (vecAt t k)|≤100*(ν {t.take k}+ epsV P (t.take k))}
def Wn (P:Par):ℕ→ Option ℕ→ Arr→ Mass→ Prop
 | 0=>Step P 0 ∅ fun _ _ _=>False
 | n+1=>Step P (n+1) (VT P (Wn P n) n) (Wn P n)
def WW (P:Par):Set Arr:={f | ∃ n w ν,Wn P n w f ν}
def VTree (P:Par):Set Hist:={t | ∃ n,t∈VT P (Wn P n) n}
end Construction
section InterfaceDefs
def pre (p:ℕ→ Entry) (k:ℕ):Hist:=(List.range k).map p
def hAt (t:Hist) (n:ℕ):Hist:=t.take (Nat.findGreatest (fun k=>endAt t k≤ n) t.length)
def PathOK (P:Par) (h:Hist) (φ:Arr):Prop:=
 FNode P h∧(∀ i∈φ.support,endAt h h.length≤ i)∧
  ∀ c≤ h.length,∃ n ν,Wn P n (some (P.sF (h.take c))) (pc h φ c) ν
def Gam (P:Par):Set (ℕ→ Entry):=
 {p | ∀ k,FNode P (pre p k)∧∃ n ν,Wn P n (some (P.sF (pre p k))) (toR (p k).2) ν}
noncomputable def brVal (p:ℕ→ Entry) (x:Arr):ℝ:=
 ∑ k∈Finset.range (x.support.sup (· + 1)),(-1:ℝ)^ k* pair (toR (p k).2) x
def PD.Mem (P:Par) (D:PD):Prop:=
 ∀ b< D.N,∀ c≤(D.h b).length,∃ n,
  Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c)
def PathEst (P:Par) (L:ℕ) (x:ℕ→ Arr) (v:(ℕ→ Entry)→ℝ):Prop:=
 ∀ D:PD,D.Syn P→ D.Mem P→∀ ε:ℕ→ℝ,(∀ l,|ε l|≤1)→∀ i0 i1,i1≤ L→
  ∃ (c u w j0 j1 k0 k1:ℕ→ℕ) (q:ℕ→ℕ→ Entry) (V:ℕ→ℝ),
   (∀ b< D.N,D.r b≤ c b∧c b≤(D.h b).length)∧
   (∀ b< D.N,i0≤ j0 b∧j1 b≤ i1∧i0≤ k0 b∧k1 b≤ i1)∧
   (∀ b< D.N,0≤ V b∧(V b≠0→ q b∈Gam P∧V b=|v (q b)|))∧
   (∀ b< D.N,∀ b'< D.N,V b≠0→ V b'≠0→ q b=q b'→ b=b')∧
   ∑ b∈Finset.range D.N,V b≤1∧
   |pair D.val (∑ l∈Finset.Ico i0 i1,ε l• x l)|≤8 +
    ∑ b∈Finset.range D.N,V b*|∑ l∈Finset.Ico (k0 b) (k1 b),ε l| +
    ∑ b∈Finset.range D.N,|D.a b| *
     |pair (cr (u b) (w b) (pc (D.h b) (D.φ b) (c b)))
      (∑ l∈Finset.Ico (j0 b) (j1 b),ε l• x l)|∧
   ∀ l:ℕ→ℕ,(∀ b< D.N,i0≤ l b∧l b< i1)→
    ∑ b∈Finset.range D.N,|D.a b| *
     |pair (cr (u b) (w b) (pc (D.h b) (D.φ b) (c b))) (x (l b))|≤3
structure RIS (P:Par) (x:ℕ→ Arr) (ω bl bh:ℕ→ℕ):Prop where
 lt:∀ l,bl l< bh l
 sep:∀ l,bh l≤ bl (l+1)
 supp:∀ l,∀ i∈(x l).support,bl l≤ i∧i< bh l
 mono:StrictMono ω
 ball:∀ l,InBall (WW P) (x l)
 avg:∀ l,∃ (q:ℕ→ℕ) (y:ℕ→ Arr),Monotone q∧
  (∀ e< P.L (ω l),(∀ i∈(y e).support,q e≤ i∧i< q (e+1))∧
   ∀ f∈WW P,|pair f (y e)|≤2)∧
  x l=(P.L (ω l):ℝ)⁻¹•∑ e∈Finset.range (P.L (ω l)),y e
 small:∀ l l',l< l'→(∑ i∈(x l).support,|x l i|)*4^(l+2)≤ P.m (ω l')
end InterfaceDefs
section BasicaMod
variable {P:Par}
lemma abz_ (P:Par) (i:ℕ):(0:ℝ)< P.m i:=by
 obtain ⟨e,he⟩:=P.m_pow i
 rw [he]
 positivity
lemma af4_ (P:Par) (i:ℕ):1≤ P.L i:=by
 have h1:=P.m_le_L i
 have h2:0< P.m i:=by exact_mod_cast abz_ P i
 omega
lemma ajo_ {x y:ℝ} (hx:1≤ x) (h:x≤ y):phiLog x≤ phiLog y:=by
 have h1:=Real.logb_le_logb_of_le (b:=2) (by norm_num) (by linarith) h
 unfold phiLog
 linarith
lemma ajp_ (n:ℕ) (hn:1≤ n):phiLog (n:ℝ)≤ n:=by
 have h1:2* n≤2^ n:=by
  induction n,hn using Nat.le_induction with
  | base=>norm_num
  | succ k hk ih=>
    rw [pow_succ]
    omega
 have h2:(2* n:ℝ)≤2^ n:=by exact_mod_cast h1
 have hn':(0:ℝ)< n:=by exact_mod_cast hn
 have h3:Real.logb 2 (2* n)≤ n:=by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
  exact h2
 have h4:Real.logb 2 (2* n)=1+ Real.logb 2 n:=by
  rw [Real.logb_mul (by norm_num) hn'.ne',Real.logb_self_eq_one (by norm_num)]
 unfold phiLog
 linarith
lemma af5_ (n:ℕ):0≤ phiLog (n:ℝ):=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·simp [phiLog]
 ·have h1:(1:ℝ)≤ n:=by exact_mod_cast hn
  linarith [aci_ h1]
lemma ack_ (N:ℕ) (νs:ℕ→ Mass) (S:Set Hist):0≤ supM N νs S:=by
 induction N with
 | zero=>exact le_refl _
 | succ N ih=>exact le_max_of_le_left ih
lemma aef_ {N:ℕ} (νs:ℕ→ Mass) (S:Set Hist) {d:ℕ} (hd:d< N):
  νs d S≤ supM N νs S:=by
 induction N with
 | zero=>omega
 | succ N ih=>
   rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h | rfl
   ·exact le_max_of_le_left (ih h)
   ·exact le_max_right _ _
lemma aeg_ {N:ℕ} {νs:ℕ→ Mass} {S:Set Hist} {c:ℝ} (hc:0≤ c)
  (h:∀ d< N,νs d S≤ c):supM N νs S≤ c:=by
 induction N with
 | zero=>exact hc
 | succ N ih=>exact max_le (ih fun d hd=>h d (by omega)) (h N (by omega))
lemma ajq_ (N:ℕ) (νs:ℕ→ Mass) (S:Set Hist):
  supM N νs S=0∨∃ d< N,supM N νs S=νs d S:=by
 induction N with
 | zero=>exact Or.inl rfl
 | succ N ih=>
   rcases max_choice (supM N νs S) (νs N S) with h | h
   ·rcases ih with h0 | ⟨d,hd,h0⟩
    ·exact Or.inl (h.trans h0)
    ·exact Or.inr ⟨d,by omega,h.trans h0⟩
   ·exact Or.inr ⟨N,by omega,h⟩
lemma af6_ {ι:Type*} (I:Finset ι) (νs:ι→ Mass) (h:∀ i∈I,MassOK (νs i)):
  ∃ F:Finset Hist,∀ i∈I,∀ G:Finset Hist,F⊆ G→
   ∀ S:Set Hist,νs i S=νs i (S ∩ (G:Set Hist)):=by
 classical
 have h1:∀ i,∃ F:Finset Hist,i∈I→∀ S:Set Hist,νs i S=νs i (S ∩ (F:Set Hist)):=by
  intro i
  by_cases hi:i∈I
  ·obtain ⟨F,hF⟩:=(h i hi).fin
   exact ⟨F,fun _=>hF⟩
  ·exact ⟨∅,fun h=>absurd h hi⟩
 choose F hF using h1
 refine ⟨I.biUnion F,fun i hi G hG S=>?_⟩
 rw [hF i hi S,hF i hi (S ∩ (G:Set Hist))]
 congr 1
 ext x
 have hx:x∈F i→ x∈G:=fun hx=>hG (Finset.mem_biUnion.2 ⟨i,hi,hx⟩)
 simp only [Set.mem_inter_iff,Finset.mem_coe]
 tauto
open Classical in
noncomputable def aaw_ (P:Par) (j:ℕ) (S:Set Hist):ℝ:=
 if ∃ h∈S,P.sV h=j then 1 else 0
lemma abq_ (j N:ℕ) (νs:ℕ→ Mass) (S:Set Hist):
 avgMass P j N νs S=aaw_ P j S+64/ P.m j* supM N νs S:=rfl
lemma ab0_ {j:ℕ} {S:Set Hist} (h:∃ h∈S,P.sV h=j):aaw_ P j S=1:=
 if_pos h
lemma abr_ {j:ℕ} {S:Set Hist} (h:¬ ∃ h∈S,P.sV h=j):aaw_ P j S=0:=
 if_neg h
lemma ajr_ (s:Hist) (S:Set Hist):aaw_ P (P.sF s) S=0:=
 abr_ fun ⟨h,_,e⟩=>P.disj h s e
lemma af7_ (j:ℕ) (S:Set Hist):0≤ aaw_ P j S:=by
 by_cases h:∃ h∈S,P.sV h=j
 ·rw [ab0_ h]; exact zero_le_one
 ·rw [abr_ h]
lemma ajs_ (j:ℕ) {S S':Set Hist} (hS:S⊆ S'):
  aaw_ P j S≤ aaw_ P j S':=by
 by_cases h:∃ h∈S,P.sV h=j
 ·obtain ⟨k,hk,e⟩:=h
  rw [ab0_ ⟨k,hk,e⟩,ab0_ ⟨k,hS hk,e⟩]
 ·rw [abr_ h]
  exact af7_ _ _
lemma ajt_ (j:ℕ) (B:Finset Hist) (S:Hist→ Set Hist)
  (hS:∀ r∈B,∀ r'∈B,r≠ r'→ Disjoint (S r) (S r')):
  ∑ r∈B,aaw_ P j (S r)≤1:=by
 by_cases hex:∃ r∈B,∃ h∈S r,P.sV h=j
 ·obtain ⟨r0,hr0,h0,hh0,e0⟩:=hex
  rw [Finset.sum_eq_single_of_mem r0 hr0,ab0_ ⟨h0,hh0,e0⟩]
  intro r hr hne
  refine abr_ ?_
  rintro ⟨k,hk,e⟩
  have hkh:k=h0:=P.sV_inj (e.trans e0.symm)
  subst hkh
  exact Set.disjoint_left.1 (hS r hr r0 hr0 hne) hk hh0
 ·rw [Finset.sum_eq_zero fun r hr=>abr_ fun h=>hex ⟨r,hr,h⟩]
  exact zero_le_one
lemma af8_ {j N:ℕ} (hN:N≤ P.L j) {νs:ℕ→ Mass} (h:∀ d< N,MassOK (νs d))
  (B:Finset Hist) (S:Hist→ Set Hist)
  (hS:∀ r∈B,∀ r'∈B,r≠ r'→ Disjoint (S r) (S r')):
  phiLog B.card*∑ r∈B,64/(P.m j:ℝ)* supM N νs (S r)≤
   256*(phiLog (P.L j)/ P.m j)* B.card:=by
 classical
 have hm:=abz_ P j
 have hL:(1:ℝ)≤ P.L j:=by exact_mod_cast af4_ P j
 have hphi:0< phiLog (P.L j):=lt_of_lt_of_le zero_lt_one (aci_ hL)
 rcases Nat.eq_zero_or_pos N with rfl | hN0
 ·have h0:∀ r∈B,64/(P.m j:ℝ)* supM 0 νs (S r)=0:=fun r _=>by simp [supM]
  rw [Finset.sum_eq_zero h0,mul_zero]
  positivity
 ·let S':Hist→ Set Hist:=fun r=>if r∈B then S r else ∅
  have hS':∀ r r',r≠ r'→ Disjoint (S' r) (S' r'):=by
   intro r r' hr
   by_cases h1:r∈B
   ·by_cases h2:r'∈B
    ·simpa only [S',if_pos h1,if_pos h2] using hS r h1 r' h2 hr
    ·simp only [S',if_neg h2,Set.disjoint_empty]
   ·simp only [S',if_neg h1,Set.empty_disjoint]
  have hw:∀ d∈Finset.range N,∀ B':Finset Hist,
    phiLog B'.card*∑ r∈B',|νs d (S' r)|≤2* B'.card:=by
   intro d hd B'
   have hd':=h d (Finset.mem_range.1 hd)
   have h1:=hd'.flat B' S' (fun r _ r' _ hr=>hS' r r' hr)
   have h2:∑ r∈B',|νs d (S' r)|=∑ r∈B',νs d (S' r):=
    Finset.sum_congr rfl fun r _=>abs_of_nonneg (hd'.nonneg _)
   rw [h2]
   exact h1
  have hv:∀ r,∃ d∈Finset.range N,|supM N νs (S' r)|≤|νs d (S' r)|:=by
   intro r
   rcases ajq_ N νs (S' r) with h0 | ⟨d,hd,h0⟩
   ·exact ⟨0,Finset.mem_range.2 hN0,by rw [h0,abs_zero]; exact abs_nonneg _⟩
   ·exact ⟨d,Finset.mem_range.2 hd,by rw [h0]⟩
  have key:phiLog B.card*∑ r∈B,|supM N νs (S' r)|≤
    2* phiLog (Finset.range N).card*2* B.card:=
   ajh_ (Finset.range N) (fun d r=>νs d (S' r))
    (fun r=>supM N νs (S' r)) 2 hw hv B
  have e1:∑ r∈B,|supM N νs (S' r)|=∑ r∈B,supM N νs (S r):=by
   refine Finset.sum_congr rfl fun r hr=>?_
   rw [abs_of_nonneg (ack_ _ _ _)]
   simp only [S',if_pos hr]
  rw [Finset.card_range,e1] at key
  have hphiN:phiLog (N:ℝ)≤ phiLog (P.L j):=
   ajo_ (by exact_mod_cast hN0) (by exact_mod_cast hN)
  rw [← Finset.mul_sum]
  calc phiLog B.card*(64/(P.m j:ℝ)*∑ r∈B,supM N νs (S r))
    = 64/(P.m j:ℝ)*(phiLog B.card*∑ r∈B,supM N νs (S r)):=by ring
   _≤64/(P.m j:ℝ)*(2* phiLog N*2* B.card):=
        mul_le_mul_of_nonneg_left key (by positivity)
   _≤64/(P.m j:ℝ)*(2* phiLog (P.L j)*2* B.card):=by gcongr
   _=256*(phiLog (P.L j)/ P.m j)* B.card:=by ring
theorem aju_ {j N:ℕ} (hN:N≤ P.L j) {νs:ℕ→ Mass} (h:∀ d< N,MassOK (νs d)):
  MassOK (avgMass P j N νs):=by
 have hm:=abz_ P j
 have hm':(0:ℝ)≤64/ P.m j:=by positivity
 refine ⟨fun S=>?_,fun S S' hS=>?_,?_,fun B S hS=>?_⟩
 ·rw [abq_]
  exact add_nonneg (af7_ _ _) (mul_nonneg hm' (ack_ _ _ _))
 ·rw [abq_,abq_]
  refine add_le_add (ajs_ j hS) (mul_le_mul_of_nonneg_left ?_ hm')
  exact aeg_ (ack_ _ _ _) fun d hd=>
   ((h d hd).mono S S' hS).trans (aef_ νs S' hd)
 ·classical
  obtain ⟨F,hF⟩:=af6_ (Finset.range N) νs
   (fun d hd=>h d (Finset.mem_range.1 hd))
  have hfin:{k:Hist | P.sV k=j}.Finite:=by
   refine Set.Subsingleton.finite ?_
   intro a ha b hb
   exact P.sV_inj (Eq.trans ha (Eq.symm hb))
  refine ⟨F ∪ hfin.toFinset,fun S=>?_⟩
  rw [abq_,abq_]
  have hsub:S ∩ ((F ∪ hfin.toFinset:Finset Hist):Set Hist)⊆ S:=Set.inter_subset_left
  have hν:∀ d< N,νs d S=νs d (S ∩ ((F ∪ hfin.toFinset:Finset Hist):Set Hist)):=
   fun d hd=>hF d (Finset.mem_range.2 hd) _ Finset.subset_union_left S
  have h1:supM N νs S=supM N νs (S ∩ ((F ∪ hfin.toFinset:Finset Hist):Set Hist)):=by
   refine le_antisymm ?_ ?_
   ·exact aeg_ (ack_ _ _ _) fun d hd=>
     (hν d hd).le.trans (aef_ νs _ hd)
   ·exact aeg_ (ack_ _ _ _) fun d hd=>
     (hν d hd).ge.trans (aef_ νs _ hd)
  have h2:aaw_ P j S=
    aaw_ P j (S ∩ ((F ∪ hfin.toFinset:Finset Hist):Set Hist)):=by
   by_cases hex:∃ h∈S,P.sV h=j
   ·obtain ⟨k,hk,e⟩:=hex
    have hk':k∈S ∩ ((F ∪ hfin.toFinset:Finset Hist):Set Hist):=by
     refine ⟨hk,?_⟩
     rw [Finset.mem_coe,Finset.mem_union,Set.Finite.mem_toFinset]
     exact Or.inr e
    rw [ab0_ ⟨k,hk,e⟩,ab0_ ⟨k,hk',e⟩]
   ·rw [abr_ hex,abr_]
    rintro ⟨k,hk,e⟩
    exact hex ⟨k,hsub hk,e⟩
  rw [← h1,← h2]
 ·rcases B.eq_empty_or_nonempty with rfl | hB
  ·simp
  have h1:=af8_ hN h B S hS
  have h2:=ajt_ (P:=P) j B S hS
  have h3:=P.sum_L {j}
  rw [Finset.sum_singleton] at h3
  have h4:=ajp_ B.card hB.card_pos
  have e:∑ r∈B,avgMass P j N νs (S r)=∑ r∈B,aaw_ P j (S r) +
    ∑ r∈B,64/(P.m j:ℝ)* supM N νs (S r):=by
   rw [← Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun r _=>abq_ _ _ _ _
  rw [e,mul_add]
  have h5:phiLog B.card*∑ r∈B,aaw_ P j (S r)≤ phiLog B.card:=
   mul_le_of_le_one_right (af5_ _) h2
  have hc:(0:ℝ)≤ B.card:=Nat.cast_nonneg _
  have h6:=mul_le_mul_of_nonneg_right h3 hc
  linarith
lemma af9_ {n:ℕ} {T:Set Hist} {R:Option ℕ→ Arr→ Mass→ Prop}
  (hR:∀ w f ν,R w f ν→ MassOK ν) {w:Option ℕ} {f:Arr} {ν:Mass}
  (h:Step P n T R w f ν):MassOK ν:=by
 induction h with
 | prev h=>exact hR _ _ _ h
 | unit i e ν hi he hν=>exact hν
 | conv N c w f νs ν hc hs hf hν hle ih=>exact hν
 | avg j N p w f νs hN hp hf hs hL ih=>exact aju_ hN ih
 | paths D ν hD hp hν hle ih=>exact hν
theorem aah_ {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):MassOK ν:=by
 induction n generalizing w f ν with
 | zero=>exact af9_ (fun _ _ _ h=>h.elim) h
 | succ n ih=>exact af9_ (fun _ _ _ h=>ih h) h
lemma aga_ {n:ℕ} {T:Set Hist} {R:Option ℕ→ Arr→ Mass→ Prop}
  {w:Option ℕ} {f:Arr} {ν:Mass} (h:Step P n T R w f ν) {j:ℕ} (hw:w=some j):
  R w f ν∨∃ (N:ℕ) (p:ℕ→ℕ) (w':ℕ→ Option ℕ) (f':ℕ→ Arr) (νs:ℕ→ Mass),
   N≤ P.L j∧Monotone p∧(∀ d< N,Step P n T R (w' d) (f' d) (νs d))∧
   (∀ d< N,∀ i∈(f' d).support,p d≤ i∧i< p (d+1))∧
   f=(P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f' d∧ν=avgMass P j N νs:=by
 cases h with
 | prev h=>exact Or.inl h
 | unit i e ν hi he hν=>cases hw
 | conv N c w f νs ν hc hs hf hν hle=>cases hw
 | avg j' N p w f νs hN hp hf hs hL=>
   cases hw
   exact Or.inr ⟨N,p,w,f,νs,hN,hp,hf,hs,rfl,rfl⟩
 | paths D ν hD hp hν hle=>cases hw
theorem ajv_ {n j:ℕ} {f:Arr} {ν:Mass} (h:Wn P n (some j) f ν):
  ∃ n'≤ n,∃ (N:ℕ) (p:ℕ→ℕ) (w':ℕ→ Option ℕ) (f':ℕ→ Arr) (νs:ℕ→ Mass),
   N≤ P.L j∧Monotone p∧(∀ d< N,Wn P n' (w' d) (f' d) (νs d))∧
   (∀ d< N,MassOK (νs d))∧
   (∀ d< N,∀ i∈(f' d).support,p d≤ i∧i< p (d+1))∧
   f=(P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f' d∧ν=avgMass P j N νs:=by
 induction n with
 | zero=>
   rcases aga_ h rfl with h | ⟨N,p,w',f',νs,hN,hp,hf,hs,e1,e2⟩
   ·exact h.elim
   ·exact ⟨0,le_refl _,N,p,w',f',νs,hN,hp,hf,
     fun d hd=>aah_ (n:=0) (hf d hd),hs,e1,e2⟩
 | succ n ih=>
   rcases aga_ h rfl with h | ⟨N,p,w',f',νs,hN,hp,hf,hs,e1,e2⟩
   ·obtain ⟨n',hn',H⟩:=ih h
    exact ⟨n',hn'.trans (Nat.le_succ n),H⟩
   ·exact ⟨n+1,le_refl _,N,p,w',f',νs,hN,hp,hf,
     fun d hd=>aah_ (n:=n+1) (hf d hd),hs,e1,e2⟩
lemma ajw_ {n:ℕ} {s:Hist} {f:Arr} {ν:Mass}
  (h:Wn P n (some (P.sF s)) f ν) (B:Finset Hist) (S:Hist→ Set Hist)
  (hS:∀ r∈B,∀ r'∈B,r≠ r'→ Disjoint (S r) (S r')):
  phiLog B.card*∑ r∈B,ν (S r)≤
   256*(phiLog (P.L (P.sF s))/ P.m (P.sF s))* B.card:=by
 obtain ⟨n',_,N,p,w',f',νs,hN,_,_,hν,_,_,rfl⟩:=ajv_ h
 have h1:=af8_ hN hν B S hS
 have e:∑ r∈B,avgMass P (P.sF s) N νs (S r)=
   ∑ r∈B,64/(P.m (P.sF s):ℝ)* supM N νs (S r):=
  Finset.sum_congr rfl fun r _=>by rw [abq_,ajr_,zero_add]
 rw [e]
 exact h1
theorem acl_ {D:PD} (hD:D.Syn P) {b b' c c':ℕ} (hb:b< D.N) (hb':b'< D.N)
  (hc:D.r b≤ c) (hc':D.r b'≤ c') (hl:c≤(D.h b).length) (hl':c'≤(D.h b').length)
  (he:P.sF ((D.h b).take c)=P.sF ((D.h b').take c')):b=b'∧c=c':=by
 have h1:(D.h b).take c=(D.h b').take c':=P.sF_inj he
 have h2:c=c':=by
  have h3:=congrArg List.length h1
  rw [List.length_take,List.length_take] at h3
  omega
 refine ⟨?_,h2⟩
 by_contra hne
 have h4:(D.h b).take (D.r b) <+: (D.h b).take c:=by
  have h5:(D.h b).take (D.r b)=((D.h b).take c).take (D.r b):=by
   rw [List.take_take,min_eq_left hc]
  rw [h5]
  exact List.take_prefix _ _
 have h6:(D.h b').take (D.r b') <+: (D.h b).take c:=by
  have h5:(D.h b').take (D.r b')=((D.h b').take c').take (D.r b'):=by
   rw [List.take_take,min_eq_left hc']
  rw [h5,h1]
  exact List.take_prefix _ _
 rcases List.prefix_or_prefix_of_prefix h4 h6 with h | h
 ·exact hD.inc b hb b' hb' hne h
 ·exact hD.inc b' hb' b hb (Ne.symm hne) h
theorem ajx_ {D:PD} (hD:D.Syn P)
  (h:∀ b< D.N,∀ c≤(D.h b).length,∃ n,
   Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c)):
  MassOK D.mass:=by
 classical
 obtain ⟨I,hIdef⟩:∃ I:Finset (Σ _:ℕ,ℕ),
  I=(Finset.range D.N).sigma fun b=>Finset.Icc (D.r b) (D.h b).length:=⟨_,rfl⟩
 have hI:∀ x∈I,x.1< D.N∧D.r x.1≤ x.2∧x.2≤(D.h x.1).length:=by
  intro x hx
  rw [hIdef,Finset.mem_sigma,Finset.mem_range,Finset.mem_Icc] at hx
  exact hx
 have hmass:∀ S,D.mass S=∑ x∈I,|D.a x.1| * D.μ x.1 x.2 S:=by
  intro S
  rw [hIdef,Finset.sum_sigma]
  rfl
 have hOK:∀ x∈I,MassOK (D.μ x.1 x.2):=by
  intro x hx
  obtain ⟨h1,h2,h3⟩:=hI x hx
  obtain ⟨n,hn⟩:=h x.1 h1 x.2 h3
  exact aah_ hn
 refine ⟨fun S=>?_,fun S S' hS=>?_,?_,fun B S hS=>?_⟩
 ·rw [hmass]
  exact Finset.sum_nonneg fun x hx=>mul_nonneg (abs_nonneg _) ((hOK x hx).nonneg S)
 ·rw [hmass,hmass]
  exact Finset.sum_le_sum fun x hx=>
   mul_le_mul_of_nonneg_left ((hOK x hx).mono S S' hS) (abs_nonneg _)
 ·obtain ⟨F,hF⟩:=af6_ I (fun x=>D.μ x.1 x.2) hOK
  refine ⟨F,fun S=>?_⟩
  rw [hmass,hmass]
  refine Finset.sum_congr rfl fun x hx=>?_
  have h1:D.μ x.1 x.2 S=D.μ x.1 x.2 (S ∩ (F:Set Hist)):=hF x hx F (Finset.Subset.refl F) S
  rw [← h1]
 ·obtain ⟨g,hg⟩:∃ g:ℕ→ℝ,∀ i,g i=phiLog (P.L i)/ P.m i:=⟨_,fun _=>rfl⟩
  obtain ⟨J,hJ⟩:∃ J:(Σ _:ℕ,ℕ)→ℕ,∀ x,J x=P.sF ((D.h x.1).take x.2):=
   ⟨_,fun _=>rfl⟩
  have hc:(0:ℝ)≤ B.card:=Nat.cast_nonneg _
  have e1:phiLog B.card*∑ r∈B,D.mass (S r)=
    ∑ x∈I,|D.a x.1| *(phiLog B.card*∑ r∈B,D.μ x.1 x.2 (S r)):=by
   have e2:∑ r∈B,D.mass (S r)=∑ x∈I,∑ r∈B,|D.a x.1| * D.μ x.1 x.2 (S r):=by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _=>hmass _
   rw [e2,Finset.mul_sum]
   refine Finset.sum_congr rfl fun x _=>?_
   rw [← Finset.mul_sum]
   ring
  have h1:∀ x∈I,|D.a x.1| *(phiLog B.card*∑ r∈B,D.μ x.1 x.2 (S r))≤
    256* g (J x)* B.card:=by
   intro x hx
   obtain ⟨h1,h2,h3⟩:=hI x hx
   obtain ⟨n,hn⟩:=h x.1 h1 x.2 h3
   have h4:=ajw_ hn B S hS
   have h5:0≤ phiLog B.card*∑ r∈B,D.μ x.1 x.2 (S r):=
    mul_nonneg (af5_ _) (Finset.sum_nonneg fun r _=>(hOK x hx).nonneg _)
   rw [hg,hJ]
   exact (mul_le_of_le_one_left h5 (hD.a_le x.1 h1)).trans h4
  have hinj:∀ x∈I,∀ y∈I,J x=J y→ x=y:=by
   rintro ⟨b,c⟩ hx ⟨b',c'⟩ hy hxy
   obtain ⟨h1,h2,h3⟩:=hI _ hx
   obtain ⟨h1',h2',h3'⟩:=hI _ hy
   rw [hJ,hJ] at hxy
   obtain ⟨e3,e4⟩:=acl_ hD h1 h1' h2 h2' h3 h3' hxy
   simp only at e3 e4
   rw [e3,e4]
  have e5:∑ i∈I.image J,g i=∑ x∈I,g (J x):=
   Finset.sum_image fun x hx y hy hxy=>
    hinj x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) hxy
  have h6:256*∑ i∈I.image J,g i≤1/4:=by
   have h7:=P.sum_L (I.image J)
   rw [Finset.sum_congr rfl fun i _=>hg i]
   exact h7
  have e6:∑ x∈I,256* g (J x)*(B.card:ℝ)=256*(∑ x∈I,g (J x))* B.card:=by
   rw [Finset.mul_sum,Finset.sum_mul]
  rw [e1]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [e6,← e5]
  have h8:=mul_le_mul_of_nonneg_right h6 hc
  linarith
end BasicaMod
section BASICBMod
variable {P:Par}
lemma ab1_ {ι:Type*} (s:Finset ι) (f:ι→ Arr) (i:ℕ):
 (∑ j∈s,f j) i=∑ j∈s,f j i:=Finsupp.finsetSum_apply s f i
lemma aan_ (x y:ℕ) (f:Arr) (i:ℕ):
 cr x y f i=if x≤ i∧i< y then f i else 0:=Finsupp.filter_apply _ _ _
lemma aeh_ {ι:Type*} (x y:ℕ) (s:Finset ι) (f:ι→ Arr):
  cr x y (∑ j∈s,f j)=∑ j∈s,cr x y (f j):=by
 ext i
 rw [aan_,ab1_,ab1_]
 by_cases h:x≤ i∧i< y
 ·rw [if_pos h]
  exact Finset.sum_congr rfl fun j _=>by rw [aan_,if_pos h]
 ·rw [if_neg h]
  exact (Finset.sum_eq_zero fun j _=>by rw [aan_,if_neg h]).symm
lemma agb_ (x y:ℕ) (c:ℝ) (f:Arr):cr x y (c• f)=c• cr x y f:=by
 ext i
 rw [Finsupp.smul_apply,aan_,aan_,Finsupp.smul_apply]
 by_cases h:x≤ i∧i< y
 ·rw [if_pos h,if_pos h]
 ·rw [if_neg h,if_neg h,smul_zero]
lemma adg_ {ι:Type*} (x y:ℕ) (s:Finset ι) (c:ι→ℝ) (f:ι→ Arr):
  cr x y (∑ j∈s,c j• f j)=∑ j∈s,c j• cr x y (f j):=by
 rw [aeh_]
 exact Finset.sum_congr rfl fun j _=>agb_ _ _ _ _
lemma acm_ (x y u v:ℕ) (f:Arr):
  cr x y (cr u v f)=cr (max x u) (min y v) f:=by
 ext i
 rw [aan_,aan_,aan_,← ite_and]
 refine if_congr ?_ rfl rfl
 constructor
 ·rintro ⟨⟨h1,h2⟩,h3,h4⟩
  exact ⟨max_le h1 h3,lt_min h2 h4⟩
 ·rintro ⟨h1,h2⟩
  exact ⟨⟨(le_max_left _ _).trans h1,h2.trans_le (min_le_left _ _)⟩,
   (le_max_right _ _).trans h1,h2.trans_le (min_le_right _ _)⟩
lemma acn_ {x y:ℕ} {f:Arr} {i:ℕ} (h:i∈(cr x y f).support):
  i∈f.support∧x≤ i∧i< y:=by
 rw [Finsupp.mem_support_iff,aan_] at h
 by_cases hc:x≤ i∧i< y
 ·rw [if_pos hc] at h
  exact ⟨Finsupp.mem_support_iff.2 h,hc⟩
 ·rw [if_neg hc] at h
  exact absurd rfl h
lemma adh_ {x y:ℕ} {f:Arr} (h:∀ i∈f.support,x≤ i∧i< y):
  cr x y f=f:=by
 ext i
 rw [aan_]
 by_cases hi:i∈f.support
 ·rw [if_pos (h i hi)]
 ·rw [Finsupp.notMem_support_iff.1 hi,ite_self]
lemma adi_ {x y:ℕ} {f:Arr} (h:∀ i∈f.support,x≤ i→ i< y→ False):
  cr x y f=0:=by
 ext i
 rw [aan_,Finsupp.zero_apply]
 by_cases hi:i∈f.support
 ·rw [if_neg fun hc=>h i hi hc.1 hc.2]
 ·rw [Finsupp.notMem_support_iff.1 hi,ite_self]
lemma adj_ {x y x' y':ℕ} {f:Arr}
  (h:∀ i∈f.support,(x≤ i∧i< y↔ x'≤ i∧i< y')):cr x y f=cr x' y' f:=by
 ext i
 rw [aan_,aan_]
 by_cases hi:i∈f.support
 ·exact if_congr (h i hi) rfl rfl
 ·rw [Finsupp.notMem_support_iff.1 hi,ite_self,ite_self]
lemma aa6_ (x y:ℕ) (f g:Arr):pair (cr x y f) g=pair f (cr x y g):=
 aam_ _ f g
lemma ajy_ (x y u v:ℕ) (f g:Arr):
  pair (cr x y f) (cr u v g)=pair f (cr (max x u) (min y v) g):=by
 rw [aa6_,acm_]
lemma aei_ {x y:ℕ} {f g:Arr} (h:∀ i∈g.support,x≤ i∧i< y):
  pair (cr x y f) g=pair f g:=by
 rw [aa6_,adh_ h]
lemma ajz_ (f g:Arr):pair (-f) g = -pair f g:=by
 rw [aab_,acd_,aab_]
lemma aa0_ (h:Hist) {κ k:ℕ} (hk:k≤κ):endAt (h.take κ) k=endAt h k:=by
 cases k with
 | zero=>rfl
 | succ k=>
   have hk':k<κ:=hk
   simp [endAt,List.getD_eq_getElem?_getD,List.getElem?_take,hk']
lemma ab2_ (h:Hist) {κ k:ℕ} (hk:k<κ):vecAt (h.take κ) k=vecAt h k:=by
 simp [vecAt,List.getD_eq_getElem?_getD,List.getElem?_take,hk]
lemma abk_ (h:Hist) {κ:ℕ} (hκ:κ≤ h.length):(h.take κ).length=κ:=by
 rw [List.length_take,min_eq_left hκ]
lemma aco_ (h:Hist) {κ k:ℕ} (hk:k≤κ):(h.take κ).take k=h.take k:=by
 rw [List.take_take,min_eq_left hk]
lemma aj0_ {h:Hist} (hE:Ends h) {j k:ℕ} (hjk:j< k) (hk:k≤ h.length):
  endAt h j< endAt h k:=by
 induction k,hjk using Nat.le_induction with
 | base=>exact (hE j hk).1
 | succ k hjk ih=>exact (ih (by omega)).trans (hE k hk).1
lemma aaq_ {h:Hist} (hE:Ends h) {j k:ℕ} (hjk:j≤ k) (hk:k≤ h.length):
  endAt h j≤ endAt h k:=by
 rcases hjk.eq_or_lt with rfl | hlt
 ·exact le_rfl
 ·exact (aj0_ hE hlt hk).le
lemma aj1_ {h:Hist} (hE:Ends h) {k:ℕ} (hk:k≤ h.length):k≤ endAt h k:=by
 induction k with
 | zero=>exact Nat.zero_le _
 | succ k ih=>exact (ih (by omega)).trans_lt (hE k hk).1
lemma aj2_ {h:Hist} (hE:Ends h) (κ:ℕ):Ends (h.take κ):=by
 intro k hk
 have hk':k<κ∧k< h.length:=by simpa [List.length_take] using hk
 rw [aa0_ h hk'.1.le,aa0_ h hk'.1,ab2_ h hk'.1]
 exact hE k hk'.2
lemma agc_ {h:Hist} (hF:FNode P h) (κ:ℕ):FNode P (h.take κ):=by
 refine ⟨aj2_ hF.1 κ,?_⟩
 intro k hk
 have hk':k<κ∧k< h.length:=by simpa [List.length_take] using hk
 rw [aa0_ h hk'.1,ab2_ h hk'.1,aco_ h hk'.1.le]
 exact hF.2 k hk'.2
lemma aj3_ {h' h:Hist} (hp:h' <+: h) (hF:FNode P h):FNode P h':=by
 rw [List.prefix_iff_eq_take.1 hp]
 exact agc_ hF _
lemma acp_ {h:Hist} (φ:Arr) {c:ℕ} (hc:c< h.length):pc h φ c=vecAt h c:=
 if_pos hc
lemma aej_ (h:Hist) (φ:Arr):pc h φ h.length=φ:=if_neg (lt_irrefl _)
lemma aek_ {h:Hist} {φ:Arr} (hE:Ends h)
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {c:ℕ} (hc:c≤ h.length):
  ∀ i∈(pc h φ c).support,endAt h c≤ i∧(c< h.length→ i< endAt h (c+1)):=by
 intro i hi
 rcases hc.eq_or_lt with rfl | hlt
 ·rw [aej_] at hi
  exact ⟨hφ i hi,fun h=>absurd h (lt_irrefl _)⟩
 ·rw [acp_ φ hlt] at hi
  exact ⟨((hE c hlt).2 i hi).1,fun _=>((hE c hlt).2 i hi).2⟩
lemma agd_ {h:Hist} {φ:Arr} (hE:Ends h) {κ y:ℕ} (hκ:κ≤ h.length)
  (hy:endAt h κ≤ y) {c:ℕ} (hc:c≤κ):
  pc (h.take κ) (cr 0 y (pc h φ κ)) c=cr 0 y (pc h φ c):=by
 have hl:=abk_ h hκ
 rcases hc.eq_or_lt with rfl | hlt
 ·have:=aej_ (h.take c) (cr 0 y (pc h φ c))
  rwa [hl] at this
 ·rw [acp_ _ (by rwa [hl]),ab2_ h hlt,
   acp_ φ (hlt.trans_le hκ)]
  refine (adh_ fun i hi=>⟨Nat.zero_le _,?_⟩).symm
  exact (((hE c (hlt.trans_le hκ)).2 i hi).2.trans_le (aaq_ hE hlt hκ)).trans_le hy
lemma aj4_ {h:Hist} {φ:Arr} (hE:Ends h)
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {κ y:ℕ} (hκ:κ≤ h.length)
  (hy:endAt h κ≤ y) (hy':κ< h.length→ y≤ endAt h (κ+1)):
  pathVal (h.take κ) (cr 0 y (pc h φ κ))=cr 0 y (pathVal h φ):=by
 unfold pathVal
 rw [adg_,abk_ h hκ]
 have h1:∀ c∈Finset.range (κ+1),
   (-1:ℝ)^ c• pc (h.take κ) (cr 0 y (pc h φ κ)) c=(-1:ℝ)^ c• cr 0 y (pc h φ c):=by
  intro c hc
  rw [agd_ hE hκ hy (by have:=Finset.mem_range.1 hc; omega)]
 rw [Finset.sum_congr rfl h1]
 refine Finset.sum_subset (fun c hc=>?_) fun c hc hc'=>?_
 ·have:=Finset.mem_range.1 hc
  exact Finset.mem_range.2 (by omega)
 ·have a1:=Finset.mem_range.1 hc
  have a2:κ< c:=by
   by_contra hcon
   exact hc' (Finset.mem_range.2 (by omega))
  have a3:c≤ h.length:=by omega
  have a4:cr 0 y (pc h φ c)=0:=by
   refine adi_ fun i hi _ hiy=>?_
   have b1:=(aek_ hE hφ a3 i hi).1
   have b2:=aaq_ hE (show κ+1≤ c from a2) a3
   have b3:=hy' (by omega)
   omega
  rw [a4,smul_zero]
def aal_ (h:Hist) (y:ℕ):ℕ:=Nat.findGreatest (fun k=>endAt h k≤ y) h.length
lemma abb_ (h:Hist) (y:ℕ):aal_ h y≤ h.length:=Nat.findGreatest_le _
lemma age_ (h:Hist) (y:ℕ):endAt h (aal_ h y)≤ y:=
 Nat.findGreatest_spec (P:=fun k=>endAt h k≤ y) (Nat.zero_le h.length) (Nat.zero_le y)
lemma aj5_ {h:Hist} {y k:ℕ} (hk:k≤ h.length) (hy:endAt h k≤ y):
 k≤ aal_ h y:=Nat.le_findGreatest hk hy
lemma aj6_ {h:Hist} {y:ℕ} (hk:aal_ h y< h.length):
  y< endAt h (aal_ h y+1):=
 not_le.1 (Nat.findGreatest_is_greatest (P:=fun k=>endAt h k≤ y) (Nat.lt_succ_self _) hk)
noncomputable def adk_ (D:PD) (x y:ℕ):PD where
 N:=D.N
 m0:=D.m0
 a:=D.a
 lo b:=max (D.lo b) x
 hi b:=min (D.hi b) y
 r:=D.r
 h b:=(D.h b).take (aal_ (D.h b) y)
 φ b:=cr 0 y (pc (D.h b) (D.φ b) (aal_ (D.h b) y))
 μ:=D.μ
lemma aj7_ {D:PD} (hD:D.Syn P) (x:ℕ) {y:ℕ} (hy:D.m0≤ y):
  (adk_ D x y).Syn P:=by
 have hr:∀ b< D.N,D.r b≤ aal_ (D.h b) y:=fun b hb=>
  aj5_ (hD.r_le b hb) ((hD.r_end b hb).trans hy)
 constructor
 ·exact hD.N_le
 ·exact hD.a_le
 ·exact fun b hb=>(hD.lo_ge b hb).trans (le_max_left _ _)
 ·exact fun b hb=>agc_ (hD.node b hb) _
 ·intro b hb
  show D.r b≤((D.h b).take (aal_ (D.h b) y)).length
  rw [abk_ _ (abb_ _ _)]
  exact hr b hb
 ·intro b hb
  show endAt ((D.h b).take (aal_ (D.h b) y)) (D.r b)≤ D.m0
  rw [aa0_ _ (hr b hb)]
  exact hD.r_end b hb
 ·intro b hb b' hb' hne
  show ¬ ((D.h b).take (aal_ (D.h b) y)).take (D.r b) <+:
   ((D.h b').take (aal_ (D.h b') y)).take (D.r b')
  rw [aco_ _ (hr b hb),aco_ _ (hr b' hb')]
  exact hD.inc b hb b' hb' hne
 ·intro b hb i hi
  show endAt ((D.h b).take (aal_ (D.h b) y))
   ((D.h b).take (aal_ (D.h b) y)).length≤ i
  rw [abk_ _ (abb_ _ _),aa0_ _ le_rfl]
  exact (aek_ (hD.node b hb).1 (hD.last b hb) (abb_ _ _) i
   (acn_ hi).1).1
lemma aj8_ {D:PD} (hD:D.Syn P) (x y:ℕ):
  (adk_ D x y).val=cr x y D.val:=by
 unfold PD.val
 rw [adg_]
 refine Finset.sum_congr rfl fun b hb=>?_
 have hb':b< D.N:=Finset.mem_range.1 hb
 show D.a b• cr (max (D.lo b) x) (min (D.hi b) y)
  (pathVal ((D.h b).take (aal_ (D.h b) y))
   (cr 0 y (pc (D.h b) (D.φ b) (aal_ (D.h b) y))))=_
 rw [aj4_ (hD.node b hb').1 (hD.last b hb') (abb_ _ _)
  (age_ _ _) fun hk=>(aj6_ hk).le,acm_,acm_]
 congr 1
 refine adj_ fun i _=>?_
 simp only [max_le_iff,lt_min_iff]
 constructor
 ·rintro ⟨⟨⟨h1,h2⟩,h3⟩,⟨h4,h5⟩,h6⟩
  exact ⟨⟨h2,h1⟩,h5,h4⟩
 ·rintro ⟨⟨h1,h2⟩,h3,h4⟩
  exact ⟨⟨⟨h2,h1⟩,Nat.zero_le _⟩,⟨h4,h3⟩,h3⟩
lemma aj9_ {D:PD} (x y:ℕ)
  (hμ:∀ b< D.N,∀ c≤(D.h b).length,MassOK (D.μ b c)) (S:Set Hist):
  (adk_ D x y).mass S≤ D.mass S:=by
 unfold PD.mass
 refine Finset.sum_le_sum fun b hb=>?_
 have hb':b< D.N:=Finset.mem_range.1 hb
 refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc=>?_) fun c hc _=>?_
 ·have h1:=Finset.mem_Icc.1 hc
  have h2:c≤((D.h b).take (aal_ (D.h b) y)).length:=h1.2
  rw [abk_ _ (abb_ _ _)] at h2
  exact Finset.mem_Icc.2 ⟨h1.1,h2.trans (abb_ _ _)⟩
 ·exact mul_nonneg (abs_nonneg _) ((hμ b hb' c (Finset.mem_Icc.1 hc).2).nonneg S)
lemma agf_ {n:ℕ} {T:Set Hist} {R:Option ℕ→ Arr→ Mass→ Prop} {ν:Mass}
  (hν:MassOK ν):Step P n T R none 0 ν:=by
 have h:=Step.conv (P:=P) (n:=n) (T:=T) (R:=R) 0 (fun _=>0) (fun _=>none)
  (fun _=>0) (fun _=>ν) ν (fun i hi=>absurd hi (Nat.not_lt_zero i)) (by simp)
  (fun i hi=>absurd hi (Nat.not_lt_zero i)) hν (fun S=>by simpa using hν.nonneg S)
 simpa using h
lemma agg_ {n:ℕ} {T:Set Hist} {R:Option ℕ→ Arr→ Mass→ Prop}
  (hR:∀ w f ν,R w f ν→∀ i,n≤ i→ f i=0)
  {w:Option ℕ} {f:Arr} {ν:Mass} (h:Step P n T R w f ν):∀ i,n≤ i→ f i=0:=by
 induction h with
 | prev h=>exact hR _ _ _ h
 | unit i e ν hi he hν=>
   intro k hk
   exact Finsupp.single_eq_of_ne (by omega)
 | conv N c w f νs ν h0 h1 hs hν hm ih=>
   intro k hk
   rw [ab1_]
   refine Finset.sum_eq_zero fun i hi=>?_
   rw [Finsupp.smul_apply,ih i (Finset.mem_range.1 hi) k hk,smul_zero]
 | avg j N p w f νs hN hp hs hsupp hL ih=>
   intro k hk
   rw [Finsupp.smul_apply,ab1_,Finset.sum_eq_zero,smul_zero]
   exact fun d hd=>ih d (Finset.mem_range.1 hd) k hk
 | paths D ν hD hs hν hm ih=>
   intro k hk
   unfold PD.val
   rw [ab1_]
   refine Finset.sum_eq_zero fun b hb=>?_
   have h1:pathVal (D.h b) (D.φ b) k=0:=by
    unfold pathVal
    rw [ab1_]
    refine Finset.sum_eq_zero fun c hc=>?_
    rw [Finsupp.smul_apply,ih b (Finset.mem_range.1 hb) c
     (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)) k hk,smul_zero]
   rw [Finsupp.smul_apply,aan_,h1,ite_self,smul_zero]
lemma agh_ {n:ℕ} {T:Set Hist} {R:Option ℕ→ Arr→ Mass→ Prop}
  (hR:∀ w f ν,R w f ν→ R w (-f) ν)
  {w:Option ℕ} {f:Arr} {ν:Mass} (h:Step P n T R w f ν):Step P n T R w (-f) ν:=by
 induction h with
 | prev h=>exact Step.prev (hR _ _ _ h)
 | unit i e ν hi he hν=>
   rw [← Finsupp.single_neg]
   exact Step.unit i (-e) ν hi (by rwa [abs_neg]) hν
 | conv N c w f νs ν h0 h1 hs hν hm ih=>
   have e : -(∑ i∈Finset.range N,c i• f i)=∑ i∈Finset.range N,c i•(-f i):=by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _=>(smul_neg _ _).symm
   rw [e]
   exact Step.conv N c w (fun i=>-f i) νs ν h0 h1 ih hν hm
 | avg j N p w f νs hN hp hs hsupp hL ih=>
   have e : -((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d)=
     (P.m j:ℝ)⁻¹•∑ d∈Finset.range N,-f d:=by
    rw [← smul_neg,Finset.sum_neg_distrib]
   rw [e]
   refine Step.avg j N p w (fun d=>-f d) νs hN hp ih
    (fun d hd i hi=>hsupp d hd i (by simpa using hi)) ?_
   intro t ht a b hab hb u v
   show |pair ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,-f d) _|≤_
   rw [← e,ajz_,abs_neg]
   exact hL t ht a b hab hb u v
 | paths D ν hD hs hν hm ih=>
   have e : -D.val=PD.val { D with a:=fun b=>-D.a b }:=by
    unfold PD.val
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _=>(neg_smul _ _).symm
   rw [e]
   refine Step.paths { D with a:=fun b=>-D.a b } ν ?_ hs hν fun S=>?_
   ·exact ⟨hD.N_le,fun b hb=>by simpa using hD.a_le b hb,hD.lo_ge,hD.node,hD.r_le,
     hD.r_end,hD.inc,hD.last⟩
   ·refine le_trans (le_of_eq ?_) (hm S)
    unfold PD.mass
    refine Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun c _=>?_
    show |-D.a b| *_=_
    rw [abs_neg]
lemma ael_ {n y:ℕ} {T T':Set Hist} {R R':Option ℕ→ Arr→ Mass→ Prop}
  (hT:T'⊆ T) (hR:∀ w f ν,R w f ν→∀ x,Step P y T' R' w (cr x y f) ν)
  (hM:∀ w f ν,Step P n T R w f ν→ MassOK ν)
  {w:Option ℕ} {f:Arr} {ν:Mass} (h:Step P n T R w f ν):
  ∀ x,Step P y T' R' w (cr x y f) ν:=by
 induction h with
 | prev h=>exact hR _ _ _ h
 | unit i e ν hi he hν=>
   intro x
   by_cases hc:x≤ i∧i< y
   ·have e1:cr x y (Finsupp.single i e)=Finsupp.single i e:=
     Finsupp.filter_single_of_pos _ hc
    rw [e1]
    exact Step.unit i e ν hc.2 he hν
   ·have e1:cr x y (Finsupp.single i e)=0:=Finsupp.filter_single_of_neg _ hc
    rw [e1]
    exact agf_ hν
 | conv N c w f νs ν h0 h1 hs hν hm ih=>
   intro x
   rw [adg_]
   exact Step.conv N c w (fun i=>cr x y (f i)) νs ν h0 h1 (fun i hi=>ih i hi x) hν hm
 | avg j N p w f νs hN hp hs hsupp hL ih=>
   intro x
   have e:cr x y ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d)=
     (P.m j:ℝ)⁻¹•∑ d∈Finset.range N,cr x y (f d):=by
    rw [agb_,aeh_]
   rw [e]
   refine Step.avg j N p w (fun d=>cr x y (f d)) νs hN hp (fun d hd=>ih d hd x)
    (fun d hd i hi=>hsupp d hd i (acn_ hi).1) ?_
   intro t ht a b hab hb u v
   show |pair ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,cr x y (f d)) _|≤_
   rw [← e,ajy_]
   exact hL t (hT ht) a b hab hb _ _
 | paths D ν hD hs hν hm ih=>
   intro x
   by_cases hy:D.m0≤ y
   ·rw [← aj8_ hD]
    refine Step.paths (adk_ D x y) ν (aj7_ hD x hy) ?_ hν fun S=>
     (aj9_ x y (fun b hb c hc=>hM _ _ _ (hs b hb c hc)) S).trans (hm S)
    intro b hb c hc
    have hb':b< D.N:=hb
    have hc1:c≤((D.h b).take (aal_ (D.h b) y)).length:=hc
    rw [abk_ _ (abb_ _ _)] at hc1
    show Step P y T' R' (some (P.sF (((D.h b).take (aal_ (D.h b) y)).take c)))
     (pc ((D.h b).take (aal_ (D.h b) y))
      (cr 0 y (pc (D.h b) (D.φ b) (aal_ (D.h b) y))) c) (D.μ b c)
    rw [aco_ _ hc1,agd_ (hD.node b hb').1 (abb_ _ _)
     (age_ _ _) hc1]
    exact ih b hb' c (hc1.trans (abb_ _ _)) 0
   ·have e:cr x y D.val=0:=by
     unfold PD.val
     rw [adg_]
     refine Finset.sum_eq_zero fun b hb=>?_
     rw [adi_,smul_zero]
     intro i hi _ hiy
     have h1:=(acn_ hi).2.1
     have h2:=hD.lo_ge b (Finset.mem_range.1 hb)
     omega
    rw [e]
    exact agf_ hν
theorem ab3_ {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  ∀ i∈f.support,i< n:=by
 have key:∀ n w f ν,Wn P n w f ν→∀ i,n≤ i→ f i=0:=by
  intro n
  induction n with
  | zero=>exact fun w f ν h=>agg_ (fun _ _ _ h=>h.elim) h
  | succ n ih=>
    exact fun w f ν h=>agg_ (fun w f ν h i hi=>ih w f ν h i (by omega)) h
 intro i hi
 by_contra hcon
 exact Finsupp.mem_support_iff.1 hi (key n w f ν h i (not_lt.1 hcon))
theorem wn_neg {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  Wn P n w (-f) ν:=by
 have key:∀ n w f ν,Wn P n w f ν→ Wn P n w (-f) ν:=by
  intro n
  induction n with
  | zero=>exact fun w f ν h=>agh_ (fun _ _ _ h=>h.elim) h
  | succ n ih=>exact fun w f ν h=>agh_ ih h
 exact key n w f ν h
theorem abc_ {n n':ℕ} (hn:n≤ n') {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  Wn P n' w f ν:=by
 induction n',hn using Nat.le_induction with
 | base=>exact h
 | succ k hk ih=>exact Step.prev ih
lemma aka_ {k y:ℕ} (hy:y≤ k)
  (hc:∀ w f ν,Wn P k w f ν→ Wn P y w (cr 0 y f) ν):
  VT P (Wn P y) y⊆ VT P (Wn P k) k:=by
 rintro t ⟨hE,hend,hcert⟩
 refine ⟨hE,hend.trans hy,fun i hi w f ν h=>?_⟩
 have h1:=hcert i hi w (cr 0 y f) ν (hc w f ν h)
 rwa [aei_] at h1
 intro l hl
 exact ⟨Nat.zero_le _,
  (((hE i hi).2 l hl).2.trans_le (aaq_ hE hi le_rfl)).trans_le hend⟩
theorem adl_ {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν) (x y:ℕ)
  (hy:y≤ n):Wn P y w (cr x y f) ν:=by
 have key:∀ n w f ν,Wn P n w f ν→∀ x y,y≤ n→ Wn P y w (cr x y f) ν:=by
  intro n
  induction n with
  | zero=>
    intro w f ν h x y hy
    obtain rfl:y=0:=by omega
    exact ael_ (P:=P) (n:=0) subset_rfl (fun _ _ _ h=>h.elim)
     (fun w f ν h=>aah_ (n:=0) h) h x
  | succ k ih=>
    intro w f ν h x y hy
    have hR:∀ w f ν,Wn P k w f ν→∀ x,Wn P y w (cr x y f) ν:=by
     intro w f ν h x
     rcases hy.eq_or_lt with rfl | hlt
     ·have e:cr x (k+1) f=cr x k f:=by
       refine adj_ fun i hi=>?_
       have:=ab3_ h i hi
       omega
      rw [e]
      exact abc_ (Nat.le_succ k) (ih w f ν h x k le_rfl)
     ·exact ih w f ν h x y (by omega)
    have hM:∀ w f ν,Step P (k+1) (VT P (Wn P k) k) (Wn P k) w f ν→ MassOK ν:=
     fun w f ν h=>aah_ (n:=k+1) h
    cases y with
    | zero=>
      exact ael_ (P:=P) (n:=k+1) (y:=0) (T':=∅)
       (R':=fun _ _ _=>False) (Set.empty_subset _) hR hM h x
    | succ y=>
      have hyk:y≤ k:=by omega
      exact ael_ (P:=P) (n:=k+1) (y:=y+1) (T':=VT P (Wn P y) y)
       (R':=Wn P y) (aka_ hyk fun w f ν h=>ih w f ν h 0 y hyk) hR hM h x
 exact key n w f ν h x y hy
theorem abd_ {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν) (x y:ℕ):
  Wn P n w (cr x y f) ν:=by
 rcases le_total y n with hy | hy
 ·exact abc_ hy (adl_ h x y hy)
 ·have e:cr x y f=cr x n f:=by
   refine adj_ fun i hi=>?_
   have:=ab3_ h i hi
   omega
  rw [e]
  exact adl_ h x n le_rfl
end BASICBMod
section BasiccMod
variable {P:Par}
lemma abe_ (x y:ℕ) (f:Arr) (i:ℕ):
  cr x y f i=if x≤ i∧i< y then f i else 0:=by
 unfold cr
 split_ifs with h
 ·exact Finsupp.filter_apply_pos _ _ h
 ·exact Finsupp.filter_apply_neg _ _ h
lemma abf_ {t:Hist} (h:Ends t) {j k:ℕ} (hjk:j≤ k) (hk:k≤ t.length):
  endAt t j≤ endAt t k:=by
 induction k,hjk using Nat.le_induction with
 | base=>exact le_rfl
 | succ k hjk ih=>exact (ih (by omega)).trans (h k (by omega)).1.le
lemma akb_ {f z:Arr} {x y:ℕ} (hz:∀ i∈z.support,x≤ i∧i< y):
  pair (cr x y f) z=pair f z:=by
 unfold cr
 rw [aam_,(Finsupp.filter_eq_self_iff _ z).2]
 intro i hi
 exact hz i (Finsupp.mem_support_iff.2 hi)
lemma agi_ {Q:Option ℕ→ Arr→ Mass→ Prop} {n:ℕ} {T:Set Hist}
  {R:Option ℕ→ Arr→ Mass→ Prop}
  (hW:∀ w f ν,Step P n T R w f ν→∃ n,Wn P n w f ν)
  (hR:∀ w f ν,R w f ν→ Q w f ν)
  (unit:∀ (i:ℕ) (e:ℝ) (ν:Mass),|e|≤1→ MassOK ν→ Q none (Finsupp.single i e) ν)
  (conv:∀ (N:ℕ) (c:ℕ→ℝ) (w:ℕ→ Option ℕ) (f:ℕ→ Arr) (νs:ℕ→ Mass) (ν:Mass),
   (∀ i< N,0≤ c i)→∑ i∈Finset.range N,c i≤1→
   (∀ i< N,(∃ n,Wn P n (w i) (f i) (νs i))∧Q (w i) (f i) (νs i))→ MassOK ν→
   (∀ S,∑ i∈Finset.range N,c i*νs i S≤ν S)→
   Q none (∑ i∈Finset.range N,c i• f i) ν)
  (avg:∀ (j N:ℕ) (p:ℕ→ℕ) (w:ℕ→ Option ℕ) (f:ℕ→ Arr) (νs:ℕ→ Mass),
   N≤ P.L j→ Monotone p→
   (∀ d< N,(∃ n,Wn P n (w d) (f d) (νs d))∧Q (w d) (f d) (νs d))→
   (∀ d< N,∀ i∈(f d).support,p d≤ i∧i< p (d+1))→
   Step P n T R (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs)→
   Legal P T ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs)→
   Q (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs))
  (paths:∀ (D:PD) (ν:Mass),D.Syn P→
   (∀ b< D.N,∀ c≤(D.h b).length,
    (∃ n,Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))∧
    Q (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))→
   MassOK ν→(∀ S,D.mass S≤ν S)→(∃ n,Wn P n none D.val ν)→ Q none D.val ν)
  {w:Option ℕ} {f:Arr} {ν:Mass} (h:Step P n T R w f ν):Q w f ν:=by
 induction h with
 | prev h=>exact hR _ _ _ h
 | unit i e ν hi he hν=>exact unit i e ν he hν
 | conv N c w f νs ν h0 h1 hs hν hle ih=>
   exact conv N c w f νs ν h0 h1 (fun i hi=>⟨hW _ _ _ (hs i hi),ih i hi⟩) hν hle
 | avg j N p w f νs hN hp hs hsupp hL ih=>
   exact avg j N p w f νs hN hp (fun i hi=>⟨hW _ _ _ (hs i hi),ih i hi⟩) hsupp
    (Step.avg j N p w f νs hN hp hs hsupp hL) hL
 | paths D ν hD hs hν hle ih=>
   exact paths D ν hD (fun b hb c hc=>⟨hW _ _ _ (hs b hb c hc),ih b hb c hc⟩) hν hle
    (hW _ _ _ (Step.paths D ν hD hs hν hle))
theorem adm_ {t:Hist} (ht:t∈VTree P) {k:ℕ} (hk:k< t.length) {n:ℕ}
  {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  |pair f (vecAt t k)|≤100*(ν {t.take k}+ epsV P (t.take k)):=by
 obtain ⟨n0,hE,hend,hc⟩:=ht
 have hz:∀ i∈(vecAt t k).support,0≤ i∧i< n0:=fun i hi=>
  ⟨Nat.zero_le _,((hE k hk).2 i hi).2.trans_le
   ((abf_ hE (Nat.succ_le_of_lt hk) le_rfl).trans hend)⟩
 rw [← akb_ (f:=f) hz]
 refine hc k hk w _ ν ?_
 rcases le_total n0 n with hle | hle
 ·exact adl_ h 0 n0 hle
 ·exact abc_ hle (abd_ h 0 n0)
theorem akc_ {t:Hist} (ht:t∈VTree P) {n:ℕ} (hn:endAt t t.length≤ n):
  t∈VT P (Wn P n) n:=by
 have ht':=ht
 obtain ⟨n0,hE,hend,hc⟩:=ht'
 exact ⟨hE,hn,fun k hk w f ν h=>adm_ ht hk h⟩
theorem akd_ {t:Hist} (ht:t∈VTree P) {e:ℕ} {z:ℕ →₀ ℚ}
  (he:endAt t t.length< e)
  (hz:∀ i∈(toR z).support,endAt t t.length≤ i∧i< e)
  (hc:∀ n w f ν,Wn P n w f ν→|pair f (toR z)|≤100*(ν {t}+ epsV P t)):
  t ++ [(e,z)]∈VTree P:=by
 have ht':=ht
 obtain ⟨n0,hE,hend,-⟩:=ht'
 have h1:∀ k≤ t.length,endAt (t ++ [(e,z)]) k=endAt t k:=by
  intro k hk
  cases k with
  | zero=>rfl
  | succ k=>simp only [endAt]; rw [List.getD_append _ _ _ _ hk]
 have h2:endAt (t ++ [(e,z)]) (t.length+1)=e:=by
  simp only [endAt]; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
 have h3:∀ k< t.length,vecAt (t ++ [(e,z)]) k=vecAt t k:=by
  intro k hk; simp only [vecAt]; rw [List.getD_append _ _ _ _ hk]
 have h4:vecAt (t ++ [(e,z)]) t.length=toR z:=by
  simp only [vecAt]; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
 have h5:(t ++ [(e,z)]).length=t.length+1:=by simp
 have h6:∀ k≤ t.length,(t ++ [(e,z)]).take k=t.take k:=fun k hk=>
  List.take_append_of_le_length hk
 refine ⟨e,?_,?_,?_⟩
 ·intro k hk
  rw [h5] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  ·rw [h1 k hk.le,h1 (k+1) hk,h3 k hk]; exact hE k hk
  ·rw [h1 _ le_rfl,h2,h4]; exact ⟨he,hz⟩
 ·rw [h5,h2]
 ·intro k hk w f ν hf
  rw [h5] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  ·rw [h3 k hk,h6 k hk.le]; exact adm_ ht hk hf
  ·rw [h4,h6 _ le_rfl,List.take_length]; exact hc _ _ _ _ hf
theorem ake_:([]:Hist)∈VTree P:=by
 refine ⟨0,?_,?_,?_⟩
 ·intro k hk; simp at hk
 ·simp [endAt]
 ·intro k hk; simp at hk
lemma agj_ {p:ℕ→ℕ→ Prop} (hm:∀ b n n',n≤ n'→ p b n→ p b n') (K:ℕ)
  (h:∀ b< K,∃ n,p b n):∃ n,∀ b< K,p b n:=by
 induction K with
 | zero=>exact ⟨0,fun b hb=>absurd hb (Nat.not_lt_zero _)⟩
 | succ K ih=>
   obtain ⟨n,hn⟩:=ih fun b hb=>h b (Nat.lt_succ_of_lt hb)
   obtain ⟨n',hn'⟩:=h K (Nat.lt_succ_self K)
   refine ⟨max n n',fun b hb=>?_⟩
   rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
   ·exact hm _ _ _ (le_max_left _ _) (hn b hb)
   ·exact hm _ _ _ (le_max_right _ _) hn'
theorem acq_ {D:PD} (hD:D.Syn P)
  (h:∀ b< D.N,∀ c≤(D.h b).length,∃ n,
   Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c)):
  ∃ n,Wn P n none D.val D.mass:=by
 have h1:∃ n,∀ b< D.N,∀ c< (D.h b).length+1,
   Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c):=by
  refine agj_ (fun b n n' hn hh c hc=>abc_ hn (hh c hc)) D.N fun b hb=>?_
  exact agj_ (p:=fun c n=>
   Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))
   (fun c n n' hn hh=>abc_ hn hh) _ fun c hc=>h b hb c (Nat.lt_succ_iff.1 hc)
 obtain ⟨n,hn⟩:=h1
 refine ⟨n+1,Step.paths D D.mass hD (fun b hb c hc=>?_) (ajx_ hD h) fun S=>le_rfl⟩
 exact Step.prev (hn b hb c (Nat.lt_succ_of_le hc))
lemma akf_ (h:Hist):0≤ epsV P h:=by unfold epsV; positivity
theorem acr_ {Q:Option ℕ→ Arr→ Mass→ Prop}
  (unit:∀ (i:ℕ) (e:ℝ) (ν:Mass),|e|≤1→ MassOK ν→ Q none (Finsupp.single i e) ν)
  (conv:∀ (N:ℕ) (c:ℕ→ℝ) (w:ℕ→ Option ℕ) (f:ℕ→ Arr) (νs:ℕ→ Mass) (ν:Mass),
   (∀ i< N,0≤ c i)→∑ i∈Finset.range N,c i≤1→
   (∀ i< N,(∃ n,Wn P n (w i) (f i) (νs i))∧Q (w i) (f i) (νs i))→ MassOK ν→
   (∀ S,∑ i∈Finset.range N,c i*νs i S≤ν S)→
   Q none (∑ i∈Finset.range N,c i• f i) ν)
  (avg:∀ (n j N:ℕ) (p:ℕ→ℕ) (w:ℕ→ Option ℕ) (f:ℕ→ Arr) (νs:ℕ→ Mass),
   N≤ P.L j→ Monotone p→
   (∀ d< N,(∃ n,Wn P n (w d) (f d) (νs d))∧Q (w d) (f d) (νs d))→
   (∀ d< N,∀ i∈(f d).support,p d≤ i∧i< p (d+1))→
   Wn P (n+1) (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs)→
   (∀ t∈VTree P,endAt t t.length≤ n→∀ x y,x< y→ y≤ t.length→∀ u v,
    |pair ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (cr u v (seg t x y))|≤
     1000*(avgMass P j N νs (segS t x y)+ epsV P (t.take x)))→
   Q (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs))
  (paths:∀ (D:PD) (ν:Mass),D.Syn P→
   (∀ b< D.N,∀ c≤(D.h b).length,
    (∃ n,Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))∧
    Q (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))→
   MassOK ν→(∀ S,D.mass S≤ν S)→(∃ n,Wn P n none D.val ν)→ Q none D.val ν)
  {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):Q w f ν:=by
 induction n generalizing w f ν with
 | zero=>
   have h':Step P 0 ∅ (fun _ _ _=>False) w f ν:=h
   refine agi_ (fun w f ν hh=>⟨0,hh⟩) (fun _ _ _ hh=>hh.elim) unit conv
    ?_ paths h'
   intro j N p w f νs hN hp hs hsupp hW _
   have h0:Wn P 0 (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs):=hW
   refine avg 0 j N p w f νs hN hp hs hsupp (abc_ (Nat.zero_le _) h0) ?_
   intro t ht _ x y hxy hy u v
   have hz:(P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d=0:=by
    ext i
    by_contra hi
    exact absurd (ab3_ h0 i (Finsupp.mem_support_iff.2 hi)) (Nat.not_lt_zero _)
   rw [hz,aab_,aap_,abs_zero]
   have h1:=(aah_ h0).nonneg (segS t x y)
   have h2:=akf_ (P:=P) (t.take x)
   positivity
 | succ n ihn=>
   have h':Step P (n+1) (VT P (Wn P n) n) (Wn P n) w f ν:=h
   refine agi_ (fun w f ν hh=>⟨n+1,hh⟩) (fun _ _ _ hh=>ihn hh) unit conv
    ?_ paths h'
   intro j N p w f νs hN hp hs hsupp hW hL
   exact avg n j N p w f νs hN hp hs hsupp hW
    (fun t ht htn x y hxy hy u v=>hL t (akc_ ht htn) x y hxy hy u v)
theorem agk_ {n j N:ℕ} {p:ℕ→ℕ} {f:ℕ→ Arr} {νs:ℕ→ Mass}
  (hN:N≤ P.L j) (hp:Monotone p) (hf:∀ d< N,∃ w,Wn P (n+1) w (f d) (νs d))
  (hs:∀ d< N,∀ i∈(f d).support,p d≤ i∧i< p (d+1))
  (hL:∀ t∈VTree P,endAt t t.length≤ n→∀ x y,x< y→ y≤ t.length→∀ u v,
   |pair ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (cr u v (seg t x y))|≤
    1000*(avgMass P j N νs (segS t x y)+ epsV P (t.take x))):
  Wn P (n+1) (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) (avgMass P j N νs):=by
 choose! w hw using hf
 exact Step.avg j N p w f νs hN hp hw hs
  fun t ht x y hxy hy u v=>hL t ⟨n,ht⟩ ht.2.1 x y hxy hy u v
lemma akg_:MassOK (fun _=>0) where
 nonneg _:=le_rfl
 mono _ _ _:=le_rfl
 fin:=⟨∅,fun _=>rfl⟩
 flat B S _:=by simp
lemma agl_ (j:ℕ):1≤(P.m j:ℝ):=by
 obtain ⟨e,he⟩:=P.m_pow j
 rw [he]; push_cast
 exact one_le_pow₀ (by norm_num)
lemma akh_ (s:Finset ℕ):∑ i∈s,((P.m i:ℝ))⁻¹≤1:=by
 refine le_trans (Finset.sum_le_sum fun i _=>?_) ((P.sum_m s).trans (by norm_num))
 have h1:=agl_ (P:=P) i
 refine inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) ?_
 calc (P.m i:ℝ)^(1/2:ℝ)≤(P.m i:ℝ)^(1:ℝ):=
       Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  _=P.m i:=Real.rpow_one _
lemma acs_ {h:Hist} {φ:Arr} (hE:Ends h)
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {c k:ℕ} (hc:c≤ h.length)
  (hne:pc h φ c k≠0):endAt h c≤ k∧(c< h.length→ k< endAt h (c+1)):=by
 unfold pc at hne
 split_ifs at hne with hlt
 ·have:=(hE c hlt).2 k (Finsupp.mem_support_iff.2 hne)
  exact ⟨this.1,fun _=>this.2⟩
 ·have hcl:c=h.length:=by omega
  subst hcl
  exact ⟨hφ k (Finsupp.mem_support_iff.2 hne),fun hh=>absurd hh hlt⟩
lemma adn_ (h:Hist) (φ:Arr) (k:ℕ):
  pathVal h φ k=∑ c∈Finset.range (h.length+1),(-1:ℝ)^ c* pc h φ c k:=by
 simp only [pathVal,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
lemma aki_ {h:Hist} {φ:Arr} (hE:Ends h)
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {c k:ℕ} (hc:c≤ h.length)
  (hne:pc h φ c k≠0):pathVal h φ k=(-1:ℝ)^ c* pc h φ c k:=by
 rw [adn_]
 refine Finset.sum_eq_single c (fun c' hc' hcc=>?_) (fun hh=>?_)
 ·have hc'l:c'≤ h.length:=Nat.lt_succ_iff.1 (Finset.mem_range.1 hc')
  by_contra hh
  have hne':pc h φ c' k≠0:=fun h0=>hh (by rw [h0,mul_zero])
  have w1:=acs_ hE hφ hc hne
  have w2:=acs_ hE hφ hc'l hne'
  rcases lt_or_gt_of_ne hcc with hlt | hlt
  ·have:=abf_ hE (show c'+1≤ c from hlt) hc
   have:=w2.2 (by omega)
   omega
  ·have:=abf_ hE (show c+1≤ c' from hlt) hc'l
   have:=w1.2 (by omega)
   omega
 ·exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hc)) hh
lemma akj_ {N:ℕ} {g:ℕ→ℝ} {C:ℝ} (hC:0≤ C) (hg:∀ d< N,|g d|≤ C)
  (hu:∀ d< N,∀ d'< N,d< d'→ g d≠0→ g d'≠0→ False):
  |∑ d∈Finset.range N,g d|≤ C:=by
 by_cases H:∃ d< N,g d≠0
 ·obtain ⟨d,hd,hne⟩:=H
  rw [Finset.sum_eq_single d]
  ·exact hg d hd
  ·intro d' hd' hdd
   by_contra hne'
   rcases lt_or_gt_of_ne hdd with hlt | hlt
   ·exact hu d' (Finset.mem_range.1 hd') d hd hlt hne' hne
   ·exact hu d hd d' (Finset.mem_range.1 hd') hlt hne hne'
  ·intro hh; exact absurd (Finset.mem_range.2 hd) hh
 ·push Not at H
  rw [Finset.sum_eq_zero fun d hd=>H d (Finset.mem_range.1 hd),abs_zero]
  exact hC
lemma akk_ {D:PD} (hD:D.Syn P)
  (h:∀ b< D.N,∀ c≤(D.h b).length,∀ k,
   |pc (D.h b) (D.φ b) c k|≤((P.m (P.sF ((D.h b).take c)):ℝ))⁻¹) (k:ℕ):
  |D.val k|≤1:=by
 have key:∀ b< D.N,∃ c,D.r b≤ c∧c≤(D.h b).length∧
   |cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b)) k|≤
    ((P.m (P.sF ((D.h b).take c)):ℝ))⁻¹:=by
  intro b hb
  have hE:=(hD.node b hb).1
  by_cases H:(D.lo b≤ k∧k< D.hi b)∧∃ c≤(D.h b).length,pc (D.h b) (D.φ b) c k≠0
  ·obtain ⟨hw,c,hc,hne⟩:=H
   have hwin:=acs_ hE (hD.last b hb) hc hne
   refine ⟨c,?_,hc,?_⟩
   ·by_contra hlt
    have h1:=abf_ hE (show c+1≤ D.r b by omega) (hD.r_le b hb)
    have h2:=hD.r_end b hb
    have h3:=hD.lo_ge b hb
    have h4:=hD.r_le b hb
    have h5:=hwin.2 (by omega)
    omega
   ·rw [abe_,if_pos hw,aki_ hE (hD.last b hb) hc hne,abs_mul,
     abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact h b hb c hc k
  ·refine ⟨(D.h b).length,hD.r_le b hb,le_rfl,?_⟩
   have h0:cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b)) k=0:=by
    rw [abe_]
    split_ifs with hw
    ·rw [adn_]
     refine Finset.sum_eq_zero fun c hc=>?_
     by_contra hh
     exact H ⟨hw,c,Nat.lt_succ_iff.1 (Finset.mem_range.1 hc),
      fun h0=>hh (by rw [h0,mul_zero])⟩
    ·rfl
   rw [h0,abs_zero]; positivity
 choose! c hc1 hc2 hc3 using key
 have hval:D.val k=∑ b∈Finset.range D.N,
   D.a b* cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b)) k:=by
  simp only [PD.val,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
 rw [hval]
 calc |∑ b∈Finset.range D.N,D.a b* cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b)) k|
   ≤ ∑ b∈Finset.range D.N,((P.m (P.sF ((D.h b).take (c b))):ℝ))⁻¹:=by
       refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb=>?_)
       have hb':=Finset.mem_range.1 hb
       rw [abs_mul]
       calc _≤1*_:=mul_le_mul_of_nonneg_right (hD.a_le b hb') (abs_nonneg _)
        _≤_:=by rw [one_mul]; exact hc3 b hb'
  _=∑ j∈(Finset.range D.N).image (fun b=>P.sF ((D.h b).take (c b))),((P.m j:ℝ))⁻¹:=by
       rw [Finset.sum_image]
       intro b hb b' hb' he
       have hb:=Finset.mem_range.1 (Finset.mem_coe.1 hb)
       have hb':=Finset.mem_range.1 (Finset.mem_coe.1 hb')
       exact (acl_ hD hb hb' (hc1 b hb) (hc1 b' hb') (hc2 b hb) (hc2 b' hb') he).1
  _≤1:=akh_ _
lemma akl_ {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  (∀ i,|f i|≤1)∧∀ j,w=some j→∀ i,|f i|≤((P.m j:ℝ))⁻¹:=by
 refine acr_ (Q:=fun w f _=>(∀ i,|f i|≤1)∧
  ∀ j,w=some j→∀ i,|f i|≤((P.m j:ℝ))⁻¹) ?_ ?_ ?_ ?_ h
 ·intro i e ν he _
  refine ⟨fun k=>?_,fun j hj=>by simp at hj⟩
  rw [Finsupp.single_apply]
  split_ifs
  ·exact he
  ·simp
 ·intro N c w f νs ν h0 h1 hs _ _
  refine ⟨fun k=>?_,fun j hj=>by simp at hj⟩
  have hval:(∑ i∈Finset.range N,c i• f i) k=∑ i∈Finset.range N,c i* f i k:=by
   simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [hval]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i hi=>?_) h1)
  have hi':=Finset.mem_range.1 hi
  rw [abs_mul,abs_of_nonneg (h0 i hi')]
  exact mul_le_of_le_one_right (h0 i hi') ((hs i hi').2.1 k)
 ·intro n j N p w f νs _ hp hs hsupp _ _
  have hm:=agl_ (P:=P) j
  have key:∀ k,|((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) k|≤((P.m j:ℝ))⁻¹:=by
   intro k
   have hval:((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d) k=
     (P.m j:ℝ)⁻¹*∑ d∈Finset.range N,f d k:=by
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
   rw [hval,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤(P.m j:ℝ)⁻¹)]
   refine mul_le_of_le_one_right (by positivity) ?_
   refine akj_ zero_le_one (fun d hd=>(hs d hd).2.1 k) ?_
   intro d hd d' hd' hlt hne hne'
   have h1:=hsupp d hd k (Finsupp.mem_support_iff.2 hne)
   have h2:=hsupp d' hd' k (Finsupp.mem_support_iff.2 hne')
   have h3:=hp (Nat.succ_le_of_lt hlt)
   simp only [Nat.succ_eq_add_one] at h3
   omega
  refine ⟨fun k=>(key k).trans (inv_le_one_of_one_le₀ hm),fun j' hj' k=>?_⟩
  obtain rfl:=Option.some.inj hj'
  exact key k
 ·intro D ν hD hs _ _ _
  refine ⟨fun k=>?_,fun j hj=>by simp at hj⟩
  exact akk_ hD (fun b hb c hc k=>(hs b hb c hc).2.2 _ rfl k) k
theorem ado_ {f:Arr} (hf:f∈WW P) (x y:ℕ):cr x y f∈WW P:=by
 obtain ⟨n,w,ν,h⟩:=hf
 exact ⟨n,w,ν,abd_ h x y⟩
theorem ww_neg {f:Arr} (hf:f∈WW P) : -f∈WW P:=by
 obtain ⟨n,w,ν,h⟩:=hf
 exact ⟨n,w,ν,wn_neg h⟩
theorem aem_:∀ f∈WW P,∀ n:ℕ,f.filter (fun i=>n≤ i)∈WW P:=by
 intro f hf n
 obtain ⟨N,w,ν,h⟩:=hf
 have he:f.filter (fun i=>n≤ i)=cr n N f:=by
  ext i
  rw [abe_,Finsupp.filter_apply]
  by_cases hi:f i=0
  ·simp [hi]
  ·have:=ab3_ h i (Finsupp.mem_support_iff.2 hi)
   simp [this]
 rw [he]
 exact ⟨N,w,ν,abd_ h n N⟩
lemma akm_ {ν1 ν2:Mass} (h1:MassOK ν1) (h2:MassOK ν2) {a b:ℝ} (ha:0≤ a)
  (hb:0≤ b) (hab:a+ b=1):MassOK (fun S=>a*ν1 S+ b*ν2 S) where
 nonneg S:=add_nonneg (mul_nonneg ha (h1.nonneg S)) (mul_nonneg hb (h2.nonneg S))
 mono S S' hS:=add_le_add (mul_le_mul_of_nonneg_left (h1.mono S S' hS) ha)
  (mul_le_mul_of_nonneg_left (h2.mono S S' hS) hb)
 fin:=by
  classical
  obtain ⟨F1,hF1⟩:=h1.fin
  obtain ⟨F2,hF2⟩:=h2.fin
  refine ⟨F1 ∪ F2,fun S=>?_⟩
  have e1:S ∩ ((F1 ∪ F2:Finset Hist):Set Hist) ∩ F1=S ∩ F1:=by
   ext h; simp only [Set.mem_inter_iff,Finset.coe_union,Set.mem_union]; tauto
  have e2:S ∩ ((F1 ∪ F2:Finset Hist):Set Hist) ∩ F2=S ∩ F2:=by
   ext h; simp only [Set.mem_inter_iff,Finset.coe_union,Set.mem_union]; tauto
  show a*ν1 S+ b*ν2 S=a*ν1 (S ∩ ((F1 ∪ F2:Finset Hist):Set Hist)) +
   b*ν2 (S ∩ ((F1 ∪ F2:Finset Hist):Set Hist))
  rw [hF1 (S ∩ ((F1 ∪ F2:Finset Hist):Set Hist)),
   hF2 (S ∩ ((F1 ∪ F2:Finset Hist):Set Hist)),e1,e2,← hF1,← hF2]
 flat B S hS:=by
  have f1:=mul_le_mul_of_nonneg_left (h1.flat B S hS) ha
  have f2:=mul_le_mul_of_nonneg_left (h2.flat B S hS) hb
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  calc _=a*(phiLog B.card*∑ r∈B,ν1 (S r))+ b*(phiLog B.card*∑ r∈B,ν2 (S r)):=by
        ring
   _≤ a*(2* B.card)+ b*(2* B.card):=add_le_add f1 f2
   _=(a+ b)*(2* B.card):=by ring
   _=2* B.card:=by rw [hab,one_mul]
theorem aen_ (P:Par):Convex ℝ (WW P):=by
 intro f hf g hg a b ha hb hab
 obtain ⟨n1,w1,ν1,h1⟩:=hf
 obtain ⟨n2,w2,ν2,h2⟩:=hg
 have h1':=abc_ (le_max_left n1 n2) h1
 have h2':=abc_ (le_max_right n1 n2) h2
 refine ⟨max n1 n2+1,none,fun S=>a*ν1 S+ b*ν2 S,?_⟩
 have h:=Step.conv (P:=P) (n:=max n1 n2+1)
  (T:=VT P (Wn P (max n1 n2)) (max n1 n2)) (R:=Wn P (max n1 n2)) 2
  (fun i=>if i=0 then a else b) (fun i=>if i=0 then w1 else w2)
  (fun i=>if i=0 then f else g) (fun i=>if i=0 then ν1 else ν2)
  (fun S=>a*ν1 S+ b*ν2 S) (fun i _=>by split_ifs <;> assumption)
  (by simp [Finset.sum_range_succ,hab])
  (fun i _=>by
   split_ifs
   ·exact Step.prev h1'
   ·exact Step.prev h2')
  (akm_ (aah_ h1) (aah_ h2) ha hb hab)
  (fun S=>by simp [Finset.sum_range_succ])
 have he:∑ i∈Finset.range 2,(if i=0 then a else b)•(if i=0 then f else g)=
  a• f+ b• g:=by simp [Finset.sum_range_succ]
 rw [← he]
 exact h
theorem aaa_ (P:Par):IsNorming (WW P) where
 coord i:=⟨i+1,none,fun _=>0,
  Step.unit i 1 _ (Nat.lt_succ_self i) (by simp) akg_⟩
 bound f hf i:=by
  obtain ⟨n,w,ν,h⟩:=hf
  exact (akl_ h).1 i
 crop f hf n:=by
  have he:f.filter (· < n)=cr 0 n f:=by
   ext i
   rw [abe_,Finsupp.filter_apply]
   simp
  rw [he]
  exact ado_ hf 0 n
lemma act_ (h:Hist) {κ k:ℕ} (hk:k≤κ):endAt (h.take κ) k=endAt h k:=by
 cases k with
 | zero=>rfl
 | succ k=>
   simp only [endAt,List.getD_eq_getElem?_getD]
   rw [List.getElem?_take_of_lt hk]
lemma adp_ (h:Hist) {κ k:ℕ} (hk:k<κ):vecAt (h.take κ) k=vecAt h k:=by
 simp only [vecAt,List.getD_eq_getElem?_getD]
 rw [List.getElem?_take_of_lt hk]
lemma adq_ (h:Hist) {κ k:ℕ} (hk:k≤κ):(h.take κ).take k=h.take k:=by
 rw [List.take_take,min_eq_left hk]
lemma aa7_ (h:Hist) {κ:ℕ} (hκ:κ≤ h.length):(h.take κ).length=κ:=by
 rw [List.length_take,min_eq_left hκ]
lemma akn_ {h:Hist} (hF:FNode P h) {κ:ℕ} (hκ:κ≤ h.length):
  FNode P (h.take κ):=by
 constructor
 ·intro k hk
  rw [aa7_ h hκ] at hk
  rw [act_ h hk.le,act_ h (Nat.succ_le_of_lt hk),
   adp_ h hk]
  exact hF.1 k (hk.trans_le hκ)
 ·intro k hk
  rw [aa7_ h hκ] at hk
  rw [act_ h (Nat.succ_le_of_lt hk),adp_ h hk,
   adq_ h hk.le]
  exact hF.2 k (hk.trans_le hκ)
lemma ako_ {h:Hist} {φ:Arr} (hE:Ends h)
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {κ y:ℕ} (hκ:κ≤ h.length)
  (hy:κ< h.length→ y≤ endAt h (κ+1)) {i:ℕ} (hi:i< y):
  pathVal (h.take κ) (cr 0 y (pc h φ κ)) i=pathVal h φ i:=by
 rw [adn_,adn_,aa7_ h hκ]
 have hsub:Finset.range (κ+1)⊆ Finset.range (h.length+1):=
  Finset.range_subset_range.2 (by omega)
 rw [← Finset.sum_subset hsub]
 ·refine Finset.sum_congr rfl fun c hc=>?_
  have hc':c≤κ:=Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
  congr 1
  unfold pc
  rw [aa7_ h hκ]
  rcases lt_or_eq_of_le hc' with hlt | rfl
  ·rw [if_pos hlt,if_pos (hlt.trans_le hκ),adp_ h hlt]
  ·rw [if_neg (lt_irrefl _),abe_,if_pos ⟨Nat.zero_le _,hi⟩]
 ·intro c hc hc'
  have h1:c≤ h.length:=Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
  have h2:κ< c:=by
   by_contra hh
   exact hc' (Finset.mem_range.2 (by omega))
  by_contra hne
  have hw:=acs_ hE hφ h1 fun h0=>hne (by rw [h0,mul_zero])
  have h3:=abf_ hE (show κ+1≤ c from h2) h1
  have h4:=hy (by omega)
  omega
lemma akp_ (B:Finset ℕ):∃ e:ℕ→ℕ,(∀ i< B.card,e i∈B)∧
  (∀ i< B.card,∀ i'< B.card,e i=e i'→ i=i')∧
  (∀ g:ℕ→ Arr,∑ i∈Finset.range B.card,g (e i)=∑ b∈B,g b)∧
  (∀ g:ℕ→ℝ,∑ i∈Finset.range B.card,g (e i)=∑ b∈B,g b):=by
 have h1:∀ i< B.card,∃ b∈B,∃ hb:b∈B,(B.equivFin ⟨b,hb⟩:ℕ)=i:=by
  intro i hi
  refine ⟨B.equivFin.symm ⟨i,hi⟩,(B.equivFin.symm ⟨i,hi⟩).2,
   (B.equivFin.symm ⟨i,hi⟩).2,?_⟩
  simp
 choose! e he hb hei using h1
 have hinj:∀ i< B.card,∀ i'< B.card,e i=e i'→ i=i':=by
  intro i hi i' hi' hee
  rw [← hei i hi,← hei i' hi']
  congr 2
  exact Subtype.ext hee
 have hsurj:∀ b∈B,∃ i< B.card,e i=b:=by
  intro b hbB
  refine ⟨B.equivFin ⟨b,hbB⟩,(B.equivFin ⟨b,hbB⟩).2,?_⟩
  have h2:=hei _ (B.equivFin ⟨b,hbB⟩).2
  have h3:=B.equivFin.injective (Fin.ext h2)
  exact congrArg Subtype.val h3
 refine ⟨e,he,hinj,fun g=>?_,fun g=>?_⟩ <;>
 ·refine Finset.sum_nbij e (fun i hi=>he i (Finset.mem_range.1 hi)) ?_ ?_ fun _ _=>rfl
  ·intro i hi i' hi' hee
   exact hinj i (Finset.mem_range.1 (Finset.mem_coe.1 hi)) i'
    (Finset.mem_range.1 (Finset.mem_coe.1 hi')) hee
  ·intro b hbB
   obtain ⟨i,hi,hib⟩:=hsurj b (Finset.mem_coe.1 hbB)
   exact ⟨i,Finset.mem_coe.2 (Finset.mem_range.2 hi),hib⟩
lemma akq_ {ι:Type*} (x y:ℕ) (s:Finset ι) (a:ι→ℝ) (f:ι→ Arr):
  cr x y (∑ b∈s,a b• f b)=∑ b∈s,a b• cr x y (f b):=by
 ext i
 rw [abe_]
 simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,abe_]
 split_ifs
 ·rfl
 ·simp
theorem akr_ {D:PD} (hD:D.Syn P)
  (h:∀ b< D.N,∀ c≤(D.h b).length,∃ n,
   Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))
  (B:Finset ℕ) (hB:∀ b∈B,b< D.N) (x y:ℕ) (hx:D.m0≤ x) (hxy:x< y):
  ∃ n ν,Wn P n none (cr x y (∑ b∈B,D.a b• cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b)))) ν∧
   ∀ S,ν S≤∑ b∈B,∑ c∈(Finset.Icc (D.r b) (D.h b).length).filter
    (fun c=>endAt (D.h b) c< y∧(c< (D.h b).length→ x< endAt (D.h b) (c+1))),
     |D.a b| * D.μ b c S:=by
 have hκ:∀ b,∃ κ≤(D.h b).length,endAt (D.h b) κ< y∧
   (κ< (D.h b).length→ y≤ endAt (D.h b) (κ+1)):=by
  intro b
  refine ⟨Nat.findGreatest (fun k=>endAt (D.h b) k< y) (D.h b).length,
   Nat.findGreatest_le _,?_,fun hlt=>?_⟩
  ·exact Nat.findGreatest_spec (P:=fun k=>endAt (D.h b) k< y) (Nat.zero_le _)
    (show endAt (D.h b) 0< y from (Nat.zero_le x).trans_lt hxy)
  ·exact not_lt.1 (Nat.findGreatest_is_greatest (P:=fun k=>endAt (D.h b) k< y)
    (Nat.lt_succ_self _) hlt)
 have hρ:∀ b,∃ ρ≤(D.h b).length,endAt (D.h b) ρ≤ x∧
   (ρ< (D.h b).length→ x< endAt (D.h b) (ρ+1)):=by
  intro b
  refine ⟨Nat.findGreatest (fun k=>endAt (D.h b) k≤ x) (D.h b).length,
   Nat.findGreatest_le _,?_,fun hlt=>?_⟩
  ·exact Nat.findGreatest_spec (P:=fun k=>endAt (D.h b) k≤ x) (Nat.zero_le _)
    (show endAt (D.h b) 0≤ x from Nat.zero_le x)
  ·exact not_le.1 (Nat.findGreatest_is_greatest (P:=fun k=>endAt (D.h b) k≤ x)
    (Nat.lt_succ_self _) hlt)
 choose κ hκl hκy hκ' using hκ
 choose ρ hρl hρx hρ' using hρ
 have hρκ:∀ b< D.N,ρ b≤κ b:=by
  intro b hb
  by_contra hlt
  have h1:=abf_ (hD.node b hb).1 (show κ b+1≤ρ b by omega) (hρl b)
  have h2:=hκ' b (by have:=hρl b; omega)
  have h3:=hρx b
  omega
 have hrρ:∀ b< D.N,D.r b≤ρ b:=by
  intro b hb
  by_contra hlt
  have h1:=abf_ (hD.node b hb).1 (show ρ b+1≤ D.r b by omega) (hD.r_le b hb)
  have h2:=hρ' b (by have:=hD.r_le b hb; omega)
  have h3:=hD.r_end b hb
  omega
 obtain ⟨e,he,hinj,hsA,hsR⟩:=akp_ B
 have heN:∀ i< B.card,e i< D.N:=fun i hi=>hB _ (he i hi)
 have hcard:B.card≤ D.N:=by
  have h1:B⊆ Finset.range D.N:=fun b hb=>Finset.mem_range.2 (hB b hb)
  simpa using Finset.card_le_card h1
 let D':PD:=
  {N:=B.card
   m0:=x
   a:=fun i=>D.a (e i)
   lo:=fun i=>max (D.lo (e i)) x
   hi:=fun i=>min (D.hi (e i)) y
   r:=fun i=>ρ (e i)
   h:=fun i=>(D.h (e i)).take (κ (e i))
   φ:=fun i=>cr 0 y (pc (D.h (e i)) (D.φ (e i)) (κ (e i)))
   μ:=fun i c=>D.μ (e i) c }
 have hD':D'.Syn P:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·show B.card≤ x+1
   have:=hD.N_le
   omega
  ·exact fun i hi=>hD.a_le _ (heN i hi)
  ·exact fun i hi=>le_max_right _ _
  ·exact fun i hi=>akn_ (hD.node _ (heN i hi)) (hκl _)
  ·intro i hi
   show ρ (e i)≤((D.h (e i)).take (κ (e i))).length
   rw [aa7_ _ (hκl _)]
   exact hρκ _ (heN i hi)
  ·intro i hi
   show endAt ((D.h (e i)).take (κ (e i))) (ρ (e i))≤ x
   rw [act_ _ (hρκ _ (heN i hi))]
   exact hρx _
  ·intro i hi i' hi' hne
   show ¬ ((D.h (e i)).take (κ (e i))).take (ρ (e i)) <+:
    ((D.h (e i')).take (κ (e i'))).take (ρ (e i'))
   rw [adq_ _ (hρκ _ (heN i hi)),adq_ _ (hρκ _ (heN i' hi'))]
   intro hpre
   have hne':e i≠ e i':=fun hh=>hne (hinj i hi i' hi' hh)
   have p1:(D.h (e i)).take (D.r (e i)) <+: D.h (e i'):=
    ((List.take_prefix_take_left (hrρ _ (heN i hi))).trans hpre).trans (List.take_prefix _ _)
   have p2:(D.h (e i')).take (D.r (e i')) <+: D.h (e i'):=List.take_prefix _ _
   rcases List.prefix_or_prefix_of_prefix p1 p2 with hp | hp
   ·exact hD.inc _ (heN i hi) _ (heN i' hi') hne' hp
   ·exact hD.inc _ (heN i' hi') _ (heN i hi) hne'.symm hp
  ·intro i hi k hk
   change k∈(cr 0 y (pc (D.h (e i)) (D.φ (e i)) (κ (e i)))).support at hk
   show endAt ((D.h (e i)).take (κ (e i))) ((D.h (e i)).take (κ (e i))).length≤ k
   rw [aa7_ _ (hκl _),act_ _ le_rfl]
   have h1:=Finsupp.mem_support_iff.1 hk
   rw [abe_] at h1
   have h2:pc (D.h (e i)) (D.φ (e i)) (κ (e i)) k≠0:=fun h0=>h1 (by rw [h0,ite_self])
   exact (acs_ (hD.node _ (heN i hi)).1 (hD.last _ (heN i hi)) (hκl _) h2).1
 have hpieces:∀ i< D'.N,∀ c≤(D'.h i).length,∃ n,
   Wn P n (some (P.sF ((D'.h i).take c))) (pc (D'.h i) (D'.φ i) c) (D'.μ i c):=by
  intro i hi c hc
  change c≤((D.h (e i)).take (κ (e i))).length at hc
  rw [aa7_ _ (hκl _)] at hc
  obtain ⟨n,hn⟩:=h (e i) (heN i hi) c (hc.trans (hκl _))
  show ∃ n,Wn P n (some (P.sF (((D.h (e i)).take (κ (e i))).take c)))
   (pc ((D.h (e i)).take (κ (e i))) (cr 0 y (pc (D.h (e i)) (D.φ (e i)) (κ (e i)))) c)
   (D.μ (e i) c)
  rw [adq_ _ hc]
  rcases lt_or_eq_of_le hc with hlt | heq
  ·have h1:pc ((D.h (e i)).take (κ (e i))) (cr 0 y (pc (D.h (e i)) (D.φ (e i)) (κ (e i)))) c=
     pc (D.h (e i)) (D.φ (e i)) c:=by
    conv_lhs=>unfold pc
    rw [aa7_ _ (hκl _),if_pos hlt,adp_ _ hlt]
    unfold pc
    rw [if_pos (hlt.trans_le (hκl _))]
   rw [h1]
   exact ⟨n,hn⟩
  ·have h1:pc ((D.h (e i)).take (κ (e i))) (cr 0 y (pc (D.h (e i)) (D.φ (e i)) (κ (e i)))) c=
     cr 0 y (pc (D.h (e i)) (D.φ (e i)) c):=by
    have h2:¬ c< ((D.h (e i)).take (κ (e i))).length:=by
     rw [aa7_ _ (hκl _)]; omega
    rw [heq] at h2 ⊢
    exact if_neg h2
   rw [h1]
   exact ⟨n,abd_ hn 0 y⟩
 obtain ⟨n,hn⟩:=acq_ hD' hpieces
 have hval:D'.val=
   cr x y (∑ b∈B,D.a b• cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b))):=by
  rw [akq_,← hsA]
  refine Finset.sum_congr rfl fun i hi=>?_
  have hi':i< B.card:=Finset.mem_range.1 hi
  show D.a (e i)• cr (max (D.lo (e i)) x) (min (D.hi (e i)) y)
   (pathVal ((D.h (e i)).take (κ (e i))) (cr 0 y (pc (D.h (e i)) (D.φ (e i)) (κ (e i)))))=_
  congr 1
  ext k
  simp only [abe_]
  by_cases hk:(x≤ k∧k< y)∧(D.lo (e i)≤ k∧k< D.hi (e i))
  ·rw [if_pos hk.1,if_pos hk.2,if_pos ⟨max_le hk.2.1 hk.1.1,lt_min hk.2.2 hk.1.2⟩]
   exact ako_ (hD.node _ (heN i hi')).1 (hD.last _ (heN i hi')) (hκl _) (hκ' _) hk.1.2
  ·rw [if_neg fun hh=>hk ⟨⟨(le_max_right _ _).trans hh.1,hh.2.trans_le (min_le_right _ _)⟩,
    ⟨(le_max_left _ _).trans hh.1,hh.2.trans_le (min_le_left _ _)⟩⟩]
   split_ifs with h1 h2
   ·exact absurd ⟨h1,h2⟩ hk
   ·rfl
   ·rfl
 refine ⟨n,D'.mass,hval ▸ hn,fun S=>?_⟩
 rw [← hsR]
 refine Finset.sum_le_sum fun i hi=>?_
 have hi':i< B.card:=Finset.mem_range.1 hi
 show ∑ c∈Finset.Icc (ρ (e i)) ((D.h (e i)).take (κ (e i))).length,
  |D.a (e i)| * D.μ (e i) c S≤_
 rw [aa7_ _ (hκl _)]
 refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
 ·intro c hc
  obtain ⟨hc1,hc2⟩:=Finset.mem_Icc.1 hc
  have hE:=(hD.node _ (heN i hi')).1
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(hrρ _ (heN i hi')).trans hc1,
   hc2.trans (hκl _)⟩,?_,fun hlt=>?_⟩
  ·exact (abf_ hE hc2 (hκl _)).trans_lt (hκy _)
  ·exact (hρ' _ (hc1.trans_lt hlt)).trans_le (abf_ hE (by omega) hlt)
 ·intro c hc _
  have hc':=(Finset.mem_Icc.1 (Finset.mem_filter.1 hc).1).2
  obtain ⟨n,hn⟩:=h (e i) (heN i hi') c hc'
  exact mul_nonneg (abs_nonneg _) ((aah_ hn).nonneg S)
end BasiccMod
section SegMod
variable {P:Par}
lemma adr_ {t:Hist} (ht:t∈VTree P):Ends t:=by
 obtain ⟨n,hn⟩:=ht
 exact hn.1
lemma aks_ {t:Hist} (ht:t∈VTree P) (κ:ℕ):t.take κ∈VTree P:=by
 obtain ⟨n,h1,h2,h3⟩:=ht
 rcases le_total t.length κ with h | h
 ·rw [List.take_of_length_le h]
  exact ⟨n,h1,h2,h3⟩
 have hl:(t.take κ).length=κ:=by simp [h]
 refine ⟨n,?_,?_,?_⟩
 ·intro k hk
  rw [hl] at hk
  rw [aa0_ t hk.le,aa0_ t (show k+1≤κ from hk),ab2_ t hk]
  exact h1 k (by omega)
 ·rw [hl,aa0_ t le_rfl]
  exact (aaq_ h1 h le_rfl).trans h2
 ·intro k hk w f ν hR
  rw [hl] at hk
  rw [ab2_ t hk,List.take_take,min_eq_left hk.le]
  exact h3 k (by omega) w f ν hR
lemma aa1_ (P:Par) (h:Hist):0< epsV P h:=
 one_div_pos.2 (abz_ P _)
lemma agm_ (P:Par) {t:Hist} {j k:ℕ} (hjk:j< k) (hk:k≤ t.length):
  2^10*(2^ k*((endAt t k:ℝ)+1))* epsV P (t.take k)≤ epsV P (t.take j):=by
 have hl:(t.take k).length=k:=by simp [hk]
 have hl':(t.take j).length=j:=by simp; omega
 have hpre:t.take j <+: t.take k:=by
  have h:t.take j=(t.take k).take j:=by rw [List.take_take,min_eq_left hjk.le]
  rw [h]
  exact List.take_prefix _ _
 have hne:t.take j≠ t.take k:=by
  intro h
  have:=congrArg List.length h
  omega
 have hg:=P.sV_growth (t.take j) (t.take k) hpre hne
 rw [hl,aa0_ t le_rfl] at hg
 have hg':(2:ℝ)^10*(2^ k*((endAt t k:ℝ)+1))*(P.m (P.sV (t.take j)):ℝ)≤
  (P.m (P.sV (t.take k)):ℝ):=by exact_mod_cast hg
 have hA:(0:ℝ)< P.m (P.sV (t.take j)):=abz_ P _
 have hB:(0:ℝ)< P.m (P.sV (t.take k)):=abz_ P _
 unfold epsV
 rw [mul_one_div,div_le_div_iff₀ hB hA,one_mul]
 exact hg'
lemma akt_ (P:Par) {t:Hist} (ht:Ends t) {x p y:ℕ} (hxp:x< p)
  (hy:y≤ t.length) {M:ℝ} (hM:p< y→ M≤ endAt t p+1):
  M*∑ k∈Finset.Ico p y,epsV P (t.take k)≤1/2^9* epsV P (t.take x):=by
 rw [Finset.mul_sum]
 have hx:=aa1_ P (t.take x)
 have h1:∀ k∈Finset.Ico p y,
   M* epsV P (t.take k)≤(1/2:ℝ)^ k*(1/2^10* epsV P (t.take x)):=by
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hg:=agm_ P (show x< k by omega) (show k≤ t.length by omega)
  have he:(endAt t p:ℝ)≤ endAt t k:=by
   exact_mod_cast aaq_ ht hk.1 (by omega)
  have hM1:=hM (by omega)
  have h2:=aa1_ P (t.take k)
  have h3:M* epsV P (t.take k)≤((endAt t k:ℝ)+1)* epsV P (t.take k):=
   mul_le_mul_of_nonneg_right (by linarith) h2.le
  refine h3.trans ?_
  have h5:((1:ℝ)/2)^ k*2^ k=1:=by
   rw [← mul_pow]
   norm_num
  calc ((endAt t k:ℝ)+1)* epsV P (t.take k)
    = (1/2:ℝ)^ k*(1/2^10 *
        (2^10*(2^ k*((endAt t k:ℝ)+1))* epsV P (t.take k))):=by
        linear_combination (-(((endAt t k:ℝ)+1)* epsV P (t.take k)))* h5
   _≤_:=by gcongr
 refine (Finset.sum_le_sum h1).trans ?_
 rw [← Finset.sum_mul]
 have h2:∑ k∈Finset.Ico p y,(1/2:ℝ)^ k≤2:=by
  refine le_trans ?_ (sum_geometric_two_le y)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _=>by positivity
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact Finset.mem_range.2 hi.2
 have h3:(0:ℝ)≤1/2^10* epsV P (t.take x):=by positivity
 have h4:=mul_le_mul_of_nonneg_right h2 h3
 refine h4.trans (le_of_eq ?_)
 ring
lemma aku_ (P:Par) {t:Hist} {x k:ℕ} (hxk:x≤ k) (hk:k≤ t.length):
  epsV P (t.take k)≤ epsV P (t.take x):=by
 rcases hxk.eq_or_lt with h | h
 ·rw [h]
 have hg:=agm_ P h hk
 have h2:=aa1_ P (t.take k)
 have h3:(1:ℝ)≤2^10*(2^ k*((endAt t k:ℝ)+1)):=by
  have a1:(1:ℝ)≤2^ k:=one_le_pow₀ (by norm_num)
  have a2:(1:ℝ)≤(endAt t k:ℝ)+1:=by
   have:(0:ℝ)≤ endAt t k:=Nat.cast_nonneg _
   linarith
  have a3:=one_le_mul_of_one_le_of_one_le a1 a2
  linarith
 have h4:=mul_le_mul_of_nonneg_right h3 h2.le
 linarith
lemma ab4_ {ι:Type*} (s:Finset ι) (f:ι→ Arr) (x:Arr):
  pair (∑ j∈s,f j) x=∑ j∈s,pair (f j) x:=by
 rw [aab_,aai_]
 exact Finset.sum_congr rfl fun j _=>aab_ _ _
lemma aa8_ (c:ℝ) (f x:Arr):pair (c• f) x=c* pair f x:=by
 rw [aab_,aaf_,aab_]
lemma ads_ {f x:Arr} (h:∀ i,f i≠0→ x i=0):pair f x=0:=by
 unfold pair Finsupp.sum
 refine Finset.sum_eq_zero fun i hi=>?_
 show f i* x i=0
 rw [h i (Finsupp.mem_support_iff.1 hi),mul_zero]
lemma acu_ (f:Arr) (t:Hist) (u v x y:ℕ):
  pair f (cr u v (seg t x y))=∑ k∈Finset.Ico x y,pair f (cr u v (vecAt t k)):=by
 unfold seg
 rw [aeh_,aai_]
lemma agn_ {t:Hist} (ht:t∈VTree P) {k:ℕ} (hk:k< t.length) (u v:ℕ) {n:ℕ}
  {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  |pair f (cr u v (vecAt t k))|≤100*(ν {t.take k}+ epsV P (t.take k)):=by
 rw [← aa6_]
 exact adm_ ht hk (abd_ h u v)
lemma ago_ {t:Hist} {x y k:ℕ} (h1:x≤ k) (h2:k< y):
  ({t.take k}:Set Hist)⊆ segS t x y:=by
 rintro _ rfl
 exact ⟨k,h1,h2,rfl⟩
lemma akv_ {t:Hist} {x y x' y':ℕ} (h1:x≤ x') (h2:y'≤ y):
  segS t x' y'⊆ segS t x y:=by
 rintro _ ⟨k,a,b,rfl⟩
 exact ⟨k,by omega,by omega,rfl⟩
lemma aeo_ {t:Hist} (ht:t∈VTree P) {x y k:ℕ} (h1:x≤ k) (h2:k< y)
  (hy:y≤ t.length) (u v:ℕ) {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass}
  (h:Wn P n w f ν):
  |pair f (cr u v (vecAt t k))|≤100*(ν (segS t x y)+ epsV P (t.take x)):=by
 have a1:=agn_ ht (show k< t.length by omega) u v h
 have a2:=(aah_ h).mono _ _ (ago_ (t:=t) h1 h2)
 have a3:=aku_ P h1 (show k≤ t.length by omega)
 linarith
lemma acv_ {t:Hist} (ht:Ends t) {k i:ℕ} (hk:k< t.length) (h:vecAt t k i≠0):
  endAt t k≤ i∧i< endAt t (k+1):=
 (ht k hk).2 i (Finsupp.mem_support_iff.2 h)
lemma akw_ {t:Hist} (ht:Ends t) {k k' i:ℕ} (hk:k< t.length)
  (hk':k'< t.length) (h:vecAt t k i≠0) (h':vecAt t k' i≠0):k=k':=by
 have a1:=acv_ ht hk h
 have a2:=acv_ ht hk' h'
 rcases lt_trichotomy k k' with hl | hl | hl
 ·have:=aaq_ ht (show k+1≤ k' from hl) hk'.le
  omega
 ·exact hl
 ·have:=aaq_ ht (show k'+1≤ k from hl) hk.le
  omega
noncomputable def seg_C:Option ℕ→ℝ
 | some _=>1100
 | none=>1500
lemma agp_ (w:Option ℕ):seg_C w≤1500:=by
 cases w <;> norm_num [seg_C]
def seg_Q (P:Par) (w:Option ℕ) (f:Arr) (ν:Mass):Prop:=
 ∀ t∈VTree P,∀ x y,x< y→ y≤ t.length→∀ u v,
  |pair f (cr u v (seg t x y))|≤ seg_C w*(ν (segS t x y)+ epsV P (t.take x))
lemma akx_ (i:ℕ) (e:ℝ) (ν:Mass) (he:|e|≤1) (hν:MassOK ν):
  seg_Q P none (Finsupp.single i e) ν:=by
 intro t ht x y hxy hy u v
 have hE:=adr_ ht
 have hW:Wn P (i+1) none (Finsupp.single i e) ν:=
  Step.unit i e ν (Nat.lt_succ_self i) he hν
 have hpos:=aa1_ P (t.take x)
 have hν0:=hν.nonneg (segS t x y)
 show _≤(1500:ℝ)*_
 rw [acu_]
 by_cases h:∃ k∈Finset.Ico x y,vecAt t k i≠0
 ·obtain ⟨k,hk,hki⟩:=h
  rw [Finset.sum_eq_single_of_mem k hk]
  ·rw [Finset.mem_Ico] at hk
   have h1:=aeo_ ht hk.1 hk.2 hy u v hW
   linarith
  ·intro k' hk' hne
   rw [Finset.mem_Ico] at hk hk'
   have h0:vecAt t k' i=0:=by
    by_contra hc
    exact hne (akw_ hE (by omega) (by omega) hc hki)
   rw [aaz_,aan_,h0]
   simp
 ·push Not at h
  rw [Finset.sum_eq_zero,abs_zero]
  ·positivity
  ·intro k hk
   rw [aaz_,aan_,h k hk]
   simp
lemma aky_ (N:ℕ) (c:ℕ→ℝ) (w:ℕ→ Option ℕ) (f:ℕ→ Arr) (νs:ℕ→ Mass) (ν:Mass)
  (hc0:∀ i< N,0≤ c i) (hc1:∑ i∈Finset.range N,c i≤1)
  (hQ:∀ i< N,seg_Q P (w i) (f i) (νs i)) (hνs:∀ i< N,MassOK (νs i))
  (hle:∀ S,∑ i∈Finset.range N,c i*νs i S≤ν S):
  seg_Q P none (∑ i∈Finset.range N,c i• f i) ν:=by
 intro t ht x y hxy hy u v
 have hpos:=aa1_ P (t.take x)
 show _≤(1500:ℝ)*_
 rw [ab4_]
 have h1:∀ i∈Finset.range N,|pair (c i• f i) (cr u v (seg t x y))|≤
   1500*(c i*νs i (segS t x y))+1500* epsV P (t.take x)* c i:=by
  intro i hi
  rw [Finset.mem_range] at hi
  rw [aa8_,abs_mul,abs_of_nonneg (hc0 i hi)]
  have h2:=hQ i hi t ht x y hxy hy u v
  have h4:=(hνs i hi).nonneg (segS t x y)
  have h5:seg_C (w i)*(νs i (segS t x y)+ epsV P (t.take x))≤
    1500*(νs i (segS t x y)+ epsV P (t.take x)):=
   mul_le_mul_of_nonneg_right (agp_ _) (by linarith)
  have h6:=mul_le_mul_of_nonneg_left (h2.trans h5) (hc0 i hi)
  linarith
 have h2:=(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
 rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h2
 have h3:=hle (segS t x y)
 have h4:=mul_le_mul_of_nonneg_left hc1 hpos.le
 linarith
lemma akz_ (n j:ℕ) (f:Arr) (ν:Mass) (hW:Wn P (n+1) (some j) f ν)
  (hL:∀ t∈VTree P,endAt t t.length≤ n→∀ x y,x< y→ y≤ t.length→∀ u v,
   |pair f (cr u v (seg t x y))|≤1000*(ν (segS t x y)+ epsV P (t.take x))):
  seg_Q P (some j) f ν:=by
 intro t ht x y hxy hy u v
 have hE:=adr_ ht
 have hν:=aah_ hW
 have hpos:=aa1_ P (t.take x)
 have hν0:=hν.nonneg (segS t x y)
 show _≤(1100:ℝ)*_
 have hκ:∃ κ≤ y,endAt t κ≤ n∧(κ< y→ n< endAt t (κ+1)):=by
  classical
  refine ⟨Nat.findGreatest (fun κ=>endAt t κ≤ n) y,Nat.findGreatest_le _,?_,?_⟩
  ·exact Nat.findGreatest_spec (P:=fun κ=>endAt t κ≤ n) (Nat.zero_le y) (Nat.zero_le n)
  ·intro h
   exact not_le.1 (Nat.findGreatest_is_greatest (P:=fun κ=>endAt t κ≤ n)
    (Nat.lt_succ_self _) h)
 obtain ⟨κ,hκy,hκn,hκ1⟩:=hκ
 have h0:∀ k,κ+1≤ k→ k< y→ pair f (cr u v (vecAt t k))=0:=by
  intro k hk1 hk2
  refine ads_ fun i hi=>?_
  have a1:=ab3_ hW i (Finsupp.mem_support_iff.2 hi)
  rw [aan_]
  split_ifs with hc
  ·by_contra hv
   have a2:=acv_ hE (show k< t.length by omega) hv
   have a3:=aaq_ hE hk1 (by omega)
   have a4:=hκ1 (by omega)
   omega
  ·rfl
 rw [acu_]
 rcases lt_or_ge κ x with hx | hx
 ·rw [Finset.sum_eq_zero,abs_zero]
  ·positivity
  ·intro k hk
   rw [Finset.mem_Ico] at hk
   exact h0 k (by omega) hk.2
 rw [← Finset.sum_Ico_consecutive _ hx hκy]
 have h1:|∑ k∈Finset.Ico x κ,pair f (cr u v (vecAt t k))|≤
   1000*(ν (segS t x y)+ epsV P (t.take x)):=by
  rcases hx.eq_or_lt with hx' | hx'
  ·rw [← hx',Finset.Ico_self,Finset.sum_empty,abs_zero]
   positivity
  have hl:(t.take κ).length=κ:=by
   rw [List.length_take]
   omega
  have h2:=hL (t.take κ) (aks_ ht κ) (by rw [hl,aa0_ t le_rfl]; exact hκn)
   x κ hx' hl.ge u v
  rw [acu_,List.take_take,min_eq_left hx] at h2
  have h3:∑ k∈Finset.Ico x κ,pair f (cr u v (vecAt (t.take κ) k))=
    ∑ k∈Finset.Ico x κ,pair f (cr u v (vecAt t k)):=by
   refine Finset.sum_congr rfl fun k hk=>?_
   rw [ab2_ t (Finset.mem_Ico.1 hk).2]
  rw [h3] at h2
  have h4:segS (t.take κ) x κ⊆ segS t x y:=by
   rintro _ ⟨k,a,b,rfl⟩
   refine ⟨k,a,by omega,?_⟩
   rw [List.take_take,min_eq_left b.le]
  have h5:=hν.mono _ _ h4
  linarith
 have h2:|∑ k∈Finset.Ico κ y,pair f (cr u v (vecAt t k))|≤
   100*(ν (segS t x y)+ epsV P (t.take x)):=by
  rcases hκy.eq_or_lt with hy' | hy'
  ·rw [hy',Finset.Ico_self,Finset.sum_empty,abs_zero]
   positivity
  rw [Finset.sum_eq_single_of_mem κ (Finset.mem_Ico.2 ⟨le_rfl,hy'⟩)]
  ·exact aeo_ ht hx hy' hy u v hW
  ·intro k hk hne
   rw [Finset.mem_Ico] at hk
   exact h0 k (by omega) hk.2
 have h3:=abs_add_le (∑ k∈Finset.Ico x κ,pair f (cr u v (vecAt t k)))
  (∑ k∈Finset.Ico κ y,pair f (cr u v (vecAt t k)))
 linarith
def aae_ (t h:Hist) (c k:ℕ):Prop:=
 c≤ h.length∧endAt h c≤ endAt t k∧(c< h.length→ endAt t (k+1)≤ endAt h (c+1))
lemma agq_ {t h:Hist} (ht:Ends t) (hh:Ends h) {c c' k:ℕ} (hk:k< t.length)
  (h1:aae_ t h c k) (h2:aae_ t h c' k):c=c':=by
 have key:∀ c c',aae_ t h c k→ aae_ t h c' k→¬ c< c':=by
  rintro c c' ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ hlt
  have e1:=a3 (by omega)
  have e2:=aaq_ hh (show c+1≤ c' from hlt) b1
  have e3:=(ht k hk).1
  omega
 have k1:=key c c' h1 h2
 have k2:=key c' c h2 h1
 omega
lemma ak0_ {t h:Hist} (ht:Ends t) (hh:Ends h) {φ:Arr}
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {c k:ℕ} (hk:k< t.length)
  (hg:aae_ t h c k) (lo hi u v:ℕ):
  pair (cr lo hi (pathVal h φ)) (cr u v (vecAt t k))=
   (-1)^ c* pair (cr lo hi (pc h φ c)) (cr u v (vecAt t k)):=by
 obtain ⟨g1,g2,g3⟩:=hg
 rw [aa6_,aa6_]
 unfold pathVal
 rw [ab4_,Finset.sum_eq_single_of_mem c (Finset.mem_range.2 (by omega)),
  aa8_]
 intro c' hc' hne
 rw [Finset.mem_range] at hc'
 rw [aa8_,ads_,mul_zero]
 intro i hi'
 have a1:=aek_ hh hφ (show c'≤ h.length by omega) i
  (Finsupp.mem_support_iff.2 hi')
 rw [aan_,aan_]
 split_ifs
 ·by_contra hv
  have a2:=acv_ ht hk hv
  rcases lt_or_gt_of_ne hne with hl | hl
  ·have a3:=a1.2 (by omega)
   have a4:=aaq_ hh (show c'+1≤ c from hl) g1
   omega
  ·have a3:=g3 (by omega)
   have a4:=aaq_ hh (show c+1≤ c' from hl) (by omega)
   omega
 ·rfl
 ·rfl
lemma aep_ (s:Finset ℕ) (q:ℕ→ Prop) [DecidablePred q]
  (hq:∀ a∈s,∀ b∈s,q a→ q b→ a=b) {e:ℝ} (he:0≤ e):
  ∑ k∈s,(if q k then e else 0)≤ e:=by
 rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
 have h:(s.filter q).card≤1:=by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hq a ha.1 b hb.1 ha.2 hb.2
 have h':((s.filter q).card:ℝ)≤1:=by exact_mod_cast h
 have:=mul_le_mul_of_nonneg_right h' he
 linarith
open Classical in
lemma ak1_ {t h:Hist} (ht:Ends t) {φ:Arr} {c p y x:ℕ}
  (hxp:x≤ p) (hy:y≤ t.length) {μ:Mass} (hμ:MassOK μ)
  (H:∀ p q,p< q→ q≤ t.length→∀ u v,
   |pair (pc h φ c) (cr u v (seg t p q))|≤1100*(μ (segS t p q)+ epsV P (t.take p)))
  (lo hi u v:ℕ):
  |∑ k∈Finset.Ico p y,(if aae_ t h c k then
    (-1)^ c* pair (cr lo hi (pc h φ c)) (cr u v (vecAt t k)) else 0)|≤
   1100*(μ (segS t x y) +
    ∑ k∈Finset.Ico p y,(if aae_ t h c k then epsV P (t.take k) else 0)):=by
 have hμ0:=hμ.nonneg (segS t x y)
 rw [← Finset.sum_filter,← Finset.sum_filter]
 set F:=(Finset.Ico p y).filter (fun k=>aae_ t h c k) with hF
 rcases F.eq_empty_or_nonempty with h0 | h0
 ·rw [h0,Finset.sum_empty,Finset.sum_empty,abs_zero]
  positivity
 have m1:=F.min'_mem h0
 have m2:=F.max'_mem h0
 set a:=F.min' h0
 set b:=F.max' h0
 have hFI:F=Finset.Ico a (b+1):=by
  ext k
  rw [Finset.mem_Ico]
  constructor
  ·intro hk
   exact ⟨F.min'_le k hk,Nat.lt_succ_of_le (F.le_max' k hk)⟩
  ·rintro ⟨h1,h2⟩
   rw [hF,Finset.mem_filter,Finset.mem_Ico] at m1 m2 ⊢
   obtain ⟨⟨p1,p2⟩,p3,p4,p5⟩:=m1
   obtain ⟨⟨q1,q2⟩,q3,q4,q5⟩:=m2
   refine ⟨⟨by omega,by omega⟩,p3,?_,?_⟩
   ·exact p4.trans (aaq_ ht h1 (by omega))
   ·intro hc
    exact (aaq_ ht (show k+1≤ b+1 by omega) (by omega)).trans (q5 hc)
 have hab:a< b+1:=Nat.lt_succ_of_le (F.min'_le b m2)
 have e1:epsV P (t.take a)≤∑ k∈F,epsV P (t.take k):=
  Finset.single_le_sum (f:=fun k=>epsV P (t.take k))
   (fun k _=>(aa1_ P (t.take k)).le) m1
 rw [hF,Finset.mem_filter,Finset.mem_Ico] at m1 m2
 have h1:∑ k∈F,(-1)^ c* pair (cr lo hi (pc h φ c)) (cr u v (vecAt t k))=
   (-1)^ c* pair (pc h φ c) (cr (max lo u) (min hi v) (seg t a (b+1))):=by
  rw [← Finset.mul_sum,hFI,← acu_,aa6_,acm_]
 rw [h1,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
 have h2:=H a (b+1) hab (by omega) (max lo u) (min hi v)
 have h3:=hμ.mono _ _ (akv_ (t:=t) (show x≤ a by omega) (show b+1≤ y by omega))
 linarith
open Classical in
lemma ak2_ {t h:Hist} (ht:Ends t) (hh:Ends h) {φ:Arr}
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {m0 r p y x:ℕ} (hr:r≤ h.length)
  (hre:endAt h r≤ m0) (hxp:x≤ p) (hy:y≤ t.length) (hp:p< y→ m0≤ endAt t p)
  {μ:ℕ→ Mass} (hμ:∀ c≤ h.length,MassOK (μ c))
  (H:∀ c≤ h.length,∀ p q,p< q→ q≤ t.length→∀ u v,
   |pair (pc h φ c) (cr u v (seg t p q))|≤1100*(μ c (segS t p q)+ epsV P (t.take p)))
  (lo hi u v:ℕ):
  |∑ k∈Finset.Ico p y,(if ∃ c,aae_ t h c k then
    pair (cr lo hi (pathVal h φ)) (cr u v (vecAt t k)) else 0)|≤
   1100*(∑ c∈Finset.Icc r h.length,μ c (segS t x y) +
    ∑ k∈Finset.Ico p y,epsV P (t.take k)):=by
 have h1:∀ k∈Finset.Ico p y,(if ∃ c,aae_ t h c k then
    pair (cr lo hi (pathVal h φ)) (cr u v (vecAt t k)) else 0)=
   ∑ c∈Finset.Icc r h.length,(if aae_ t h c k then
    (-1)^ c* pair (cr lo hi (pc h φ c)) (cr u v (vecAt t k)) else 0):=by
  intro k hk
  rw [Finset.mem_Ico] at hk
  split_ifs with hc
  ·obtain ⟨c,hc⟩:=hc
   have hrc:r≤ c:=by
    by_contra hlt
    have a1:=hc.2.2 (by omega)
    have a2:=aaq_ hh (show c+1≤ r by omega) hr
    have a3:=hp (by omega)
    have a4:=aaq_ ht hk.1 (by omega)
    have a5:=(ht k (by omega)).1
    omega
   rw [Finset.sum_eq_single_of_mem c (Finset.mem_Icc.2 ⟨hrc,hc.1⟩),if_pos hc,
    ak0_ ht hh hφ (by omega) hc]
   intro c' _ hne
   exact if_neg fun hc'=>hne (agq_ ht hh (by omega) hc' hc)
  ·push Not at hc
   exact (Finset.sum_eq_zero fun c _=>if_neg (hc c)).symm
 rw [Finset.sum_congr rfl h1,Finset.sum_comm]
 have h2:∀ c∈Finset.Icc r h.length,
   |∑ k∈Finset.Ico p y,(if aae_ t h c k then
    (-1)^ c* pair (cr lo hi (pc h φ c)) (cr u v (vecAt t k)) else 0)|≤
   1100*(μ c (segS t x y) +
    ∑ k∈Finset.Ico p y,(if aae_ t h c k then epsV P (t.take k) else 0)):=by
  intro c hc
  rw [Finset.mem_Icc] at hc
  exact ak1_ ht hxp hy (hμ c hc.2) (H c hc.2) lo hi u v
 refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h2)).trans ?_
 rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.Icc r h.length)]
 have h3:∑ k∈Finset.Ico p y,∑ c∈Finset.Icc r h.length,
   (if aae_ t h c k then epsV P (t.take k) else 0)≤
   ∑ k∈Finset.Ico p y,epsV P (t.take k):=by
  refine Finset.sum_le_sum fun k hk=>?_
  rw [Finset.mem_Ico] at hk
  exact aep_ _ (fun c=>aae_ t h c k)
   (fun a _ b _ ha hb=>agq_ ht hh (by omega) ha hb) (aa1_ P _).le
 linarith
open Classical in
lemma ak3_ {t h:Hist} (ht:Ends t) {r p y:ℕ} (hy:y≤ t.length)
  {g:ℕ→ℝ} (hg:∀ c≤ h.length,0≤ g c):
  ∑ k∈Finset.Ico p y,(if ∃ c,aae_ t h c k then 0 else
   ∑ c∈(Finset.Icc r h.length).filter (fun c=>endAt h c< endAt t (k+1)∧
    (c< h.length→ endAt t k< endAt h (c+1))),g c)≤
   2*∑ c∈Finset.Icc r h.length,g c:=by
 have h1:∀ k∈Finset.Ico p y,(if ∃ c,aae_ t h c k then 0 else
   ∑ c∈(Finset.Icc r h.length).filter (fun c=>endAt h c< endAt t (k+1)∧
    (c< h.length→ endAt t k< endAt h (c+1))),g c)≤
   ∑ c∈Finset.Icc r h.length,
    ((if endAt t k< endAt h c∧endAt h c< endAt t (k+1) then g c else 0) +
    (if endAt t k< endAt h (c+1)∧endAt h (c+1)< endAt t (k+1) then g c else 0)):=by
  intro k hk
  split_ifs with hc
  ·refine Finset.sum_nonneg fun c hc=>?_
   have:=hg c (Finset.mem_Icc.1 hc).2
   split_ifs <;> linarith
  ·push Not at hc
   rw [Finset.sum_filter]
   refine Finset.sum_le_sum fun c hcm=>?_
   have hcl:=(Finset.mem_Icc.1 hcm).2
   have h0:=hg c hcl
   have hb:=hc c
   unfold aae_ at hb
   by_cases hw:endAt h c< endAt t (k+1)∧(c< h.length→ endAt t k< endAt h (c+1))
   ·rw [if_pos hw]
    by_cases h2:endAt t k< endAt h c
    ·rw [if_pos ⟨h2,hw.1⟩]
     split_ifs <;> linarith
    ·have h3:c< h.length∧endAt h (c+1)< endAt t (k+1):=by
      by_contra hn
      refine hb ⟨hcl,not_lt.1 h2,fun hl=>?_⟩
      by_contra hm
      exact hn ⟨hl,not_le.1 hm⟩
     rw [if_pos (show endAt t k< endAt h (c+1)∧endAt h (c+1)< endAt t (k+1) from
      ⟨hw.2 h3.1,h3.2⟩)]
     split_ifs <;> linarith
   ·rw [if_neg hw]
    split_ifs <;> linarith
 refine (Finset.sum_le_sum h1).trans ?_
 rw [Finset.sum_comm,Finset.mul_sum]
 refine Finset.sum_le_sum fun c hc=>?_
 have h0:=hg c (Finset.mem_Icc.1 hc).2
 have huni:∀ E:ℕ,∀ a∈Finset.Ico p y,∀ b∈Finset.Ico p y,
   (endAt t a< E∧E< endAt t (a+1))→(endAt t b< E∧E< endAt t (b+1))→ a=b:=by
  intro E a ha b hb h2 h3
  rw [Finset.mem_Ico] at ha hb
  rcases lt_trichotomy a b with hl | hl | hl
  ·have:=aaq_ ht (show a+1≤ b from hl) (by omega)
   omega
  ·exact hl
  ·have:=aaq_ ht (show b+1≤ a from hl) (by omega)
   omega
 rw [Finset.sum_add_distrib]
 have h2:=aep_ (Finset.Ico p y)
  (fun k=>endAt t k< endAt h c∧endAt h c< endAt t (k+1)) (huni _) h0
 have h3:=aep_ (Finset.Ico p y)
  (fun k=>endAt t k< endAt h (c+1)∧endAt h (c+1)< endAt t (k+1)) (huni _) h0
 linarith
open Classical in
lemma ak4_ {D:PD} (hD:D.Syn P)
  (hp:∀ b< D.N,∀ c≤(D.h b).length,
   ∃ n,Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))
  {t:Hist} (ht:t∈VTree P) {k x y:ℕ} (hxk:x≤ k) (hky:k< y) (hy:y≤ t.length)
  (hm:D.m0≤ endAt t k) (u v:ℕ):
  |∑ b∈Finset.range D.N,(if ∃ c,aae_ t (D.h b) c k then 0 else
    D.a b* pair (cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b))) (cr u v (vecAt t k)))|≤
   100*(∑ b∈Finset.range D.N,(if ∃ c,aae_ t (D.h b) c k then 0 else
    ∑ c∈(Finset.Icc (D.r b) (D.h b).length).filter (fun c=>
     endAt (D.h b) c< endAt t (k+1)∧
     (c< (D.h b).length→ endAt t k< endAt (D.h b) (c+1))),
     |D.a b| * D.μ b c (segS t x y))+ epsV P (t.take k)):=by
 have hE:=adr_ ht
 have hk:k< t.length:=by omega
 set B:=(Finset.range D.N).filter (fun b=>¬ ∃ c,aae_ t (D.h b) c k) with hB
 have hBN:∀ b∈B,b< D.N:=by
  intro b hb
  rw [hB,Finset.mem_filter,Finset.mem_range] at hb
  exact hb.1
 obtain ⟨n,ν',hW,hν⟩:=akr_ hD hp B hBN (endAt t k) (endAt t (k+1)) hm (hE k hk).1
 have h1:=agn_ ht hk u v hW
 have h2:∀ G:Arr,pair (cr (endAt t k) (endAt t (k+1)) G) (cr u v (vecAt t k))=
   pair G (cr u v (vecAt t k)):=by
  intro G
  refine aei_ fun i hi=>?_
  exact (hE k hk).2 i (acn_ hi).1
 rw [h2,ab4_] at h1
 have h3:∑ b∈Finset.range D.N,(if ∃ c,aae_ t (D.h b) c k then 0 else
    D.a b* pair (cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b))) (cr u v (vecAt t k)))=
   ∑ b∈B,pair (D.a b• cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b)))
    (cr u v (vecAt t k)):=by
  rw [hB,Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [ite_not,aa8_]
 rw [h3]
 refine h1.trans ?_
 have h4:=hν {t.take k}
 have h5:∑ b∈B,∑ c∈(Finset.Icc (D.r b) (D.h b).length).filter (fun c=>
    endAt (D.h b) c< endAt t (k+1)∧
    (c< (D.h b).length→ endAt t k< endAt (D.h b) (c+1))),
    |D.a b| * D.μ b c {t.take k}≤
   ∑ b∈B,∑ c∈(Finset.Icc (D.r b) (D.h b).length).filter (fun c=>
    endAt (D.h b) c< endAt t (k+1)∧
    (c< (D.h b).length→ endAt t k< endAt (D.h b) (c+1))),
    |D.a b| * D.μ b c (segS t x y):=by
  refine Finset.sum_le_sum fun b hb=>Finset.sum_le_sum fun c hc=>?_
  rw [Finset.mem_filter,Finset.mem_Icc] at hc
  obtain ⟨n',hn'⟩:=hp b (hBN b hb) c hc.1.2
  exact mul_le_mul_of_nonneg_left ((aah_ hn').mono _ _ (ago_ hxk hky))
   (abs_nonneg _)
 have h6:∑ b∈B,∑ c∈(Finset.Icc (D.r b) (D.h b).length).filter (fun c=>
     endAt (D.h b) c< endAt t (k+1)∧
     (c< (D.h b).length→ endAt t k< endAt (D.h b) (c+1))),
     |D.a b| * D.μ b c (segS t x y)=
   ∑ b∈Finset.range D.N,(if ∃ c,aae_ t (D.h b) c k then 0 else
    ∑ c∈(Finset.Icc (D.r b) (D.h b).length).filter (fun c=>
     endAt (D.h b) c< endAt t (k+1)∧
     (c< (D.h b).length→ endAt t k< endAt (D.h b) (c+1))),
     |D.a b| * D.μ b c (segS t x y)):=by
  rw [hB,Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [ite_not]
 rw [← h6]
 linarith
open Classical in
lemma ak5_ (D:PD) (ν:Mass) (hD:D.Syn P)
  (hp:∀ b< D.N,∀ c≤(D.h b).length,
   (∃ n,Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))∧
   seg_Q P (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c))
  (hν:MassOK ν) (hle:∀ S,D.mass S≤ν S) (hW:∃ n,Wn P n none D.val ν):
  seg_Q P none D.val ν:=by
 intro t ht x y hxy hy u v
 have hE:=adr_ ht
 have hpos:=aa1_ P (t.take x)
 have hν0:=hν.nonneg (segS t x y)
 obtain ⟨n,hW⟩:=hW
 show _≤(1500:ℝ)*_
 have hμ:∀ b< D.N,∀ c≤(D.h b).length,MassOK (D.μ b c):=fun b hb c hc=>
  (hp b hb c hc).1.elim fun _ h=>aah_ h
 have hk0:∃ k0,x≤ k0∧k0≤ y∧(∀ k,x≤ k→ k< k0→ endAt t (k+1)≤ D.m0)∧
   (k0< y→ D.m0< endAt t (k0+1)):=by
  have hex:∃ k,x≤ k∧(k< y→ D.m0< endAt t (k+1)):=
   ⟨y,hxy.le,fun h=>absurd h (lt_irrefl y)⟩
  refine ⟨Nat.find hex,(Nat.find_spec hex).1,?_,?_,(Nat.find_spec hex).2⟩
  ·exact Nat.find_min' hex ⟨hxy.le,fun h=>absurd h (lt_irrefl y)⟩
  ·intro k h1 h2
   by_contra hc
   exact Nat.find_min hex h2 ⟨h1,fun _=>not_le.1 hc⟩
 obtain ⟨k0,hxk,hky,hz,hm⟩:=hk0
 have hval:∀ k,pair D.val (cr u v (vecAt t k))=∑ b∈Finset.range D.N,
   D.a b* pair (cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b))) (cr u v (vecAt t k)):=by
  intro k
  unfold PD.val
  rw [ab4_]
  exact Finset.sum_congr rfl fun b _=>aa8_ _ _ _
 have hz':∑ k∈Finset.Ico x k0,pair D.val (cr u v (vecAt t k))=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw [Finset.mem_Ico] at hk
  rw [hval]
  refine Finset.sum_eq_zero fun b hb=>?_
  rw [Finset.mem_range] at hb
  rw [ads_,mul_zero]
  intro i hi
  rw [aan_] at hi ⊢
  split_ifs at hi with hi1
  ·split_ifs
   ·by_contra hv
    have a1:=acv_ hE (show k< t.length by omega) hv
    have a2:=hz k hk.1 hk.2
    have a3:=hD.lo_ge b hb
    omega
   ·rfl
  ·exact absurd rfl hi
 rw [acu_,← Finset.sum_Ico_consecutive _ hxk hky,hz',zero_add]
 rcases hky.eq_or_lt with hky' | hky'
 ·rw [hky',Finset.Ico_self,Finset.sum_empty,abs_zero]
  positivity
 rw [Finset.sum_eq_sum_Ico_succ_bot hky']
 have hm':=hm hky'
 have h1:=aeo_ ht hxk hky' hy u v hW
 set V:ℕ→ℕ→ℝ:=fun b k=>
  pair (cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b))) (cr u v (vecAt t k)) with hV
 set E:=∑ k∈Finset.Ico (k0+1) y,epsV P (t.take k) with hEdef
 have hE0:0≤ E:=Finset.sum_nonneg fun k _=>(aa1_ P _).le
 have hEN:((D.m0:ℝ)+1)* E≤1/2^9* epsV P (t.take x):=by
  refine akt_ P hE (show x< k0+1 by omega) hy fun _=>?_
  have:(D.m0:ℝ)≤ endAt t (k0+1):=by exact_mod_cast hm'.le
  linarith
 have hmass:D.mass (segS t x y)=∑ b∈Finset.range D.N,
   |D.a b| *∑ c∈Finset.Icc (D.r b) (D.h b).length,D.μ b c (segS t x y):=by
  unfold PD.mass
  exact Finset.sum_congr rfl fun b _=>(Finset.mul_sum _ _ _).symm
 have hsplit:∑ k∈Finset.Ico (k0+1) y,pair D.val (cr u v (vecAt t k))=
   ∑ b∈Finset.range D.N,D.a b*∑ k∈Finset.Ico (k0+1) y,
    (if ∃ c,aae_ t (D.h b) c k then V b k else 0) +
   ∑ k∈Finset.Ico (k0+1) y,∑ b∈Finset.range D.N,
    (if ∃ c,aae_ t (D.h b) c k then 0 else D.a b* V b k):=by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.range D.N),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [hval,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _=>?_
  split_ifs
  ·rw [add_zero]
  ·rw [mul_zero,zero_add]
 have hgood:|∑ b∈Finset.range D.N,D.a b*∑ k∈Finset.Ico (k0+1) y,
    (if ∃ c,aae_ t (D.h b) c k then V b k else 0)|≤
   1100*(D.mass (segS t x y)+1/2^9* epsV P (t.take x)):=by
  have g1:∀ b∈Finset.range D.N,|D.a b*∑ k∈Finset.Ico (k0+1) y,
    (if ∃ c,aae_ t (D.h b) c k then V b k else 0)|≤
    1100*(|D.a b| *∑ c∈Finset.Icc (D.r b) (D.h b).length,D.μ b c (segS t x y)) +
     1100* E:=by
   intro b hb
   rw [Finset.mem_range] at hb
   have g2:=ak2_ (P:=P) hE (hD.node b hb).1 (hD.last b hb) (hD.r_le b hb)
    (hD.r_end b hb) (show x≤ k0+1 by omega) hy (fun _=>hm'.le) (hμ b hb)
    (fun c hc p q hpq hq u v=>(hp b hb c hc).2 t ht p q hpq hq u v)
    (D.lo b) (D.hi b) u v
   rw [abs_mul]
   have g3:=mul_le_mul_of_nonneg_left g2 (abs_nonneg (D.a b))
   have g4:=mul_le_mul_of_nonneg_right (hD.a_le b hb) hE0
   refine g3.trans ?_
   rw [← hEdef]
   linarith
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum g1)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← hmass,Finset.sum_const,Finset.card_range,
   nsmul_eq_mul]
  have g5:(D.N:ℝ)≤ D.m0+1:=by exact_mod_cast hD.N_le
  have g6:=mul_le_mul_of_nonneg_right g5 hE0
  linarith
 have hbad:|∑ k∈Finset.Ico (k0+1) y,∑ b∈Finset.range D.N,
    (if ∃ c,aae_ t (D.h b) c k then 0 else D.a b* V b k)|≤
   100*(2* D.mass (segS t x y)+1/2^9* epsV P (t.take x)):=by
  have g1:∀ k∈Finset.Ico (k0+1) y,|∑ b∈Finset.range D.N,
    (if ∃ c,aae_ t (D.h b) c k then 0 else D.a b* V b k)|≤
    100*(∑ b∈Finset.range D.N,(if ∃ c,aae_ t (D.h b) c k then 0 else
    ∑ c∈(Finset.Icc (D.r b) (D.h b).length).filter (fun c=>
     endAt (D.h b) c< endAt t (k+1)∧
     (c< (D.h b).length→ endAt t k< endAt (D.h b) (c+1))),
     |D.a b| * D.μ b c (segS t x y))+ epsV P (t.take k)):=by
   intro k hk
   rw [Finset.mem_Ico] at hk
   refine ak4_ hD (fun b hb c hc=>(hp b hb c hc).1) ht (by omega) hk.2 hy ?_ u v
   exact hm'.le.trans (aaq_ hE hk.1 (by omega))
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum g1)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_comm,← hEdef]
  have g2:∀ b∈Finset.range D.N,∑ k∈Finset.Ico (k0+1) y,
    (if ∃ c,aae_ t (D.h b) c k then 0 else
    ∑ c∈(Finset.Icc (D.r b) (D.h b).length).filter (fun c=>
     endAt (D.h b) c< endAt t (k+1)∧
     (c< (D.h b).length→ endAt t k< endAt (D.h b) (c+1))),
     |D.a b| * D.μ b c (segS t x y))≤
    2*(|D.a b| *∑ c∈Finset.Icc (D.r b) (D.h b).length,D.μ b c (segS t x y)):=by
   intro b hb
   rw [Finset.mem_range] at hb
   rw [Finset.mul_sum (Finset.Icc (D.r b) (D.h b).length)]
   exact ak3_ hE hy (g:=fun c=>|D.a b| * D.μ b c (segS t x y))
    fun c hc=>mul_nonneg (abs_nonneg _) ((hμ b hb c hc).nonneg _)
  have g3:=Finset.sum_le_sum g2
  rw [← Finset.mul_sum,← hmass] at g3
  have g4:E≤((D.m0:ℝ)+1)* E:=by
   have:(0:ℝ)≤ D.m0* E:=mul_nonneg (Nat.cast_nonneg _) hE0
   linarith
  linarith
 rw [hsplit]
 have hle':=hle (segS t x y)
 have t1:=abs_add_le (pair D.val (cr u v (vecAt t k0)))
  (∑ b∈Finset.range D.N,D.a b*∑ k∈Finset.Ico (k0+1) y,
    (if ∃ c,aae_ t (D.h b) c k then V b k else 0) +
   ∑ k∈Finset.Ico (k0+1) y,∑ b∈Finset.range D.N,
    (if ∃ c,aae_ t (D.h b) c k then 0 else D.a b* V b k))
 have t2:=abs_add_le (∑ b∈Finset.range D.N,D.a b*∑ k∈Finset.Ico (k0+1) y,
   (if ∃ c,aae_ t (D.h b) c k then V b k else 0))
  (∑ k∈Finset.Ico (k0+1) y,∑ b∈Finset.range D.N,
   (if ∃ c,aae_ t (D.h b) c k then 0 else D.a b* V b k))
 norm_num at hgood hbad
 linarith
theorem aeq_ {t:Hist} (ht:t∈VTree P) {x y:ℕ} (hxy:x< y) (hy:y≤ t.length)
  (u v:ℕ) {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  |pair f (cr u v (seg t x y))|≤1500*(ν (segS t x y)+ epsV P (t.take x)):=by
 have hQ:seg_Q P w f ν:=by
  refine acr_ (Q:=seg_Q P) ?_ ?_ ?_ ?_ h
  ·exact fun i e ν he hν=>akx_ i e ν he hν
  ·intro N c w f νs ν hc0 hc1 hi _ hle
   exact aky_ N c w f νs ν hc0 hc1 (fun i hiN=>(hi i hiN).2)
    (fun i hiN=>(hi i hiN).1.elim fun _ h=>aah_ h) hle
  ·intro n j N p w f νs _ _ _ _ hW hL
   exact akz_ n j _ _ hW hL
  ·intro D ν hD hp hν hle hW
   exact ak5_ D ν hD hp hν hle hW
 have h1:=hQ t ht x y hxy hy u v
 have h2:=(aah_ h).nonneg (segS t x y)
 have h3:=aa1_ P (t.take x)
 exact h1.trans (mul_le_mul_of_nonneg_right (agp_ w) (by linarith))
end SegMod
section TreeMod
theorem aax_ (p:ℕ→ Entry) (k:ℕ):(pre p k).length=k:=by
 simp [pre]
theorem acw_ (p:ℕ→ Entry) (k n:ℕ) (h:k≤ n):(pre p n).take k=pre p k:=by
 apply List.ext_getElem
 ·simp [pre,h]
 ·intro i h1 h2
  simp [pre]
theorem ak6_ (C:Set Hist) (hC:∀ z∈C,∀ z'∈C,z <+: z'∨ z' <+: z)
  (hi:C.Infinite):
  ∃ p:ℕ→ Entry,(∀ z∈C,z=pre p z.length)∧∀ n,∃ z∈C,n< z.length:=by
 have hu:∀ n,∃ z∈C,n< z.length:=by
  intro n
  by_contra hcon
  push Not at hcon
  apply hi
  have h1:(List.length '' C).Finite:=by
   apply (Set.finite_Iic n).subset
   rintro _ ⟨z,hz,rfl⟩
   exact hcon z hz
  refine h1.of_finite_image ?_
  intro z hz z' hz' hzz
  rcases hC z hz z' hz' with h | h
  ·exact h.eq_of_length hzz
  ·exact (h.eq_of_length hzz.symm).symm
 choose Z hZ hZl using hu
 refine ⟨fun k=>(Z k)[k]'(hZl k),?_,fun n=>⟨Z n,hZ n,hZl n⟩⟩
 intro z hz
 apply List.ext_getElem
 ·simp [pre]
 ·intro i h1 h2
  simp only [pre,List.getElem_map,List.getElem_range]
  rcases hC z hz (Z i) (hZ i) with h | h
  ·exact h.getElem h1
  ·exact (h.getElem (hZl i)).symm
theorem agr_ (M:Set Hist) (hM:∀ s t:Hist,s <+: t→ t∈M→ s∈M) (K:ℕ)
  (hK:∀ Q:Finset Hist,(∀ y∈Q,y∈M)→
   (∀ y∈Q,∀ y'∈Q,y≠ y'→¬ y <+: y')→ Q.card≤ K):
  ∃ (Br:Finset (ℕ→ Entry)) (Nb:Finset Hist),(∀ p∈Br,∀ k,pre p k∈M)∧
   ∀ y∈M,(∃ p∈Br,∃ k,y=pre p k)∨ y∈Nb:=by
 classical
 obtain ⟨Q,hQM,hQa,hQmax⟩:∃ Q:Finset Hist,(∀ y∈Q,y∈M)∧
   (∀ y∈Q,∀ y'∈Q,y≠ y'→¬ y <+: y')∧
   ∀ Q':Finset Hist,(∀ y∈Q',y∈M)→
    (∀ y∈Q',∀ y'∈Q',y≠ y'→¬ y <+: y')→ Q'.card≤ Q.card:=by
  let A:Set ℕ:={n | ∃ Q:Finset Hist,(∀ y∈Q,y∈M)∧
   (∀ y∈Q,∀ y'∈Q,y≠ y'→¬ y <+: y')∧Q.card=n}
  have hA0:A.Nonempty:=⟨0,∅,by simp,by simp,by simp⟩
  have hAb:BddAbove A:=by
   refine ⟨K,?_⟩
   rintro n ⟨Q,h1,h2,rfl⟩
   exact hK Q h1 h2
  obtain ⟨Q,h1,h2,h3⟩:=Nat.sSup_mem hA0 hAb
  refine ⟨Q,h1,h2,?_⟩
  intro Q' h1' h2'
  rw [h3]
  exact le_csSup hAb ⟨Q',h1',h2',rfl⟩
 have hch:∀ y∈Q,∀ z∈M,∀ z'∈M,y <+: z→ y <+: z'→ z <+: z'∨ z' <+: z:=by
  intro y hy z hz z' hz' hyz hyz'
  by_contra hcon
  push Not at hcon
  obtain ⟨hn1,hn2⟩:=hcon
  have hout:∀ w,y <+: w→∀ q∈Q.erase y,¬ q <+: w∧¬ w <+: q:=by
   intro w hw q hq
   obtain ⟨hqy,hqQ⟩:=Finset.mem_erase.mp hq
   refine ⟨fun h=>?_,fun h=>hQa y hy q hqQ (Ne.symm hqy) (hw.trans h)⟩
   rcases List.prefix_or_prefix_of_prefix hw h with h' | h'
   ·exact hQa y hy q hqQ (Ne.symm hqy) h'
   ·exact hQa q hqQ y hy hqy h'
  have hz1:z'∉ Q.erase y:=fun h=>(hout z' hyz' z' h).1 (List.prefix_refl _)
  have hz2:z∉ insert z' (Q.erase y):=by
   intro h
   rcases Finset.mem_insert.mp h with h | h
   ·exact hn1 (h ▸ List.prefix_refl _)
   ·exact (hout z hyz z h).1 (List.prefix_refl _)
  have hcard:=hQmax (insert z (insert z' (Q.erase y))) (by
   intro w hw
   rcases Finset.mem_insert.mp hw with rfl | hw
   ·exact hz
   rcases Finset.mem_insert.mp hw with rfl | hw
   ·exact hz'
   ·exact hQM w (Finset.mem_of_mem_erase hw)) (by
   intro w hw w' hw' hne
   rcases Finset.mem_insert.mp hw with h1 | hw
   ·rcases Finset.mem_insert.mp hw' with h2 | hw'
    ·exact absurd (h1.trans h2.symm) hne
    rcases Finset.mem_insert.mp hw' with h2 | hw'
    ·rw [h1,h2]; exact hn1
    ·rw [h1]; exact (hout z hyz w' hw').2
   rcases Finset.mem_insert.mp hw with h1 | hw
   ·rcases Finset.mem_insert.mp hw' with h2 | hw'
    ·rw [h1,h2]; exact hn2
    rcases Finset.mem_insert.mp hw' with h2 | hw'
    ·exact absurd (h1.trans h2.symm) hne
    ·rw [h1]; exact (hout z' hyz' w' hw').2
   ·rcases Finset.mem_insert.mp hw' with h2 | hw'
    ·rw [h2]; exact (hout z hyz w hw).1
    rcases Finset.mem_insert.mp hw' with h2 | hw'
    ·rw [h2]; exact (hout z' hyz' w hw).1
    ·exact hQa w (Finset.mem_of_mem_erase hw) w' (Finset.mem_of_mem_erase hw') hne)
  rw [Finset.card_insert_of_notMem hz2,Finset.card_insert_of_notMem hz1,
   Finset.card_erase_of_mem hy] at hcard
  have:=Finset.card_pos.mpr ⟨y,hy⟩
  omega
 have hcomp:∀ z∈M,∃ y∈Q,z <+: y∨ y <+: z:=by
  intro z hz
  by_contra hcon
  push Not at hcon
  have hzQ:z∉ Q:=fun h=>(hcon z h).1 (List.prefix_refl _)
  have hcard:=hQmax (insert z Q) (by
   intro w hw
   rcases Finset.mem_insert.mp hw with rfl | hw
   ·exact hz
   ·exact hQM w hw) (by
   intro w hw w' hw' hne
   rcases Finset.mem_insert.mp hw with h1 | hw
   ·rcases Finset.mem_insert.mp hw' with h2 | hw'
    ·exact absurd (h1.trans h2.symm) hne
    ·rw [h1]; exact (hcon w' hw').1
   ·rcases Finset.mem_insert.mp hw' with h2 | hw'
    ·rw [h2]; exact (hcon w hw).2
    ·exact hQa w hw w' hw' hne)
  rw [Finset.card_insert_of_notMem hzQ] at hcard
  omega
 have hone:∀ y:Hist,∃ (B:Finset (ℕ→ Entry)) (N:Finset Hist),y∈Q→
   (∀ p∈B,∀ k,pre p k∈M)∧
   ∀ z∈M,y <+: z→(∃ p∈B,∃ k,z=pre p k)∨ z∈N:=by
  intro y
  by_cases hf:{z | z∈M∧y <+: z}.Finite
  ·refine ⟨∅,hf.toFinset,fun _=>⟨by simp,?_⟩⟩
   intro z hz hyz
   right
   rw [Set.Finite.mem_toFinset]
   exact ⟨hz,hyz⟩
  ·by_cases hy:y∈Q
   ·obtain ⟨p,hp1,hp2⟩:=ak6_ {z | z∈M∧y <+: z}
     (fun z hz z' hz'=>hch y hy z hz.1 z' hz'.1 hz.2 hz'.2) hf
    refine ⟨{p},∅,fun _=>⟨?_,?_⟩⟩
    ·intro q hq k
     rw [Finset.mem_singleton] at hq
     subst hq
     obtain ⟨z,hz,hzl⟩:=hp2 k
     refine hM _ z ?_ hz.1
     rw [← acw_ q k z.length hzl.le,← hp1 z hz]
     exact List.take_prefix _ _
    ·intro z hz hyz
     exact Or.inl ⟨p,Finset.mem_singleton_self p,z.length,hp1 z ⟨hz,hyz⟩⟩
   ·exact ⟨∅,∅,fun h=>absurd h hy⟩
 choose B N hBN using hone
 refine ⟨Q.biUnion B,Q.biUnion N ∪ Q.biUnion fun y=>y.inits.toFinset,?_,?_⟩
 ·intro p hp k
  obtain ⟨y,hy,hpy⟩:=Finset.mem_biUnion.mp hp
  exact (hBN y hy).1 p hpy k
 ·intro z hz
  obtain ⟨y,hy,h | h⟩:=hcomp z hz
  ·right
   refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,hy,?_⟩)
   rw [List.mem_toFinset,List.mem_inits]
   exact h
  ·rcases (hBN y hy).2 z hz h with ⟨p,hp,k,hk⟩ | h'
   ·exact Or.inl ⟨p,Finset.mem_biUnion.mpr ⟨y,hy,hp⟩,k,hk⟩
   ·exact Or.inr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨y,hy,h'⟩))
theorem ak7_ (t:Hist) (k:ℕ):endAt (t.take k) k=endAt t k:=by
 cases k with
 | zero=>rfl
 | succ k=>simp [endAt,List.getD_eq_getElem?_getD,List.getElem?_take]
theorem ags_ (V:Set Hist) (hV:∀ s t:Hist,s <+: t→ t∈V→ s∈V)
  (hE:∀ t∈V,Ends t) (c:ℕ→ Hist→ℝ) (hc:∀ l y y',y <+: y'→ c l y'≤ c l y)
  (lo hi:ℕ→ℕ) (hlh:∀ l,lo l< hi l) (hhl:∀ l l',l< l'→ hi l≤ lo l')
  (Br:Set (ℕ→ Entry)) (l0:ℕ) (τ:ℝ)
  (h1:∀ l l',l0< l→ l< l'→∀ y∈V,endAt y y.length≤ lo l→τ≤ c l y→τ≤ c l' y→
   (∃ p∈Br,∃ k,y=pre p k)∨∀ l'',l0< l''→ endAt y y.length≤ lo l'')
  (t:Hist) (ht:t∈V) (Lm:ℕ):
  ∃ κ≤ t.length,∃ lam e1 e2:ℕ,
   (∀ l,l0< l→ l< lam→ hi l≤ endAt t κ→∃ p∈Br,t.take κ=pre p κ)∧
   (∀ l,l0< l→ l< lam→ l≠ e1→ hi l≤ endAt t κ∨
    (endAt t κ≤ lo l∧(κ< t.length→ hi l≤ endAt t (κ+1))))∧
   (∀ l,l0< l→ lam< l→ l< Lm→ l≠ e2→ c l (hAt t (lo l))<τ):=by
 classical
 let Big:Finset ℕ:=(Finset.range Lm).filter fun l=>l0< l∧τ≤ c l (hAt t (lo l))
 have hBig:∀ l,l∈Big↔ l< Lm∧l0< l∧τ≤ c l (hAt t (lo l)):=by
  intro l
  simp only [Big,Finset.mem_filter,Finset.mem_range]
 by_cases hne:Big.Nonempty
 swap
 ·refine ⟨0,Nat.zero_le _,l0,0,0,?_,?_,?_⟩
  ·intro l h2 h3; omega
  ·intro l h2 h3; omega
  ·intro l h2 _ h4 _
   by_contra hcon
   exact hne ⟨l,(hBig l).mpr ⟨h4,h2,not_lt.mp hcon⟩⟩
 obtain ⟨e2,he2,hmax⟩:∃ e∈Big,∀ l∈Big,l≤ e:=
  ⟨Big.max' hne,Big.max'_mem hne,fun l hl=>Big.le_max' l hl⟩
 by_cases hne':(Big.erase e2).Nonempty
 swap
 ·refine ⟨0,Nat.zero_le _,l0,0,e2,?_,?_,?_⟩
  ·intro l h2 h3; omega
  ·intro l h2 h3; omega
  ·intro l h2 _ h4 h5
   by_contra hcon
   exact hne' ⟨l,Finset.mem_erase.mpr ⟨h5,(hBig l).mpr ⟨h4,h2,not_lt.mp hcon⟩⟩⟩
 obtain ⟨lam,hlam,hmax'⟩:∃ e∈Big.erase e2,∀ l∈Big.erase e2,l≤ e:=
  ⟨_,(Big.erase e2).max'_mem hne',fun l hl=>(Big.erase e2).le_max' l hl⟩
 obtain ⟨hl2,hlB⟩:=Finset.mem_erase.mp hlam
 have hlt:lam< e2:=lt_of_le_of_ne (hmax lam hlB) hl2
 obtain ⟨-,hl0,hτ1⟩:=(hBig lam).mp hlB
 obtain ⟨-,-,hτ2⟩:=(hBig e2).mp he2
 obtain ⟨κ,hκ⟩:∃ κ,κ=Nat.findGreatest (fun k=>endAt t k≤ lo lam) t.length:=⟨_,rfl⟩
 have hκl:κ≤ t.length:=hκ ▸ Nat.findGreatest_le _
 have hκe:endAt t κ≤ lo lam:=by
  rw [hκ]
  exact Nat.findGreatest_spec (P:=fun k=>endAt t k≤ lo lam) (Nat.zero_le _)
   (Nat.zero_le _)
 have hκs:κ< t.length→ lo lam< endAt t (κ+1):=by
  intro h
  have:=Nat.findGreatest_is_greatest (P:=fun k=>endAt t k≤ lo lam) (n:=t.length)
   (k:=κ+1) (by omega) h
  exact not_le.mp this
 have hy:hAt t (lo lam)=t.take κ:=by rw [hAt,← hκ]
 have hyl:(t.take κ).length=κ:=by rw [List.length_take]; omega
 have hye:endAt (t.take κ) (t.take κ).length=endAt t κ:=by
  rw [hyl,ak7_]
 have hle:lo lam≤ lo e2:=(hlh lam).le.trans (hhl lam e2 hlt)
 have hpre:t.take κ <+: hAt t (lo e2):=by
  rw [hAt]
  apply List.take_prefix_take_left
  exact Nat.le_findGreatest hκl (hκe.trans hle)
 rw [hy] at hτ1
 have hdich:=h1 lam e2 hl0 hlt (t.take κ) (hV _ t (List.take_prefix _ _) ht)
  (hye ▸ hκe) hτ1 (hτ2.trans (hc e2 _ _ hpre))
 rw [hye] at hdich
 obtain ⟨e1,he1⟩:∃ e1,∀ l,l0< l→ l< lam→ l≠ e1→
   ¬ (lo l< endAt t κ∧endAt t κ< hi l):=by
  by_cases hex:∃ l,lo l< endAt t κ∧endAt t κ< hi l
  ·obtain ⟨e,h2,h3⟩:=hex
   refine ⟨e,fun l _ _ hle' ⟨h4,h5⟩=>?_⟩
   rcases lt_or_gt_of_ne hle' with h | h
   ·have:=hhl l e h; omega
   ·have:=hhl e l h; omega
  ·exact ⟨0,fun l _ _ _ h=>hex ⟨l,h⟩⟩
 refine ⟨κ,hκl,lam,e1,e2,?_,?_,?_⟩
 ·intro l h2 h3 h4
  rcases hdich with ⟨p,hp,k,hk⟩ | h
  ·refine ⟨p,hp,?_⟩
   have hkκ:k=κ:=by rw [← hyl,hk,aax_]
   rw [hk,hkκ]
  ·have:=h l h2
   have:=hlh l
   omega
 ·intro l h2 h3 h4
  have h5:=he1 l h2 h3 h4
  by_cases h6:hi l≤ endAt t κ
  ·exact Or.inl h6
  ·refine Or.inr ⟨by omega,fun h7=>?_⟩
   have:=hκs h7
   have:=hhl l lam h3
   omega
 ·intro l h2 h3 h4 h5
  by_contra hcon
  have:=hmax' l (Finset.mem_erase.mpr ⟨h5,(hBig l).mpr ⟨h4,h2,not_lt.mp hcon⟩⟩)
  omega
end TreeMod
section LegalMod
variable {P:Par}
lemma adt_ {G z z':Arr} {lo hi:ℕ} (hG:∀ i∈G.support,lo≤ i∧i< hi)
  (h:∀ i,lo≤ i→ i< hi→ z i=z' i):pair G z=pair G z':=by
 rw [aar_ z (Finset.Subset.refl _),aar_ z' (Finset.Subset.refl _)]
 exact Finset.sum_congr rfl fun i hi'=>by rw [h i (hG i hi').1 (hG i hi').2]
lemma ab5_ {G z:Arr} {lo hi:ℕ} (hG:∀ i∈G.support,lo≤ i∧i< hi)
  (h:∀ i,lo≤ i→ i< hi→ z i=0):pair G z=0:=by
 rw [adt_ (z':=0) hG (by simpa using h),aap_]
lemma aau_ (x y:ℕ) (f:Arr) (i:ℕ):
  cr x y f i=if x≤ i∧i< y then f i else 0:=by
 unfold cr; rw [Finsupp.filter_apply]
lemma agt_ (x y:ℕ) (f g:Arr):cr x y (f+ g)=cr x y f+ cr x y g:=by
 ext i; simp only [aau_,Finsupp.add_apply]; split_ifs <;> simp
lemma abl_ {t:Hist} (h:Ends t) {a b:ℕ} (hab:a≤ b) (hb:b≤ t.length):
  endAt t a≤ endAt t b:=by
 induction b,hab using Nat.le_induction with
 | base=>exact le_rfl
 | succ b hab ih=>exact (ih (by omega)).trans (h b (by omega)).1.le
lemma ak8_ {t:Hist} (h:Ends t) {a:ℕ} (ha:a≤ t.length):a≤ endAt t a:=by
 induction a with
 | zero=>exact Nat.zero_le _
 | succ a ih=>have:=(h a (by omega)).1; have:=ih (by omega); omega
lemma ak9_ {t:Hist} (h:Ends t) {k i:ℕ} (hk:k< t.length)
  (hi:i< endAt t k∨ endAt t (k+1)≤ i):vecAt t k i=0:=by
 by_contra hne
 have:=(h k hk).2 i (Finsupp.mem_support_iff.2 hne)
 omega
lemma aay_ {t:Hist} (h:Ends t) {x y i:ℕ} (hy:y≤ t.length)
  (hi:i< endAt t x∨ endAt t y≤ i):seg t x y i=0:=by
 unfold seg
 rw [Finsupp.finset_sum_apply]
 refine Finset.sum_eq_zero fun k hk=>?_
 rw [Finset.mem_Ico] at hk
 refine ak9_ h (by omega) ?_
 rcases hi with hi | hi
 ·exact Or.inl (hi.trans_le (abl_ h hk.1 (by omega)))
 ·exact Or.inr ((abl_ h (by omega) hy).trans hi)
lemma abm_ (t:Hist) {x k y:ℕ} (h1:x≤ k) (h2:k≤ y):
 seg t x y=seg t x k+ seg t k y:=(Finset.sum_Ico_consecutive _ h1 h2).symm
lemma aer_ (t:Hist) (k:ℕ):seg t k (k+1)=vecAt t k:=by
 simp [seg]
lemma acx_ (t:Hist) {k κ:ℕ} (h:k≤κ):endAt (t.take κ) k=endAt t k:=by
 cases k with
 | zero=>rfl
 | succ k=>
   have hk:k<κ:=h
   simp [endAt,List.getD_eq_getElem?_getD,List.getElem?_take,hk]
lemma aes_ (t:Hist) {k κ:ℕ} (h:k<κ):vecAt (t.take κ) k=vecAt t k:=by
 simp [vecAt,List.getD_eq_getElem?_getD,List.getElem?_take,h]
lemma agu_ (t:Hist) (κ:ℕ):seg (t.take κ) 0 κ=seg t 0 κ:=
 Finset.sum_congr rfl fun k hk=>aes_ t (Finset.mem_Ico.1 hk).2
lemma aet_ (p:ℕ→ Entry) (k:ℕ):(pre p k).length=k:=by simp [pre]
lemma agv_ (p:ℕ→ Entry) {k K:ℕ} (h:k≤ K):(pre p K).take k=pre p k:=by
 simp [pre,← List.map_take,List.take_range,min_eq_left h]
noncomputable def aa2_ (G:Arr) (H:ℕ) (p:ℕ→ Entry):ℝ:=pair G (seg (pre p H) 0 H)
lemma ala_ {G:Arr} {lo hi:ℕ} (hG:∀ i∈G.support,lo≤ i∧i< hi) {p:ℕ→ Entry}
  (hE:∀ k,Ends (pre p k)) {κ:ℕ} (hκ:hi≤ endAt (pre p κ) κ):
  pair G (seg (pre p κ) 0 κ)=aa2_ G hi p:=by
 have key:∀ a b,a≤ b→ hi≤ endAt (pre p a) a→
   pair G (seg (pre p b) 0 b)=pair G (seg (pre p a) 0 a):=by
  intro a b hab ha
  rw [abm_ (pre p b) (Nat.zero_le a) hab,abp_]
  have h2:pair G (seg (pre p b) a b)=0:=by
   refine ab5_ hG fun i _ hi'=>aay_ (hE b) (aet_ p b).ge ?_
   left
   rw [← acx_ (pre p b) (le_refl a),agv_ p hab]
   omega
  rw [h2,add_zero,← agu_ (pre p b) a,agv_ p hab]
 have hH:hi≤ endAt (pre p hi) hi:=ak8_ (hE hi) (aet_ p hi).ge
 rcases le_total κ hi with h | h
 ·exact (key κ hi h hκ).symm
 ·exact key hi κ h hH
lemma alb_ {t:Hist} (ht:t∈VTree P) {κ:ℕ} (hκ:κ≤ t.length):
  t.take κ∈VTree P:=by
 obtain ⟨n,hE,hn,hc⟩:=ht
 have hl:(t.take κ).length=κ:=by simp [hκ]
 refine ⟨n,?_,?_,?_⟩
 ·intro k hk
  rw [hl] at hk
  rw [acx_ t hk.le,acx_ t (show k+1≤κ from hk),aes_ t hk]
  exact hE k (by omega)
 ·rw [hl,acx_ t le_rfl]
  exact (abl_ hE hκ le_rfl).trans hn
 ·intro k hk w f ν hf
  rw [hl] at hk
  rw [aes_ t hk,List.take_take,min_eq_left hk.le]
  exact hc k (by omega) w f ν hf
lemma agw_ {s t:Hist} (h:s <+: t) (ht:t∈VTree P):s∈VTree P:=by
 rw [List.prefix_iff_eq_take.1 h]
 exact alb_ ht h.length_le
lemma adu_ {t:Hist} (ht:t∈VTree P):Ends t:=by
 obtain ⟨n,hE,_⟩:=ht
 exact hE
lemma aeu_ (P:Par) (i:ℕ):2^20≤ P.m i:=by
 induction i with
 | zero=>exact P.m_zero
 | succ i ih=>
   refine ih.trans (le_trans ?_ (P.m_succ i))
   exact Nat.le_self_pow (by norm_num) _
lemma ab6_ (P:Par) (i:ℕ):(0:ℝ)< P.m i:=by
 have:=aeu_ P i
 exact_mod_cast (by omega:0< P.m i)
lemma adv_ (h:Hist):0≤ epsV P h:=by
 unfold epsV; have:=ab6_ P (P.sV h); positivity
lemma agx_ {t:Hist} {k:ℕ} (hk:k< t.length):
  epsV P (t.take (k+1))≤ epsV P (t.take k)/2:=by
 have h1:t.take k <+: t.take (k+1):=by
  rw [← List.take_append_drop k (t.take (k+1))]
  simp [List.take_take]
 have h2:t.take k≠ t.take (k+1):=by
  intro h
  have:=congrArg List.length h
  simp at this
  omega
 have h3:=P.sV_growth _ _ h1 h2
 have h4:2* P.m (P.sV (t.take k))≤ P.m (P.sV (t.take (k+1))):=by
  refine le_trans (Nat.mul_le_mul_right _ ?_) h3
  have h5:1≤2^(t.take (k+1)).length*(endAt (t.take (k+1)) (t.take (k+1)).length+1):=
   Nat.one_le_iff_ne_zero.2 (by positivity)
  omega
 have h6:=ab6_ P (P.sV (t.take k))
 have h7:=ab6_ P (P.sV (t.take (k+1)))
 have h8:(2:ℝ)* P.m (P.sV (t.take k))≤ P.m (P.sV (t.take (k+1))):=by exact_mod_cast h4
 unfold epsV
 rw [div_div,div_le_div_iff₀ h7 (by positivity)]
 linarith
lemma alc_ {t:Hist} {x:ℕ}:∀ y,x≤ y→ y≤ t.length→
  ∑ k∈Finset.Ico x y,epsV P (t.take k)≤2* epsV P (t.take x) - 2* epsV P (t.take y):=by
 intro y hxy
 induction y,hxy using Nat.le_induction with
 | base=>intro _; simp
 | succ y hxy ih=>
   intro hy
   rw [Finset.sum_Ico_succ_top hxy]
   have:=ih (by omega)
   have:=agx_ (P:=P) (t:=t) (k:=y) (by omega)
   linarith
lemma agy_ {t:Hist} {x y:ℕ} (hxy:x≤ y) (hy:y≤ t.length):
  epsV P (t.take y)≤ epsV P (t.take x):=by
 induction y,hxy using Nat.le_induction with
 | base=>exact le_rfl
 | succ y hxy ih=>
   have:=ih (by omega)
   have:=agx_ (P:=P) (t:=t) (k:=y) (by omega)
   have:=adv_ (P:=P) (t.take y)
   linarith
open Classical in
noncomputable def aao_ (P:Par) (j:ℕ) (S:Set Hist):ℝ:=
 if ∃ h∈S,P.sV h=j then 1 else 0
lemma aev_ (j:ℕ) (S:Set Hist):0≤ aao_ P j S:=by
 unfold aao_; split_ifs <;> norm_num
lemma agz_ (j:ℕ) {S S':Set Hist} (h:S⊆ S'):
  aao_ P j S≤ aao_ P j S':=by
 unfold aao_
 split_ifs with h1 h2 h2
 ·exact le_rfl
 ·obtain ⟨a,ha,hj⟩:=h1
  exact absurd ⟨a,h ha,hj⟩ h2
 ·norm_num
 ·exact le_rfl
lemma ag0_ (j N:ℕ) (νs:ℕ→ Mass) (S:Set Hist):
 avgMass P j N νs S=aao_ P j S+64/ P.m j* supM N νs S:=rfl
lemma ald_ {νs:ℕ→ Mass} {S:Set Hist} {T:ℝ} (hT:0≤ T):
  ∀ N,(∀ d< N,νs d S≤ T)→ supM N νs S≤ T:=by
 intro N
 induction N with
 | zero=>intro _; exact hT
 | succ N ih=>
   intro h
   exact max_le (ih fun d hd=>h d (by omega)) (h N (by omega))
lemma ale_ {νs:ℕ→ Mass} {S:Set Hist}:
  ∀ N,∀ d< N,νs d S≤ supM N νs S:=by
 intro N
 induction N with
 | zero=>intro d hd; omega
 | succ N ih=>
   intro d hd
   rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | h
   ·exact (ih d h).trans (le_max_left _ _)
   ·subst h; exact le_max_right _ _
lemma alf_ {νs:ℕ→ Mass} {S:Set Hist}:∀ N,0≤ supM N νs S:=by
 intro N
 induction N with
 | zero=>exact le_rfl
 | succ N ih=>exact ih.trans (le_max_left _ _)
lemma alg_ {t:Hist} {x y j:ℕ} (hy:y≤ t.length):
  ∑ k∈Finset.Ico x y,aao_ P j {t.take k}≤ aao_ P j (segS t x y):=by
 by_cases h:∃ k∈Finset.Ico x y,P.sV (t.take k)=j
 ·obtain ⟨k0,hk0,hj⟩:=h
  rw [Finset.sum_eq_single_of_mem k0 hk0]
  ·refine agz_ j ?_
   rintro _ rfl
   rw [Finset.mem_Ico] at hk0
   exact ⟨k0,hk0.1,hk0.2,rfl⟩
  ·intro k hk hne
   unfold aao_
   rw [if_neg]
   rintro ⟨a,rfl,ha⟩
   have h1:=congrArg List.length (P.sV_inj (ha.trans hj.symm))
   rw [Finset.mem_Ico] at hk hk0
   simp at h1
   omega
 ·rw [Finset.sum_eq_zero]
  ·exact aev_ _ _
  ·intro k hk
   unfold aao_
   rw [if_neg]
   rintro ⟨a,rfl,ha⟩
   exact h ⟨k,hk,ha⟩
lemma ag1_ (t:Hist) {x x' y:ℕ} (h:x≤ x'):segS t x' y⊆ segS t x y:=by
 rintro _ ⟨k,h1,h2,rfl⟩
 exact ⟨k,h.trans h1,h2,rfl⟩
lemma aew_ (t:Hist) {x k y:ℕ} (h:x≤ k) (h':k< y):
  {t.take k}⊆ segS t x y:=by
 rintro _ rfl
 exact ⟨k,h,h',rfl⟩
lemma abs_ (w:ℕ→ℝ) (a b q:ℕ) {β1 M β2:ℝ} (hβ1:0≤β1) (hM0:0≤ M) (hβ2:0≤β2)
  (h1:∀ a' b',a≤ a'→ b'≤ b→ b'≤ q→|∑ l∈Finset.Ico a' b',w l|≤β1)
  (hM:a≤ q→ q< b→|w q|≤ M)
  (h2:∀ a' b',a≤ a'→ b'≤ b→ q< a'→|∑ l∈Finset.Ico a' b',w l|≤β2):
  |∑ l∈Finset.Ico a b,w l|≤β1+ M+β2:=by
 by_cases hq:q< a
 ·have:=h2 a b le_rfl le_rfl hq
  linarith
 by_cases hq':b≤ q
 ·have:=h1 a b le_rfl le_rfl hq'
  linarith
 push Not at hq hq'
 have e:∑ l∈Finset.Ico a b,w l=
   ∑ l∈Finset.Ico a q,w l+(w q+∑ l∈Finset.Ico (q+1) b,w l):=by
  rw [← Finset.sum_Ico_consecutive w hq hq'.le,Finset.sum_eq_sum_Ico_succ_bot hq']
 rw [e]
 have i1:=h1 a q le_rfl hq'.le le_rfl
 have i2:=hM hq hq'
 have i3:=h2 (q+1) b (by omega) le_rfl (by omega)
 have i4:=abs_add_le (∑ l∈Finset.Ico a q,w l) (w q+∑ l∈Finset.Ico (q+1) b,w l)
 have i5:=abs_add_le (w q) (∑ l∈Finset.Ico (q+1) b,w l)
 linarith
lemma alh_ (a b:ℕ):|∑ l∈Finset.Ico a b,(-1:ℝ)^ l|≤1:=by
 rw [Finset.sum_Ico_eq_sum_range]
 simp only [pow_add]
 rw [← Finset.mul_sum,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,neg_one_geom_sum]
 split_ifs <;> simp
lemma ali_ (A:ℕ→ℝ) (c τ:ℝ) (a b:ℕ)
  (h:∀ l,a≤ l→ l< b→|A l - c|≤τ):
  |∑ l∈Finset.Ico a b,(-1:ℝ)^ l* A l|≤|c| +((b - a:ℕ):ℝ)*τ:=by
 have e:∑ l∈Finset.Ico a b,(-1:ℝ)^ l* A l=
   c*∑ l∈Finset.Ico a b,(-1:ℝ)^ l+∑ l∈Finset.Ico a b,(-1:ℝ)^ l*(A l - c):=by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _=>by ring
 rw [e]
 refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
 ·rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (alh_ a b)
 ·refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ τ fun l hl=>?_).trans ?_
  ·rw [Finset.mem_Ico] at hl
   rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
   exact h l hl.1 hl.2
  ·simp
lemma aex_ {lo hi:ℕ→ℕ} (hlh:∀ l,lo l< hi l) (hhl:∀ l l',l< l'→ hi l≤ lo l')
  (U:ℕ):∃ q,(∀ l< q,hi l≤ U)∧∀ l,q< l→ U≤ lo l:=by
 have h1:∀ l,l< hi l:=by
  intro l
  induction l with
  | zero=>exact (Nat.zero_le _).trans_lt (hlh 0)
  | succ l ih=>have:=hhl l (l+1) (by omega); have:=hlh (l+1); omega
 have h2:∃ q,U< hi q:=⟨U,h1 U⟩
 classical
 refine ⟨Nat.find h2,fun l hl=>not_lt.1 (Nat.find_min h2 hl),fun l hl=>?_⟩
 exact (Nat.find_spec h2).le.trans (hhl _ _ hl)
lemma alj_ {K:ℕ→ℕ} (hK:Monotone K) (k:ℕ) {a b:ℕ} (hab:a≤ b):
  ∃ c,a≤ c∧c≤ b∧(∀ d,a≤ d→ d< c→ K d≤ k)∧∀ d,c≤ d→ d< b→ k+1≤ K d:=by
 induction b,hab using Nat.le_induction with
 | base=>exact ⟨a,le_rfl,le_rfl,fun d h1 h2=>by omega,fun d h1 h2=>by omega⟩
 | succ b hab ih=>
   obtain ⟨c,h1,h2,h3,h4⟩:=ih
   by_cases hb:K b≤ k
   ·refine ⟨b+1,by omega,le_rfl,fun d _ hd=>(hK (by omega)).trans hb,fun d h5 h6=>by omega⟩
   ·refine ⟨c,h1,by omega,h3,fun d h5 h6=>?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h6 with h | h
    ·exact h4 d h5 h
    ·subst h; omega
lemma alk_ {t:Hist} (hE:Ends t) {x y:ℕ} (hy:y≤ t.length) (u v:ℕ)
  {lo hi:ℕ→ℕ} (hhl:∀ l l',l< l'→ hi l≤ lo l')
  {G:ℕ→ Arr} (hG:∀ l,∀ i∈(G l).support,lo l≤ i∧i< hi l)
  {ν:ℕ→ Mass} (hν:∀ l,MassOK (ν l)) {j L:ℕ}
  (hT:∀ l x',x'< y→|pair (G l) (cr u v (seg t x' y))|≤
   1500*(ν l (segS t x' y)+ epsV P (t.take x')))
  (hC:∀ a b k,b≤ L→ k< y→∀ T,0≤ T→(∀ d,a≤ d→ d< b→ν d {t.take k}≤ T)→
   |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (vecAt t k))|≤
    100*(P.m j* aao_ P j {t.take k}+64* T+ P.m j* epsV P (t.take k)))
  {κ:ℕ→ℕ} (hκm:Monotone κ) (hκ0:∀ d,endAt t (κ d)≤ lo d) (hκl:∀ d,κ d≤ t.length)
  (hκ1:∀ d,κ d< t.length→ lo d< endAt t (κ d+1)) {τ:ℝ} (hτ:0≤τ):
  ∀ n k,k+ n=y→ x≤ k→∀ a b,a≤ b→ b≤ L→
   (∀ d,a≤ d→ d< b→ k≤ max x (κ d)∧ν d (segS t (max x (κ d)) y)≤τ)→
   |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))|≤
    ((b - a:ℕ):ℝ)*(7900*τ)+∑ i∈Finset.Ico k y,
      (100* P.m j* aao_ P j {t.take i}+(100* P.m j+1500)* epsV P (t.take i)):=by
 have hm:=ab6_ P j
 intro n
 induction n with
 | zero=>
   intro k hk hxk a b hab hb h
   have hk':k=y:=by omega
   subst hk'
   rw [Finset.sum_eq_zero]
   ·simp only [abs_zero,Finset.Ico_self,Finset.sum_empty,add_zero]
    positivity
   ·intro d hd
    rw [Finset.mem_Ico] at hd
    rw [ab5_ (hG d),mul_zero]
    intro i h1 _
    rw [aau_,aay_ hE hy,ite_self]
    have h2:=(h d hd.1 hd.2).1
    rcases le_total x (κ d) with hx | hx
    ·right
     rw [max_eq_right hx] at h2
     exact ((abl_ hE h2 (hκl d)).trans (hκ0 d)).trans h1
    ·rw [max_eq_left hx] at h2
     have h3:x=k:=le_antisymm hxk h2
     rw [h3]
     exact lt_or_ge _ _
 | succ n ih=>
   intro k hk hxk a b hab hb h
   obtain ⟨c,hac,hcb,h1,h2⟩:=alj_ (K:=fun d=>max x (κ d))
    (fun d d' hd=>max_le_max le_rfl (hκm hd)) k hab
   have hky:k< y:=by omega
   have i2:=ih (k+1) (by omega) (by omega) c b hcb hb
    (fun d hd hd'=>⟨h2 d hd hd',(h d (by omega) hd').2⟩)
   rw [← Finset.sum_Ico_consecutive _ hac hcb,Finset.sum_eq_sum_Ico_succ_bot hky]
   have hi0:=aev_ (P:=P) j {t.take k}
   have he0:=adv_ (P:=P) (t.take k)
   have he:0≤100* P.m j* aao_ P j {t.take k} +
    (100* P.m j+1500)* epsV P (t.take k):=by positivity
   have i1:|∑ d∈Finset.Ico a c,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))|≤
     ((c - a:ℕ):ℝ)*(7900*τ)+(100* P.m j* aao_ P j {t.take k} +
       (100* P.m j+1500)* epsV P (t.take k)):=by
    rcases hac.eq_or_lt with hac' | hac'
    ·subst hac'
     simpa using he
    have hK:∀ d,a≤ d→ d< c→ max x (κ d)=k:=fun d hd hd'=>
     le_antisymm (h1 d hd hd') (h d hd (by omega)).1
    have hs:∀ d,a≤ d→ d< c→ pair (G d) (cr u v (seg t x y))=
      pair (G d) (cr u v (vecAt t k))+ pair (G d) (cr u v (seg t (k+1) y)):=by
     intro d hd hd'
     rw [abm_ t hxk hky.le,abm_ t (show k≤ k+1 by omega)
      (show k+1≤ y by omega),aer_,
      agt_,agt_,abp_,abp_,
      ab5_ (z:=cr u v (seg t x k)) (hG d),zero_add]
     intro i hi _
     rw [aau_,aay_ hE (by omega),ite_self]
     have h3:=hK d hd hd'
     rcases le_total x (κ d) with hx | hx
     ·right
      rw [max_eq_right hx] at h3
      rw [← h3]
      exact (hκ0 d).trans hi
     ·rw [max_eq_left hx] at h3
      rw [h3]
      exact lt_or_ge _ _
    have hz:∀ d,a≤ d→ d+1< c→ pair (G d) (cr u v (seg t (k+1) y))=0:=by
     intro d hd hd'
     refine ab5_ (hG d) fun i _ hi=>?_
     rw [aau_,aay_ hE hy,ite_self]
     left
     have h3:κ (d+1)≤ k:=(le_max_right x _).trans (hK (d+1) (by omega) hd').le
     have h4:=hκ1 (d+1) (by omega)
     have h5:=abl_ hE (show κ (d+1)+1≤ k+1 by omega) (by omega)
     have h6:=hhl d (d+1) (by omega)
     omega
    have e1:∑ d∈Finset.Ico a c,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))=
      ∑ d∈Finset.Ico a c,(-1:ℝ)^ d* pair (G d) (cr u v (vecAt t k)) +
       (-1:ℝ)^(c - 1)* pair (G (c - 1)) (cr u v (seg t (k+1) y)):=by
     have e2:∑ d∈Finset.Ico a c,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))=
       ∑ d∈Finset.Ico a c,(-1:ℝ)^ d* pair (G d) (cr u v (vecAt t k)) +
       ∑ d∈Finset.Ico a c,(-1:ℝ)^ d* pair (G d) (cr u v (seg t (k+1) y)):=by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd=>?_
      rw [Finset.mem_Ico] at hd
      rw [hs d hd.1 hd.2,mul_add]
     rw [e2,Finset.sum_eq_single_of_mem (c - 1) (Finset.mem_Ico.2 ⟨by omega,by omega⟩)
      (f:=fun d=>(-1:ℝ)^ d* pair (G d) (cr u v (seg t (k+1) y)))]
     intro d hd hne
     rw [Finset.mem_Ico] at hd
     show (-1:ℝ)^ d* pair (G d) (cr u v (seg t (k+1) y))=0
     rw [hz d hd.1 (by omega),mul_zero]
    have b1:=hC a c k (by omega) hky τ hτ (fun d hd hd'=>
     ((hν d).mono _ _ (aew_ t (hK d hd hd').le hky)).trans (h d hd (by omega)).2)
    have b2:|pair (G (c - 1)) (cr u v (seg t (k+1) y))|≤
      1500*(τ+ epsV P (t.take k)):=by
     by_cases hk1:k+1< y
     ·refine (hT (c - 1) (k+1) hk1).trans ?_
      have h3:=(hν (c - 1)).mono _ _ (ag1_ t (y:=y)
       (show max x (κ (c - 1))≤ k+1 by rw [hK (c - 1) (by omega) (by omega)]; omega))
      have h4:=(h (c - 1) (by omega) (by omega)).2
      have h5:=agy_ (P:=P) (t:=t) (Nat.le_succ k) (by omega)
      linarith
     ·have h3:cr u v (seg t (k+1) y)=0:=by
       rw [show k+1=y by omega]
       ext i
       rw [aau_]
       simp [seg]
      rw [h3,aap_,abs_zero]
      positivity
    rw [e1]
    have b3:=abs_add_le (∑ d∈Finset.Ico a c,(-1:ℝ)^ d* pair (G d) (cr u v (vecAt t k)))
     ((-1:ℝ)^(c - 1)* pair (G (c - 1)) (cr u v (seg t (k+1) y)))
    rw [abs_mul ((-1:ℝ)^(c - 1)),abs_pow,abs_neg,abs_one,one_pow,one_mul] at b3
    have b4:(1:ℝ)≤((c - a:ℕ):ℝ):=by exact_mod_cast (by omega:1≤ c - a)
    have b5:7900*τ≤((c - a:ℕ):ℝ)*(7900*τ):=
     le_mul_of_one_le_left (by positivity) b4
    linarith
   have e3:((b - a:ℕ):ℝ)=((c - a:ℕ):ℝ)+((b - c:ℕ):ℝ):=by
    rw [← Nat.cast_add]
    congr 1
    omega
   rw [e3,add_mul]
   refine (abs_add_le _ _).trans ?_
   linarith
lemma abt_ (l:ℕ) (a:ℝ):|(-1:ℝ)^ l* a|=|a|:=by
 rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
lemma all_ {t:Hist} (hE:Ends t) {x y:ℕ} (hxy:x≤ y) (hy:y≤ t.length) (u v:ℕ)
  {lo hi:ℕ→ℕ} (hlh:∀ l,lo l< hi l) (hhl:∀ l l',l< l'→ hi l≤ lo l')
  {G:ℕ→ Arr} (hG:∀ l,∀ i∈(G l).support,lo l≤ i∧i< hi l)
  {p:ℕ→ Entry} (hp:∀ k,Ends (pre p k)) {κ:ℕ} (hκ:κ≤ t.length)
  (hpt:t.take κ=pre p κ) {c τ M:ℝ} {L a b:ℕ} (hτ:0≤τ) (hM0:0≤ M)
  (hin:∀ l,a≤ l→ l< b→ hi l≤ endAt t κ)
  (hval:∀ l,a≤ l→ l< b→|aa2_ (G l) (hi l) p - c|≤τ)
  (hM:∀ l,a≤ l→ l< b→|pair (G l) (cr u v (seg t x y))|≤ M) (hb:b≤ L):
  |∑ l∈Finset.Ico a b,(-1:ℝ)^ l* pair (G l) (cr u v (seg t x y))|≤
   3* M+2*(L*τ):=by
 have hz:∀ l,hi l≤ max u (endAt t x)∨ min v (endAt t y)≤ lo l→
   pair (G l) (cr u v (seg t x y))=0:=by
  intro l hl
  refine ab5_ (hG l) fun i h1 h2=>?_
  rw [aau_]
  split_ifs with h3
  ·refine aay_ hE hy ?_
   rcases hl with hl | hl
   ·rcases le_max_iff.1 hl with hl | hl
    ·omega
    ·left; omega
   ·rcases min_le_iff.1 hl with hl | hl
    ·omega
    ·right; omega
  ·rfl
 have hv:∀ l,a≤ l→ l< b→ max u (endAt t x)≤ lo l→ hi l≤ min v (endAt t y)→
   pair (G l) (cr u v (seg t x y))=aa2_ (G l) (hi l) p:=by
  intro l hl hl' h1 h2
  have h3:=hin l hl hl'
  rw [max_le_iff] at h1
  rw [le_min_iff] at h2
  rw [← ala_ (hG l) hp (κ:=κ) (by rw [← hpt,acx_ t le_rfl]; exact h3),
   ← hpt,agu_]
  refine adt_ (hG l) fun i h4 h5=>?_
  rw [aau_,if_pos (show u≤ i∧i< v from ⟨by omega,by omega⟩)]
  have e1:seg t 0 t.length i=seg t x y i:=by
   rw [abm_ t (Nat.zero_le x) (hxy.trans hy),abm_ t hxy hy,
    Finsupp.add_apply,Finsupp.add_apply,
    aay_ hE (hxy.trans hy) (Or.inr (show endAt t x≤ i by omega)),
    aay_ hE le_rfl (Or.inl (show i< endAt t y by omega))]
   ring
  have e2:seg t 0 t.length i=seg t 0 κ i:=by
   rw [abm_ t (Nat.zero_le κ) hκ,Finsupp.add_apply,
    aay_ hE le_rfl (Or.inl (show i< endAt t κ by omega)),add_zero]
  rw [← e1,e2]
 obtain ⟨q1,hq1,hq1'⟩:=aex_ hlh hhl (max u (endAt t x))
 obtain ⟨q2,hq2,hq2'⟩:=aex_ hlh hhl (min v (endAt t y))
 have hLτ:0≤ L*τ:=by positivity
 refine (abs_ _ a b q1 (β1:=0) (M:=M) (β2:=(M+2*(L*τ))+ M+0) le_rfl hM0
  (by linarith) ?_ ?_ ?_).trans (by linarith)
 ·intro a' b' h1 h2 h3
  rw [Finset.sum_eq_zero,abs_zero]
  intro l hl
  rw [Finset.mem_Ico] at hl
  rw [hz l (Or.inl (hq1 l (by omega))),mul_zero]
 ·intro h1 h2
  rw [abt_]
  exact hM q1 h1 h2
 ·intro a' b' h1 h2 h3
  refine abs_ _ a' b' q2 (by linarith) hM0 le_rfl ?_ ?_ ?_
  ·intro a2 b2 h4 h5 h6
   by_cases h7:a2< b2
   ·have h8:∀ l,a2≤ l→ l< b2→ pair (G l) (cr u v (seg t x y))=
      aa2_ (G l) (hi l) p:=fun l h9 h10=>
     hv l (by omega) (by omega) (hq1' l (by omega)) (hq2 l (by omega))
    have h9:|∑ l∈Finset.Ico a2 b2,(-1:ℝ)^ l* pair (G l) (cr u v (seg t x y))|≤
      |c| +((b2 - a2:ℕ):ℝ)*τ:=ali_ (fun l=>pair (G l) (cr u v (seg t x y))) c τ a2 b2
     (fun l h9 h10=>by
      show |pair (G l) (cr u v (seg t x y)) - c|≤τ
      rw [h8 l h9 h10]
      exact hval l (by omega) (by omega))
    have h10:=hval a2 (by omega) (by omega)
    rw [← h8 a2 le_rfl h7] at h10
    have h11:=hM a2 (by omega) (by omega)
    have h12:|c|≤ M+τ:=by
     have:=abs_sub_abs_le_abs_sub c (pair (G a2) (cr u v (seg t x y)))
     rw [abs_sub_comm] at this
     linarith
    have h13:((b2 - a2:ℕ):ℝ)*τ≤ L*τ:=
     mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega:b2 - a2≤ L)) hτ
    have h14:1*τ≤ L*τ:=
     mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega:1≤ L)) hτ
    linarith
   ·rw [Finset.Ico_eq_empty (by omega),Finset.sum_empty,abs_zero]
    linarith
  ·intro h4 h5
   rw [abt_]
   exact hM q2 (by omega) (by omega)
  ·intro a2 b2 h4 h5 h6
   rw [Finset.sum_eq_zero,abs_zero]
   intro l hl
   rw [Finset.mem_Ico] at hl
   rw [hz l (Or.inr (hq2' l (by omega))),mul_zero]
structure legal_Sel (P:Par) (j:ℕ) (lo hi:ℕ→ℕ) (G:ℕ→ Arr) (ν:ℕ→ Mass) (δ:ℕ→ℝ)
  (Br:ℕ→ Set (ℕ→ Entry)) (v:(ℕ→ Entry)→ℝ):Prop where
 lohi:∀ l,lo l< hi l
 hilo:∀ l l',l< l'→ hi l≤ lo l'
 supp:∀ l,∀ i∈(G l).support,lo l≤ i∧i< hi l
 wn:∀ l,∃ n w,Wn P n w (G l) (ν l)
 dpos:∀ D,0<δ D
 gap:∀ D S,0<ν D S→ P.L j*δ D≤ν D S
 br:∀ D,∀ p∈Br D,∀ k,pre p k∈VTree P
 val:∀ D l,D< l→∀ p∈Br D,|aa2_ (G l) (hi l) p - v p|≤δ D
 tree:∀ D l l',D< l→ l< l'→∀ y∈VTree P,endAt y y.length≤ lo l→
  δ D≤ν l {h | y <+: h}→δ D≤ν l' {h | y <+: h}→
  (∃ p∈Br D,∃ k,y=pre p k)∨∀ l'',D< l''→ endAt y y.length≤ lo l''
lemma alm_ {j:ℕ} {lo hi:ℕ→ℕ} {G:ℕ→ Arr} {ν:ℕ→ Mass} {δ:ℕ→ℝ}
  {Br:ℕ→ Set (ℕ→ Entry)} {v0:(ℕ→ Entry)→ℝ} (S:legal_Sel P j lo hi G ν δ Br v0)
  {t:Hist} (ht:t∈VTree P) {x y:ℕ} (hxy:x< y) (hy:y≤ t.length) (u v:ℕ)
  (hC:∀ a b k,b≤ P.L j→ k< y→∀ T,0≤ T→(∀ d,a≤ d→ d< b→ν d {t.take k}≤ T)→
   |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (vecAt t k))|≤
    100*(P.m j* aao_ P j {t.take k}+64* T+ P.m j* epsV P (t.take k)))
  {d0 d1:ℕ} (hd:d1≤ P.L j) {θ:ℝ} (hθ0:0≤θ)
  (hθ:∀ d,d0≤ d→ d< d1→ν d (segS t x y)≤θ):
  |∑ d∈Finset.Ico d0 d1,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))|≤
   1000*(P.m j* aao_ P j (segS t x y)+64*θ+ P.m j* epsV P (t.take x)):=by
 classical
 have hE:=adu_ ht
 have hν:∀ l,MassOK (ν l):=fun l=>by
  obtain ⟨n,w,h⟩:=S.wn l
  exact aah_ h
 have hT:∀ l x',x'< y→|pair (G l) (cr u v (seg t x' y))|≤
   1500*(ν l (segS t x' y)+ epsV P (t.take x')):=fun l x' hx'=>by
  obtain ⟨n,w,h⟩:=S.wn l
  exact aeq_ ht hx' hy u v h
 have hm:=ab6_ P j
 have hmb:(1048576:ℝ)≤ P.m j:=by
  exact_mod_cast (by have:=aeu_ P j; omega:1048576≤ P.m j)
 set ε:=epsV P (t.take x) with hε
 have hε0:0≤ε:=adv_ _
 set I:=aao_ P j (segS t x y) with hI
 have hI0:0≤ I:=aev_ _ _
 have hmI:0≤ P.m j* I:=by positivity
 have hmε:(1048576:ℝ)*ε≤ P.m j*ε:=mul_le_mul_of_nonneg_right hmb hε0
 have hlomono:Monotone lo:=by
  refine monotone_nat_of_le_succ fun l=>?_
  exact (S.lohi l).le.trans (S.hilo l (l+1) (by omega))
 let κ:ℕ→ℕ:=fun d=>Nat.findGreatest (fun k=>endAt t k≤ lo d) t.length
 have hκm:Monotone κ:=fun d d' h=>
  Nat.findGreatest_mono_left (fun k (hk:endAt t k≤ lo d)=>hk.trans (hlomono h)) _
 have hκ0:∀ d,endAt t (κ d)≤ lo d:=fun d=>
  Nat.findGreatest_spec (P:=fun k=>endAt t k≤ lo d) (Nat.zero_le _) (Nat.zero_le _)
 have hκl:∀ d,κ d≤ t.length:=fun d=>Nat.findGreatest_le _
 have hκ1:∀ d,κ d< t.length→ lo d< endAt t (κ d+1):=fun d h=>by
  have:=Nat.findGreatest_is_greatest (P:=fun k=>endAt t k≤ lo d) (n:=t.length)
   (k:=κ d+1) (Nat.lt_succ_self _) h
  exact not_le.1 this
 have hZ:∀ τ:ℝ,0≤τ→∀ a b,b≤ P.L j→
   (∀ d,a≤ d→ d< b→ν d (segS t (max x (κ d)) y)≤τ)→
   |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))|≤
    7900*(P.L j*τ)+(100*(P.m j* I)+200*(P.m j*ε)+3000*ε):=by
  intro τ hτ a b hb h
  have hnn:0≤7900*(P.L j*τ):=by positivity
  by_cases hab:a≤ b
  ·have h1:=alk_ hE hy u v S.hilo S.supp hν hT hC hκm hκ0 hκl hκ1 hτ (y - x) x
    (by omega) le_rfl a b hab hb (fun d hd hd'=>⟨le_max_left _ _,h d hd hd'⟩)
   refine h1.trans ?_
   have h2:((b - a:ℕ):ℝ)*(7900*τ)≤ P.L j*(7900*τ):=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega:b - a≤ P.L j)) (by positivity)
   rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
   have h3:∑ k∈Finset.Ico x y,aao_ P j {t.take k}≤ I:=alg_ hy
   have h4:∑ k∈Finset.Ico x y,epsV P (t.take k)≤2*ε - 2* epsV P (t.take y):=
    alc_ y hxy.le hy
   have h5:=adv_ (P:=P) (t.take y)
   have h6:=mul_le_mul_of_nonneg_left h3 (show (0:ℝ)≤100* P.m j by positivity)
   have h4':∑ k∈Finset.Ico x y,epsV P (t.take k)≤2*ε:=by linarith
   have h7:=mul_le_mul_of_nonneg_left h4' (show (0:ℝ)≤100* P.m j+1500 by positivity)
   linarith
  ·rw [Finset.Ico_eq_empty (by omega),Finset.sum_empty,abs_zero]
   have:0≤ P.m j*ε:=by positivity
   linarith
 have hZ0:∀ a b,b≤ P.L j→(∀ d,a≤ d→ d< b→ν d (segS t x y)≤0)→
   |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))|≤
    100*(P.m j* I)+200*(P.m j*ε)+3000*ε:=by
  intro a b hb h
  have:=hZ 0 le_rfl a b hb (fun d hd hd'=>
   ((hν d).mono _ _ (ag1_ t (le_max_left x (κ d)))).trans (h d hd hd'))
  linarith
 by_cases hex:∃ d,d0≤ d∧d< d1∧0<ν d (segS t x y)
 swap
 ·refine (hZ0 d0 d1 hd fun d h1 h2=>?_).trans (by linarith)
  by_contra h3
  exact hex ⟨d,h1,h2,not_le.1 h3⟩
 obtain ⟨hD1,hD2,hD3⟩:=Nat.find_spec hex
 have hDmin:∀ d,d< Nat.find hex→¬ (d0≤ d∧d< d1∧0<ν d (segS t x y)):=
  fun d h=>Nat.find_min hex h
 generalize Nat.find hex=D at hD1 hD2 hD3 hDmin
 have hτ0:=(S.dpos D).le
 have hLτ:P.L j*δ D≤θ:=(S.gap D _ hD3).trans (hθ D hD1 hD2)
 have hLτ0:0≤ P.L j*δ D:=by positivity
 set M:ℝ:=1500*(θ+ε) with hMdef
 have hM0:0≤ M:=by positivity
 have hM:∀ l,d0≤ l→ l< d1→|pair (G l) (cr u v (seg t x y))|≤ M:=fun l h1 h2=>by
  have h3:|pair (G l) (cr u v (seg t x y))|≤1500*(ν l (segS t x y)+ε):=hT l x hxy
  have h4:=hθ l h1 h2
  linarith
 obtain ⟨κ0,hκκ,lam,e1,e2,T1,T2,T3⟩:=ags_ (VTree P)
  (fun s t h ht=>agw_ h ht) (fun t ht=>adu_ ht)
  (fun l y=>ν l {h | y <+: h})
  (fun l y y' h=>(hν l).mono _ _ fun a (ha:y' <+: a)=>(h.trans ha:y <+: a))
  lo hi S.lohi S.hilo (Br D) D (δ D) (S.tree D) t ht d1
 have hEnt:∀ a b,(∀ l,a≤ l→ l< b→ d0≤ l∧l< d1∧endAt t κ0≤ lo l∧
   (κ0< t.length→ hi l≤ endAt t (κ0+1)))→
   |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))|≤
    100*(P.m j* I+64*θ+ P.m j*ε):=by
  intro a b h
  by_cases hin:x≤κ0∧κ0< y
  ·obtain ⟨h1,h2⟩:=hin
   have h3:∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))=
     ∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (vecAt t κ0)):=by
    refine Finset.sum_congr rfl fun l hl=>?_
    rw [Finset.mem_Ico] at hl
    obtain ⟨_,_,h4,h5⟩:=h l hl.1 hl.2
    have h5:=h5 (by omega)
    congr 1
    refine adt_ (S.supp l) fun i h6 h7=>?_
    rw [aau_,aau_,abm_ t h1 h2.le,
     abm_ t (show κ0≤κ0+1 by omega) (show κ0+1≤ y by omega),aer_,Finsupp.add_apply,
     Finsupp.add_apply,aay_ hE hκκ (Or.inr (h4.trans h6)),
     aay_ hE hy (Or.inl (h7.trans_le h5)),zero_add,add_zero]
   by_cases hab:a< b
   ·have hb:b≤ P.L j:=by have:=(h (b - 1) (by omega) (by omega)).2.1; omega
    rw [h3]
    refine (hC a b κ0 hb h2 θ hθ0 fun d h4 h5=>?_).trans ?_
    ·exact ((hν d).mono _ _ (aew_ t h1 h2)).trans
      (hθ d (h d h4 h5).1 (h d h4 h5).2.1)
    ·have h4:(P.m j:ℝ)* aao_ P j {t.take κ0}≤ P.m j* I:=
      mul_le_mul_of_nonneg_left (agz_ j (aew_ t h1 h2)) hm.le
     have h5:(P.m j:ℝ)* epsV P (t.take κ0)≤ P.m j*ε:=
      mul_le_mul_of_nonneg_left (agy_ h1 hκκ) hm.le
     linarith
   ·rw [Finset.Ico_eq_empty hab,Finset.sum_empty,abs_zero]
    positivity
  ·rw [Finset.sum_eq_zero,abs_zero]
   ·positivity
   ·intro l hl
    rw [Finset.mem_Ico] at hl
    obtain ⟨_,_,h4,h5⟩:=h l hl.1 hl.2
    rw [ab5_ (S.supp l),mul_zero]
    intro i h6 h7
    rw [aau_,aay_ hE hy,ite_self]
    by_cases h8:y≤κ0
    ·right
     exact ((abl_ hE h8 hκκ).trans h4).trans h6
    ·left
     have h9:=h5 (by omega)
     have h10:=abl_ hE (show κ0+1≤ x by omega) (by omega)
     omega
 have hEnt0:0≤100*(P.m j* I+64*θ+ P.m j*ε):=by positivity
 have hmε0:0≤ P.m j*ε:=by positivity
 have hZτ0:0≤7900*(P.L j*δ D)+(100*(P.m j* I)+200*(P.m j*ε)+3000*ε):=by
  positivity
 have hMid:∀ a b,D< a→ b≤ d1→ b≤ lam→
   |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))|≤
    (3* M+2*(P.L j*δ D))+ M+(100*(P.m j* I+64*θ+ P.m j*ε)+ M +
     100*(P.m j* I+64*θ+ P.m j*ε)):=by
  intro a b ha hb hb'
  obtain ⟨q,hq,hq'⟩:=aex_ S.lohi S.hilo (endAt t κ0)
  refine abs_ _ a b q (by linarith) hM0 (by linarith) ?_ ?_ ?_
  ·intro a2 b2 h1 h2 h3
   by_cases h4:a2< b2
   ·obtain ⟨p,hp,hpt⟩:=T1 a2 (by omega) (by omega) (hq a2 (by omega))
    exact all_ hE hxy.le hy u v S.lohi S.hilo S.supp
     (fun k=>adu_ (S.br D p hp k)) hκκ hpt (c:=v0 p) hτ0 hM0
     (fun l h5 h6=>hq l (by omega)) (fun l h5 h6=>S.val D l (by omega) p hp)
     (fun l h5 h6=>hM l (by omega) (by omega)) (by omega)
   ·rw [Finset.Ico_eq_empty h4,Finset.sum_empty,abs_zero]
    linarith
  ·intro h1 h2
   rw [abt_]
   exact hM q (by omega) (by omega)
  ·intro a2 b2 h1 h2 h3
   have h4:∀ l,a2≤ l→ l< b2→ l≠ e1→ d0≤ l∧l< d1∧endAt t κ0≤ lo l∧
     (κ0< t.length→ hi l≤ endAt t (κ0+1)):=by
    intro l h5 h6 h7
    have h8:=hq' l (by omega)
    have h9:=S.lohi l
    refine ⟨by omega,by omega,h8,?_⟩
    rcases T2 l (by omega) (by omega) h7 with h10 | h10
    ·omega
    ·exact h10.2
   refine abs_ _ a2 b2 e1 hEnt0 hM0 hEnt0 ?_ ?_ ?_
   ·intro a3 b3 h5 h6 h7
    exact hEnt a3 b3 fun l h8 h9=>h4 l (by omega) (by omega) (by omega)
   ·intro h5 h6
    rw [abt_]
    exact hM e1 (by omega) (by omega)
   ·intro a3 b3 h5 h6 h7
    exact hEnt a3 b3 fun l h8 h9=>h4 l (by omega) (by omega) (by omega)
 have hSm:∀ a b,D< a→ b≤ d1→ lam< a→
   |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))|≤
    (7900*(P.L j*δ D)+(100*(P.m j* I)+200*(P.m j*ε)+3000*ε))+ M +
    (7900*(P.L j*δ D)+(100*(P.m j* I)+200*(P.m j*ε)+3000*ε)):=by
  intro a b ha hb hb'
  have h4:∀ l,a≤ l→ l< b→ l≠ e2→ν l (segS t (max x (κ l)) y)≤δ D:=by
   intro l h5 h6 h7
   refine le_trans ((hν l).mono _ _ ?_) (T3 l (by omega) (by omega) (by omega) h7).le
   rintro _ ⟨k,h8,h9,rfl⟩
   show t.take (κ l) <+: t.take k
   have h10:κ l≤ k:=(le_max_right _ _).trans h8
   rw [← min_eq_left h10,← List.take_take]
   exact List.take_prefix _ _
  refine abs_ _ a b e2 hZτ0 hM0 hZτ0 ?_ ?_ ?_
  ·intro a3 b3 h5 h6 h7
   exact hZ _ hτ0 a3 b3 (by omega) fun l h8 h9=>h4 l (by omega) (by omega) (by omega)
  ·intro h5 h6
   rw [abt_]
   exact hM e2 (by omega) (by omega)
  ·intro a3 b3 h5 h6 h7
   exact hZ _ hτ0 a3 b3 (by omega) fun l h8 h9=>h4 l (by omega) (by omega) (by omega)
 have hfin:=abs_ (fun d=>(-1:ℝ)^ d* pair (G d) (cr u v (seg t x y))) d0 d1 D
  (β1:=100*(P.m j* I)+200*(P.m j*ε)+3000*ε) (M:=M)
  (β2:=((3* M+2*(P.L j*δ D))+ M+(100*(P.m j* I+64*θ+ P.m j*ε)+ M +
     100*(P.m j* I+64*θ+ P.m j*ε)))+ M +
   ((7900*(P.L j*δ D)+(100*(P.m j* I)+200*(P.m j*ε)+3000*ε))+ M +
     (7900*(P.L j*δ D)+(100*(P.m j* I)+200*(P.m j*ε)+3000*ε))))
  (by positivity) hM0 (by linarith)
  (fun a b h1 h2 h3=>hZ0 a b (by omega) fun d h4 h5=>by
   by_contra h6
   exact hDmin d (by omega) ⟨by omega,by omega,not_le.1 h6⟩)
  (fun h1 h2=>by rw [abt_]; exact hM D h1 h2)
  (fun a b h1 h2 h3=>abs_ _ a b lam (by linarith) hM0 (by linarith)
   (fun a2 b2 h4 h5 h6=>hMid a2 b2 (by omega) (by omega) h6)
   (fun h4 h5=>by rw [abt_]; exact hM lam (by omega) (by omega))
   (fun a2 b2 h4 h5 h6=>hSm a2 b2 (by omega) (by omega) h6))
 refine hfin.trans ?_
 linarith
lemma ag2_ (m:ℝ) (G:ℕ→ Arr) (a b n:ℕ) {z:Arr} (hz:∀ i,n≤ i→ z i=0):
  pair (m⁻¹•∑ d∈Finset.range (b - a),(-1:ℝ)^(a+ d)• cr 0 n (G (a+ d))) z=
   m⁻¹*∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) z:=by
 have h1:∀ g:Arr,pair (cr 0 n g) z=pair g z:=fun g=>
  aei_ fun i hi=>⟨Nat.zero_le _,by
   by_contra h
   exact Finsupp.mem_support_iff.1 hi (hz i (not_lt.1 h))⟩
 rw [aab_,aaf_,aai_,Finset.sum_Ico_eq_sum_range]
 congr 1
 refine Finset.sum_congr rfl fun d _=>?_
 rw [aaf_,aab_,h1]
lemma aln_ {j:ℕ} {lo hi:ℕ→ℕ} {G:ℕ→ Arr} {ν:ℕ→ Mass} {δ:ℕ→ℝ}
  {Br:ℕ→ Set (ℕ→ Entry)} {v0:(ℕ→ Entry)→ℝ} (S:legal_Sel P j lo hi G ν δ Br v0):
  ∀ n,∀ d0 d1,d1≤ P.L j→
   Wn P n (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range (d1 - d0),
    (-1:ℝ)^(d0+ d)• cr 0 n (G (d0+ d))) (avgMass P j (d1 - d0) fun d=>ν (d0+ d)):=by
 have hlomono:Monotone lo:=by
  refine monotone_nat_of_le_succ fun l=>?_
  exact (S.lohi l).le.trans (S.hilo l (l+1) (by omega))
 have hch:∀ n l,∃ w,Wn P n w ((-1:ℝ)^ l• cr 0 n (G l)) (ν l):=by
  intro n l
  obtain ⟨n0,w,h⟩:=S.wn l
  have h1:=adl_ (abc_ (le_max_left n0 n) h) 0 n (le_max_right _ _)
  refine ⟨w,?_⟩
  rcases neg_one_pow_eq_or ℝ l with h2 | h2
  ·rw [h2,one_smul]
   exact h1
  ·rw [h2,neg_one_smul]
   exact wn_neg h1
 have hsu:∀ n l,∀ i∈((-1:ℝ)^ l• cr 0 n (G l)).support,lo l≤ i∧i< hi l:=by
  intro n l i hi'
  refine S.supp l i (Finsupp.mem_support_iff.2 fun h0=>Finsupp.mem_support_iff.1 hi' ?_)
  rw [Finsupp.smul_apply,aau_,h0]
  simp
 have hm:=ab6_ P j
 intro n
 induction n with
 | zero=>
   intro d0 d1 hd
   choose w hw using hch 0
   exact Step.avg j (d1 - d0) (fun d=>lo (d0+ d)) (fun d=>w (d0+ d))
    (fun d=>(-1:ℝ)^(d0+ d)• cr 0 0 (G (d0+ d))) (fun d=>ν (d0+ d)) (by omega)
    (fun a b h=>hlomono (by omega)) (fun d _=>hw (d0+ d))
    (fun d _ i hi'=>⟨(hsu 0 (d0+ d) i hi').1,
     (hsu 0 (d0+ d) i hi').2.trans_le (S.hilo _ _ (by omega))⟩)
    (fun t ht=>absurd ht (Set.notMem_empty t))
 | succ n ih=>
   intro d0 d1 hd
   refine agk_ (p:=fun d=>lo (d0+ d))
    (f:=fun d=>(-1:ℝ)^(d0+ d)• cr 0 (n+1) (G (d0+ d)))
    (νs:=fun d=>ν (d0+ d)) (by omega)
    (fun a b h=>hlomono (by omega)) (fun d _=>hch (n+1) (d0+ d))
    (fun d _ i hi'=>⟨(hsu (n+1) (d0+ d) i hi').1,
     (hsu (n+1) (d0+ d) i hi').2.trans_le (S.hilo _ _ (by omega))⟩) ?_
   intro t ht hn x y hxy hy u v
   have hE:=adu_ ht
   have hz:∀ x' y',y'≤ t.length→∀ i,n≤ i→ cr u v (seg t x' y') i=0:=by
    intro x' y' hy' i hi'
    rw [aau_,aay_ hE hy'
     (Or.inr (((abl_ hE hy' le_rfl).trans hn).trans hi')),ite_self]
   have harith:∀ I s e c:ℝ,(P.m j:ℝ)*(c*(I+64/ P.m j* s+ e))=
     c*(P.m j* I+64* s+ P.m j* e):=by
    intro I s e c
    have h:(P.m j:ℝ)*(64/ P.m j)=64:=by field_simp
    linear_combination c* s* h
   have hC:∀ a b k,b≤ P.L j→ k< y→∀ T,0≤ T→
     (∀ d,a≤ d→ d< b→ν d {t.take k}≤ T)→
     |∑ d∈Finset.Ico a b,(-1:ℝ)^ d* pair (G d) (cr u v (vecAt t k))|≤
     100*(P.m j* aao_ P j {t.take k}+64* T+ P.m j* epsV P (t.take k)):=by
    intro a b k hb hk T hT hTd
    have h1:=adm_ ht (show k< t.length by omega) (abd_ (ih a b hb) u v)
    have hz':∀ i,n≤ i→ cr u v (vecAt t k) i=0:=by
     rw [← aer_]
     exact hz k (k+1) (by omega)
    rw [aa6_,ag2_ (P.m j:ℝ) G a b n hz',abs_mul,
     abs_of_pos (inv_pos.2 hm),inv_mul_le_iff₀ hm,ag0_,harith] at h1
    refine h1.trans ?_
    have h2:supM (b - a) (fun d=>ν (a+ d)) {t.take k}≤ T:=
     ald_ hT _ fun d hd=>hTd (a+ d) (by omega) (by omega)
    linarith
   have h1:=alm_ S ht hxy hy u v hC hd (d0:=d0)
    (θ:=supM (d1 - d0) (fun d=>ν (d0+ d)) (segS t x y)) (alf_ _)
    (fun d h1 h2=>by
     have h3:=ale_ (νs:=fun d=>ν (d0+ d)) (S:=segS t x y) (d1 - d0) (d - d0)
      (by omega)
     simp only [show d0+(d - d0)=d by omega] at h3
     exact h3)
   show |pair ((P.m j:ℝ)⁻¹•∑ d∈Finset.range (d1 - d0),
     (-1:ℝ)^(d0+ d)• cr 0 (n+1) (G (d0+ d))) (cr u v (seg t x y))|≤
    1000*(avgMass P j (d1 - d0) (fun d=>ν (d0+ d)) (segS t x y)+ epsV P (t.take x))
   rw [ag2_ (P.m j:ℝ) G d0 d1 (n+1) (fun i hi'=>hz x y hy i (by omega)),abs_mul,
    abs_of_pos (inv_pos.2 hm),inv_mul_le_iff₀ hm,ag0_,harith]
   exact h1
lemma ag3_ (f:ℕ→ℝ) (C:ℝ) (h:∀ r,|f r|≤ C):
  ∃ o,Tendsto f (hyperfilter ℕ:Filter ℕ) (𝓝 o):=by
 obtain ⟨o,_,ho⟩:=(isCompact_Icc (a:=-C) (b:=C)).ultrafilter_le_nhds
  ((hyperfilter ℕ).map f) (by
    rw [Ultrafilter.coe_map,Filter.le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' fun r=>abs_le.1 (h r)))
 exact ⟨o,ho⟩
lemma ag4_ {ν:Mass} (h:MassOK ν) (S:Set Hist):ν S≤2:=by
 have:=h.flat {([]:Hist)} (fun _=>S) (by simp)
 simpa [phiLog] using this
lemma alo_ {ν:Mass} (h:MassOK ν):ν ∅ = 0:=by
 by_contra hne
 have h0:0<ν ∅:=lt_of_le_of_ne (h.nonneg _) (Ne.symm hne)
 obtain ⟨k,hk⟩:=exists_nat_gt (2/ν ∅)
 obtain ⟨B,hB⟩:=Infinite.exists_subset_card_eq Hist (2^ k)
 have h1:=h.flat B (fun _=>∅) (fun _ _ _ _ _=>Set.disjoint_empty _)
 rw [Finset.sum_const,hB,nsmul_eq_mul] at h1
 have h2:phiLog ((2^ k:ℕ):ℝ)=1+ k:=by
  unfold phiLog
  push_cast
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
  ring
 rw [h2] at h1
 have h3:(0:ℝ)< ((2^ k:ℕ):ℝ):=by positivity
 rw [div_lt_iff₀ h0] at hk
 nlinarith [mul_pos h3 (sub_pos.2 hk),mul_pos h3 h0]
lemma alp_ {ν:Mass} (h:MassOK ν):∃ γ:ℝ,0<γ∧∀ S,0<ν S→γ≤ν S:=by
 classical
 obtain ⟨F,hF⟩:=h.fin
 let T:Finset ℝ:=(F.powerset.image fun A:Finset Hist=>ν (A:Set Hist)).filter (0 < ·)
 have hT:∀ S,0<ν S→ν S∈T:=by
  intro S hS
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨F.filter (· ∈ S),
   Finset.mem_powerset.2 (Finset.filter_subset _ _),?_⟩,hS⟩
  rw [hF S]
  congr 1
  ext a
  simp [and_comm]
 by_cases hne:T.Nonempty
 ·exact ⟨T.min' hne,(Finset.mem_filter.1 (T.min'_mem hne)).2,fun S hS=>T.min'_le _ (hT S hS)⟩
 ·exact ⟨1,one_pos,fun S hS=>absurd ⟨_,hT S hS⟩ hne⟩
lemma alq_ {ν:Mass} (h:MassOK ν) {δ:ℝ} (hδ:0<δ):
  {y:Hist | δ≤ν {a | y <+: a}}.Finite:=by
 classical
 obtain ⟨F,hF⟩:=h.fin
 refine (F.biUnion fun a=>a.inits.toFinset).finite_toSet.subset ?_
 intro y (hy:δ≤ν {a | y <+: a})
 have hne:({a | y <+: a} ∩ (F:Set Hist)).Nonempty:=by
  rw [Set.nonempty_iff_ne_empty]
  intro h0
  rw [hF,h0,alo_ h] at hy
  linarith
 obtain ⟨a,ha,haF⟩:=hne
 exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a,haF,List.mem_toFinset.2 ((List.mem_inits _ _).2 ha)⟩)
lemma alr_ {ν:ℕ→ Mass} (hν:∀ r,MassOK (ν r)) {om:Hist→ℝ}
  (hom:∀ y,Tendsto (fun r=>ν r {h | y <+: h}) (hyperfilter ℕ:Filter ℕ) (𝓝 (om y)))
  {τ:ℝ} (hτ:0<τ):∃ K:ℕ,∀ Q:Finset Hist,(∀ y∈Q,τ≤ om y)→
   (∀ y∈Q,∀ y'∈Q,y≠ y'→¬ y <+: y')→ Q.card≤ K:=by
 refine ⟨⌈(2:ℝ)^(2/τ)⌉₊,fun Q h1 h2=>?_⟩
 rcases Q.eq_empty_or_nonempty with h0 | h0
 ·simp [h0]
 have h3:phiLog Q.card*∑ y∈Q,om y≤2* Q.card:=by
  refine le_of_tendsto ((tendsto_finsetSum Q fun y _=>hom y).const_mul _)
   (Filter.Eventually.of_forall fun r=>?_)
  refine (hν r).flat Q (fun y=>{h | y <+: h}) ?_
  intro y hy y' hy' hne
  rw [Set.disjoint_left]
  intro a ha ha'
  rcases List.prefix_or_prefix_of_prefix ha ha' with h | h
  ·exact h2 y hy y' hy' hne h
  ·exact h2 y' hy' y hy hne.symm h
 have h4:(1:ℝ)≤ Q.card:=by exact_mod_cast h0.card_pos
 have h5:(Q.card:ℝ)*τ≤∑ y∈Q,om y:=by
  have:=Finset.card_nsmul_le_sum Q om τ h1
  rwa [nsmul_eq_mul] at this
 have h6:=aci_ h4
 have h7:phiLog Q.card*τ≤2:=by
  have h8:phiLog Q.card*(Q.card*τ)≤2* Q.card:=
   (mul_le_mul_of_nonneg_left h5 (by linarith)).trans h3
  by_contra h9
  push Not at h9
  nlinarith
 have h8:Real.logb 2 Q.card≤2/τ:=by
  rw [le_div_iff₀ hτ]
  unfold phiLog at h7
  nlinarith
 rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)] at h8
 exact_mod_cast h8.trans (Nat.le_ceil _)
lemma als_ {G:Arr} {lo hi:ℕ} (hG:∀ i∈G.support,lo≤ i∧i< hi) (hlh:lo< hi)
  {n:ℕ} {w:Option ℕ} {ν:Mass} (h:Wn P n w G ν) {p:ℕ→ Entry}
  (hp:∀ k,pre p k∈VTree P):|aa2_ G hi p|≤4500:=by
 have h1:=aeq_ (hp hi) (show 0< hi by omega) (aet_ p hi).ge 0 hi h
 have h2:pair G (cr 0 hi (seg (pre p hi) 0 hi))=aa2_ G hi p:=
  adt_ hG fun i _ h3=>by rw [aau_,if_pos (show 0≤ i∧i< hi from ⟨Nat.zero_le _,h3⟩)]
 rw [h2] at h1
 have h3:=ag4_ (aah_ h) (segS (pre p hi) 0 hi)
 have h4:epsV P ((pre p hi).take 0)≤1:=by
  unfold epsV
  have h5:=aeu_ P (P.sV ((pre p hi).take 0))
  have h6:(1:ℝ)≤ P.m (P.sV ((pre p hi).take 0)):=by
   exact_mod_cast (by omega:1≤ P.m (P.sV ((pre p hi).take 0)))
  exact (div_le_one (by linarith)).2 h6
 linarith
lemma alt_ (P:Par) (p0:ℕ→ℕ) (g:ℕ→ Arr) (hp:StrictMono p0)
  (hs:∀ r,(g r).support⊆ Finset.Ico (p0 r) (p0 (r+1))) (hg:∀ r,g r∈WW P) (j:ℕ):
  ∃ r:ℕ→ℕ,StrictMono r∧∃ ν δ Br v,
   legal_Sel P j (fun l=>p0 (r l)) (fun l=>p0 (r l+1)) (fun l=>g (r l)) ν δ Br v:=by
 classical
 have hg':∀ r,∃ n w ν,Wn P n w (g r) ν:=hg
 choose n0 w0 ν hW using hg'
 have hν:∀ r,MassOK (ν r):=fun r=>aah_ (hW r)
 have hsu:∀ r,∀ i∈(g r).support,p0 r≤ i∧i< p0 (r+1):=fun r i hi=>
  Finset.mem_Ico.1 (hs r hi)
 have hL:(0:ℝ)< P.L j:=by
  exact_mod_cast (by have:=af4_ P j; omega:0< P.L j)
 choose γ hγ0 hγ using fun r=>alp_ (hν r)
 let δ:ℕ→ℝ:=fun r=>
  (Finset.range (r+1)).inf' ⟨0,Finset.mem_range.2 (Nat.succ_pos r)⟩ γ/ P.L j
 have hδ0:∀ r,0<δ r:=fun r=>
  div_pos ((Finset.lt_inf'_iff _).2 fun s _=>hγ0 s) hL
 have hδa:∀ r r',r≤ r'→δ r'≤δ r:=fun r r' h=>
  div_le_div_of_nonneg_right (Finset.inf'_mono γ
   (Finset.range_subset_range.2 (by omega)) ⟨0,Finset.mem_range.2 (Nat.succ_pos r)⟩) hL.le
 have hδγ:∀ r,P.L j*δ r≤γ r:=fun r=>by
  show (P.L j:ℝ)*(_/ P.L j)≤γ r
  rw [mul_div_cancel₀ _ hL.ne']
  exact Finset.inf'_le γ (Finset.mem_range.2 (Nat.lt_succ_self r))
 have hom':∀ y:Hist,∃ o,Tendsto (fun r=>ν r {h | y <+: h})
   (hyperfilter ℕ:Filter ℕ) (𝓝 o):=fun y=>
  ag3_ _ 2 fun r=>by
   rw [abs_of_nonneg ((hν r).nonneg _)]
   exact ag4_ (hν r) _
 choose om hom using hom'
 have hfb:∀ r,∃ (Br:Finset (ℕ→ Entry)) (Nb:Finset Hist),
   (∀ p∈Br,∀ k,pre p k∈{y | y∈VTree P∧δ r/2≤ om y})∧
   ∀ y∈{y | y∈VTree P∧δ r/2≤ om y},(∃ p∈Br,∃ k,y=pre p k)∨ y∈Nb:=by
  intro r
  obtain ⟨K,hK⟩:=alr_ hν hom (half_pos (hδ0 r))
  refine agr_ _ ?_ K fun Q h1 h2=>hK Q (fun y hy=>(h1 y hy).2) h2
  rintro s t hst ⟨h1,h2⟩
  refine ⟨agw_ hst h1,h2.trans ?_⟩
  exact le_of_tendsto_of_tendsto' (hom t) (hom s) fun r=>
   (hν r).mono _ _ fun a (ha:t <+: a)=>(hst.trans ha:s <+: a)
 choose Br Nb hBr hNb using hfb
 have hv':∀ p:ℕ→ Entry,∃ o,(∀ k,pre p k∈VTree P)→
   Tendsto (fun r=>aa2_ (g r) (p0 (r+1)) p) (hyperfilter ℕ:Filter ℕ) (𝓝 o):=by
  intro p
  by_cases h:∀ k,pre p k∈VTree P
  ·obtain ⟨o,ho⟩:=ag3_ (fun r=>aa2_ (g r) (p0 (r+1)) p) 4500 fun r=>
    als_ (hsu r) (hp (Nat.lt_succ_self r)) (hW r) h
   exact ⟨o,fun _=>ho⟩
  ·exact ⟨0,fun h'=>absurd h' h⟩
 choose v hv using hv'
 let R:ℕ→ℕ→ Prop:=fun r r'=>r< r'∧
  (∀ y∈{y:Hist | δ r≤ν r {a | y <+: a}},|ν r' {a | y <+: a} - om y|≤δ r/2)∧
  (∀ p∈Br r,|aa2_ (g r') (p0 (r'+1)) p - v p|≤δ r)∧
  ∀ y∈Nb r,endAt y y.length≤ p0 r'
 have hR:∀ r,∀ᶠ r' in (hyperfilter ℕ:Filter ℕ),R r r':=by
  intro r
  have hat:=Nat.hyperfilter_le_atTop
  have r1:∀ᶠ r' in (hyperfilter ℕ:Filter ℕ),r< r':=
   (Filter.eventually_gt_atTop r).filter_mono hat
  have r2:∀ᶠ r' in (hyperfilter ℕ:Filter ℕ),∀ y∈{y:Hist | δ r≤ν r {a | y <+: a}},
    |ν r' {a | y <+: a} - om y|≤δ r/2:=by
   refine (Filter.eventually_all_finite (alq_ (hν r) (hδ0 r))).2 fun y _=>?_
   filter_upwards [Metric.tendsto_nhds.1 (hom y) _ (half_pos (hδ0 r))] with r' h
   rw [Real.dist_eq] at h
   exact h.le
  have r3:∀ᶠ r' in (hyperfilter ℕ:Filter ℕ),∀ p∈Br r,
    |aa2_ (g r') (p0 (r'+1)) p - v p|≤δ r:=by
   refine (Filter.eventually_all_finset (Br r)).2 fun p hpB=>?_
   filter_upwards [Metric.tendsto_nhds.1 (hv p fun k=>(hBr r p hpB k).1) _ (hδ0 r)] with r' h
   rw [Real.dist_eq] at h
   exact h.le
  have r4:∀ᶠ r' in (hyperfilter ℕ:Filter ℕ),∀ y∈Nb r,endAt y y.length≤ p0 r':=by
   refine (Filter.eventually_all_finset (Nb r)).2 fun y _=>?_
   refine Filter.Eventually.filter_mono hat ?_
   filter_upwards [Filter.eventually_ge_atTop (endAt y y.length)] with r' h
   exact h.trans (hp.le_apply)
  filter_upwards [r1,r2,r3,r4] with r' a1 a2 a3 a4
  exact ⟨a1,a2,a3,a4⟩
 obtain ⟨r,_,hr⟩:=exists_seq_of_forall_finset_exists (fun _:ℕ=>True) R
  (fun s _=>by
   obtain ⟨y,hy⟩:=((Filter.eventually_all_finset s).2 fun x _=>hR x).exists
   exact ⟨y,trivial,hy⟩)
 have hrm:StrictMono r:=fun a b h=>(hr a b h).1
 refine ⟨r,hrm,fun l=>ν (r l),fun l=>δ (r l),fun l=>(Br (r l):Set (ℕ→ Entry)),v,?_⟩
 refine
  {lohi:=fun l=>hp (Nat.lt_succ_self _)
   hilo:=fun l l' h=>hp.monotone (hrm h)
   supp:=fun l=>hsu (r l)
   wn:=fun l=>⟨n0 (r l),w0 (r l),hW (r l)⟩
   dpos:=fun D=>hδ0 _
   gap:=fun D S h=>(hδγ (r D)).trans (hγ (r D) S h)
   br:=fun D p hpB k=>(hBr (r D) p hpB k).1
   val:=fun D l h p hpB=>(hr D l h).2.2.1 p hpB
   tree:=?_ }
 intro D l l' h1 h2 y hy hyl h3 h4
 have h5:δ (r l)≤δ (r D):=hδa _ _ (hrm h1).le
 have h6:=(hr l l' h2).2.1 y (h5.trans h3)
 have h7:δ (r D)/2≤ om y:=by
  have:=(abs_le.1 h6).2
  linarith
 rcases hNb (r D) y ⟨hy,h7⟩ with h8 | h8
 ·exact Or.inl h8
 ·exact Or.inr fun l'' h9=>(hr D l'' h9).2.2.2 y h8
theorem ag5_ (P:Par) (p:ℕ→ℕ) (g:ℕ→ Arr) (hp:StrictMono p)
  (hs:∀ r,(g r).support⊆ Finset.Ico (p r) (p (r+1))) (hg:∀ r,g r∈WW P) (j:ℕ):
  ∃ r:ℕ→ℕ,StrictMono r∧∀ N≤ P.L j,∃ n ν,
   Wn P n (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,(-1:ℝ)^ d• g (r d)) ν:=by
 obtain ⟨r,hr,ν,δ,Br,v,S⟩:=alt_ P p g hp hs hg j
 refine ⟨r,hr,fun N hN=>⟨p (r N),avgMass P j (N - 0) (fun d=>ν (0+ d)),?_⟩⟩
 have h1:Wn P (p (r N)) (some j) ((P.m j:ℝ)⁻¹•∑ d∈Finset.range (N - 0),
   (-1:ℝ)^(0+ d)• cr 0 (p (r N)) (g (r (0+ d)))) (avgMass P j (N - 0) fun d=>ν (0+ d)):=
  aln_ S (p (r N)) 0 N hN
 have h2:∑ d∈Finset.range (N - 0),(-1:ℝ)^(0+ d)• cr 0 (p (r N)) (g (r (0+ d)))=
   ∑ d∈Finset.range N,(-1:ℝ)^ d• g (r d):=by
  rw [Nat.sub_zero]
  refine Finset.sum_congr rfl fun d hd=>?_
  rw [Finset.mem_range] at hd
  rw [zero_add,adh_]
  intro i hi
  have h3:=(Finset.mem_Ico.1 (hs (r d) hi)).2
  exact ⟨Nat.zero_le _,h3.trans_le (hp.monotone (hr hd))⟩
 rw [h2] at h1
 exact h1
end LegalMod
section PathMod
variable {P:Par}
theorem alu_ (x:Arr):pair 0 x=0:=by
 simp [pair]
theorem alv_ (j:ℕ):∃ n ν,Wn P n (some j) 0 ν:=by
 refine ⟨1,avgMass P j 0 (fun _ _=>0),?_⟩
 have h:=agk_ (P:=P) (n:=0) (j:=j) (N:=0) (p:=fun _=>0)
  (f:=fun _=>0) (νs:=fun _ _=>0) (Nat.zero_le _) (fun _ _ _=>le_rfl)
  (fun d hd=>absurd hd (Nat.not_lt_zero _)) (fun d hd=>absurd hd (Nat.not_lt_zero _)) ?_
 ·simp only [Finset.range_zero,Finset.sum_empty,smul_zero] at h
  exact h
 ·intro t _ _ x y _ _ u v
  have h1:0≤ avgMass P j 0 (fun _ _=>0) (segS t x y):=by
   unfold avgMass
   simp only [supM]
   split_ifs <;> norm_num
  have h2:0≤ epsV P (t.take x):=by
   unfold epsV
   positivity
  simp only [Finset.range_zero,Finset.sum_empty,smul_zero,alu_,abs_zero]
  exact mul_nonneg (by norm_num) (add_nonneg h1 h2)
theorem aey_ {h:Hist} {φ:Arr} (hok:PathOK P h φ) (u w:ℕ):
  cr u w (pathVal h φ)∈WW P:=by
 obtain ⟨hF,hφ,hW⟩:=hok
 choose n0 ν0 hν0 using hW
 let D:PD:=⟨1,0,fun _=>1,fun _=>u,fun _=>w,fun _=>0,fun _=>h,
  fun _=>φ,fun _ c=>if hc:c≤ h.length then ν0 c hc else 0⟩
 have hS:D.Syn P:=
  {N_le:=le_rfl
   a_le:=fun _ _=>by simp [D]
   lo_ge:=fun _ _=>Nat.zero_le _
   node:=fun _ _=>hF
   r_le:=fun _ _=>Nat.zero_le _
   r_end:=fun _ _=>le_rfl
   inc:=fun b hb b' hb' hne=>by
    exfalso
    have:b=0:=by simpa [D] using hb
    have:b'=0:=by simpa [D] using hb'
    omega
   last:=fun _ _=>hφ }
 have hM:∀ b< D.N,∀ c≤(D.h b).length,∃ n,
   Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c):=by
  intro b _ c hc
  refine ⟨n0 c hc,?_⟩
  simp only [D,dif_pos hc]
  exact hν0 c hc
 obtain ⟨n,hn⟩:=acq_ hS hM
 have hv:D.val=cr u w (pathVal h φ):=by
  simp [PD.val,D]
 exact ⟨n,none,D.mass,hv ▸ hn⟩
theorem abg_ (p:ℕ→ Entry) (k:ℕ):(pre p k).length=k:=by
 simp [pre]
theorem aa9_ (p:ℕ→ Entry) {c k:ℕ} (hc:c≤ k):(pre p k).take c=pre p c:=by
 simp [pre,← List.map_take,List.take_range,min_eq_left hc]
theorem alw_ (p:ℕ→ Entry) {c k:ℕ} (hc:c< k):
  (pre p k).getD c (0,0)=p c:=by
 simp [pre,List.getD_eq_getElem?_getD,List.getElem?_range hc]
theorem adw_ (p:ℕ→ Entry) {c k:ℕ} (hc:c< k):
  vecAt (pre p k) c=toR (p c).2:=by
 unfold vecAt
 rw [alw_ p hc]
theorem aez_ {p:ℕ→ Entry} (hp:p∈Gam P) (M:ℕ):PathOK P (pre p M) 0:=by
 refine ⟨(hp M).1,by simp,?_⟩
 intro c hc
 rw [abg_] at hc
 rcases Nat.lt_or_ge c M with hlt | hge
 ·obtain ⟨n,ν,h⟩:=(hp c).2
  refine ⟨n,ν,?_⟩
  have e1:pc (pre p M) 0 c=toR (p c).2:=by
   simp [pc,abg_,hlt,adw_ p hlt]
  rw [e1,aa9_ p hc]
  exact h
 ·have hcM:c=M:=le_antisymm hc hge
  subst hcM
  have e1:pc (pre p c) 0 c=0:=by
   simp [pc,abg_]
  rw [e1,aa9_ p le_rfl]
  exact alv_ _
theorem ab7_ {x:Arr} {u w:ℕ} (hx:∀ i∈x.support,u≤ i∧i< w)
  (f:Arr):pair (cr u w f) x=pair f x:=by
 unfold cr
 rw [aam_]
 congr 1
 rw [Finsupp.filter_eq_self_iff]
 intro i hi
 exact hx i (Finsupp.mem_support_iff.mpr hi)
theorem ag6_ (p:ℕ→ Entry) (x:Arr):
  brVal p x=pair (cr 0 (x.support.sup (· + 1)) (pathVal (pre p (x.support.sup (· + 1))) 0)) x:=by
 set M:=x.support.sup (· + 1) with hMdef
 have hx:∀ i∈x.support,0≤ i∧i< M:=by
  intro i hi
  refine ⟨Nat.zero_le _,?_⟩
  have:=Finset.le_sup (f:=(· + 1)) hi
  simp only [hMdef]
  omega
 rw [ab7_ hx]
 unfold pathVal brVal
 rw [← hMdef,aab_,aai_,abg_,Finset.sum_range_succ]
 have elast:pc (pre p M) 0 M=0:=by simp [pc,abg_]
 rw [elast,smul_zero,aap_,add_zero]
 refine Finset.sum_congr rfl fun c hc=>?_
 have hc':c< M:=Finset.mem_range.mp hc
 rw [aaf_]
 have e1:pc (pre p M) 0 c=toR (p c).2:=by
  simp [pc,abg_,hc',adw_ p hc']
 rw [e1,aab_]
theorem ae0_ {p:ℕ→ Entry} (hp:p∈Gam P) {x:Arr} (hx:InBall (WW P) x):
  |brVal p x|≤1:=by
 rw [ag6_]
 exact hx _ (aey_ (aez_ hp _) _ _)
noncomputable def aac_ (P:Par) (x:Arr) (y:Hist):ℝ:=
 sSup ({0} ∪ {s | ∃ h φ u w,PathOK P h φ∧y <+: h∧s=|pair (cr u w (pathVal h φ)) x|})
theorem ag7_ {x:Arr} (hx:InBall (WW P) x) (y:Hist):
  BddAbove ({0} ∪ {s | ∃ h φ u w,PathOK P h φ∧y <+: h∧
   s=|pair (cr u w (pathVal h φ)) x|}):=by
 refine ⟨1,?_⟩
 rintro s (hs | ⟨h,φ,u,w,hok,_,rfl⟩)
 ·rw [Set.mem_singleton_iff] at hs
  rw [hs]
  norm_num
 ·exact hx _ (aey_ hok u w)
theorem acy_ {x:Arr} (hx:InBall (WW P) x) (y:Hist):0≤ aac_ P x y:=
 le_csSup (ag7_ hx y) (Or.inl rfl)
theorem alx_ {x:Arr} (hx:InBall (WW P) x) (y:Hist):aac_ P x y≤1:=by
 refine csSup_le ⟨0,Or.inl rfl⟩ ?_
 rintro s (hs | ⟨h,φ,u,w,hok,_,rfl⟩)
 ·rw [Set.mem_singleton_iff] at hs
  rw [hs]
  norm_num
 ·exact hx _ (aey_ hok u w)
theorem acz_ {x:Arr} (hx:InBall (WW P) x) {y h:Hist} {φ:Arr} (hok:PathOK P h φ)
  (hy:y <+: h) (u w:ℕ):|pair (cr u w (pathVal h φ)) x|≤ aac_ P x y:=
 le_csSup (ag7_ hx y) (Or.inr ⟨h,φ,u,w,hok,hy,rfl⟩)
theorem ag8_ {x:Arr} (hx:InBall (WW P) x) {y y':Hist} (hyy:y <+: y'):
  aac_ P x y'≤ aac_ P x y:=by
 refine csSup_le ⟨0,Or.inl rfl⟩ ?_
 rintro s (hs | ⟨h,φ,u,w,hok,hy,rfl⟩)
 ·rw [Set.mem_singleton_iff] at hs
  rw [hs]
  exact acy_ hx y
 ·exact acz_ hx hok (hyy.trans hy) u w
theorem aly_ {y h:Hist} (hy:y <+: h):endAt h y.length=endAt y y.length:=by
 obtain ⟨t,rfl⟩:=hy
 cases hl:y.length with
 | zero=>rfl
 | succ j=>
   simp only [endAt]
   rw [List.getD_append _ _ _ _ (by omega)]
theorem alz_ {x:Arr} {n:ℕ} (hxs:∀ i∈x.support,n≤ i) (u w:ℕ) (f:Arr):
  pair (cr (max n u) w f) x=pair (cr u w f) x:=by
 unfold cr
 rw [aam_,aam_]
 congr 1
 ext i
 simp only [Finsupp.filter_apply]
 by_cases hi:x i=0
 ·simp [hi]
 ·have hn:=hxs i (Finsupp.mem_support_iff.mpr hi)
  have e:(max n u≤ i∧i< w)↔(u≤ i∧i< w):=by
   constructor
   ·rintro ⟨h1,h2⟩
    exact ⟨le_trans (le_max_right _ _) h1,h2⟩
   ·rintro ⟨h1,h2⟩
    exact ⟨max_le hn h1,h2⟩
  by_cases hc:u≤ i∧i< w
  ·rw [if_pos (e.mpr hc),if_pos hc]
  ·rw [if_neg (fun h=>hc (e.mp h)),if_neg hc]
theorem ag9_ {x:Arr} (hx:InBall (WW P) x) (n:ℕ)
  (hxs:∀ i∈x.support,n≤ i) (Q:Finset Hist) (hQ:Q.card≤ n+1)
  (hQF:∀ y∈Q,FNode P y∧endAt y y.length≤ n)
  (hQa:∀ y∈Q,∀ y'∈Q,y≠ y'→¬ y <+: y'):
  ∑ y∈Q,aac_ P x y≤1:=by
 classical
 refine le_of_forall_pos_le_add fun ε hε=>?_
 set δ:ℝ:=ε/(Q.card+1) with hδ
 have hδpos:0<δ:=by positivity
 have hw:∀ y,∃ H:Hist,∃ Φ:Arr,∃ u w:ℕ,(PathOK P H Φ∧y <+: H∧
   aac_ P x y - δ< |pair (cr u w (pathVal H Φ)) x|)∨ aac_ P x y<δ:=by
  intro y
  have hlt0:aac_ P x y - δ< aac_ P x y:=by linarith
  obtain ⟨s,hs,hlt⟩:=exists_lt_of_lt_csSup (s:=({0} ∪ {s | ∃ h φ u w,PathOK P h φ∧
   y <+: h∧s=|pair (cr u w (pathVal h φ)) x|})) ⟨0,Or.inl rfl⟩ hlt0
  rcases hs with hs | ⟨h,φ,u,w,hok,hy,rfl⟩
  ·rw [Set.mem_singleton_iff] at hs
   rw [hs] at hlt
   exact ⟨[],0,0,0,Or.inr (by linarith)⟩
  ·exact ⟨h,φ,u,w,Or.inl ⟨hok,hy,hlt⟩⟩
 choose H Φ U Wd hHW using hw
 set Q':=Q.filter (fun y=>PathOK P (H y) (Φ y)∧y <+: H y∧
  aac_ P x y - δ< |pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|) with hQ'
 have hQ'm:∀ y∈Q',y∈Q∧PathOK P (H y) (Φ y)∧y <+: H y∧
   aac_ P x y - δ< |pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|:=by
  intro y hy
  exact Finset.mem_filter.mp hy
 have hmain:∑ y∈Q',|pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|≤1:=by
  have hmem:∀ y c,∃ ν:Mass,y∈Q'→ c≤(H y).length→
    ∃ m,Wn P m (some (P.sF ((H y).take c))) (pc (H y) (Φ y) c) ν:=by
   intro y c
   by_cases hy:y∈Q'∧c≤(H y).length
   ·obtain ⟨m,ν,hm⟩:=(hQ'm y hy.1).2.1.2.2 c hy.2
    exact ⟨ν,fun _ _=>⟨m,hm⟩⟩
   ·exact ⟨0,fun h1 h2=>absurd ⟨h1,h2⟩ hy⟩
  choose μ0 hμ0 using hmem
  let e:ℕ→ Hist:=fun b=>if hb:b< Q'.card then (Q'.equivFin.symm ⟨b,hb⟩).1 else []
  have he:∀ b< Q'.card,e b∈Q':=by
   intro b hb
   simp only [e,dif_pos hb]
   exact (Q'.equivFin.symm ⟨b,hb⟩).2
  have heinj:∀ b< Q'.card,∀ b'< Q'.card,e b=e b'→ b=b':=by
   intro b hb b' hb' hee
   simp only [e,dif_pos hb,dif_pos hb'] at hee
   have:=Q'.equivFin.symm.injective (Subtype.ext hee)
   exact congrArg Fin.val this
  let σ:Hist→ℝ:=fun y=>
   if 0≤ pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x then 1 else -1
  have hσ:∀ y,σ y* pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x=
    |pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|:=by
   intro y
   simp only [σ]
   split_ifs with h0
   ·rw [abs_of_nonneg h0,one_mul]
   ·rw [abs_of_neg (not_le.mp h0)]
    ring
  let D:PD:=⟨Q'.card,n,fun b=>σ (e b),fun b=>max n (U (e b)),fun b=>Wd (e b),
   fun b=>(e b).length,fun b=>H (e b),fun b=>Φ (e b),fun b c=>μ0 (e b) c⟩
  have hS:D.Syn P:=
   {N_le:=(Finset.card_filter_le Q _).trans hQ
    a_le:=fun b _=>by
     show |σ (e b)|≤1
     simp only [σ]
     split_ifs <;> simp
    lo_ge:=fun b _=>le_max_left _ _
    node:=fun b hb=>(hQ'm _ (he b hb)).2.1.1
    r_le:=fun b hb=>(hQ'm _ (he b hb)).2.2.1.length_le
    r_end:=fun b hb=>by
     show endAt (H (e b)) (e b).length≤ n
     rw [aly_ (hQ'm _ (he b hb)).2.2.1]
     exact (hQF _ (hQ'm _ (he b hb)).1).2
    inc:=fun b hb b' hb' hne=>by
     show ¬ (H (e b)).take (e b).length <+: (H (e b')).take (e b').length
     rw [← List.prefix_iff_eq_take.mp (hQ'm _ (he b hb)).2.2.1,
      ← List.prefix_iff_eq_take.mp (hQ'm _ (he b' hb')).2.2.1]
     exact hQa _ (hQ'm _ (he b hb)).1 _ (hQ'm _ (he b' hb')).1
      (fun hee=>hne (heinj b hb b' hb' hee))
    last:=fun b hb=>(hQ'm _ (he b hb)).2.1.2.1 }
  have hM:∀ b< D.N,∀ c≤(D.h b).length,∃ m,
    Wn P m (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c):=
   fun b hb c hc=>hμ0 (e b) c (he b hb) hc
  obtain ⟨m,hm⟩:=acq_ hS hM
  have h1:=hx _ ⟨m,none,D.mass,hm⟩
  have hval:pair D.val x=∑ y∈Q',|pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|:=by
   unfold PD.val
   rw [aab_,aai_]
   refine Finset.sum_bij (fun b _=>e b) (fun b hb=>he b (Finset.mem_range.mp hb))
    (fun b hb b' hb' hee=>heinj b (Finset.mem_range.mp hb) b' (Finset.mem_range.mp hb') hee)
    ?_ ?_
   ·intro y hy
    refine ⟨(Q'.equivFin ⟨y,hy⟩).1,Finset.mem_range.mpr (Q'.equivFin ⟨y,hy⟩).2,?_⟩
    simp [e]
   ·intro b _
    show pair x (σ (e b)• cr (max n (U (e b))) (Wd (e b)) (pathVal (H (e b)) (Φ (e b))))=_
    rw [aaf_,aab_,alz_ hxs,hσ]
  rw [← hval]
  exact (le_abs_self _).trans h1
 have hsplit:=Finset.sum_filter_add_sum_filter_not Q (fun y=>PathOK P (H y) (Φ y)∧
  y <+: H y∧aac_ P x y - δ< |pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|)
  (fun y=>aac_ P x y)
 rw [← hsplit,← hQ']
 have hA:∑ y∈Q',aac_ P x y≤
   ∑ y∈Q',(|pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x| +δ):=
  Finset.sum_le_sum fun y hy=>by linarith [(hQ'm y hy).2.2.2]
 have hB:∑ y∈Q.filter (fun y=>¬ (PathOK P (H y) (Φ y)∧y <+: H y∧
   aac_ P x y - δ< |pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|)),aac_ P x y≤
   ∑ y∈Q.filter (fun y=>¬ (PathOK P (H y) (Φ y)∧y <+: H y∧
   aac_ P x y - δ< |pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|)),δ:=by
  refine Finset.sum_le_sum fun y hy=>?_
  have hy':=(Finset.mem_filter.mp hy).2
  rcases hHW y with h | h
  ·exact absurd h hy'
  ·exact h.le
 rw [Finset.sum_add_distrib] at hA
 have hsδ:=Finset.sum_filter_add_sum_filter_not Q (fun y=>PathOK P (H y) (Φ y)∧
  y <+: H y∧aac_ P x y - δ< |pair (cr (U y) (Wd y) (pathVal (H y) (Φ y))) x|)
  (fun _=>δ)
 rw [← hQ'] at hsδ
 have hQδ:∑ y∈Q,δ≤ε:=by
  rw [Finset.sum_const,nsmul_eq_mul,hδ,mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith
 linarith
noncomputable def aak_ (P:Par) {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr) (y:Hist):ℝ:=
 limUnder (𝒰:Filter ι) (fun α=>aac_ P (x α) y)
theorem abu_ {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr)
  (hball:∀ α,InBall (WW P) (x α)) (y:Hist):
  Tendsto (fun α=>aac_ P (x α) y) (𝒰:Filter ι) (𝓝 (aak_ P 𝒰 x y)):=by
 obtain ⟨a,-,ha⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).ultrafilter_le_nhds
  (𝒰.map (fun α=>aac_ P (x α) y))
  (by
   rw [Ultrafilter.coe_map,le_principal_iff]
   exact Filter.mem_map.mpr (Filter.univ_mem' fun α=>
    show aac_ P (x α) y∈Set.Icc 0 1 from
     ⟨acy_ (hball α) y,alx_ (hball α) y⟩))
 have ht:Tendsto (fun α=>aac_ P (x α) y) (𝒰:Filter ι) (𝓝 a):=by
  rw [Tendsto,← Ultrafilter.coe_map]
  exact ha
 exact tendsto_nhds_limUnder ⟨a,ht⟩
theorem aha_ {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr) (bl:ι→ℕ)
  (hx:∀ α,∀ i∈(x α).support,bl α≤ i) (hball:∀ α,InBall (WW P) (x α))
  (hfar:∀ n,∀ᶠ α in (𝒰:Filter ι),n≤ bl α) (Q:Finset Hist)
  (hQF:∀ y∈Q,FNode P y) (hQa:∀ y∈Q,∀ y'∈Q,y≠ y'→¬ y <+: y'):
  ∑ y∈Q,aak_ P 𝒰 x y≤1:=by
 have hlim:Tendsto (fun α=>∑ y∈Q,aac_ P (x α) y) (𝒰:Filter ι)
   (𝓝 (∑ y∈Q,aak_ P 𝒰 x y)):=
  tendsto_finset_sum Q fun y _=>abu_ 𝒰 x hball y
 refine le_of_tendsto hlim ?_
 filter_upwards [hfar (Q.card+∑ y∈Q,endAt y y.length)] with α hα
 refine ag9_ (hball α) (Q.card+∑ y∈Q,endAt y y.length)
  (fun i hi=>le_trans hα (hx α i hi)) Q (by omega) (fun y hy=>⟨hQF y hy,?_⟩) hQa
 have:=Finset.single_le_sum (f:=fun y=>endAt y y.length) (fun _ _=>Nat.zero_le _) hy
 omega
theorem al0_ {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr)
  (hball:∀ α,InBall (WW P) (x α)) {y y':Hist} (hyy:y <+: y'):
  aak_ P 𝒰 x y'≤ aak_ P 𝒰 x y:=
 le_of_tendsto_of_tendsto' (abu_ 𝒰 x hball y') (abu_ 𝒰 x hball y)
  fun α=>ag8_ (hball α) hyy
theorem ahb_ (t:Hist) {i k:ℕ} (hi:i< k):
  (t.take k).getD i (0,0)=t.getD i (0,0):=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_take,hi]
theorem abn_ (t:Hist) {j k:ℕ} (hj:j≤ k):endAt (t.take k) j=endAt t j:=by
 cases j with
 | zero=>rfl
 | succ i=>
   simp only [endAt]
   rw [ahb_ t (by omega)]
theorem adx_ (t:Hist) {j k:ℕ} (hj:j< k):vecAt (t.take k) j=vecAt t j:=by
 unfold vecAt
 rw [ahb_ t hj]
theorem ady_ {t:Hist} (ht:FNode P t) (k:ℕ):FNode P (t.take k):=by
 obtain ⟨hE,hG⟩:=ht
 have hl:∀ j< (t.take k).length,j< k∧j< t.length:=by
  intro j hj
  rw [List.length_take] at hj
  exact ⟨by omega,by omega⟩
 refine ⟨fun j hj=>?_,fun j hj i=>?_⟩
 ·obtain ⟨h1,h2⟩:=hl j hj
  rw [abn_ t h1.le,abn_ t (j:=j+1) h1,adx_ t h1]
  exact hE j h2
 ·obtain ⟨h1,h2⟩:=hl j hj
  rw [adx_ t h1,abn_ t (j:=j+1) h1,List.take_take,
   min_eq_left h1.le]
  exact hG j h2 i
theorem al1_ {x:Arr} {y:Hist} (h0:0< aac_ P x y):
  ∃ h φ,PathOK P h φ∧y <+: h:=by
 by_contra hne
 push_neg at hne
 have:aac_ P x y≤0:=by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro s (hs | ⟨h,φ,u,w,hok,hy,rfl⟩)
  ·rw [Set.mem_singleton_iff] at hs
   exact hs.le
  ·exact absurd hy (hne h φ hok)
 linarith
theorem al2_ {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr)
  (hball:∀ α,InBall (WW P) (x α)) {p:ℕ→ Entry} {τ:ℝ} (hτ:0<τ)
  (hp:∀ k,FNode P (pre p k)∧τ≤ aak_ P 𝒰 x (pre p k)):p∈Gam P:=by
 intro k
 refine ⟨(hp k).1,?_⟩
 have hev:=(abu_ 𝒰 x hball (pre p (k+1))).eventually
  (lt_mem_nhds (lt_of_lt_of_le hτ (hp (k+1)).2))
 obtain ⟨α,hα⟩:=hev.exists
 obtain ⟨h,φ,hok,hpre⟩:=al1_ hα
 have hlen0:=hpre.length_le
 rw [abg_] at hlen0
 obtain ⟨n,ν,hW⟩:=hok.2.2 k (by omega)
 have e:pre p (k+1)=h.take (k+1):=by
  have:=List.prefix_iff_eq_take.mp hpre
  rwa [abg_] at this
 have htk:h.take k=pre p k:=by
  rw [← aa9_ p (Nat.le_succ k),e,List.take_take,min_eq_left (Nat.le_succ k)]
 have hpc:pc h φ k=toR (p k).2:=by
  unfold pc
  rw [if_pos (show k< h.length by omega),← adx_ h (Nat.lt_succ_self k),← e,
   adw_ p (Nat.lt_succ_self k)]
 rw [hpc,htk] at hW
 exact ⟨n,ν,hW⟩
theorem al3_ {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr) (bl:ι→ℕ)
  (hx:∀ α,∀ i∈(x α).support,bl α≤ i) (hball:∀ α,InBall (WW P) (x α))
  (hfar:∀ n,∀ᶠ α in (𝒰:Filter ι),n≤ bl α) {τ:ℝ} (hτ:0<τ):
  ∃ (Br:Finset (ℕ→ Entry)) (Nb:Finset Hist),
   (∀ p∈Br,p∈Gam P∧∀ k,τ≤ aak_ P 𝒰 x (pre p k))∧
   ∀ y,FNode P y→τ≤ aak_ P 𝒰 x y→(∃ p∈Br,∃ k,y=pre p k)∨ y∈Nb:=by
 have hM:∀ s t:Hist,s <+: t→ t∈{y | FNode P y∧τ≤ aak_ P 𝒰 x y}→
   s∈{y | FNode P y∧τ≤ aak_ P 𝒰 x y}:=by
  intro s t hst ht
  refine ⟨?_,le_trans ht.2 (al0_ 𝒰 x hball hst)⟩
  rw [List.prefix_iff_eq_take.mp hst]
  exact ady_ ht.1 _
 have hK:∀ Q:Finset Hist,(∀ y∈Q,y∈{y | FNode P y∧τ≤ aak_ P 𝒰 x y})→
   (∀ y∈Q,∀ y'∈Q,y≠ y'→¬ y <+: y')→ Q.card≤⌊1/τ⌋₊:=by
  intro Q hQ hQa
  have hs:=aha_ 𝒰 x bl hx hball hfar Q (fun y hy=>(hQ y hy).1) hQa
  have hc:(Q.card:ℝ)*τ≤1:=by
   calc (Q.card:ℝ)*τ=∑ y∈Q,τ:=by simp
    _≤∑ y∈Q,aak_ P 𝒰 x y:=Finset.sum_le_sum fun y hy=>(hQ y hy).2
    _≤1:=hs
  apply Nat.le_floor
  rw [le_div_iff₀ hτ]
  exact hc
 obtain ⟨Br,Nb,h1,h2⟩:=agr_ _ hM _ hK
 refine ⟨Br,Nb,fun p hp=>⟨al2_ 𝒰 x hball hτ (h1 p hp),fun k=>(h1 p hp k).2⟩,
  fun y hy hτy=>h2 y ⟨hy,hτy⟩⟩
theorem ahc_ {t:Hist} (ht:Ends t):∀ k≤ t.length,k≤ endAt t k:=by
 intro k
 induction k with
 | zero=>intro _; exact Nat.zero_le _
 | succ k ih=>
   intro hk
   have h1:=ih (by omega)
   have h2:=(ht k (by omega)).1
   omega
theorem al4_ (n:ℕ):{y:Hist | FNode P y∧endAt y y.length≤ n}.Finite:=by
 classical
 let G:Hist→ Set ℚ:=fun y=>↑((Finset.range (n+1) ×ˢ
  Finset.Icc (-((4:ℤ)^ n* P.m (P.sF y))) ((4:ℤ)^ n* P.m (P.sF y))).image
  (fun q:ℕ × ℤ=>(q.2:ℚ)/((4:ℚ)^ q.1* P.m (P.sF y))))
 let Z:Hist→ Set (ℕ →₀ ℚ):=fun y=>{z | ∀ i,(z i≠0→ i< n)∧z i∈G y}
 have hZ:∀ y,(Z y).Finite:=by
  intro y
  refine Set.Finite.of_finite_image (f:=fun z:ℕ →₀ ℚ=>fun i:Fin n=>z i) ?_ ?_
  ·refine (Set.Finite.pi (t:=fun _:Fin n=>G y) fun _=>Finset.finite_toSet _).subset ?_
   rintro g ⟨z,hz,rfl⟩
   exact Set.mem_univ_pi.mpr fun i=>(hz i).2
  ·intro z hz z' hz' hzz
   ext i
   by_cases hi:i< n
   ·exact congrFun hzz ⟨i,hi⟩
   ·have a1:z i=0:=by
     by_contra h
     exact hi ((hz i).1 h)
    have a2:z' i=0:=by
     by_contra h
     exact hi ((hz' i).1 h)
    rw [a1,a2]
 let S:ℕ→ Set Hist:=fun k=>{y | FNode P y∧endAt y y.length≤ n∧y.length=k}
 have hS:∀ k,(S k).Finite:=by
  intro k
  induction k with
  | zero=>
    refine (Set.finite_singleton ([]:Hist)).subset ?_
    rintro y ⟨-,-,hy⟩
    exact List.length_eq_zero_iff.mp hy
  | succ k ih=>
    refine (ih.biUnion fun y _=>((Set.finite_Iic n).prod (hZ y)).image
     (fun e=>y ++ [e])).subset ?_
    rintro t ⟨htF,htn,htl⟩
    rcases List.eq_nil_or_concat t with h0 | ⟨L,b,rfl⟩
    ·subst h0
     simp at htl
    ·rw [List.concat_eq_append] at htF htn htl ⊢
     have hLl:L.length=k:=by simpa using htl
     have hLt:(L ++ [b]).take k=L:=by
      rw [← hLl]
      simp
     have hk:k< (L ++ [b]).length:=by simp [hLl]
     have hb:(L ++ [b]).getD k (0,0)=b:=by
      rw [← hLl]
      simp [List.getD_eq_getElem?_getD]
     have hend:endAt (L ++ [b]) (k+1)=b.1:=by
      simp only [endAt]
      rw [hb]
     have hlen:(L ++ [b]).length=k+1:=by simp [hLl]
     rw [hlen] at htn
     have hb1:b.1≤ n:=by
      rw [← hend]
      exact htn
     have hLF:FNode P L:=by
      rw [← hLt]
      exact ady_ htF k
     have hLe:endAt L L.length≤ n:=by
      rw [hLl,← hLt,abn_ _ le_rfl]
      exact le_trans (htF.1 k hk).1.le htn
     refine Set.mem_biUnion (x:=L) ⟨hLF,hLe,hLl⟩ ⟨b,⟨hb1,?_⟩,rfl⟩
     intro i
     have hv:vecAt (L ++ [b]) k=toR b.2:=by
      unfold vecAt
      rw [hb]
     have hvi:vecAt (L ++ [b]) k i=(b.2 i:ℝ):=by
      rw [hv]
      simp [toR]
     refine ⟨fun hne=>?_,?_⟩
     ·have hmem:i∈(vecAt (L ++ [b]) k).support:=by
       rw [Finsupp.mem_support_iff,hvi]
       exact_mod_cast hne
      have:=((htF.1 k hk).2 i hmem).2
      omega
     ·obtain ⟨h1,z,hz⟩:=htF.2 k hk i
      rw [hvi] at h1 hz
      rw [hend,hLt] at hz
      have hm:(0:ℝ)< P.m (P.sF L):=by
       obtain ⟨e,he⟩:=P.m_pow (P.sF L)
       rw [he]
       positivity
      have hD:(0:ℝ)<4^ b.1* P.m (P.sF L):=by positivity
      have hzabs:|(z:ℝ)|≤4^ n* P.m (P.sF L):=by
       rw [← hz,abs_mul,abs_of_pos hD]
       calc |(b.2 i:ℝ)| *(4^ b.1* P.m (P.sF L))≤1*(4^ b.1* P.m (P.sF L)):=
             mul_le_mul_of_nonneg_right h1 hD.le
        _≤4^ n* P.m (P.sF L):=by
         rw [one_mul]
         exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb1) hm.le
      have hzabs':|z|≤(4:ℤ)^ n* P.m (P.sF L):=by exact_mod_cast hzabs
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(b.1,z),Finset.mem_product.mpr
       ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb1),Finset.mem_Icc.mpr
        ⟨(by linarith [neg_abs_le z] : -((4:ℤ)^ n* P.m (P.sF L))≤ z),
          (by linarith [le_abs_self z]:z≤(4:ℤ)^ n* P.m (P.sF L))⟩⟩,?_⟩)
      show (z:ℚ)/((4:ℚ)^ b.1* P.m (P.sF L))=b.2 i
      have:(((z:ℚ)/((4:ℚ)^ b.1* P.m (P.sF L)):ℚ):ℝ)=(b.2 i:ℝ):=by
       push_cast
       rw [← hz,mul_div_cancel_right₀ _ hD.ne']
      exact_mod_cast this
 refine ((Set.finite_Iic n).biUnion fun k _=>hS k).subset ?_
 rintro y ⟨hyF,hyn⟩
 exact Set.mem_biUnion (x:=y.length) (le_trans (ahc_ hyF.1 _ le_rfl) hyn)
  ⟨hyF,hyn,rfl⟩
theorem ahd_ {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr) (bl:ι→ℕ)
  (hball:∀ α,InBall (WW P) (x α)) (hfar:∀ n,∀ᶠ α in (𝒰:Filter ι),n≤ bl α)
  (v:(ℕ→ Entry)→ℝ)
  (hv:∀ p∈Gam P,Tendsto (fun α=>brVal p (x α)) (𝒰:Filter ι) (𝓝 (v p)))
  (n:ℕ) {δ:ℝ} (hδ:0<δ) (Br:Finset (ℕ→ Entry)) (hBr:∀ p∈Br,p∈Gam P)
  (Nb:Finset Hist):
  ∀ᶠ α' in (𝒰:Filter ι),n≤ bl α'∧
   (∀ y∈{y:Hist | FNode P y∧endAt y y.length≤ n},
    |aac_ P (x α') y - aak_ P 𝒰 x y|≤δ)∧
   (∀ p∈Br,|brVal p (x α') - v p|≤δ)∧(∀ y∈Nb,endAt y y.length≤ bl α'):=by
 have h1:∀ᶠ α' in (𝒰:Filter ι),∀ y∈{y:Hist | FNode P y∧endAt y y.length≤ n},
   |aac_ P (x α') y - aak_ P 𝒰 x y|≤δ:=by
  refine (Filter.eventually_all_finite (al4_ n)).mpr fun y _=>?_
  filter_upwards [Metric.tendsto_nhds.mp (abu_ 𝒰 x hball y) δ hδ] with α hα
  rw [Real.dist_eq] at hα
  exact hα.le
 have h2:∀ᶠ α' in (𝒰:Filter ι),∀ p∈Br,|brVal p (x α') - v p|≤δ:=by
  refine (Filter.eventually_all_finset Br).mpr fun p hp=>?_
  filter_upwards [Metric.tendsto_nhds.mp (hv p (hBr p hp)) δ hδ] with α hα
  rw [Real.dist_eq] at hα
  exact hα.le
 filter_upwards [hfar n,h1,h2,hfar (Nb.sup fun y=>endAt y y.length)] with α ha hb hc hd
 exact ⟨ha,hb,hc,fun y hy=>le_trans (Finset.le_sup (f:=fun y=>endAt y y.length) hy) hd⟩
theorem al5_ {p:ℕ→ Entry} (hp:p∈Gam P) {x:Arr} (hx:InBall (WW P) x)
  {k:ℕ} (hk:∀ i∈x.support,k≤ i):|brVal p x|≤ aac_ P x (pre p k):=by
 by_cases hk':k≤ x.support.sup (· + 1)
 ·rw [ag6_]
  refine acz_ hx (aez_ hp _) ?_ 0 _
  rw [← aa9_ p hk']
  exact List.take_prefix _ _
 ·have hx0:x.support = ∅:=by
   by_contra hne
   obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr hne
   have h1:=hk i hi
   have h2:=Finset.le_sup (f:=(· + 1)) hi
   omega
  have hb0:brVal p x=0:=by
   unfold brVal
   rw [hx0]
   simp
  rw [hb0,abs_zero]
  exact acy_ hx _
theorem al6_ {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr) (bl:ι→ℕ)
  (hx:∀ α,∀ i∈(x α).support,bl α≤ i) (hball:∀ α,InBall (WW P) (x α))
  (hfar:∀ n,∀ᶠ α in (𝒰:Filter ι),n≤ bl α) (v:(ℕ→ Entry)→ℝ) {p:ℕ→ Entry}
  (hp:p∈Gam P) (hv:Tendsto (fun α=>brVal p (x α)) (𝒰:Filter ι) (𝓝 (v p))) (k:ℕ):
  |v p|≤ aak_ P 𝒰 x (pre p k):=by
 refine le_of_tendsto_of_tendsto hv.abs (abu_ 𝒰 x hball (pre p k)) ?_
 filter_upwards [hfar k] with α hα
 exact al5_ hp (hball α) fun i hi=>le_trans hα (hx α i hi)
theorem ac0_ {t:Hist} (ht:Ends t) {a b:ℕ} (hab:a≤ b) (hb:b≤ t.length):
  endAt t a≤ endAt t b:=by
 induction b with
 | zero=>
   have:a=0:=by omega
   subst this
   exact le_rfl
 | succ b ih=>
   rcases Nat.lt_or_ge a (b+1) with h | h
   ·exact le_trans (ih (by omega) (by omega)) (ht b (by omega)).1.le
   ·have:a=b+1:=by omega
    subst this
    exact le_rfl
theorem ae1_ {h:Hist} {φ:Arr} (hF:FNode P h)
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {c:ℕ} (hc:c≤ h.length):
  ∀ i∈(pc h φ c).support,endAt h c≤ i∧(c< h.length→ i< endAt h (c+1)):=by
 intro i hi
 unfold pc at hi
 by_cases hcl:c< h.length
 ·rw [if_pos hcl] at hi
  exact ⟨(hF.1 c hcl).2 i hi |>.1,fun _=>((hF.1 c hcl).2 i hi).2⟩
 ·rw [if_neg hcl] at hi
  have:c=h.length:=by omega
  subst this
  exact ⟨hφ i hi,fun h'=>absurd h' hcl⟩
theorem ahe_ {h:Hist} {φ:Arr} (hF:FNode P h)
  (hφ:∀ i∈φ.support,endAt h h.length≤ i) {c:ℕ} (hc:c≤ h.length) {u w:ℕ}
  (hu:endAt h c≤ u) (hw:c< h.length→ w≤ endAt h (c+1)):
  cr u w (pathVal h φ)=(-1:ℝ)^ c• cr u w (pc h φ c):=by
 unfold pathVal cr
 rw [Finsupp.filter_sum]
 rw [Finset.sum_eq_single c]
 ·rw [Finsupp.filter_smul]
 ·intro c' hc' hne
  rw [Finsupp.filter_smul]
  have hc'l:c'≤ h.length:=by
   have:=Finset.mem_range.mp hc'
   omega
  have hz:(pc h φ c').filter (fun i=>u≤ i∧i< w)=0:=by
   rw [Finsupp.filter_eq_zero_iff]
   intro i hi
   by_contra hne0
   have hs:=ae1_ hF hφ hc'l i (Finsupp.mem_support_iff.mpr hne0)
   rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
   ·have h1:=hs.2 (by omega)
    have h2:=ac0_ hF.1 (show c'+1≤ c by omega) hc
    omega
   ·have h1:=hw (by omega)
    have h2:=ac0_ hF.1 (show c+1≤ c' by omega) hc'l
    omega
  rw [hz,smul_zero]
 ·intro hc'
  exact absurd (Finset.mem_range.mpr (by omega)) hc'
theorem al7_ {x:Arr} (hx:InBall (WW P) x) {h:Hist} {φ:Arr} (hok:PathOK P h φ)
  {c:ℕ} (hc:c≤ h.length) {y:Hist} (hy:y <+: h) (u w:ℕ):
  |pair (cr u w (pc h φ c)) x|≤ aac_ P x y:=by
 obtain ⟨w',hw'⟩:∃ w',w'=if c< h.length then min w (endAt h (c+1)) else w:=⟨_,rfl⟩
 have e1:cr u w (pc h φ c)=cr (max u (endAt h c)) w' (pc h φ c):=by
  refine adj_ fun i hi=>?_
  have h1:=ae1_ hok.1 hok.2.1 hc i hi
  rw [hw']
  split_ifs <;> omega
 have e2:=ahe_ hok.1 hok.2.1 hc (le_max_right u (endAt h c)) (w:=w') (fun hcl=>by
  rw [hw',if_pos hcl]; exact min_le_right _ _)
 have h3:=acz_ hx hok hy (max u (endAt h c)) w'
 rw [e2,aa8_,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h3
 rwa [e1]
theorem ae2_ {h:Hist} {φ:Arr} (hok:PathOK P h φ) {p:ℕ→ Entry} {κ:ℕ}
  (hκ:κ≤ h.length) (hhp:h.take κ=pre p κ) {x:Arr}
  (hx:∀ i∈x.support,i< endAt h κ):
  pair (pathVal h φ) x=∑ k∈Finset.range κ,(-1:ℝ)^ k* pair (toR (p k).2) x:=by
 rw [pathVal,ab4_,
  ← Finset.sum_subset (Finset.range_mono (show κ≤ h.length+1 by omega)) fun c hc hc'=>?_]
 ·refine Finset.sum_congr rfl fun c hc=>?_
  have hc':=Finset.mem_range.mp hc
  rw [aa8_,acp_ φ (by omega),← adx_ h hc',hhp,
   adw_ p hc']
 ·rw [Finset.mem_range] at hc hc'
  rw [aa8_,ads_,mul_zero]
  intro i hi
  by_contra hxi
  have h1:=(ae1_ hok.1 hok.2.1 (show c≤ h.length by omega) i
   (Finsupp.mem_support_iff.mpr hi)).1
  have h2:=ac0_ hok.1.1 (show κ≤ c by omega) (show c≤ h.length by omega)
  have h3:=hx i (Finsupp.mem_support_iff.mpr hxi)
  omega
theorem al8_ {h:Hist} {φ:Arr} (hok:PathOK P h φ) {p:ℕ→ Entry} (hp:p∈Gam P)
  {κ:ℕ} (hκ:κ≤ h.length) (hhp:h.take κ=pre p κ) {x:Arr}
  (hx:∀ i∈x.support,i< endAt h κ):pair (pathVal h φ) x=brVal p x:=by
 have h2:=aez_ hp (x.support.sup (· + 1)+κ)
 have hl:=abg_ p (x.support.sup (· + 1)+κ)
 rw [ae2_ hok hκ hhp hx,brVal,← ae2_ h2 (κ:=x.support.sup (· + 1)) (by omega)
  (aa9_ p (by omega)) fun i hi=>lt_of_lt_of_le (Finset.le_sup (f:=(· + 1)) hi) (ahc_ h2.1.1 _ (by omega)),
  ae2_ h2 (κ:=κ) (by omega) (aa9_ p (by omega)) fun i hi=>?_]
 rw [← abn_ _ le_rfl,aa9_ p (by omega),← hhp,abn_ _ le_rfl]
 exact hx i hi
lemma ahf_ (S:Finset ℕ) (i0 i1:ℕ) (hS:S⊆ Finset.Ico i0 i1)
  (hc:∀ a∈S,∀ b∈S,∀ l,a≤ l→ l≤ b→ l∈S):
  ∃ a b,i0≤ a∧b≤ i1∧S=Finset.Ico a b:=by
 rcases S.eq_empty_or_nonempty with h | h
 ·rcases le_total i0 i1 with h' | h'
  ·exact ⟨i0,i0,le_rfl,h',by simp [h]⟩
  ·exact ⟨i0,i1,le_rfl,le_rfl,by rw [h,Finset.Ico_eq_empty_of_le h']⟩
 ·have h1:=Finset.mem_Ico.1 (hS (S.min'_mem h))
  have h2:=Finset.mem_Ico.1 (hS (S.max'_mem h))
  refine ⟨S.min' h,S.max' h+1,h1.1,h2.2,?_⟩
  ext l
  rw [Finset.mem_Ico]
  exact ⟨fun hl=>⟨S.min'_le l hl,Nat.lt_succ_of_le (S.le_max' l hl)⟩,
   fun hl=>hc _ (S.min'_mem h) _ (S.max'_mem h) l hl.1 (Nat.le_of_lt_succ hl.2)⟩
lemma ahg_ (lo hi:ℕ→ℕ) (hhl:∀ l l',l< l'→ hi l≤ lo l') (d:ℕ):
  ∃ a,∀ l,lo l< d→ d< hi l→ l=a:=by
 by_cases h:∃ a,lo a< d∧d< hi a
 ·obtain ⟨a,ha⟩:=h
  refine ⟨a,fun l h1 h2=>?_⟩
  rcases lt_trichotomy l a with h3 | h3 | h3
  ·have:=hhl _ _ h3
   omega
  ·exact h3
  ·have:=hhl _ _ h3
   omega
 ·exact ⟨0,fun l h1 h2=>absurd ⟨l,h1,h2⟩ h⟩
lemma al9_ (F S1 S2 Ex:Finset ℕ) (h1:S1⊆ F) (h2:S2⊆ F) (hd:Disjoint S1 S2)
  (g:ℕ→ℝ) {K τ B1 B2:ℝ} {n:ℕ} (hF:F.card≤ n) (hEx:Ex.card≤5) (hK:0≤ K)
  (hτ:0≤τ) (hg:∀ l∈F,l∉ S1→ l∉ S2→ l∉ Ex→|g l|≤τ) (hgK:∀ l∈F,|g l|≤ K)
  (b1:|∑ l∈S1,g l|≤ B1+ S1.card*τ) (b2:|∑ l∈S2,g l|≤ B2):
  |∑ l∈F,g l|≤5* K+2* n*τ+ B1+ B2:=by
 have e:=Finset.sum_sdiff (f:=g) (Finset.union_subset h1 h2)
 rw [Finset.sum_union hd] at e
 have hR:|∑ l∈F \ (S1 ∪ S2),g l|≤5* K+ n*τ:=by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h3:∀ l∈F \ (S1 ∪ S2),|g l|≤(if l∈Ex then K else 0)+τ:=by
   intro l hl
   rw [Finset.mem_sdiff,Finset.mem_union,not_or] at hl
   split_ifs with h4
   ·linarith [hgK l hl.1]
   ·linarith [hg l hl.1 hl.2.1 hl.2.2 h4]
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
   nsmul_eq_mul,nsmul_eq_mul]
  have h5:(((F \ (S1 ∪ S2)).filter (· ∈ Ex)).card:ℝ)≤5:=by
   exact_mod_cast (Finset.card_le_card fun l hl=>(Finset.mem_filter.1 hl).2).trans hEx
  have h6:((F \ (S1 ∪ S2)).card:ℝ)≤ n:=by
   exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hF
  exact add_le_add (mul_le_mul_of_nonneg_right h5 hK) (mul_le_mul_of_nonneg_right h6 hτ)
 have h7:(S1.card:ℝ)*τ≤ n*τ:=
  mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card h1).trans hF) hτ
 rw [← e]
 have h8:=abs_add_le (∑ l∈F \ (S1 ∪ S2),g l) (∑ l∈S1,g l+∑ l∈S2,g l)
 have h9:=abs_add_le (∑ l∈S1,g l) (∑ l∈S2,g l)
 linarith
lemma ama_ {h:Hist} {φ:Arr} (hok:PathOK P h φ) {κ:ℕ} (hκ:κ≤ h.length)
  {x:Arr} {u w dl dh:ℕ} (hx:∀ i∈x.support,u≤ i∧i< w) (hu:endAt h κ≤ u)
  (hw:κ< h.length→ w≤ endAt h (κ+1)) (h1:dl≤ u) (h2:w≤ dh):
  pair (cr dl dh (pathVal h φ)) x=(-1:ℝ)^κ* pair (cr dl dh (pc h φ κ)) x:=by
 have hx':∀ i∈x.support,dl≤ i∧i< dh:=fun i hi=>
  ⟨h1.trans (hx i hi).1,(hx i hi).2.trans_le h2⟩
 calc pair (cr dl dh (pathVal h φ)) x=pair (cr u w (pathVal h φ)) x:=
       (ab7_ hx' _).trans (ab7_ hx _).symm
  _=(-1:ℝ)^κ* pair (pc h φ κ) x:=by
       rw [ahe_ hok.1 hok.2.1 hκ hu hw,aa8_,ab7_ hx]
  _=_:=by rw [ab7_ hx']
theorem amb_ (X:ℕ→ Arr) (lo hi:ℕ→ℕ) (hlh:∀ l,lo l< hi l)
  (hhl:∀ l l',l< l'→ hi l≤ lo l') (hX:∀ l,∀ i∈(X l).support,lo l≤ i∧i< hi l)
  (hball:∀ l,InBall (WW P) (X l)) (om:Hist→ℝ) (v:(ℕ→ Entry)→ℝ)
  (Br:Finset (ℕ→ Entry)) (hBr:∀ p∈Br,p∈Gam P) (l0:ℕ) (τ:ℝ) (hτ:0<τ)
  (h1:∀ l l',l0< l→ l< l'→∀ y,FNode P y→ endAt y y.length≤ lo l→
   τ≤ aac_ P (X l) y→τ≤ aac_ P (X l') y→
   (∃ p∈Br,∃ k,y=pre p k)∨∀ l'',l0< l''→ endAt y y.length≤ lo l'')
  (hom:∀ l,l0< l→∀ y,FNode P y→ endAt y y.length≤ hi l0→
   aac_ P (X l) y≤ om y+τ/4)
  (hv:∀ p∈Br,∀ l,l0< l→|brVal p (X l) - v p|≤τ)
  (ε:ℕ→ℝ) (hε:∀ l,|ε l|≤1) (i0 i1 L:ℕ) (hiL:i1≤ L)
  {h:Hist} {φ:Arr} (hok:PathOK P h φ) (r m0:ℕ) (hr:r≤ h.length)
  (hrm:endAt h r≤ m0) (hm:m0≤ hi l0) (dl dh:ℕ):
  ∃ (c j0 j1 k0 k1:ℕ) (q:ℕ→ Entry) (V:ℝ),(r≤ c∧c≤ h.length)∧
   (i0≤ j0∧j1≤ i1∧i0≤ k0∧k1≤ i1)∧0≤ V∧
   (V≠0→ q∈Br∧V=|v q|∧h.take r=pre q r)∧
   |∑ l∈(Finset.Ico i0 i1).filter (l0 < ·),ε l* pair (cr dl dh (pathVal h φ)) (X l)|≤
    5*(om (h.take r)+τ/4)+2* L*τ+ V*|∑ l∈Finset.Ico k0 k1,ε l| +
     |pair (cr dl dh (pc h φ c)) (∑ l∈Finset.Ico j0 j1,ε l• X l)|:=by
 classical
 have hF:=hok.1
 have hE:=hF.1
 obtain ⟨κ,hκ,lam,e1,e2,T1,T2,T3⟩:=ags_ {y | FNode P y}
  (fun s t hst ht=>aj3_ hst ht) (fun t ht=>ht.1)
  (fun l y=>aac_ P (X l) y) (fun l y y' hy=>ag8_ (hball l) hy) lo hi hlh hhl
  (↑Br) l0 τ h1 h hF i1
 have hlo:∀ l,l0< l→ endAt h r≤ lo l:=fun l hl=>hrm.trans (hm.trans (hhl l0 l hl))
 have hmon:∀ a b,a≤ b→ lo a≤ lo b∧hi a≤ hi b:=by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hab
  ·exact ⟨le_rfl,le_rfl⟩
  ·have:=hhl a b hab
   have:=hlh a
   have:=hlh b
   omega
 have hεm:∀ l x,|ε l* x|≤|x|:=fun l x=>by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hε l)
 have hA:∀ l,l0< l→|pair (cr dl dh (pathVal h φ)) (X l)|≤ om (h.take r)+τ/4:=
  fun l hl=>(acz_ (hball l) hok (List.take_prefix r h) dl dh).trans
   (hom l hl _ (ady_ hF r) (by
    rw [abk_ h hr,abn_ h le_rfl]
    exact hrm.trans hm))
 have hK:=(abs_nonneg _).trans (hA (l0+1) (Nat.lt_succ_self _))
 obtain ⟨a1,ha1⟩:=ahg_ lo hi hhl dl
 obtain ⟨a2,ha2⟩:=ahg_ lo hi hhl dh
 have mF:∀ l,l∈(Finset.Ico i0 i1).filter (l0 < ·)↔(i0≤ l∧l< i1)∧l0< l:=fun l=>by
  rw [Finset.mem_filter,Finset.mem_Ico]
 obtain ⟨S1,m1⟩:∃ S:Finset ℕ,∀ l,l∈S↔((i0≤ l∧l< i1)∧l0< l)∧
   l< lam∧hi l≤ endAt h κ∧dl≤ lo l∧hi l≤ dh:=
  ⟨((Finset.Ico i0 i1).filter (l0 < ·)).filter
    (fun l=>l< lam∧hi l≤ endAt h κ∧dl≤ lo l∧hi l≤ dh),fun l=>by
     rw [Finset.mem_filter,mF]⟩
 obtain ⟨S2,m2⟩:∃ S:Finset ℕ,∀ l,l∈S↔((i0≤ l∧l< i1)∧l0< l)∧
   l< lam∧endAt h κ≤ lo l∧(κ< h.length→ hi l≤ endAt h (κ+1))∧
    dl≤ lo l∧hi l≤ dh:=
  ⟨((Finset.Ico i0 i1).filter (l0 < ·)).filter
    (fun l=>l< lam∧endAt h κ≤ lo l∧(κ< h.length→ hi l≤ endAt h (κ+1))∧
     dl≤ lo l∧hi l≤ dh),fun l=>by rw [Finset.mem_filter,mF]⟩
 obtain ⟨q,V,hV0,hVq,b1⟩:∃ (q:ℕ→ Entry) (V:ℝ),0≤ V∧
   (V≠0→ q∈Br∧V=|v q|∧h.take r=pre q r)∧
   |∑ l∈S1,ε l* pair (cr dl dh (pathVal h φ)) (X l)|≤
    V*|∑ l∈S1,ε l| + S1.card*τ:=by
  rcases S1.eq_empty_or_nonempty with h0 | ⟨l,hl⟩
  ·exact ⟨fun _=>(0,0),0,le_rfl,fun h=>absurd rfl h,by simp [h0]⟩
  ·obtain ⟨⟨_,l1⟩,l2,l3,l4,l5⟩:=(m1 l).1 hl
   obtain ⟨p,hp,hpk⟩:=T1 l l1 l2 l3
   have hrk:r≤κ:=by
    by_contra hh
    have:=ac0_ hE (le_of_not_ge hh) hr
    have:=hlo l l1
    have:=hlh l
    omega
   refine ⟨p,|v p|,abs_nonneg _,fun _=>⟨hp,rfl,?_⟩,?_⟩
   ·rw [← aa9_ p hrk,← hpk,aco_ h hrk]
   ·have key:∀ m∈S1,ε m* pair (cr dl dh (pathVal h φ)) (X m)=
      v p*ε m+ε m*(brVal p (X m) - v p):=by
     intro m hm
     obtain ⟨-,-,n3,n4,n5⟩:=(m1 m).1 hm
     rw [ab7_ (fun i hi'=>
         ⟨n4.trans (hX m i hi').1,(hX m i hi').2.trans_le n5⟩),
      al8_ hok (hBr p hp) hκ hpk (fun i hi'=>(hX m i hi').2.trans_le n3)]
     ring
    rw [Finset.sum_congr rfl key,Finset.sum_add_distrib,← Finset.mul_sum,← abs_mul]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← nsmul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ τ fun m hm=>
     (hεm _ _).trans (hv p hp m ((m1 m).1 hm).1.2))
 have b2:|∑ l∈S2,ε l* pair (cr dl dh (pathVal h φ)) (X l)|≤
   |pair (cr dl dh (pc h φ (max r κ))) (∑ l∈S2,ε l• X l)|:=by
  rcases S2.eq_empty_or_nonempty with h0 | ⟨l,hl⟩
  ·simp [h0]
  ·obtain ⟨⟨_,l1⟩,l2,l3,l4,l5⟩:=(m2 l).1 hl
   have hrk:r≤κ:=by
    by_contra hh
    have:endAt h (κ+1)≤ endAt h r:=ac0_ hE (not_le.1 hh) hr
    have:=l4 ((not_le.1 hh).trans_le hr)
    have:=hlo l l1
    have:=hlh l
    omega
   have key:∑ l∈S2,ε l* pair (cr dl dh (pathVal h φ)) (X l)=
     (-1:ℝ)^κ* pair (cr dl dh (pc h φ κ)) (∑ l∈S2,ε l• X l):=by
    rw [aai_,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm=>?_
    obtain ⟨-,-,n3,n4,n5,n6⟩:=(m2 m).1 hm
    rw [aaf_,ama_ hok hκ (hX m) n3 n4 n5 n6]
    ring
   rw [max_eq_right hrk,key,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
 have hg:∀ l∈(Finset.Ico i0 i1).filter (l0 < ·),l∉ S1→ l∉ S2→
   l∉({lam,e1,e2,a1,a2}:Finset ℕ)→
   |ε l* pair (cr dl dh (pathVal h φ)) (X l)|≤τ:=by
  intro l hl n1 n2 hx
  refine (hεm _ _).trans ?_
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
  obtain ⟨x1,x2,x3,x4,x5⟩:=hx
  have hl':=(mF l).1 hl
  rcases lt_or_gt_of_ne x1 with hlt | hgt
  ·by_cases hz:hi l≤ dl∨ dh≤ lo l
   ·rw [aa6_,adi_,aap_,abs_zero]
    ·exact hτ.le
    ·intro i hi' g1 g2
     have:=hX l i hi'
     omega
   ·have y1:dl≤ lo l:=by
     by_contra hh
     exact x4 (ha1 l (by omega) (by omega))
    have y2:hi l≤ dh:=by
     by_contra hh
     exact x5 (ha2 l (by omega) (by omega))
    rcases T2 l hl'.2 hlt x2 with h3 | h3
    ·exact absurd ((m1 l).2 ⟨hl',hlt,h3,y1,y2⟩) n1
    ·exact absurd ((m2 l).2 ⟨hl',hlt,h3.1,h3.2,y1,y2⟩) n2
  ·exact (acz_ (y:=hAt h (lo l)) (hball l) hok (List.take_prefix _ _) dl dh).trans
    (T3 l hl'.2 hgt hl'.1.2 x3).le
 obtain ⟨k0,k1,hk0,hk1,hS1⟩:=ahf_ S1 i0 i1
  (fun l hl=>Finset.mem_Ico.2 ((m1 l).1 hl).1.1) (by
   intro a ha b hb l hal hlb
   have A:=(m1 a).1 ha
   have B:=(m1 b).1 hb
   have:=hmon a l hal
   have:=hmon l b hlb
   exact (m1 l).2 (by omega))
 obtain ⟨j0,j1,hj0,hj1,hS2⟩:=ahf_ S2 i0 i1
  (fun l hl=>Finset.mem_Ico.2 ((m2 l).1 hl).1.1) (by
   intro a ha b hb l hal hlb
   have A:=(m2 a).1 ha
   have B:=(m2 b).1 hb
   have:=hmon a l hal
   have:=hmon l b hlb
   exact (m2 l).2 (by omega))
 refine ⟨max r κ,j0,j1,k0,k1,q,V,⟨le_max_left _ _,max_le hr hκ⟩,
  ⟨hj0,hj1,hk0,hk1⟩,hV0,hVq,?_⟩
 rw [← hS1,← hS2]
 refine al9_ _ S1 S2 {lam,e1,e2,a1,a2} (fun l hl=>(mF l).2 ((m1 l).1 hl).1)
  (fun l hl=>(mF l).2 ((m2 l).1 hl).1) ?_ _ ?_ Finset.card_le_five hK hτ.le hg
  (fun l hl=>(hεm _ _).trans (hA l ((mF l).1 hl).2)) b1 b2
 ·refine Finset.disjoint_left.2 fun l g1 g2=>?_
  have:=(m1 l).1 g1
  have:=(m2 l).1 g2
  have:=hlh l
  omega
 ·refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Ico]
  omega
theorem ahh_ {N:ℕ} (y:ℕ→ Hist)
  (hinc:∀ b< N,∀ b'< N,b≠ b'→¬ y b <+: y b') (g:Hist→ℝ)
  (hQ:∀ Q:Finset Hist,Q.card≤ N→(∀ z∈Q,∃ b< N,z=y b)→
   (∀ z∈Q,∀ z'∈Q,z≠ z'→¬ z <+: z')→∑ z∈Q,g z≤1):
  ∑ b∈Finset.range N,g (y b)≤1:=by
 classical
 have hinj:Set.InjOn y (Finset.range N):=fun b hb b' hb' he=>by_contra fun hne=>
  hinc b (by simpa using hb) b' (by simpa using hb') hne ⟨[],by rw [List.append_nil,he]⟩
 have hm:∀ z∈(Finset.range N).image y,∃ b< N,z=y b:=fun z hz=>
  let ⟨b,hb,e⟩:=Finset.mem_image.mp hz
  ⟨b,Finset.mem_range.mp hb,e.symm⟩
 rw [← Finset.sum_image (f:=g) hinj]
 refine hQ _ (Finset.card_image_le.trans (Finset.card_range N).le) hm ?_
 intro z hz z' hz' hne
 obtain ⟨b,hb,rfl⟩:=hm z hz
 obtain ⟨b',hb',rfl⟩:=hm z' hz'
 exact hinc b hb b' hb' fun h=>hne (congrArg y h)
theorem ae3_ {D:PD} (hD:D.Syn P) {b:ℕ} (hb:b< D.N):
  FNode P ((D.h b).take (D.r b))∧
   endAt ((D.h b).take (D.r b)) ((D.h b).take (D.r b)).length≤ D.m0:=by
 refine ⟨ady_ (hD.node b hb) _,?_⟩
 rw [abk_ _ (hD.r_le b hb),abn_ _ le_rfl]
 exact hD.r_end b hb
theorem ahi_ {D:PD} (hD:D.Syn P) (hM:D.Mem P) {b:ℕ} (hb:b< D.N):
  PathOK P (D.h b) (D.φ b):=
 ⟨hD.node b hb,hD.last b hb,fun c hc=>(hM b hb c hc).imp fun _ hn=>⟨_,hn⟩⟩
theorem ahj_ {x:Arr} {u w m:ℕ} (hx:∀ i∈x.support,i< m) (h:m≤ u) (f:Arr):
  pair (cr u w f) x=0:=by
 rw [aa6_,adi_ (fun i hi _ _=>by have:=hx i hi; omega),aap_]
theorem amc_ {X:ℕ→ Arr} (hball:∀ l,InBall (WW P) (X l)) {D:PD} (hD:D.Syn P)
  (hM:D.Mem P) {l0:ℕ} (hX:∀ l< l0,∀ i∈(X l).support,i< D.m0)
  {ε:ℕ→ℝ} (hε:∀ l,|ε l|≤1) (i0 i1:ℕ):
  |pair D.val (∑ l∈Finset.Ico i0 i1,ε l• X l)|≤1+∑ b∈Finset.range D.N,|D.a b| *
   |∑ l∈(Finset.Ico i0 i1).filter (l0 < ·),
    ε l* pair (cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b))) (X l)|:=by
 have hval:∀ z,pair D.val z=∑ b∈Finset.range D.N,
   D.a b* pair (cr (D.lo b) (D.hi b) (pathVal (D.h b) (D.φ b))) z:=fun z=>by
  simp only [PD.val,ab4_,aa8_]
 have hz:∀ l< l0,pair D.val (X l)=0:=fun l hl=>by
  rw [hval]
  refine Finset.sum_eq_zero fun b hb=>?_
  rw [ahj_ (hX l hl) (hD.lo_ge b (Finset.mem_range.mp hb)),mul_zero]
 have h0:|ε l0* pair D.val (X l0)|≤1:=by
  obtain ⟨n,hn⟩:=acq_ hD hM
  rw [abs_mul]
  exact mul_le_one₀ (hε l0) (abs_nonneg _) (hball l0 _ ⟨n,none,D.mass,hn⟩)
 rw [aai_,← Finset.sum_filter_add_sum_filter_not _ (l0 < ·),add_comm]
 refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
 ·have hz':∀ l∈(Finset.Ico i0 i1).filter (fun l=>¬ l0< l),l≠ l0→
    pair D.val (ε l• X l)=0:=fun l hl hne=>by
   have:=(Finset.mem_filter.mp hl).2
   rw [aaf_,hz l (by omega),mul_zero]
  by_cases hm:l0∈(Finset.Ico i0 i1).filter (fun l=>¬ l0< l)
  ·rwa [Finset.sum_eq_single_of_mem l0 hm hz',aaf_]
  ·rw [Finset.sum_eq_zero fun l hl=>hz' l hl fun h=>hm (h ▸ hl),abs_zero]
   exact zero_le_one
 ·simp only [aaf_,hval]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _=>?_)
  rw [← abs_mul,Finset.mul_sum]
theorem amd_ {X:ℕ→ Arr} (hball:∀ l,InBall (WW P) (X l)) {D:PD} (hD:D.Syn P)
  (hM:D.Mem P) {l0:ℕ} (hX:∀ l< l0,∀ i∈(X l).support,i< D.m0)
  {om:Hist→ℝ} (hom0:∀ y,0≤ om y) {τ:ℝ} (hτ:0<τ) (hτN:(D.N:ℝ)*τ≤1/100)
  (hom:∀ l,l0< l→∀ y,FNode P y→ endAt y y.length≤ D.m0→
   aac_ P (X l) y≤ om y+τ/4)
  (hO:∑ b∈Finset.range D.N,om ((D.h b).take (D.r b))≤1) {c:ℕ→ℕ}
  (hc:∀ b< D.N,c b≤(D.h b).length) (l:ℕ→ℕ):
  ∑ b∈Finset.range D.N,|D.a b| *
   |pair (cr (D.lo b) (D.hi b) (pc (D.h b) (D.φ b) (c b))) (X (l b))|≤3:=by
 have hX'b:InBall (WW P) ((X l0).filter (D.m0 ≤ ·)):=fun f hf=>by
  rw [← aam_]
  exact hball l0 _ (aem_ f hf _)
 have hG:=ahh_ (fun b=>(D.h b).take (D.r b)) hD.inc _ fun Q hQ hQm hQa=>
  ag9_ hX'b D.m0 (fun i hi=>by_contra fun h=>
   Finsupp.mem_support_iff.mp hi (Finsupp.filter_apply_neg _ _ h)) Q (hQ.trans hD.N_le)
   (fun z hz=>by obtain ⟨b,hb,rfl⟩:=hQm z hz; exact ae3_ hD hb) hQa
 refine (Finset.sum_le_sum (g:=fun b=>aac_ P ((X l0).filter (D.m0 ≤ ·))
  ((D.h b).take (D.r b))+(om ((D.h b).take (D.r b))+τ/4)) fun b hb=>?_).trans ?_
 ·have hb:=Finset.mem_range.mp hb
  have hn:=ae3_ hD hb
  have hp:=fun {x} (hx:InBall (WW P) x)=>al7_ hx (ahi_ hD hM hb) (hc b hb)
   (List.take_prefix (D.r b) (D.h b)) (D.lo b) (D.hi b)
  have hg:=acy_ hX'b ((D.h b).take (D.r b))
  have ho:=hom0 ((D.h b).take (D.r b))
  have h3:=hD.lo_ge b hb
  refine (mul_le_of_le_one_left (abs_nonneg _) (hD.a_le b hb)).trans ?_
  rcases lt_trichotomy (l b) l0 with h | h | h
  ·rw [ahj_ (hX _ h) h3,abs_zero]
   linarith
  ·have h1:=hp hX'b
   rw [← aam_,(Finsupp.filter_eq_self_iff _ _).mpr fun i hi=>h3.trans
    (acn_ (Finsupp.mem_support_iff.mpr hi)).2.1] at h1
   rw [h]
   linarith
  ·have h1:=hp (hball (l b))
   have h2:=hom (l b) h _ hn.1 hn.2
   linarith
 ·rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
   nsmul_eq_mul]
  linarith
theorem ame_ {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr) (bl bh:ι→ℕ)
  (hb:∀ α,bl α< bh α) (hx:∀ α,∀ i∈(x α).support,bl α≤ i∧i< bh α)
  (hball:∀ α,InBall (WW P) (x α)) (hfar:∀ n,∀ᶠ α in (𝒰:Filter ι),n≤ bl α) (L:ℕ)
  (v:(ℕ→ Entry)→ℝ)
  (hv:∀ p∈Gam P,Tendsto (fun α=>brVal p (x α)) (𝒰:Filter ι) (𝓝 (v p)))
  (δ:ι→ℝ) (hδdef:∀ α,δ α=1/(100*((L:ℝ)+1)*((bh α:ℝ)+2)))
  (Br:ι→ Finset (ℕ→ Entry)) (Nb:ι→ Finset Hist)
  (hBr:∀ α,∀ p∈Br α,p∈Gam P∧∀ k,δ α/2≤ aak_ P 𝒰 x (pre p k))
  (hNb:∀ α y,FNode P y→δ α/2≤ aak_ P 𝒰 x y→
   (∃ p∈Br α,∃ k,y=pre p k)∨ y∈Nb α)
  (s:ℕ→ι)
  (hR:∀ l l',l< l'→ bh (s l)≤ bl (s l')∧
   (∀ y∈{y:Hist | FNode P y∧endAt y y.length≤ bh (s l)},
    |aac_ P (x (s l')) y - aak_ P 𝒰 x y|≤δ (s l)/4)∧
   (∀ p∈Br (s l),|brVal p (x (s l')) - v p|≤δ (s l))∧
   (∀ y∈Nb (s l),endAt y y.length≤ bl (s l'))):
  PathEst P L (fun l=>x (s l)) v:=by
 have hhl:∀ l l',l< l'→ bh (s l)≤ bl (s l'):=fun l l' h=>(hR l l' h).1
 have hge:∀ l,l≤ bh (s l):=fun l=>Nat.rec (Nat.zero_le _) (fun l ih=>
  (ih.trans (hhl l (l+1) l.lt_succ_self)).trans_lt (hb _)) l
 intro D hD hM ε hε i0 i1 hi1
 obtain ⟨l0,hm,hlt⟩:∃ l0,D.m0≤ bh (s l0)∧∀ l< l0,bh (s l)< D.m0:=by
  classical
  have hex:∃ l,D.m0≤ bh (s l):=⟨D.m0,hge _⟩
  exact ⟨Nat.find hex,Nat.find_spec hex,fun l hl=>not_le.mp (Nat.find_min hex hl)⟩
 obtain ⟨τ,hτ⟩:∃ τ,τ=δ (s l0):=⟨_,rfl⟩
 have hτ0:0<τ:=by rw [hτ,hδdef]; positivity
 have hδτ:∀ l,l0< l→δ (s l)≤τ:=fun l hl=>by
  rw [hτ,hδdef,hδdef]
  have h1:(bh (s l0):ℝ)≤ bh (s l):=by exact_mod_cast (hhl l0 l hl).trans (hb _).le
  exact one_div_le_one_div_of_le (by positivity)
   (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
 obtain ⟨hτN,hτL⟩:(D.N:ℝ)*τ≤1/100∧(D.N:ℝ)*(L*τ)≤1/100:=by
  have hN:(D.N:ℝ)≤ bh (s l0)+1:=by exact_mod_cast hD.N_le.trans (by omega)
  have e:((L:ℝ)+1)*((bh (s l0):ℝ)+2)*τ=1/100:=by
   rw [hτ,hδdef]
   field_simp
  have hL:0≤(L:ℝ)*τ:=by positivity
  have a0:0≤ bh (s l0)*τ:=by positivity
  have a1:=mul_le_mul_of_nonneg_right hN hτ0.le
  have a2:=mul_le_mul_of_nonneg_right hN hL
  have a3:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) (bh (s l0))) hL
  constructor <;> linarith
 have hxs:∀ α,∀ i∈(x α).support,bl α≤ i:=fun α i hi=>(hx α i hi).1
 have hxh:∀ l< l0,∀ i∈(x (s l)).support,i< D.m0:=fun l hl i hi=>
  (hx _ i hi).2.trans (hlt l hl)
 have hom0:∀ y,0≤ aak_ P 𝒰 x y:=fun y=>
  ge_of_tendsto' (abu_ 𝒰 x hball y) fun α=>acy_ (hball α) y
 have hom:∀ l,l0< l→∀ y,FNode P y→ endAt y y.length≤ bh (s l0)→
   aac_ P (x (s l)) y≤ aak_ P 𝒰 x y+τ/4:=fun l hl y hy he=>by
  have:=(abs_le.mp ((hR l0 l hl).2.1 y ⟨hy,he⟩)).2
  rw [← hτ] at this
  linarith
 have hO:=ahh_ (fun b=>(D.h b).take (D.r b)) hD.inc (aak_ P 𝒰 x)
  fun Q _ hQm hQa=>aha_ 𝒰 x bl hxs hball hfar Q (fun z hz=>by
   obtain ⟨b,hb,rfl⟩:=hQm z hz; exact (ae3_ hD hb).1) hQa
 have key:=fun b (hbN:b< D.N)=>amb_ (P:=P) (fun l=>x (s l)) (fun l=>bl (s l))
  (fun l=>bh (s l)) (fun l=>hb (s l)) hhl (fun l=>hx (s l)) (fun l=>hball (s l))
  (aak_ P 𝒰 x) v (Br (s l0)) (fun p hp=>(hBr _ p hp).1) l0 τ hτ0
  (fun l l' hl hll y hy he _ hc=>(hNb (s l0) y hy (by
   have h2:=(abs_le.mp ((hR l l' hll).2.1 y ⟨hy,he.trans (hb _).le⟩)).2
   have h3:=hδτ l hl
   rw [← hτ]
   linarith)).imp id fun h l'' hl''=>(hR l0 l'' hl'').2.2.2 y h) hom
  (fun p hp l hl=>hτ ▸ (hR l0 l hl).2.2.1 p hp) ε hε i0 i1 L hi1 (ahi_ hD hM hbN) (D.r b)
  D.m0 (hD.r_le b hbN) (hD.r_end b hbN) hm (D.lo b) (D.hi b)
 choose! c j0 j1 k0 k1 q V hc hj hV0 hV hB using key
 have hVo:∀ b< D.N,V b≤ aak_ P 𝒰 x ((D.h b).take (D.r b)):=by
  intro b hbN
  by_cases h:V b=0
  ·exact h ▸ hom0 _
  ·obtain ⟨hq,e,hp⟩:=hV b hbN h
   have hG:=(hBr _ _ hq).1
   rw [e,hp]
   exact al6_ 𝒰 x bl hxs hball hfar v hG (hv _ hG) _
 refine ⟨c,D.lo,D.hi,j0,j1,k0,k1,q,V,hc,hj,fun b hbN=>⟨hV0 b hbN,fun h=>
  ⟨(hBr _ _ (hV b hbN h).1).1,(hV b hbN h).2.1⟩⟩,?_,?_,?_,fun l _=>
  amd_ (fun l=>hball (s l)) hD hM hxh hom0 hτ0 hτN
   (fun l hl y hy he=>hom l hl y hy (he.trans hm)) hO (fun b hbN=>(hc b hbN).2) l⟩
 ·intro b hbN b' hbN' h h' he
  by_contra hne
  rcases le_total (D.r b) (D.r b') with hr | hr
  ·refine hD.inc b hbN b' hbN' hne ?_
   rw [(hV b hbN h).2.2,(hV b' hbN' h').2.2,he,← aa9_ _ hr]
   exact List.take_prefix _ _
  ·refine hD.inc b' hbN' b hbN (Ne.symm hne) ?_
   rw [(hV b hbN h).2.2,(hV b' hbN' h').2.2,he,← aa9_ _ hr]
   exact List.take_prefix _ _
 ·exact (Finset.sum_le_sum fun b hbN=>hVo b (Finset.mem_range.mp hbN)).trans hO
 ·refine (amc_ (fun l=>hball (s l)) hD hM hxh hε i0 i1).trans ?_
  have hb1:=Finset.sum_le_sum (s:=Finset.range D.N) fun b hbN=>by
   have hbN:=Finset.mem_range.mp hbN
   have h2:=mul_le_mul_of_nonneg_left (hB b hbN) (abs_nonneg (D.a b))
   rw [mul_add,mul_add 5,add_assoc (5*_)] at h2
   refine h2.trans (add_le_add_left (mul_le_of_le_one_left ?_ (hD.a_le b hbN)) _)
   have h3:=hom0 ((D.h b).take (D.r b))
   have h4:=hV0 b hbN
   positivity
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
   Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hb1
  linarith
theorem ahk_ (P:Par) {ι:Type*} (𝒰:Ultrafilter ι) (x:ι→ Arr) (bl bh:ι→ℕ)
  (hb:∀ α,bl α< bh α) (hx:∀ α,∀ i∈(x α).support,bl α≤ i∧i< bh α)
  (hball:∀ α,InBall (WW P) (x α)) (hfar:∀ n,∀ᶠ α in (𝒰:Filter ι),n≤ bl α) (L:ℕ)
  (v:(ℕ→ Entry)→ℝ)
  (hv:∀ p∈Gam P,Tendsto (fun α=>brVal p (x α)) (𝒰:Filter ι) (𝓝 (v p))):
  ∃ R:ι→ι→ Prop,(∀ α,∀ᶠ α' in (𝒰:Filter ι),R α α')∧∀ s:ℕ→ι,
   (∀ l l',l< l'→ R (s l) (s l'))→(∀ l l',l< l'→ bh (s l)≤ bl (s l'))→
   PathEst P L (fun l=>x (s l)) v:=by
 classical
 let δ:ι→ℝ:=fun α=>1/(100*((L:ℝ)+1)*((bh α:ℝ)+2))
 have hδ:∀ α,0<δ α:=fun α=>by
  show (0:ℝ)<1/(100*((L:ℝ)+1)*((bh α:ℝ)+2))
  positivity
 have hxs:∀ α,∀ i∈(x α).support,bl α≤ i:=fun α i hi=>(hx α i hi).1
 choose Br Nb hBr hNb using fun α=>al3_ 𝒰 x bl hxs hball hfar (half_pos (hδ α))
 let R:ι→ι→ Prop:=fun α α'=>bh α≤ bl α'∧
  (∀ y∈{y:Hist | FNode P y∧endAt y y.length≤ bh α},
   |aac_ P (x α') y - aak_ P 𝒰 x y|≤δ α/4)∧
  (∀ p∈Br α,|brVal p (x α') - v p|≤δ α)∧(∀ y∈Nb α,endAt y y.length≤ bl α')
 refine ⟨R,fun α=>?_,?_⟩
 ·filter_upwards [ahd_ 𝒰 x bl hball hfar v hv (bh α) (div_pos (hδ α) (by norm_num:(0:ℝ)<4))
   (Br α) (fun p hp=>(hBr α p hp).1) (Nb α),
   ahd_ 𝒰 x bl hball hfar v hv (bh α) (hδ α) (Br α) (fun p hp=>(hBr α p hp).1) (Nb α)]
   with α' h1 h2
  exact ⟨h1.1,h1.2.1,h2.2.2.1,h1.2.2.2⟩
 ·intro s hR _
  exact ame_ 𝒰 x bl bh hb hx hball hfar L v hv δ (fun _=>rfl) Br Nb hBr hNb s hR
end PathMod
section SumMod
variable {P:Par}
lemma ac1_ {q:ℕ→ℕ} (hq:Monotone q) (S:Finset ℕ) (a:ℕ):
  ∑ e∈S,(if q e≤ a∧a< q (e+1) then (1:ℝ) else 0)≤1:=by
 rw [Finset.sum_boole]
 have h:(S.filter fun e=>q e≤ a∧a< q (e+1)).card≤1:=by
  refine Finset.card_le_one.2 fun e he e' he'=>?_
  rw [Finset.mem_filter] at he he'
  rcases lt_trichotomy e e' with h | h | h
  ·have:=hq (show e+1≤ e' from h)
   omega
  ·exact h
  ·have:=hq (show e'+1≤ e from h)
   omega
 exact_mod_cast h
lemma adz_ {ι:Type*} (S:Finset ι) (f:ι→ Arr) (x:Arr):
  pair (∑ j∈S,f j) x=∑ j∈S,pair (f j) x:=by
 rw [aab_,aai_]
 exact Finset.sum_congr rfl fun j _=>aab_ _ _
lemma ad0_ (c:ℝ) (f x:Arr):pair (c• f) x=c* pair f x:=by
 rw [aab_,aaf_,aab_]
lemma aag_ (P:Par) (j:ℕ):(0:ℝ)< P.m j:=by
 obtain ⟨e,he⟩:=P.m_pow j
 rw [he]
 positivity
lemma abh_ (P:Par) (j:ℕ):(2:ℝ)^20≤ P.m j∧2*(P.m j:ℝ)≤ P.m (j+1):=by
 have h0:∀ j,2^20≤ P.m j:=by
  intro j
  induction j with
  | zero=>exact P.m_zero
  | succ j ih=>exact (ih.trans (Nat.le_self_pow (by norm_num) _)).trans (P.m_succ j)
 have h1:2* P.m j≤ P.m (j+1):=by
  refine le_trans ?_ (P.m_succ j)
  have h2:2≤ P.m j^3:=
   (le_trans (by norm_num) (h0 j)).trans (Nat.le_self_pow (by norm_num) _)
  calc 2* P.m j≤ P.m j^3* P.m j:=Nat.mul_le_mul_right _ h2
   _=P.m j^4:=by ring
 exact ⟨by exact_mod_cast h0 j,by exact_mod_cast h1⟩
lemma ae4_ (P:Par) (k d:ℕ):2^ d*(P.m k:ℝ)≤ P.m (k+ d):=by
 induction d with
 | zero=>simp
 | succ d ih=>
   have h:=(abh_ P (k+ d)).2
   calc 2^(d+1)*(P.m k:ℝ)=2*(2^ d*(P.m k:ℝ)):=by ring
    _≤2* P.m (k+ d):=by linarith
    _≤_:=h
lemma ahl_ (P:Par) {k j:ℕ} (h:k≤ j):(P.m k:ℝ)≤ P.m j:=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
 refine le_trans ?_ (ae4_ P k d)
 have h1:(1:ℝ)≤2^ d:=one_le_pow₀ (by norm_num)
 nlinarith [aag_ P k]
lemma ahm_ (P:Par) (T:Finset ℕ) (k:ℕ) (hT:∀ j∈T,k≤ j):
  ∑ j∈T,(P.m j:ℝ)⁻¹≤2*(P.m k:ℝ)⁻¹:=by
 have h1:∀ j∈T,(P.m j:ℝ)⁻¹≤(P.m k:ℝ)⁻¹*(1/2)^(j - k):=by
  intro j hj
  have h:=ae4_ P k (j - k)
  rw [Nat.add_sub_cancel' (hT j hj)] at h
  rw [one_div,inv_pow,← mul_inv,mul_comm]
  exact inv_anti₀ (mul_pos (by positivity) (aag_ P k)) h
 have h2:∑ j∈T,(1/2:ℝ)^(j - k)≤2:=by
  have h3:∑ i∈T.image (fun j=>j - k),(1/2:ℝ)^ i=∑ j∈T,(1/2:ℝ)^(j - k):=
   Finset.sum_image fun a ha b hb hab=>by
    have:=hT a ha
    have:=hT b hb
    omega
  rw [← h3]
  exact sum_le_hasSum _ (fun i _=>by positivity) hasSum_geometric_two
 calc _≤∑ j∈T,(P.m k:ℝ)⁻¹*(1/2)^(j - k):=Finset.sum_le_sum h1
  _=(P.m k:ℝ)⁻¹*∑ j∈T,(1/2:ℝ)^(j - k):=(Finset.mul_sum _ _ _).symm
  _≤(P.m k:ℝ)⁻¹*2:=mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (aag_ P k).le)
  _=_:=mul_comm _ _
lemma amf_ (S:Finset ℕ):∑ l∈S,(1/4:ℝ)^(l+2)≤1/12:=by
 have h1:HasSum (fun i:ℕ=>(1/4:ℝ)^(i+2)) (1/12):=by
  have h:=(hasSum_geometric_of_lt_one (show (0:ℝ)≤1/4 by norm_num)
   (by norm_num)).mul_right ((1/4:ℝ)^2)
  have h2:(1 - 1/4:ℝ)⁻¹*(1/4)^2=1/12:=by norm_num
  rw [h2] at h
  simpa only [pow_add] using h
 exact sum_le_hasSum S (fun i _=>by positivity) h1
def aav_ (P:Par) (j:ℕ) (f:Arr):Prop:=
 ∃ (N:ℕ) (p:ℕ→ℕ) (g:ℕ→ Arr),N≤ P.L j∧Monotone p∧(∀ d< N,g d∈WW P)∧
  (∀ d< N,∀ i∈(g d).support,p d≤ i∧i< p (d+1))∧
  f=(P.m j:ℝ)⁻¹•∑ d∈Finset.range N,g d
lemma ad1_ {n j:ℕ} {f:Arr} {ν:Mass} (h:Wn P n (some j) f ν):aav_ P j f:=by
 have h1:∀ i,some j=some i→ aav_ P i f:=by
  refine acr_ (P:=P) (Q:=fun w f _=>∀ i,w=some i→ aav_ P i f)
   ?_ ?_ ?_ ?_ h
  ·intro i e ν _ _ k hk
   cases hk
  ·intro N c w f νs ν _ _ _ _ _ k hk
   cases hk
  ·intro n j N p w f νs hN hp hf hs _ _ k hk
   cases hk
   refine ⟨N,p,f,hN,hp,fun d hd=>?_,hs,rfl⟩
   obtain ⟨⟨n',h'⟩,_⟩:=hf d hd
   exact ⟨n',_,_,h'⟩
  ·intro D ν _ _ _ _ _ k hk
   cases hk
 exact h1 j rfl
lemma amg_ {f:Arr} (hf:f∈WW P) (i:ℕ):|f i|≤1:=(aaa_ P).bound f hf i
lemma amh_ {j:ℕ} {f:Arr} (h:aav_ P j f) (i:ℕ):|f i|≤(P.m j:ℝ)⁻¹:=by
 obtain ⟨N,p,g,hN,hp,hg,hs,rfl⟩:=h
 have hm:=inv_nonneg.2 (aag_ P j).le
 rw [Finsupp.smul_apply,Finsupp.finset_sum_apply,smul_eq_mul,abs_mul,abs_of_nonneg hm]
 have h1:|∑ d∈Finset.range N,g d i|≤1:=by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun d hd=>?_)
   (ac1_ hp (Finset.range N) i))
  have hd':=Finset.mem_range.1 hd
  split_ifs with hi
  ·exact amg_ (hg d hd') i
  ·have h0:g d i=0:=by
    by_contra h0
    exact hi (hs d hd' i (Finsupp.mem_support_iff.2 h0))
   rw [h0,abs_zero]
 calc _≤(P.m j:ℝ)⁻¹*1:=mul_le_mul_of_nonneg_left h1 hm
  _=_:=mul_one _
lemma ami_ {j:ℕ} {f:Arr} (h:aav_ P j f) (x:Arr):
  |pair f x|≤(∑ i∈x.support,|x i|)*(P.m j:ℝ)⁻¹:=by
 rw [aab_,aar_ f (Finset.Subset.refl _),Finset.sum_mul]
 refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_)
 rw [abs_mul]
 exact mul_le_mul_of_nonneg_left (amh_ h i) (abs_nonneg _)
lemma ahn_ {j M:ℕ} {f:Arr} (h:aav_ P j f) (hM:P.L j≤ M) {q:ℕ→ℕ}
  {y:ℕ→ Arr} (hq:Monotone q)
  (hy:∀ e< M,(∀ i∈(y e).support,q e≤ i∧i< q (e+1))∧
   ∀ f∈WW P,|pair f (y e)|≤2):
  |pair f ((M:ℝ)⁻¹•∑ e∈Finset.range M,y e)|≤4*(P.m j:ℝ)⁻¹:=by
 obtain ⟨N,p,g,hN,hp,hg,hs,rfl⟩:=h
 have hm:=inv_nonneg.2 (aag_ P j).le
 have hMpos:(0:ℝ)< M:=by
  have h1:=P.m_le_L j
  have h2:=aag_ P j
  have h3:0< P.m j:=by exact_mod_cast h2
  exact_mod_cast lt_of_lt_of_le h3 (h1.trans hM)
 have hNM:(N:ℝ)≤ M:=by exact_mod_cast hN.trans hM
 have key:∀ d< N,∀ e< M,|pair (g d) (y e)|≤
   2*(if q e≤ p d∧p d< q (e+1) then (1:ℝ) else 0) +
   2*(if p d≤ q e∧q e< p (d+1) then (1:ℝ) else 0):=by
  intro d hd e he
  by_cases h0:pair (g d) (y e)=0
  ·rw [h0,abs_zero]
   split_ifs <;> norm_num
  ·have h1:∃ i,i∈(g d).support∧i∈(y e).support:=by
    by_contra hno
    push_neg at hno
    refine h0 ?_
    rw [aar_ (y e) (Finset.Subset.refl _)]
    refine Finset.sum_eq_zero fun i hi=>?_
    rw [Finsupp.notMem_support_iff.1 (hno i hi),mul_zero]
   obtain ⟨i,hi,hi'⟩:=h1
   have h2:=hs d hd i hi
   have h3:=(hy e he).1 i hi'
   have h4:=(hy e he).2 _ (hg d hd)
   rcases le_total (q e) (p d) with h5 | h5
   ·rw [if_pos (show q e≤ p d∧p d< q (e+1) by omega)]
    split_ifs <;> linarith
   ·rw [if_pos (show p d≤ q e∧q e< p (d+1) by omega)]
    split_ifs <;> linarith
 have h1:∑ d∈Finset.range N,∑ e∈Finset.range M,|pair (g d) (y e)|≤4* M:=by
  calc _≤∑ d∈Finset.range N,∑ e∈Finset.range M,
        (2*(if q e≤ p d∧p d< q (e+1) then (1:ℝ) else 0) +
        2*(if p d≤ q e∧q e< p (d+1) then (1:ℝ) else 0)):=
        Finset.sum_le_sum fun d hd=>Finset.sum_le_sum fun e he=>
         key d (Finset.mem_range.1 hd) e (Finset.mem_range.1 he)
   _=2*∑ d∈Finset.range N,∑ e∈Finset.range M,
        (if q e≤ p d∧p d< q (e+1) then (1:ℝ) else 0) +
        2*∑ e∈Finset.range M,∑ d∈Finset.range N,
         (if p d≤ q e∧q e< p (d+1) then (1:ℝ) else 0):=by
        rw [Finset.sum_comm (s:=Finset.range M)]
        simp only [Finset.sum_add_distrib,Finset.mul_sum]
   _≤2*∑ d∈Finset.range N,(1:ℝ)+2*∑ e∈Finset.range M,(1:ℝ):=by
        have h2:=Finset.sum_le_sum fun d (_:d∈Finset.range N)=>
         ac1_ hq (Finset.range M) (p d)
        have h3:=Finset.sum_le_sum fun e (_:e∈Finset.range M)=>
         ac1_ hp (Finset.range N) (q e)
        linarith
   _≤4* M:=by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
        linarith
 rw [aaf_,ad0_,adz_]
 simp only [aai_]
 rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_pos (inv_pos.2 hMpos)]
 have h2:|∑ d∈Finset.range N,∑ e∈Finset.range M,pair (g d) (y e)|≤4* M:=
  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _=>
    Finset.abs_sum_le_sum_abs _ _)).trans h1
 calc (M:ℝ)⁻¹*((P.m j:ℝ)⁻¹*|∑ d∈Finset.range N,∑ e∈Finset.range M,pair (g d) (y e)|)
   ≤ (M:ℝ)⁻¹*((P.m j:ℝ)⁻¹*(4* M)):=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hm) (inv_nonneg.2 hMpos.le)
  _=4*(P.m j:ℝ)⁻¹:=by field_simp
lemma amj_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {j:ℕ} {f:Arr}
  (h:aav_ P j f) (l:ℕ):
  |pair f (x l)|≤(if ω l≤ j∧j<ω (l+1) then |pair f (x l)| else 0) +
   (if ω (l+1)≤ j then (1/4:ℝ)^(l+2)*(P.m (ω (l+1))*(P.m j:ℝ)⁻¹) else 0) +
   4*(P.m j:ℝ)⁻¹:=by
 have hm:=inv_nonneg.2 (aag_ P j).le
 have hlt:=hR.mono (Nat.lt_succ_self l)
 rcases lt_or_ge j (ω l) with h1 | h1
 ·rw [if_neg (by omega),if_neg (by simp only [Nat.succ_eq_add_one] at hlt; omega)]
  obtain ⟨q,y,hq,hy,hx⟩:=hR.avg l
  rw [hx]
  have:=ahn_ h (P.L_mono h1).le hq hy
  linarith
 ·rcases lt_or_ge j (ω (l+1)) with h2 | h2
  ·rw [if_pos ⟨h1,h2⟩,if_neg (by omega)]
   linarith
  ·rw [if_neg (by omega),if_pos h2]
   have h3:=ami_ h (x l)
   have h4:=hR.small l (l+1) (Nat.lt_succ_self l)
   have h5:∑ i∈(x l).support,|x l i|≤(1/4:ℝ)^(l+2)* P.m (ω (l+1)):=by
    rw [one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact h4
   have h6:=mul_le_mul_of_nonneg_right h5 hm
   rw [mul_assoc] at h6
   linarith
lemma amk_ {x:ℕ→ Arr} {ω:ℕ→ℕ} (hω:Monotone ω) (f:Arr) (j:ℕ) {i0 i1:ℕ}
  (hi:i0< i1):∃ l,i0≤ l∧l< i1∧
   ∑ l∈Finset.Ico i0 i1,(if ω l≤ j∧j<ω (l+1) then |pair f (x l)| else 0)≤
    |pair f (x l)|:=by
 by_cases h:∃ l∈Finset.Ico i0 i1,ω l≤ j∧j<ω (l+1)
 ·obtain ⟨l,hl,h1⟩:=h
  refine ⟨l,(Finset.mem_Ico.1 hl).1,(Finset.mem_Ico.1 hl).2,?_⟩
  rw [Finset.sum_eq_single l]
  ·rw [if_pos h1]
  ·intro l' _ hne
   refine if_neg fun h2=>?_
   rcases lt_or_gt_of_ne hne with h3 | h3
   ·have:=hω (show l'+1≤ l from h3)
    omega
   ·have:=hω (show l+1≤ l' from h3)
    omega
  ·exact fun h2=>absurd hl h2
 ·push_neg at h
  refine ⟨i0,le_rfl,hi,?_⟩
  rw [Finset.sum_eq_zero]
  ·exact abs_nonneg _
  ·intro l hl
   exact if_neg fun h1=>absurd h1.2 (not_lt.2 (h l hl h1.1))
theorem ad2_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {N a b:ℕ} (hab:a< b)
  {k:ℕ→ℕ} (hk:Set.InjOn k (Finset.range N:Set ℕ)) (ψ:ℕ→ Arr):
  ∃ (E:ℕ→ℝ) (t:ℕ→ℕ),(∀ s,0≤ E s)∧∑ s∈Finset.range N,E s≤1∧
   (∀ s,a≤ t s∧t s< b)∧∀ s,aav_ P (k s) (ψ s)→∀ p q,a≤ p→ q≤ b→
    ∑ l∈Finset.Ico p q,|pair (ψ s) (x l)|≤
     |pair (ψ s) (x (t s))| + E s+(q - p:ℕ)*(4*(P.m (k s):ℝ)⁻¹):=by
 choose t h0 h1 h2 using fun s=>amk_ (x:=x) hR.mono.monotone (ψ s) (k s) hab
 refine ⟨fun s=>∑ l∈Finset.Ico a b,(if ω (l+1)≤ k s then
  (1/4:ℝ)^(l+2)*(P.m (ω (l+1))*(P.m (k s):ℝ)⁻¹) else 0),t,
  fun s=>Finset.sum_nonneg fun l _=>by split_ifs <;> positivity,?_,
  fun s=>⟨h0 s,h1 s⟩,fun s hs p q hp hq=>?_⟩
 ·rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g:=fun l=>2*(1/4:ℝ)^(l+2)) fun l _=>?_).trans
   (by rw [← Finset.mul_sum]; linarith [amf_ (Finset.Ico a b)])
  rw [← Finset.sum_filter,← Finset.mul_sum,← Finset.mul_sum,
   ← Finset.sum_image (f:=fun j=>(P.m j:ℝ)⁻¹) (g:=k)
    (hk.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  have h:=ahm_ P (((Finset.range N).filter fun s=>ω (l+1)≤ k s).image k)
   (ω (l+1)) fun j hj=>by
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.1 hj
    exact (Finset.mem_filter.1 hs).2
  have h0:=aag_ P (ω (l+1))
  calc _≤(1/4:ℝ)^(l+2)*((P.m (ω (l+1)):ℝ)*(2*(P.m (ω (l+1)):ℝ)⁻¹)):=by
        gcongr
   _=_:=by field_simp
 ·have hsub:Finset.Ico p q⊆ Finset.Ico a b:=Finset.Ico_subset_Ico hp hq
  refine (Finset.sum_le_sum fun l _=>amj_ hR hs l).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Ico,
   nsmul_eq_mul]
  refine add_le_add_left (add_le_add
   ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _=>?_).trans (h2 s))
   (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _=>?_)) _ <;>
  split_ifs <;> positivity
lemma aml_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {j:ℕ} {f:Arr}
  (h:aav_ P j f) (hf:f∈WW P) {i0 i1:ℕ} (hi:i0< i1):
  |pair f (∑ l∈Finset.Ico i0 i1,x l)|≤2+4*(i1 - i0:ℕ)*(P.m j:ℝ)⁻¹:=by
 obtain ⟨E,t,-,h1,-,h2⟩:=ad2_ hR hi (N:=1) (k:=fun _=>j) (by simp) fun _=>f
 rw [Finset.sum_range_one] at h1
 rw [aai_]
 have:=(Finset.abs_sum_le_sum_abs _ _).trans (h2 0 h _ _ le_rfl le_rfl)
 linarith [hR.ball (t 0) f hf]
lemma amm_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {L:ℕ}
  {v:(ℕ→ Entry)→ℝ} (hE:PathEst P L x v) {c:ℝ} (hc:0≤ c)
  (hv:∀ F:Finset (ℕ→ Entry),(∀ p∈F,p∈Gam P)→∑ p∈F,|v p|≤ c)
  {D:PD} (hD:D.Syn P) (hM:D.Mem P) {i0 i1:ℕ} (hi:i0< i1) (hL:i1≤ L):
  |pair D.val (∑ l∈Finset.Ico i0 i1,x l)|≤20+(c+1/8)*(i1 - i0:ℕ):=by
 obtain ⟨cb,u,w,j0,j1,k0,k1,q,V,h1,h2,h3,h4,_,h6,h7⟩:=
  hE D hD hM (fun _=>1) (fun _=>by simp) i0 i1 hL
 simp only [one_smul] at h6
 set n:ℝ:=((i1 - i0:ℕ):ℝ) with hn
 have hn0:0≤ n:=Nat.cast_nonneg _
 let k:ℕ→ℕ:=fun b=>P.sF ((D.h b).take (cb b))
 let ψ:ℕ→ Arr:=fun b=>cr (u b) (w b) (pc (D.h b) (D.φ b) (cb b))
 have hk:Set.InjOn k (Finset.range D.N:Set ℕ):=fun b hb b' hb' he=>by
  rw [Finset.mem_coe,Finset.mem_range] at hb hb'
  exact (acl_ hD hb hb' (h1 b hb).1 (h1 b' hb').1 (h1 b hb).2 (h1 b' hb').2 he).1
 have hA:∑ b∈Finset.range D.N,V b*|∑ l∈Finset.Ico (k0 b) (k1 b),(1:ℝ)|≤ c* n:=by
  have hA1:∑ b∈Finset.range D.N,V b≤ c:=by
   classical
   have e1:∑ b∈Finset.range D.N,V b=∑ b∈(Finset.range D.N).filter (V · ≠ 0),V b:=
    (Finset.sum_filter_ne_zero _).symm
   have e2:∑ b∈(Finset.range D.N).filter (V · ≠ 0),V b=
     ∑ p∈((Finset.range D.N).filter (V · ≠ 0)).image q,|v p|:=by
    rw [Finset.sum_image]
    ·refine Finset.sum_congr rfl fun b hb=>?_
     rw [Finset.mem_filter,Finset.mem_range] at hb
     exact ((h3 b hb.1).2 hb.2).2
    ·intro b hb b' hb' he
     have hb1:=Finset.mem_filter.1 (Finset.mem_coe.1 hb)
     have hb2:=Finset.mem_filter.1 (Finset.mem_coe.1 hb')
     exact h4 b (Finset.mem_range.1 hb1.1) b' (Finset.mem_range.1 hb2.1) hb1.2 hb2.2 he
   rw [e1,e2]
   refine hv _ fun p hp=>?_
   obtain ⟨b,hb,rfl⟩:=Finset.mem_image.1 hp
   rw [Finset.mem_filter,Finset.mem_range] at hb
   exact ((h3 b hb.1).2 hb.2).1
  calc _≤∑ b∈Finset.range D.N,V b* n:=by
        refine Finset.sum_le_sum fun b hb=>?_
        have hb':=Finset.mem_range.1 hb
        refine mul_le_mul_of_nonneg_left ?_ (h3 b hb').1
        rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,abs_of_nonneg (Nat.cast_nonneg _)]
        have:=h2 b hb'
        rw [hn]
        exact_mod_cast (show k1 b - k0 b≤ i1 - i0 by omega)
   _=(∑ b∈Finset.range D.N,V b)* n:=(Finset.sum_mul _ _ _).symm
   _≤ c* n:=mul_le_mul_of_nonneg_right hA1 hn0
 obtain ⟨E,t,hE0,hE1,ht,hg⟩:=ad2_ hR hi hk ψ
 have hB1:=h7 t fun b _=>ht b
 have hB4:∑ b∈Finset.range D.N,(P.m (k b):ℝ)⁻¹≤1/32:=by
  rw [← Finset.sum_image (f:=fun j=>(P.m j:ℝ)⁻¹) hk]
  refine (ahm_ P _ 0 fun j _=>Nat.zero_le j).trans ?_
  have h10:(P.m 0:ℝ)⁻¹≤(2^20)⁻¹:=inv_anti₀ (by positivity) (abh_ P 0).1
  linarith [show 2*((2:ℝ)^20)⁻¹≤1/32 by norm_num]
 have hB5:∀ b∈Finset.range D.N,
   |D.a b| *|pair (ψ b) (∑ l∈Finset.Ico (j0 b) (j1 b),x l)|≤
    |D.a b| *|pair (ψ b) (x (t b))| + E b+ n*(4*(P.m (k b):ℝ)⁻¹):=by
  intro b hb
  have hb':=Finset.mem_range.1 hb
  obtain ⟨n',hn'⟩:=hM b hb' (cb b) (h1 b hb').2
  have e1:=hg b (ad1_ (abd_ hn' _ _)) _ _ (h2 b hb').1 (h2 b hb').2.1
  have e2:((j1 b - j0 b:ℕ):ℝ)≤ n:=Nat.cast_le.2 (by have:=h2 b hb'; omega)
  have e3:0≤4*(P.m (k b):ℝ)⁻¹:=by positivity
  have e4:=(Finset.abs_sum_le_sum_abs _ _).trans e1
  rw [← aai_] at e4
  have e5:=mul_le_mul_of_nonneg_left (e4.trans (add_le_add_right
   (mul_le_mul_of_nonneg_right e2 e3) _)) (abs_nonneg (D.a b))
  have e6:=mul_le_of_le_one_left (add_nonneg (hE0 b) (mul_nonneg hn0 e3)) (hD.a_le b hb')
  linarith
 have hB:=Finset.sum_le_sum hB5
 simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hB
 have e7:=mul_le_mul_of_nonneg_left hB4 hn0
 change _≤8+_+∑ b∈Finset.range D.N,
  |D.a b| *|pair (ψ b) (∑ l∈Finset.Ico (j0 b) (j1 b),x l)| at h6
 linarith
theorem amn_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {L:ℕ}
  {v:(ℕ→ Entry)→ℝ} (hE:PathEst P L x v) {c:ℝ} (hc:0≤ c)
  (hv:∀ F:Finset (ℕ→ Entry),(∀ p∈F,p∈Gam P)→∑ p∈F,|v p|≤ c)
  {n:ℕ} (hn:n≤ L) {f:Arr} (h:f∈WW P):
  |pair f (∑ l∈Finset.range n,x l)|≤20+(c+1/8)* n:=by
 rcases Nat.eq_zero_or_pos n with rfl | hpos
 ·simp [aap_]
 obtain ⟨n',w',ν',hW⟩:=h
 have hB0:(0:ℝ)≤20+(c+1/8)* n:=by positivity
 rw [Finset.range_eq_Ico]
 have hB1:((n - 0:ℕ):ℝ)=n:=by simp
 refine acr_ (P:=P)
  (Q:=fun _ f _=>|pair f (∑ l∈Finset.Ico 0 n,x l)|≤20+(c+1/8)* n)
  ?_ ?_ ?_ ?_ hW
 ·intro i e ν he _
  have hbl:Monotone bl:=monotone_nat_of_le_succ fun l=>(hR.lt l).le.trans (hR.sep l)
  have h1:|∑ l∈Finset.Ico 0 n,x l i|≤1:=by
   refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun l _=>?_)
    (ac1_ hbl (Finset.Ico 0 n) i))
   split_ifs with hi
   ·have h2:=hR.ball l _ ((aaa_ P).coord i)
    rwa [aaz_,one_mul] at h2
   ·have h0:x l i=0:=by
     by_contra h0
     have h2:=hR.supp l i (Finsupp.mem_support_iff.2 h0)
     have h3:=hR.sep l
     exact hi (by omega)
    rw [h0,abs_zero]
  rw [aaz_,Finsupp.finset_sum_apply,abs_mul]
  have h2:|e| *|∑ l∈Finset.Ico 0 n,x l i|≤1*1:=
   mul_le_mul he h1 (abs_nonneg _) zero_le_one
  have h3:(0:ℝ)≤(c+1/8)* n:=by positivity
  linarith
 ·intro N a w f νs ν ha0 ha1 hf _ _
  rw [adz_]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _≤∑ i∈Finset.range N,a i*(20+(c+1/8)* n):=by
        refine Finset.sum_le_sum fun i hi=>?_
        have hi':=Finset.mem_range.1 hi
        rw [ad0_,abs_mul,abs_of_nonneg (ha0 i hi')]
        exact mul_le_mul_of_nonneg_left (hf i hi').2 (ha0 i hi')
   _=(∑ i∈Finset.range N,a i)*(20+(c+1/8)* n):=(Finset.sum_mul _ _ _).symm
   _≤1*(20+(c+1/8)* n):=mul_le_mul_of_nonneg_right ha1 hB0
   _=_:=one_mul _
 ·intro n1 j N p w f νs _ _ _ _ hW' _
  have h1:=aml_ hR (ad1_ hW') ⟨_,_,_,hW'⟩ hpos
  rw [hB1] at h1
  have h2:(P.m j:ℝ)⁻¹≤(2^20)⁻¹:=inv_anti₀ (by positivity) (abh_ P j).1
  have h3:4*(n:ℝ)*(P.m j:ℝ)⁻¹≤4* n*(1/32):=
   mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) (by positivity)
  have h4:(0:ℝ)≤ c* n:=by positivity
  linarith
 ·intro D ν hD hM _ _ _
  have h1:=amm_ hR hE hc hv hD (fun b hb c hc=>(hM b hb c hc).1) hpos hn
  rwa [hB1] at h1
end SumMod
section ExactMod
variable {P:Par}
theorem ac2_ (i:ℕ):(0:ℝ)< P.m i:=aag_ P i
theorem ab8_ (i:ℕ):(1:ℝ)≤ P.m i:=by linarith [(abh_ P i).1]
theorem amo_ (νs:ℕ→ Mass) (S:Set Hist):
  ∀ N,∀ d< N,νs d S≤ supM N νs S:=by
 intro N
 induction N with
 | zero=>intro d hd; omega
 | succ N ih=>
   intro d hd
   show νs d S≤ max (supM N νs S) (νs N S)
   rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h | h
   ·exact le_trans (ih d h) (le_max_left _ _)
   ·subst h; exact le_max_right _ _
theorem amp_ (νs:ℕ→ Mass) (S:Set Hist):∀ N,0≤ supM N νs S:=by
 intro N
 induction N with
 | zero=>exact le_refl _
 | succ N ih=>
   show 0≤ max (supM N νs S) (νs N S)
   exact le_trans ih (le_max_left _ _)
theorem amq_ {m L s M a:ℝ} (hm:1≤ m) (hmL:m≤ L) (hA:m^2≤ L^ a)
  (hs:m^2≤ s) (hM:0≤ M):
  m/ L*(M*(3+12* L/ m)+16* L^(1 - a)+8* L/ s)≤15* M+24/ m:=by
 have hm0:0< m:=by linarith
 have hL:0< L:=by linarith
 have hm2:0< m^2:=by positivity
 have hs0:0< s:=lt_of_lt_of_le hm2 hs
 have hLa:0< L^ a:=lt_of_lt_of_le hm2 hA
 have e1:L^(1 - a)=L/ L^ a:=by rw [Real.rpow_sub hL,Real.rpow_one]
 rw [e1]
 have t1:m/ L*(M*(3+12* L/ m)+16*(L/ L^ a)+8* L/ s)=
   3* M*(m/ L)+12* M+16*(m/ L^ a)+8*(m/ s):=by
  field_simp
 rw [t1]
 have b1:m/ L≤1:=(div_le_one hL).mpr hmL
 have b2:m/ L^ a≤1/ m:=by
  rw [div_le_div_iff₀ hLa hm0]
  nlinarith
 have b3:m/ s≤1/ m:=by
  rw [div_le_div_iff₀ hs0 hm0]
  nlinarith
 have b4:3* M*(m/ L)≤3* M:=by
  have:=mul_le_mul_of_nonneg_left b1 (by linarith:(0:ℝ)≤3* M)
  linarith
 have e2:24/ m=16*(1/ m)+8*(1/ m):=by ring
 rw [e2]
 nlinarith
theorem amr_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {j:ℕ} {f:Arr}
  (h:aav_ P j f) {l:ℕ} (hl:j<ω l):
  |pair f (x l)|≤4/ P.m j:=by
 obtain ⟨q,y,hq,hy,hx⟩:=hR.avg l
 rw [hx,div_eq_mul_inv]
 exact ahn_ h (P.L_mono.monotone hl.le) hq hy
noncomputable def aad_ (x:ℕ→ Arr) (a b:ℕ):Arr:=
 ∑ l∈Finset.Ico a b,(-1:ℝ)^ l• x l
noncomputable def aaj_ (P:Par) (i:ℕ) (Mv:ℝ) (k:ℕ):ℝ:=
 Mv*(3+12*(k:ℝ)/ P.m i)+16*(k:ℝ)^(1 - P.a i) +
  8*(k:ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ)
noncomputable def aba_ (P:Par) (i j:ℕ) (W:ℝ) (k:ℕ):ℝ:=
 32*(k:ℝ)^(1 - P.a i)/(P.m j:ℝ)^(1/2:ℝ)+ W*(8*(k:ℝ)/ P.m i) +
  8*(k:ℝ)/(P.m j*(P.m (i+1):ℝ)^(1/2:ℝ))
theorem ams_ {n:ℕ} {f:Arr} (h:∀ i∈f.support,i< n):cr 0 n f=f:=by
 unfold cr
 rw [Finsupp.filter_eq_self_iff]
 intro k hk
 exact ⟨Nat.zero_le _,h k (Finsupp.mem_support_iff.mpr hk)⟩
theorem aho_ (u v N:ℕ) (c:ℕ→ℝ) (f:ℕ→ Arr):
  cr u v (∑ k∈Finset.range N,c k• f k)=∑ k∈Finset.range N,c k• cr u v (f k):=by
 unfold cr
 rw [Finsupp.filter_sum]
 exact Finset.sum_congr rfl fun k _=>Finsupp.filter_smul
theorem ac3_ (P:Par) (i:ℕ) (Mv:ℝ) (k:ℕ):
  aaj_ P i Mv k=Mv*(3+12*(k:ℝ)/ P.m i)+ aaj_ P i 0 k:=by
 unfold aaj_; ring
theorem ad3_ (P:Par) (i k:ℕ):0≤ aaj_ P i 0 k:=by
 unfold aaj_
 have:=aag_ P i
 have:=aag_ P (i+1)
 have h1:(0:ℝ)≤(k:ℝ)^(1 - P.a i):=Real.rpow_nonneg (Nat.cast_nonneg k) _
 have h2:(0:ℝ)≤8*(k:ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ):=by positivity
 nlinarith
theorem ab9_ (x:ℕ→ Arr) {a b:ℕ} (hab:b - a=0):aad_ x a b=0:=by
 unfold aad_
 rw [Finset.Ico_eq_empty_of_le (by omega),Finset.sum_empty]
theorem amt_ (P:Par) (i k:ℕ) (hk:1≤ k):
  16+8*(k:ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ)≤ aaj_ P i 0 k:=by
 have hk':(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 have hpow:(1:ℝ)≤(k:ℝ)^(1 - P.a i):=
  Real.one_le_rpow hk' (by have:=P.a_le i; linarith)
 unfold aaj_
 linarith
theorem ahp_ (P:Par) (i j k:ℕ) {W:ℝ} (hW:0≤ W):0≤ aba_ P i j W k:=by
 unfold aba_
 have:=aag_ P i
 have:=aag_ P j
 have:=aag_ P (i+1)
 have h1:(0:ℝ)≤32*(k:ℝ)^(1 - P.a i)/(P.m j:ℝ)^(1/2:ℝ):=by positivity
 have h2:(0:ℝ)≤8*(k:ℝ)/ P.m i:=by positivity
 have h3:(0:ℝ)≤8*(k:ℝ)/(P.m j*(P.m (i+1):ℝ)^(1/2:ℝ)):=by positivity
 have:=mul_nonneg hW h2
 linarith
theorem amu_ (j:ℕ):j+1≤2^ j:=by
 induction j with
 | zero=>simp
 | succ k ih=>rw [pow_succ]; omega
theorem amv_ {j:ℕ} {f:Arr} (h:aav_ P j f) (u v:ℕ):
  aav_ P j (cr u v f):=by
 obtain ⟨N,p,g,hN,hp,hg,hs,rfl⟩:=h
 refine ⟨N,p,fun d=>cr u v (g d),hN,hp,fun d hd=>ado_ (hg d hd) u v,?_,?_⟩
 ·intro d hd i hi
  unfold cr at hi
  rw [Finsupp.support_filter,Finset.mem_filter] at hi
  exact hs d hd i hi.1
 ·unfold cr
  rw [Finsupp.filter_smul,Finsupp.filter_sum]
theorem ahq_ (f:Arr) (x:ℕ→ Arr) (a b:ℕ):
  |pair f (aad_ x a b)|≤∑ l∈Finset.Ico a b,|pair f (x l)|:=by
 unfold aad_
 rw [aai_]
 refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _=>?_)
 rw [aaf_,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
theorem ahr_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {j:ℕ} {f:Arr}
  (h:aav_ P j f) (hf:f∈WW P) (a b:ℕ):
  |pair f (aad_ x a b)|≤2+4*((b - a:ℕ):ℝ)*(P.m j:ℝ)⁻¹:=by
 by_cases hab:a< b
 ·obtain ⟨E,t,-,h1,-,h2⟩:=ad2_ hR hab (N:=1) (k:=fun _=>j) (by simp) fun _=>f
  rw [Finset.sum_range_one] at h1
  linarith [(ahq_ f x a b).trans (h2 0 h _ _ le_rfl le_rfl),hR.ball (t 0) f hf]
 ·rw [ab9_ x (by omega),aap_,abs_zero]
  positivity
theorem exl_r (P:Par) (k:ℕ):4*((k:ℝ)+1)≤(P.m k:ℝ)^(1/2:ℝ)∧
  0< (P.m k:ℝ)^(1/2:ℝ)∧
  (P.m k:ℝ)^(1/2:ℝ)*(P.m k:ℝ)^(1/2:ℝ)=P.m k:=by
 have h:16*(((k:ℝ)+1)^2+2*(k+1)+2)≤ P.m k:=by
  induction k with
  | zero=>
    push_cast
    linarith [(abh_ P 0).1]
  | succ k ih=>
    push_cast
    nlinarith [(abh_ P k).2,(Nat.cast_nonneg k:(0:ℝ)≤ k)]
 have h0:=aag_ P k
 rw [← Real.sqrt_eq_rpow]
 exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [(Nat.cast_nonneg k:(0:ℝ)≤ k)]),
  Real.sqrt_pos.2 h0,Real.mul_self_sqrt h0.le⟩
theorem amw_ (p q:ℕ):|∑ l∈Finset.Ico p q,(-1:ℝ)^ l|≤1:=by
 rcases le_total p q with h | h
 ·rw [geom_sum_Ico (by norm_num) h]
  rcases neg_one_pow_eq_or ℝ p with h1 | h1 <;> rcases neg_one_pow_eq_or ℝ q with h2 | h2 <;>
   rw [h1,h2] <;> norm_num
 ·simp [Finset.Ico_eq_empty_of_le h]
theorem amx_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {i:ℕ}
  {v:(ℕ→ Entry)→ℝ} (hE:PathEst P (P.L i) x v) {D:PD} (hD:D.Syn P) (hM:D.Mem P)
  (W:ℕ→ℕ→ℝ) (Mv:ℝ) (hW0:∀ b< D.N,∀ c≤(D.h b).length,0≤ W b c) (hMv:0≤ Mv)
  (hWs:∀ c:ℕ→ℕ,(∀ b< D.N,D.r b≤ c b∧c b≤(D.h b).length)→
   ∑ b∈Finset.range D.N,|D.a b| * W b (c b)≤ Mv)
  (hMi:(∃ s,P.sF s=i)→1≤ Mv)
  (hIH:∀ b'< D.N,∀ c≤(D.h b').length,P.sF ((D.h b').take c)< i→∀ u w a b,
   b≤ P.L i→(∀ l∈Finset.Ico a b,P.sF ((D.h b').take c)<ω l)→
   |pair (cr u w (pc (D.h b') (D.φ b') c)) (aad_ x a b)|≤
    aba_ P i (P.sF ((D.h b').take c)) (W b' c) (b - a)) {a b:ℕ} (hb:b≤ P.L i):
  |pair D.val (aad_ x a b)|≤ aaj_ P i Mv (b - a):=by
 have hmi:=aag_ P i
 by_cases hab:b - a=0
 ·rw [ab9_ x hab,aap_,abs_zero,ac3_]
  have:=ad3_ P i (b - a)
  positivity
 obtain ⟨cb,u,w,j0,j1,k0,k1,q,V,h1,h2,h3,-,h5,h6,h7⟩:=
  hE D hD hM (fun l=>(-1)^ l) (fun l=>by simp) a b hb
 let k:ℕ→ℕ:=fun s=>P.sF ((D.h s).take (cb s))
 let ψ:ℕ→ Arr:=fun s=>cr (u s) (w s) (pc (D.h s) (D.φ s) (cb s))
 let r:ℕ→ℝ:=fun s=>(P.m (k s):ℝ)^(1/2:ℝ)
 have hk:Set.InjOn k (Finset.range D.N:Set ℕ):=fun s hs s' hs' he=>by
  rw [Finset.mem_coe,Finset.mem_range] at hs hs'
  exact (acl_ hD hs hs' (h1 s hs).1 (h1 s' hs').1 (h1 s hs).2 (h1 s' hs').2 he).1
 have hA:=(Finset.sum_le_sum fun s hs=>mul_le_of_le_one_right
  (h3 s (Finset.mem_range.1 hs)).1 (amw_ (k0 s) (k1 s))).trans h5
 obtain ⟨E,t,hE0,hE1,ht,hgen⟩:=ad2_ hR (show a< b by omega) hk ψ
 have hB1:=h7 t fun s _=>ht s
 have hB4:=P.sum_m ((Finset.range D.N).image k)
 rw [Finset.sum_image hk] at hB4
 have hn1:(1:ℝ)≤((b - a:ℕ):ℝ)^(1 - P.a i):=
  Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hab) (by linarith [P.a_le i])
 have s0:=(exl_r P (i+1)).2.1
 have hn:∀ p q,a≤ p→ q≤ b→((q - p:ℕ):ℝ)≤((b - a:ℕ):ℝ):=fun p q _ _=>
  Nat.cast_le.2 (by omega)
 have hn0:(0:ℝ)≤((b - a:ℕ):ℝ):=Nat.cast_nonneg _
 have hG:aaj_ P i Mv (b - a)=Mv*3+ Mv*(12*(((b - a:ℕ):ℝ)/ P.m i)) +
   16*((b - a:ℕ):ℝ)^(1 - P.a i) +
    8*(((b - a:ℕ):ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ)):=by
  unfold aaj_
  ring
 rw [hG]
 set n:ℝ:=((b - a:ℕ):ℝ)
 set σ:ℝ:=(P.m (i+1):ℝ)^(1/2:ℝ)
 have hz:0≤ n/σ:=by positivity
 have hq:0≤ n/ P.m i:=by positivity
 let C:ℝ:=1+(32* n^(1 - P.a i)+8*(n/σ))
 have hC0:8*(n/σ)≤ C:=by simp only [C]; linarith
 let I:ℕ→ℝ:=fun j=>if j=i then 4*(n/ P.m i) else 0
 have hI0:∀ j,0≤ I j:=fun j=>by simp only [I]; split_ifs <;> positivity
 have hB6:∑ s∈Finset.range D.N,I (k s)≤ Mv*(4*(n/ P.m i)):=by
  rw [← Finset.sum_image (f:=I) hk,Finset.sum_ite_eq']
  split_ifs with h
  ·obtain ⟨s,_,he⟩:=Finset.mem_image.1 h
   exact le_mul_of_one_le_left (by positivity) (hMi ⟨_,he⟩)
  ·positivity
 have hB:∀ s∈Finset.range D.N,|D.a s| *|pair (ψ s) (aad_ x (j0 s) (j1 s))|≤
   |D.a s| *|pair (ψ s) (x (t s))| + E s+(r s)⁻¹* C +
    |D.a s| * W s (cb s)*(8*(n/ P.m i))+ I (k s):=by
  intro s hs
  rw [Finset.mem_range] at hs
  have hc:=(h1 s hs).2
  have hj:=h2 s hs
  obtain ⟨r1,r0,r2⟩:4*((k s:ℝ)+1)≤ r s∧0< r s∧r s* r s=P.m (k s):=
   exl_r P (k s)
  have hr:(P.m (k s):ℝ)⁻¹=(r s)⁻¹*(r s)⁻¹:=by rw [← mul_inv,r2]
  obtain ⟨n',hn'⟩:=hM s hs (cb s) hc
  have hg:∀ p q,j0 s≤ p→ q≤ j1 s→|pair (ψ s) (aad_ x p q)|≤
    |pair (ψ s) (x (t s))| + E s+((q - p:ℕ):ℝ)*(4*((r s)⁻¹*(r s)⁻¹)):=by
   intro p q hp hq
   rw [← hr]
   exact (ahq_ _ _ _ _).trans
    (hgen s (ad1_ (abd_ hn' _ _)) p q (hj.1.trans hp) (hq.trans hj.2.1))
  have hW:=hW0 s hs _ hc
  have p1:0≤(r s)⁻¹* C:=mul_nonneg (inv_pos.2 r0).le (by linarith)
  have p2:0≤ W s (cb s)*(8*(n/ P.m i)):=by positivity
  have p3:=hI0 (k s)
  have key:|pair (ψ s) (aad_ x (j0 s) (j1 s))|≤|pair (ψ s) (x (t s))| + E s +
    (r s)⁻¹* C+ W s (cb s)*(8*(n/ P.m i))+ I (k s):=by
   have e1:=(hg _ _ le_rfl le_rfl).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (hn _ _ hj.1 hj.2.1) (by positivity)) _)
   rcases lt_trichotomy (k s) i with h | h | h
   ·by_cases hj':j0 s≤ j1 s
    ·obtain ⟨c,hac,hcb,hck,hlat⟩:∃ c,j0 s≤ c∧c≤ j1 s∧c - j0 s≤ k s+1∧
       ∀ l∈Finset.Ico c (j1 s),k s<ω l:=by
      refine ⟨min (j1 s) (max (j0 s) (k s+1)),by omega,by omega,by omega,
       fun l hl=>?_⟩
      have:=hR.mono.id_le l
      simp only [Finset.mem_Ico,id] at hl this
      omega
     have e1:=hg _ c le_rfl hcb
     have e2:=hIH s hs _ hc h (u s) (w s) c _ (hj.2.1.trans hb) hlat
     have hn':=hn c _ (hj.1.trans hac) hj.2.1
     have hck':((c - j0 s:ℕ):ℝ)≤ k s+1:=by exact_mod_cast hck
     have e3:((c - j0 s:ℕ):ℝ)*(4*((r s)⁻¹*(r s)⁻¹))≤(r s)⁻¹:=
      calc _=4*((c - j0 s:ℕ):ℝ)*(r s)⁻¹*(r s)⁻¹:=by ring
       _≤ r s*(r s)⁻¹*(r s)⁻¹:=by
        gcongr
        linarith
       _=_:=by rw [mul_inv_cancel₀ r0.ne',one_mul]
     have e4:aba_ P i (k s) (W s (cb s)) (j1 s - c)≤
       32* n^(1 - P.a i)/ r s+ W s (cb s)*(8* n/ P.m i)+8* n/(r s*σ):=by
      have:r s≤ P.m (k s):=by nlinarith [(Nat.cast_nonneg (k s):(0:ℝ)≤ k s)]
      have:=P.a_le i
      unfold aba_
      gcongr
      linarith
     have e5:32* n^(1 - P.a i)/ r s+ W s (cb s)*(8* n/ P.m i)+8* n/(r s*σ) +
      (r s)⁻¹=(r s)⁻¹* C+ W s (cb s)*(8*(n/ P.m i)):=by ring
     rw [show aad_ x (j0 s) (j1 s)=aad_ x (j0 s) c+ aad_ x c (j1 s) from
      (Finset.sum_Ico_consecutive _ hac hcb).symm,abp_]
     refine (abs_add_le _ _).trans ?_
     linarith
    ·rw [ab9_ x (by omega),aap_,abs_zero]
     linarith [hE0 s,abs_nonneg (pair (ψ s) (x (t s)))]
   ·rw [← hr,h] at e1
    have:I (k s)=n*(4*(P.m i:ℝ)⁻¹):=(if_pos h).trans (by ring)
    linarith
   ·have e3:(r s)⁻¹≤σ⁻¹:=
     inv_anti₀ s0 (Real.rpow_le_rpow (aag_ P _).le (ahl_ P h) (by norm_num))
    have e2:n*(4*((r s)⁻¹*(r s)⁻¹))≤(r s)⁻¹* C:=
     calc _≤ n*(4*((r s)⁻¹*σ⁻¹)):=by gcongr
      _=(r s)⁻¹*(4*(n/σ)):=by ring
      _≤_:=by
       gcongr
       linarith
    linarith
  have t1:=mul_le_mul_of_nonneg_left key (abs_nonneg (D.a s))
  have t2:=mul_le_of_le_one_left (add_nonneg (add_nonneg (hE0 s) p1) p3) (hD.a_le s hs)
  linarith
 have hB':=Finset.sum_le_sum hB
 simp only [Finset.sum_add_distrib,← Finset.sum_mul] at hB'
 have f1:=mul_le_mul_of_nonneg_right hB4 (show 0≤ C by linarith)
 have f2:=mul_le_mul_of_nonneg_right (hWs cb h1) (show 0≤8*(n/ P.m i) by positivity)
 refine h6.trans ?_
 change 8+_+∑ s∈Finset.range D.N,|D.a s| *|pair (ψ s) (aad_ x (j0 s) (j1 s))|≤_
 simp only [C] at f1 hB'
 linarith
theorem ahs_ {N:ℕ} {t:ℕ→ℝ} {A B a:ℝ} (ha0:0≤ a) (ha1:0≤1 - a) (hA:0< A)
  (hB:0< B) (hN:(N:ℝ)≤ A) (ht:∀ d,0≤ t d) (hk:∑ d∈Finset.range N,t d≤ B):
  ∑ d∈Finset.range N,t d^(1 - a)≤ A^ a* B^(1 - a):=by
 have hA':0< A^ a:=Real.rpow_pos_of_pos hA _
 have hB':0< B^(1 - a):=Real.rpow_pos_of_pos hB _
 have h1:∀ d∈Finset.range N,t d^(1 - a)≤
   A^ a* B^(1 - a)*((1 - a)*(t d/ B)+ a* A⁻¹):=fun d _=>by
  have h:=Real.geom_mean_le_arith_mean2_weighted ha1 ha0 (div_nonneg (ht d) hB.le)
   (inv_nonneg.2 hA.le) (by ring)
  rw [Real.div_rpow (ht d) hB.le,Real.inv_rpow hA.le] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  field_simp
 refine (Finset.sum_le_sum h1).trans ?_
 rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
  Finset.sum_const,Finset.card_range,nsmul_eq_mul]
 refine mul_le_of_le_one_right (by positivity) ?_
 calc _≤(1 - a)*(B/ B)+ A*(a* A⁻¹):=by gcongr
  _=1:=by field_simp; ring
theorem amy_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {i j N:ℕ}
  (hji:j< i) (hN:N≤ P.L j) {p:ℕ→ℕ} (hp:Monotone p) {f:ℕ→ Arr}
  (hs:∀ d< N,∀ k∈(f d).support,p d≤ k∧k< p (d+1)) (Mv:ℕ→ℝ) (W:ℝ)
  (hMv:∀ d< N,0≤ Mv d∧Mv d≤2) (hW0:0≤ W) (hMW:∀ d< N,2* Mv d/ P.m j≤ W)
  (u v:ℕ) (hIH:∀ d< N,∀ a b,b≤ P.L i→
   |pair (cr u v (f d)) (aad_ x a b)|≤ aaj_ P i (Mv d) (b - a)) {a b:ℕ}
  (hb:b≤ P.L i) (h4:∀ l∈Finset.Ico a b,
   |pair (cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d)) (x l)|≤4/ P.m j):
  |pair (cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d)) (aad_ x a b)|≤
   aba_ P i j W (b - a):=by
 classical
 by_cases hab:b - a=0
 ·rw [ab9_ x hab,aap_,abs_zero]
  exact ahp_ P i j _ hW0
 have hbl:Monotone bl:=monotone_nat_of_le_succ fun k=>(hR.lt k).le.trans (hR.sep k)
 have hbh:Monotone bh:=monotone_nat_of_le_succ fun k=>(hR.sep k).trans (hR.lt (k+1)).le
 have hm:=aag_ P j
 have hFp:∀ y,pair (cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d)) y=
   (P.m j:ℝ)⁻¹*∑ d∈Finset.range N,pair (cr u v (f d)) y:=by
  intro y
  rw [← adz_,← ad0_]
  unfold cr
  rw [Finsupp.filter_smul,Finsupp.filter_sum]
 set F:=cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d)
 let g:ℕ→ Arr:=fun d=>cr u v (f d)
 let J:ℕ→ Finset ℕ:=fun d=>(Finset.Ico a b).filter fun l=>p d≤ bl l∧bh l≤ p (d+1)
 let K:ℕ→ Finset ℕ:=fun d=>(Finset.Ico a b).filter fun l=>bl l< p d∧p d< bh l
 let C:Finset ℕ:=(Finset.range (N+1)).biUnion K
 have hCI:C⊆ Finset.Ico a b:=Finset.biUnion_subset.2 fun d _=>Finset.filter_subset _ _
 have hC:∀ l∈Finset.Ico a b \ C,∀ d≤ N,bl l< p d→ bh l≤ p d:=by
  intro l hl d hd h
  rw [Finset.mem_sdiff] at hl
  by_contra h'
  exact hl.2 (Finset.mem_biUnion.2 ⟨d,Finset.mem_range.2 (by omega),
   Finset.mem_filter.2 ⟨hl.1,h,by omega⟩⟩)
 have hz:∀ d< N,∀ l∈Finset.Ico a b \ C,l∉ J d→(-1:ℝ)^ l* pair (g d) (x l)=0:=by
  intro d hd l hl hlJ
  rw [aar_ (x l) (Finset.Subset.refl _),Finset.sum_eq_zero,mul_zero]
  intro k hk
  by_contra hne
  simp only [g,cr,Finsupp.support_filter,Finset.mem_filter] at hk
  have e1:=hs d hd k hk.1
  have e2:=hR.supp l k (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hne))
  have e3:=hC l hl d hd.le
  have e4:=hC l hl (d+1) hd
  exact hlJ (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hl).1,by omega,by omega⟩)
 have hdis:∀ d< N,J d⊆ Finset.Ico a b \ C:=by
  intro d hd l hl
  obtain ⟨hl1,hl2,hl3⟩:=Finset.mem_filter.1 hl
  refine Finset.mem_sdiff.2 ⟨hl1,fun hlC=>?_⟩
  obtain ⟨d',_,hd'⟩:=Finset.mem_biUnion.1 hlC
  obtain ⟨_,h5,h6⟩:=Finset.mem_filter.1 hd'
  rcases Nat.lt_or_ge d d' with h | h
  ·have:=hp (show d+1≤ d' from h)
   omega
  ·have:=hp h
   omega
 have hiv:∀ d,∃ α β,β≤ b∧J d=Finset.Ico α β:=by
  intro d
  rcases (J d).eq_empty_or_nonempty with h | h
  ·exact ⟨0,0,Nat.zero_le _,by rw [h]; simp⟩
  ·have h1:=Finset.mem_filter.1 (Finset.min'_mem _ h)
   have h2:=Finset.mem_filter.1 (Finset.max'_mem _ h)
   refine ⟨Finset.min' _ h,Finset.max' _ h+1,(Finset.mem_Ico.1 h2.1).2,
    Finset.Subset.antisymm (fun l hl=>Finset.mem_Ico.2
     ⟨Finset.min'_le _ l hl,Nat.lt_succ_of_le (Finset.le_max' _ l hl)⟩) fun l hl=>?_⟩
   obtain ⟨h3,h4⟩:=Finset.mem_Ico.1 hl
   have h4:=Nat.le_of_lt_succ h4
   rw [Finset.mem_Ico] at h1 h2
   exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1.1.1.trans h3,h4.trans_lt h2.1.2⟩,
    h1.2.1.trans (hbl h3),(hbh h4).trans h2.2.2⟩
 choose α β hβ hJ using hiv
 have hX:pair F (aad_ x a b)=(P.m j:ℝ)⁻¹*∑ d∈Finset.range N,
   pair (g d) (aad_ x (α d) (β d))+∑ l∈C,(-1:ℝ)^ l* pair F (x l):=by
  have e1:∀ f a b,pair f (aad_ x a b)=∑ l∈Finset.Ico a b,(-1:ℝ)^ l* pair f (x l):=
   fun f a b=>(aai_ _ _ _).trans (Finset.sum_congr rfl fun l _=>aaf_ _ _ _)
  rw [e1,← Finset.sum_sdiff hCI]
  congr 1
  simp only [hFp,mul_left_comm _ (P.m j:ℝ)⁻¹]
  rw [← Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd=>?_
  have hd':=Finset.mem_range.1 hd
  rw [← Finset.mul_sum,← Finset.sum_subset (hdis d hd') (hz d hd'),e1,hJ d]
 have hCN:C.card≤ N+1:=by
  refine (Finset.card_biUnion_le_card_mul _ _ 1 fun d _=>?_).trans (by simp)
  refine Finset.card_le_one.2 fun l hl l' hl'=>?_
  have h5:=(Finset.mem_filter.1 hl).2
  have h7:=(Finset.mem_filter.1 hl').2
  rcases lt_trichotomy l l' with h | h | h
  ·have:=(hR.sep l).trans (hbl (show l+1≤ l' from h))
   omega
  ·exact h
  ·have:=(hR.sep l').trans (hbl (show l'+1≤ l from h))
   omega
 have hCn:=Finset.card_le_card hCI
 rw [Nat.card_Ico] at hCn
 obtain ⟨t,ht⟩:∃ t:ℕ→ℝ,∀ d,t d=((β d - α d:ℕ):ℝ):=⟨_,fun _=>rfl⟩
 have ht0:∀ d,0≤ t d:=fun d=>(ht d).symm ▸ Nat.cast_nonneg _
 have hsum:∑ d∈Finset.range N,t d≤((b - a:ℕ):ℝ):=by
  have e1:∀ d∈Finset.range N,t d≤
    ∑ l∈Finset.Ico a b,if p d≤ bl l∧bl l< p (d+1) then (1:ℝ) else 0:=by
   intro d _
   rw [ht,← Nat.card_Ico,← hJ d,Finset.sum_boole]
   refine Nat.cast_le.2 (Finset.card_le_card fun l hl=>?_)
   rw [Finset.mem_filter] at hl ⊢
   exact ⟨hl.1,hl.2.1,(hR.lt l).trans_le hl.2.2⟩
  refine (Finset.sum_le_sum e1).trans ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun l _=>ac1_ hp (Finset.range N) (bl l)).trans (by simp)
 have ha0:=(P.a_pos i).le
 have ha1:0≤1 - P.a i:=by linarith [P.a_le i]
 have hL1:(1:ℝ)≤ P.L j:=(ab8_ j).trans (by exact_mod_cast P.m_le_L j)
 have hNL:(N:ℝ)≤ P.L j:=by exact_mod_cast hN
 have hn1:(0:ℝ)< ((b - a:ℕ):ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hab
 have hS:=ahs_ ha0 ha1 (by linarith) hn1 hNL ht0 hsum
 have hCc:(C.card:ℝ)≤2*(P.L j:ℝ)^ P.a i*((b - a:ℕ):ℝ)^(1 - P.a i):=by
  have hCN':(C.card:ℝ)≤ N+1:=by exact_mod_cast hCN
  have h:=ahs_ (N:=C.card) (t:=fun _=>1) (A:=2* P.L j) ha0 ha1
   (by linarith) hn1 (by linarith) (fun _=>zero_le_one) (by simpa using hCn)
  simp only [Real.one_rpow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h
  refine h.trans ?_
  gcongr
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_nonneg.1 ha1)
 obtain ⟨-,r0,r1⟩:=exl_r P j
 have s0:=(exl_r P (i+1)).2.1
 have hi:=aag_ P i
 unfold aba_
 have hY:=mul_le_mul_of_nonneg_right (P.L_a_small j i hji) (Real.rpow_nonneg hn1.le (1 - P.a i))
 set n:ℝ:=((b - a:ℕ):ℝ)
 set r:ℝ:=(P.m j:ℝ)^(1/2:ℝ)
 set s:ℝ:=(P.m (i+1):ℝ)^(1/2:ℝ) with hsd
 have hd1:∀ d∈Finset.range N,|pair (g d) (aad_ x (α d) (β d))|≤
   22* t d^(1 - P.a i)+ t d*(P.m j*(6* W/ P.m i)+8/ s):=by
  intro d hd
  have hd':=Finset.mem_range.1 hd
  have hd0:=ht0 d
  by_cases h0:β d - α d=0
  ·rw [ab9_ x h0,aap_,abs_zero]
   positivity
  ·have hk1:1≤ t d^(1 - P.a i):=
    Real.one_le_rpow (by rw [ht]; exact_mod_cast Nat.one_le_iff_ne_zero.2 h0) ha1
   have hMW':=hMW d hd'
   rw [div_le_iff₀ hm] at hMW'
   calc _≤ aaj_ P i (Mv d) (β d - α d):=hIH d hd' _ _ ((hβ d).trans hb)
    _=3* Mv d+2* Mv d*(6* t d/ P.m i)+16* t d^(1 - P.a i)+8* t d/ s:=by
     rw [ht,hsd]
     unfold aaj_
     ring
    _≤3*(2* t d^(1 - P.a i))+ W* P.m j*(6* t d/ P.m i) +
         16* t d^(1 - P.a i)+8* t d/ s:=by
     gcongr
     linarith [(hMv d hd').2]
    _=_:=by ring
 have hc1:|∑ l∈C,(-1:ℝ)^ l* pair F (x l)|≤ C.card*(4/ P.m j):=by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun l hl=>?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h4 l (hCI hl)
 have hd2:=(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hd1)
 rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hd2
 have hd3:=mul_le_mul_of_nonneg_right hsum
  (show 0≤ P.m j*(6* W/ P.m i)+8/ s by positivity)
 set Y:ℝ:=n^(1 - P.a i)
 rw [hX]
 calc _≤|(P.m j:ℝ)⁻¹*∑ d∈Finset.range N,pair (g d) (aad_ x (α d) (β d))| +
       |∑ l∈C,(-1:ℝ)^ l* pair F (x l)|:=abs_add_le _ _
  _≤(P.m j:ℝ)⁻¹*(22*(r* Y)+ n*(P.m j*(6* W/ P.m i)+8/ s)) +
       2*(r* Y)*(4/ P.m j):=by
       rw [abs_mul,abs_of_pos (inv_pos.2 hm)]
       refine add_le_add (by gcongr; linarith) (hc1.trans ?_)
       gcongr
       linarith
  _=30* Y/ r+ W*(6* n/ P.m i)+8* n/(P.m j* s):=by
       rw [← r1]
       field_simp
       ring
  _≤_:=by gcongr <;> norm_num
theorem amz_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {i:ℕ}
  {v:(ℕ→ Entry)→ℝ} (hE:PathEst P (P.L i) x v)
  (M:Mass→ℝ) (Mw:ℕ→ Mass→ℝ)
  (hM0:∀ ν,MassOK ν→0≤ M ν∧M ν≤2)
  (hMw0:∀ j ν,MassOK ν→0≤ Mw j ν)
  (hMavg:∀ j N (νs:ℕ→ Mass),N≤ P.L j→(∀ d< N,MassOK (νs d))→∀ d< N,
   2* M (νs d)/ P.m j≤ Mw j (avgMass P j N νs))
  (hMwM:∀ j N (νs:ℕ→ Mass),Mw j (avgMass P j N νs)≤ M (avgMass P j N νs))
  (hMi:∀ N (νs:ℕ→ Mass),1≤ M (avgMass P i N νs))
  (hMconv:∀ N (c:ℕ→ℝ) (νs:ℕ→ Mass) (ν:Mass),(∀ k< N,0≤ c k)→
   ∑ k∈Finset.range N,c k≤1→(∀ k< N,MassOK (νs k))→
   (∀ S,∑ k∈Finset.range N,c k*νs k S≤ν S)→
   ∑ k∈Finset.range N,c k* M (νs k)≤ M ν)
  (hMpd:∀ (D:PD) (ν:Mass),D.Syn P→ D.Mem P→(∀ S,D.mass S≤ν S)→
   ∀ c:ℕ→ℕ,(∀ b< D.N,D.r b≤ c b∧c b≤(D.h b).length)→
   ∑ b∈Finset.range D.N,|D.a b| * Mw (P.sF ((D.h b).take (c b))) (D.μ b (c b))≤ M ν)
  (hMsF:(∃ s,P.sF s=i)→∀ ν,1≤ M ν)
  {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν) {a b:ℕ}
  (hb:b≤ P.L i):
  |pair f (∑ l∈Finset.Ico a b,(-1:ℝ)^ l• x l)|≤
   M ν*(3+12*((b - a:ℕ):ℝ)/ P.m i)+16*((b - a:ℕ):ℝ)^(1 - P.a i) +
    8*((b - a:ℕ):ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ):=by
 have hQ:=acr_ (P:=P) (Q:=fun w f ν=>∀ u v a b,b≤ P.L i→
  |pair (cr u v f) (aad_ x a b)|≤ aaj_ P i (M ν) (b - a)∧
  ∀ j,w=some j→ j< i→(∀ l∈Finset.Ico a b,j<ω l)→
   |pair (cr u v f) (aad_ x a b)|≤ aba_ P i j (Mw j ν) (b - a)) ?_ ?_ ?_ ?_ h
 ·have e:=ams_ (ab3_ h)
  have:=(hQ 0 n a b hb).1
  rw [e] at this
  exact this
 ·
  intro i0 e ν he hν u v a b hb
  refine ⟨?_,fun j hj=>absurd hj (by simp)⟩
  have hGM:aaj_ P i (M ν) (b - a)=
   M ν*(3+12*((b - a:ℕ):ℝ)/ P.m i)+ aaj_ P i 0 (b - a):=ac3_ _ _ _ _
  have hMn:=(hM0 ν hν).1
  have hA:(0:ℝ)≤3+12*((b - a:ℕ):ℝ)/ P.m i:=by
   have:=aag_ P i; positivity
  have hG0:=ad3_ P i (b - a)
  have hMA:0≤ M ν*(3+12*((b - a:ℕ):ℝ)/ P.m i):=mul_nonneg hMn hA
  by_cases hab:b - a=0
  ·have hE0:aad_ x a b=0:=by
    unfold aad_
    rw [Finset.Ico_eq_empty_of_le (by omega),Finset.sum_empty]
   rw [hE0,aap_,abs_zero,hGM]
   linarith
  ·have hbl:Monotone bl:=
    monotone_nat_of_le_succ (fun k=>le_trans (hR.lt k).le (hR.sep k))
   have hx1:∀ l,|x l i0|≤1:=by
    intro l
    have:=hR.ball l _ ((aaa_ P).coord i0)
    rwa [aaz_,one_mul] at this
   have huniq:∀ l l',x l i0≠0→ x l' i0≠0→ l=l':=by
    intro l l' h1 h2
    have s1:=hR.supp l i0 (Finsupp.mem_support_iff.mpr h1)
    have s2:=hR.supp l' i0 (Finsupp.mem_support_iff.mpr h2)
    rcases lt_trichotomy l l' with h | h | h
    ·have:=hR.sep l
     have:=hbl (show l+1≤ l' from h)
     omega
    ·exact h
    ·have:=hR.sep l'
     have:=hbl (show l'+1≤ l from h)
     omega
   have hX:|(aad_ x a b) i0|≤1:=by
    unfold aad_
    rw [Finsupp.finset_sum_apply]
    by_cases hex:∃ l0∈Finset.Ico a b,x l0 i0≠0
    ·obtain ⟨l0,hl0,hne⟩:=hex
     rw [Finset.sum_eq_single_of_mem l0 hl0]
     ·rw [Finsupp.smul_apply,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
       one_mul]
      exact hx1 l0
     ·intro l _ hll
      have h0:x l i0=0:=by
       by_contra hne'
       exact hll (huniq l l0 hne' hne)
      rw [Finsupp.smul_apply,h0,smul_zero]
    ·push_neg at hex
     rw [Finset.sum_eq_zero (fun l hl=>by rw [Finsupp.smul_apply,hex l hl,smul_zero])]
     simp
   have hpair:|pair (cr u v (Finsupp.single i0 e)) (aad_ x a b)|≤1:=by
    unfold cr
    rw [aam_,aaz_,Finsupp.filter_apply]
    split_ifs
    ·rw [abs_mul]
     exact mul_le_one₀ he (abs_nonneg _) hX
    ·simp
   have hk:(1:ℝ)≤((b - a:ℕ):ℝ):=by
    have:1≤ b - a:=Nat.one_le_iff_ne_zero.mpr hab
    exact_mod_cast this
   have hpow:(1:ℝ)≤((b - a:ℕ):ℝ)^(1 - P.a i):=
    Real.one_le_rpow hk (by have:=P.a_le i; linarith)
   have h16:16≤ aaj_ P i 0 (b - a):=by
    unfold aaj_
    have:=aag_ P (i+1)
    have h2:(0:ℝ)≤8*((b - a:ℕ):ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ):=by
     positivity
    nlinarith
   rw [hGM]
   linarith
 ·
  intro N c w f νs ν hc hc1 hIH hν hS u v a b hb
  refine ⟨?_,fun j hj=>absurd hj (by simp)⟩
  rw [aho_,adz_]
  have hk:∀ k∈Finset.range N,|pair (c k• cr u v (f k)) (aad_ x a b)|≤
    c k* aaj_ P i (M (νs k)) (b - a):=by
   intro k hk
   have hk':=Finset.mem_range.mp hk
   rw [ad0_,abs_mul,abs_of_nonneg (hc k hk')]
   exact mul_le_mul_of_nonneg_left ((hIH k hk').2 u v a b hb).1 (hc k hk')
  have hMk:∀ k< N,MassOK (νs k):=fun k hk'=>by
   obtain ⟨n',hn'⟩:=(hIH k hk').1
   exact aah_ hn'
  have hsumM:=hMconv N c νs ν hc hc1 hMk hS
  have hA:(0:ℝ)≤3+12*((b - a:ℕ):ℝ)/ P.m i:=by
   have:=aag_ P i; positivity
  have hG0:=ad3_ P i (b - a)
  calc |∑ k∈Finset.range N,pair (c k• cr u v (f k)) (aad_ x a b)|
    ≤ ∑ k∈Finset.range N,|pair (c k• cr u v (f k)) (aad_ x a b)|:=
        Finset.abs_sum_le_sum_abs _ _
   _≤∑ k∈Finset.range N,c k* aaj_ P i (M (νs k)) (b - a):=Finset.sum_le_sum hk
   _=(∑ k∈Finset.range N,c k* M (νs k))*(3+12*((b - a:ℕ):ℝ)/ P.m i) +
        (∑ k∈Finset.range N,c k)* aaj_ P i 0 (b - a):=by
        rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _=>?_
        rw [ac3_]; ring
   _≤ M ν*(3+12*((b - a:ℕ):ℝ)/ P.m i)+1* aaj_ P i 0 (b - a):=by
        gcongr
   _=aaj_ P i (M ν) (b - a):=by rw [one_mul,← ac3_]
 ·
  intro n' j N p w f νs hN hp hIH hs hW hL u v a b hb
  have hWc:=abd_ hW u v
  have hrep:=amv_ (ad1_ hW) u v
  have hmem:cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d)∈WW P:=⟨_,_,_,hWc⟩
  have hgen:=ahr_ hR hrep hmem a b
  have hν:=aah_ hW
  have hMn:=(hM0 _ hν).1
  have hA:(0:ℝ)≤3+12*((b - a:ℕ):ℝ)/ P.m i:=by
   have:=aag_ P i; positivity
  have hG0:=ad3_ P i (b - a)
  have hMA:0≤ M (avgMass P j N νs)*(3+12*((b - a:ℕ):ℝ)/ P.m i):=mul_nonneg hMn hA
  rw [ac3_]
  by_cases hab:b - a=0
  ·rw [ab9_ x hab,aap_,abs_zero]
   refine ⟨by linarith,fun j' _ _ _=>ahp_ P i j' (b - a) (hMw0 j' _ hν)⟩
  have hk:1≤ b - a:=Nat.one_le_iff_ne_zero.mpr hab
  have hG16:=amt_ P i (b - a) hk
  have hn0:(0:ℝ)≤((b - a:ℕ):ℝ):=Nat.cast_nonneg _
  rcases lt_trichotomy j i with hji | hji | hji
  ·have hW:∀ a' b',b'≤ P.L i→(∀ l∈Finset.Ico a' b',j<ω l)→
     |pair (cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d)) (aad_ x a' b')|≤
      aba_ P i j (Mw j (avgMass P j N νs)) (b' - a'):=by
    intro a' b' hb' hl
    have hmk:∀ d< N,MassOK (νs d):=fun d hd=>by
     obtain ⟨n1,h1⟩:=(hIH d hd).1
     exact aah_ h1
    exact amy_ hR hji hN hp hs (fun d=>M (νs d)) _ (fun d hd=>hM0 _ (hmk d hd))
     (hMw0 j _ hν) (hMavg j N νs hN hmk) u v
     (fun d hd a b hb=>((hIH d hd).2 u v a b hb).1) hb'
     fun l hl'=>amr_ hR hrep (hl l hl')
   refine ⟨?_,fun j' hj' _ hlat=>?_⟩
   ·have hac:a≤ min b (max a (j+1)):=by omega
    have hcb:min b (max a (j+1))≤ b:=by omega
    have hsplit:aad_ x a b=aad_ x a (min b (max a (j+1))) +
      aad_ x (min b (max a (j+1))) b:=by
     unfold aad_
     exact (Finset.sum_Ico_consecutive _ hac hcb).symm
    have hlat:∀ l∈Finset.Ico (min b (max a (j+1))) b,j<ω l:=by
     intro l hl
     rw [Finset.mem_Ico] at hl
     have hl':l≤ω l:=hR.mono.id_le l
     have hl2:j+1≤ l:=by
      rcases min_le_iff.mp hl.1 with h | h
      ·omega
      ·exact le_trans (le_max_right _ _) h
     omega
    rw [hsplit,abp_]
    have h1:=ahr_ hR hrep hmem a (min b (max a (j+1)))
    have h2:=hW (min b (max a (j+1))) b hb hlat
    have hmj:(4:ℝ)*((j:ℝ)+1)≤ P.m j:=by
     have h:=ae4_ P 0 j
     rw [Nat.zero_add] at h
     have h0:=(abh_ P 0).1
     have hj:(j:ℝ)+1≤2^ j:=by exact_mod_cast amu_ j
     have h2j:(0:ℝ)≤2^ j:=by positivity
     nlinarith
    have hca:((min b (max a (j+1)) - a:ℕ):ℝ)≤(j:ℝ)+1:=by
     have:min b (max a (j+1)) - a≤ j+1:=by omega
     exact_mod_cast this
    have hq:4*((min b (max a (j+1)) - a:ℕ):ℝ)*(P.m j:ℝ)⁻¹≤1:=by
     rw [← div_eq_mul_inv,div_le_one (aag_ P j)]
     linarith
    have hbc:((b - min b (max a (j+1)):ℕ):ℝ)≤((b - a:ℕ):ℝ):=by
     have:b - min b (max a (j+1))≤ b - a:=by omega
     exact_mod_cast this
    have hbc0:(0:ℝ)≤((b - min b (max a (j+1)):ℕ):ℝ):=Nat.cast_nonneg _
    have hpa:(0:ℝ)≤1 - P.a i:=by have:=P.a_le i; linarith
    have hpow:((b - min b (max a (j+1)):ℕ):ℝ)^(1 - P.a i)≤
     ((b - a:ℕ):ℝ)^(1 - P.a i):=Real.rpow_le_rpow hbc0 hbc hpa
    have hk':(1:ℝ)≤((b - a:ℕ):ℝ):=by exact_mod_cast hk
    have hpow1:(1:ℝ)≤((b - a:ℕ):ℝ)^(1 - P.a i):=Real.one_le_rpow hk' hpa
    have hsq:(4:ℝ)≤(P.m j:ℝ)^(1/2:ℝ):=by
     have h16:(16:ℝ)≤ P.m j:=by have:=(abh_ P j).1; linarith
     have e:(4:ℝ)=(16:ℝ)^(1/2:ℝ):=by
      rw [show (16:ℝ)=(4:ℝ)^(2:ℝ) by norm_num,← Real.rpow_mul (by norm_num)]
      norm_num
     rw [e]
     exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
    have hsq0:(0:ℝ)< (P.m j:ℝ)^(1/2:ℝ):=by linarith
    have hs0:(0:ℝ)< (P.m (i+1):ℝ)^(1/2:ℝ):=by
     have:=aag_ P (i+1); positivity
    have hmi:=aag_ P i
    have hm1:=ab8_ (P:=P) j
    have t1:32*((b - min b (max a (j+1)):ℕ):ℝ)^(1 - P.a i) /
      (P.m j:ℝ)^(1/2:ℝ)≤8*((b - a:ℕ):ℝ)^(1 - P.a i):=by
     rw [div_le_iff₀ hsq0]
     have h0:(0:ℝ)≤((b - a:ℕ):ℝ)^(1 - P.a i):=by linarith
     nlinarith
    have hWM:=hMwM j N νs
    have hW0:=hMw0 j _ hν
    have t2:Mw j (avgMass P j N νs)*(8*((b - min b (max a (j+1)):ℕ):ℝ)/ P.m i)
      ≤ M (avgMass P j N νs)*(12*((b - a:ℕ):ℝ)/ P.m i):=by
     have h8:8*((b - min b (max a (j+1)):ℕ):ℝ)/ P.m i≤
       12*((b - a:ℕ):ℝ)/ P.m i:=by
      apply div_le_div_of_nonneg_right _ hmi.le
      linarith
     have h80:0≤8*((b - min b (max a (j+1)):ℕ):ℝ)/ P.m i:=by positivity
     exact mul_le_mul hWM h8 h80 hMn
    have t3:8*((b - min b (max a (j+1)):ℕ):ℝ) /
      (P.m j*(P.m (i+1):ℝ)^(1/2:ℝ))≤
      8*((b - a:ℕ):ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ):=by
     rw [div_le_div_iff₀ (by positivity) hs0]
     have hX:(0:ℝ)≤((b - min b (max a (j+1)):ℕ):ℝ)*(P.m (i+1):ℝ)^(1/2:ℝ):=
      by positivity
     nlinarith [mul_le_mul_of_nonneg_right hbc hs0.le]
    have hG:aaj_ P i 0 (b - a)=16*((b - a:ℕ):ℝ)^(1 - P.a i) +
      8*((b - a:ℕ):ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ):=by
     unfold aaj_; ring
    have hM3:0≤ M (avgMass P j N νs)*3:=by linarith
    have hsum:M (avgMass P j N νs)*(3+12*((b - a:ℕ):ℝ)/ P.m i)=
      M (avgMass P j N νs)*3+ M (avgMass P j N νs)*(12*((b - a:ℕ):ℝ)/ P.m i):=by
     ring
    unfold aba_ at h2
    rw [hG,hsum]
    calc |pair (cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d))
           (aad_ x a (min b (max a (j+1)))) +
          pair (cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d))
           (aad_ x (min b (max a (j+1))) b)|
      ≤ |pair (cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d))
          (aad_ x a (min b (max a (j+1))))| +
          |pair (cr u v ((P.m j:ℝ)⁻¹•∑ d∈Finset.range N,f d))
           (aad_ x (min b (max a (j+1))) b)|:=abs_add_le _ _
     _≤_:=by linarith
   ·have:=Option.some.inj hj'
    subst this
    exact hW a b hb hlat
  ·have hM1:1≤ M (avgMass P j N νs):=by rw [hji]; exact hMi N νs
   refine ⟨?_,fun j' hj' hj'i _=>?_⟩
   ·have hmi:=aag_ P i
    have h1:3+12*((b - a:ℕ):ℝ)/ P.m i≤
      M (avgMass P j N νs)*(3+12*((b - a:ℕ):ℝ)/ P.m i):=
     le_mul_of_one_le_left hA hM1
    have h2:4*((b - a:ℕ):ℝ)*(P.m j:ℝ)⁻¹≤12*((b - a:ℕ):ℝ)/ P.m i:=by
     rw [hji,div_eq_mul_inv]
     have:=inv_pos.mpr hmi
     nlinarith
    linarith
   ·have:=Option.some.inj hj'; omega
  ·refine ⟨?_,fun j' hj' hj'i _=>?_⟩
   ·have hmi:=aag_ P (i+1)
    have hsq:(P.m (i+1):ℝ)^(1/2:ℝ)≤ P.m j:=by
     have h1:=ab8_ (P:=P) (i+1)
     have:=Real.rpow_le_rpow_of_exponent_le h1 (show (1/2:ℝ)≤1 by norm_num)
     rw [Real.rpow_one] at this
     exact this.trans (ahl_ P hji)
    have hsq0:0< (P.m (i+1):ℝ)^(1/2:ℝ):=by positivity
    have h2:4*((b - a:ℕ):ℝ)*(P.m j:ℝ)⁻¹≤
      8*((b - a:ℕ):ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ):=by
     rw [div_eq_mul_inv,mul_assoc,mul_assoc]
     have h3:(P.m j:ℝ)⁻¹≤((P.m (i+1):ℝ)^(1/2:ℝ))⁻¹:=
      inv_anti₀ hsq0 hsq
     have h4:0≤((b - a:ℕ):ℝ)*(P.m j:ℝ)⁻¹:=by
      have:=aag_ P j; positivity
     nlinarith [mul_le_mul_of_nonneg_left h3 hn0]
    linarith
   ·have:=Option.some.inj hj'; omega
 ·
  intro D ν hD hIH hν hS hW u v a b hb
  refine ⟨?_,fun j hj=>absurd hj (by simp)⟩
  let D':PD:={ D with lo:=fun s=>max u (D.lo s),hi:=fun s=>min v (D.hi s) }
  have hval:cr u v D.val=D'.val:=by
   unfold PD.val
   rw [aho_]
   exact Finset.sum_congr rfl fun s _=>by rw [acm_]
  have hD':D'.Syn P:={ hD with lo_ge:=fun s hs=>le_max_of_le_right (hD.lo_ge s hs) }
  have hM':D'.Mem P:=fun s hs c hc=>(hIH s hs c hc).1
  have hms:∀ s< D.N,∀ c≤(D.h s).length,MassOK (D.μ s c):=fun s hs c hc=>by
   obtain ⟨n1,h1⟩:=(hIH s hs c hc).1
   exact aah_ h1
  rw [hval]
  exact amx_ hR hE hD' hM' (fun s c=>Mw (P.sF ((D.h s).take c)) (D.μ s c)) (M ν)
   (fun s hs c hc=>hMw0 _ _ (hms s hs c hc)) (hM0 ν hν).1 (hMpd D' ν hD' hM' hS)
   (fun h=>hMsF h ν)
   (fun s hs c hc hci u' w' a b hb hl=>((hIH s hs c hc).2 u' w' a b hb).2 _ rfl hci hl) hb
theorem aht_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {i:ℕ}
  {v:(ℕ→ Entry)→ℝ} (hE:PathEst P (P.L i) x v)
  (M:Mass→ℝ) (Mw:ℕ→ Mass→ℝ)
  (hM0:∀ ν,MassOK ν→0≤ M ν∧M ν≤2)
  (hMw0:∀ j ν,MassOK ν→0≤ Mw j ν)
  (hMavg:∀ j N (νs:ℕ→ Mass),N≤ P.L j→(∀ d< N,MassOK (νs d))→∀ d< N,
   2* M (νs d)/ P.m j≤ Mw j (avgMass P j N νs))
  (hMwM:∀ j N (νs:ℕ→ Mass),Mw j (avgMass P j N νs)≤ M (avgMass P j N νs))
  (hMi:∀ N (νs:ℕ→ Mass),1≤ M (avgMass P i N νs))
  (hMconv:∀ N (c:ℕ→ℝ) (νs:ℕ→ Mass) (ν:Mass),(∀ k< N,0≤ c k)→
   ∑ k∈Finset.range N,c k≤1→(∀ k< N,MassOK (νs k))→
   (∀ S,∑ k∈Finset.range N,c k*νs k S≤ν S)→
   ∑ k∈Finset.range N,c k* M (νs k)≤ M ν)
  (hMpd:∀ (D:PD) (ν:Mass),D.Syn P→ D.Mem P→(∀ S,D.mass S≤ν S)→
   ∀ c:ℕ→ℕ,(∀ b< D.N,D.r b≤ c b∧c b≤(D.h b).length)→
   ∑ b∈Finset.range D.N,|D.a b| * Mw (P.sF ((D.h b).take (c b))) (D.μ b (c b))≤ M ν)
  (hMsF:(∃ s,P.sF s=i)→∀ ν,1≤ M ν)
  {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  |pair f (((P.m i:ℝ)/ P.L i)•∑ l∈Finset.range (P.L i),(-1:ℝ)^ l• x l)|≤
   15* M ν+24/ P.m i:=by
 have key:=amz_ hR hE M Mw hM0 hMw0 hMavg hMwM hMi hMconv hMpd hMsF h (a:=0)
  (b:=P.L i) le_rfl
 rw [← Finset.range_eq_Ico] at key
 simp only [Nat.sub_zero] at key
 have hm1:=ab8_ (P:=P) i
 have hmL:(P.m i:ℝ)≤ P.L i:=by exact_mod_cast P.m_le_L i
 have hL0:(0:ℝ)< P.L i:=by linarith
 have hA:(P.m i:ℝ)^2≤(P.L i:ℝ)^ P.a i:=P.L_a_big i
 have hs:(P.m i:ℝ)^2≤(P.m (i+1):ℝ)^(1/2:ℝ):=by
  have h4:((P.m i:ℝ)^4)≤ P.m (i+1):=by exact_mod_cast P.m_succ i
  have hm0:(0:ℝ)≤ P.m i:=by linarith
  have e:(P.m i:ℝ)^2=((P.m i:ℝ)^4)^(1/2:ℝ):=by
   rw [show ((P.m i:ℝ)^4)=((P.m i:ℝ)^2)^(2:ℝ) by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hm0]; norm_num]
   rw [← Real.rpow_mul (by positivity)]; norm_num
  rw [e]
  exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
 have hMn:0≤ M ν:=(hM0 ν (aah_ h)).1
 have harith:=amq_ hm1 hmL hA hs hMn (a:=P.a i)
 rw [aaf_,abs_mul,abs_of_nonneg (by positivity)]
 calc (P.m i:ℝ)/ P.L i*|pair f (∑ l∈Finset.range (P.L i),(-1:ℝ)^ l• x l)|
   ≤ (P.m i:ℝ)/ P.L i*(M ν*(3+12*(P.L i:ℝ)/ P.m i) +
       16*(P.L i:ℝ)^(1 - P.a i)+8*(P.L i:ℝ)/(P.m (i+1):ℝ)^(1/2:ℝ)):=
       mul_le_mul_of_nonneg_left key (by positivity)
  _≤15* M ν+24/ P.m i:=harith
theorem am0_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {y:Hist}
  {v:(ℕ→ Entry)→ℝ} (hE:PathEst P (P.L (P.sV y)) x v)
  {n:ℕ} {w:Option ℕ} {f:Arr} {ν:Mass} (h:Wn P n w f ν):
  |pair f (((P.m (P.sV y):ℝ)/ P.L (P.sV y))•
   ∑ l∈Finset.range (P.L (P.sV y)),(-1:ℝ)^ l• x l)|≤90*(ν {y}+ epsV P y):=by
 have key:=aht_ hR hE (fun μ=>μ {y}) (fun _ μ=>μ {y}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
 ·have hn:0≤ν {y}:=(aah_ h).nonneg _
  have hm0:=ac2_ (P:=P) (P.sV y)
  have he:epsV P y=1/ P.m (P.sV y):=rfl
  rw [he]
  have:24/(P.m (P.sV y):ℝ)≤90*(1/ P.m (P.sV y)):=by
   rw [div_eq_mul_one_div]; nlinarith [one_div_pos.mpr hm0]
  have key':|pair f (((P.m (P.sV y):ℝ)/ P.L (P.sV y))•
   ∑ l∈Finset.range (P.L (P.sV y)),(-1:ℝ)^ l• x l)|≤
    15*ν {y}+24/ P.m (P.sV y):=key
  linarith
 ·intro μ hμ
  refine ⟨hμ.nonneg _,?_⟩
  have:=hμ.flat {y} (fun _=>{y}) (by intro r hr r' hr' hne; simp at hr hr'; subst hr; subst hr'; exact absurd rfl hne)
  simpa [phiLog] using this
 ·intro j μ hμ; exact hμ.nonneg _
 ·intro j N νs hN hνs d hd
  show 2*νs d {y}/ P.m j≤ avgMass P j N νs {y}
  unfold avgMass
  have h1:=amo_ νs {y} N d hd
  have h2:0≤νs d {y}:=(hνs d hd).nonneg _
  have hm0:=ac2_ (P:=P) j
  have:2*νs d {y}/ P.m j≤64/ P.m j* supM N νs {y}:=by
   rw [div_eq_mul_inv,div_eq_mul_inv]
   have hinv:0< (P.m j:ℝ)⁻¹:=inv_pos.mpr hm0
   nlinarith
  split_ifs <;> linarith
 ·intro j N νs; exact le_rfl
 ·intro N νs
  show 1≤ avgMass P (P.sV y) N νs {y}
  unfold avgMass
  have hc:∃ h∈({y}:Set Hist),P.sV h=P.sV y:=⟨y,rfl,rfl⟩
  rw [if_pos hc]
  have:=amp_ νs {y} N
  have hm0:=ac2_ (P:=P) (P.sV y)
  have:0≤64/(P.m (P.sV y):ℝ)* supM N νs {y}:=by positivity
  linarith
 ·intro N c νs μ hc _ _ hS
  exact hS {y}
 ·intro D μ hD hMem hS c hc
  refine le_trans ?_ (hS {y})
  unfold PD.mass
  apply Finset.sum_le_sum
  intro b hb
  have hb':b< D.N:=Finset.mem_range.mp hb
  have hmem:c b∈Finset.Icc (D.r b) (D.h b).length:=Finset.mem_Icc.mpr (hc b hb')
  refine Finset.single_le_sum (f:=fun c=>|D.a b| * D.μ b c {y}) ?_ hmem
  intro c' hc'
  obtain ⟨n',hn'⟩:=hMem b hb' c' (Finset.mem_Icc.mp hc').2
  exact mul_nonneg (abs_nonneg _) ((aah_ hn').nonneg _)
 ·rintro ⟨s,hs⟩
  exact absurd hs.symm (P.disj y s)
theorem am1_ {x:ℕ→ Arr} {ω bl bh:ℕ→ℕ} (hR:RIS P x ω bl bh) {i:ℕ}
  {v:(ℕ→ Entry)→ℝ} (hE:PathEst P (P.L i) x v) {f:Arr} (h:f∈WW P):
  |pair f (((P.m i:ℝ)/ P.L i)•
   ∑ l∈Finset.range (P.L i),(-1:ℝ)^ l• x l)|≤90:=by
 obtain ⟨n,w,ν,hW⟩:=h
 have key:=aht_ hR hE (fun _=>1) (fun j _=>2/ P.m j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hW
 ·have hm1:=ab8_ (P:=P) i
  have:24/(P.m i:ℝ)≤24:=div_le_self (by norm_num) hm1
  have key':|pair f (((P.m i:ℝ)/ P.L i)•
   ∑ l∈Finset.range (P.L i),(-1:ℝ)^ l• x l)|≤15*1+24/ P.m i:=key
  linarith
 ·intro μ _; norm_num
 ·intro j μ _; have:=ac2_ (P:=P) j; positivity
 ·intro j N νs _ _ d _
  have:=ac2_ (P:=P) j
  show 2*1/(P.m j:ℝ)≤2/ P.m j
  exact div_le_div_of_nonneg_right (by norm_num) this.le
 ·intro j N νs
  show 2/(P.m j:ℝ)≤1
  exact (div_le_one (aag_ P j)).mpr (by have:=(abh_ P j).1; linarith)
 ·intro N νs; exact le_rfl
 ·intro N c νs μ _ hc1 _ _
  simpa using hc1
 ·intro D μ hD hMem hS c hc
  have hinj:Set.InjOn (fun b=>P.sF ((D.h b).take (c b))) (Finset.range D.N):=by
   intro b hb b' hb' he
   have hb1:b< D.N:=by simpa using hb
   have hb2:b'< D.N:=by simpa using hb'
   exact (acl_ hD hb1 hb2 (hc b hb1).1 (hc b' hb2).1 (hc b hb1).2 (hc b' hb2).2 he).1
  calc ∑ b∈Finset.range D.N,|D.a b| *(2/(P.m (P.sF ((D.h b).take (c b))):ℝ))
    ≤ ∑ b∈Finset.range D.N,
        2*((P.m (P.sF ((D.h b).take (c b))):ℝ)^(1/2:ℝ))⁻¹:=by
        apply Finset.sum_le_sum
        intro b hb
        have hb':=Finset.mem_range.mp hb
        have ha:=hD.a_le b hb'
        have hm1:=ab8_ (P:=P) (P.sF ((D.h b).take (c b)))
        have hsq:(P.m (P.sF ((D.h b).take (c b))):ℝ)^(1/2:ℝ)≤
          P.m (P.sF ((D.h b).take (c b))):=by
         have:=Real.rpow_le_rpow_of_exponent_le hm1 (show (1/2:ℝ)≤1 by norm_num)
         simpa using this
        have hsq0:0< (P.m (P.sF ((D.h b).take (c b))):ℝ)^(1/2:ℝ):=by positivity
        have h1:2/(P.m (P.sF ((D.h b).take (c b))):ℝ)≤
          2*((P.m (P.sF ((D.h b).take (c b))):ℝ)^(1/2:ℝ))⁻¹:=by
         rw [div_eq_mul_inv]
         gcongr
        have h2:0≤2/(P.m (P.sF ((D.h b).take (c b))):ℝ):=by positivity
        calc |D.a b| *(2/(P.m (P.sF ((D.h b).take (c b))):ℝ))
          ≤ 1*(2/(P.m (P.sF ((D.h b).take (c b))):ℝ)):=
              mul_le_mul_of_nonneg_right ha h2
         _≤_:=by rw [one_mul]; exact h1
   _=2*∑ j∈(Finset.range D.N).image (fun b=>P.sF ((D.h b).take (c b))),
        ((P.m j:ℝ)^(1/2:ℝ))⁻¹:=by
        rw [Finset.sum_image hinj,Finset.mul_sum]
   _≤2*(1/16):=by
        have:=P.sum_m ((Finset.range D.N).image (fun b=>P.sF ((D.h b).take (c b))))
        linarith
   _≤1:=by norm_num
 ·intro _ _; exact le_rfl
end ExactMod
section SelectMod
lemma ae5_ (i:ℕ):3* i+1≤4^ i:=by
 induction i with
 | zero=>simp
 | succ i ih=>rw [pow_succ]; omega
lemma ahu_ (s:Finset ℕ):∑ i∈s,(1/2:ℝ)^(i+1)≤1:=by
 have h1:HasSum (fun i:ℕ=>(1/2:ℝ)^(i+1)) 1:=by
  have h:=hasSum_geometric_two.mul_left (1/2:ℝ)
  have h2:(1/2:ℝ)*2=1:=by norm_num
  rw [h2] at h
  refine h.congr_fun ?_ |> fun h=>h
  intro i
  rw [pow_succ]
  ring
 exact sum_le_hasSum s (fun i _=>by positivity) h1
lemma ae6_ (n:ℕ) (a:ℝ):((2:ℝ)^ n)^ a=2^((n:ℝ)* a):=by
 rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
theorem am2_:Nonempty Par:=by
 let m:ℕ→ℕ:=fun i=>2^(20*4^ i)
 let L:ℕ→ℕ:=fun i=>2^(60*16^ i)
 have hm:StrictMono m:=fun i j h=>
  Nat.pow_lt_pow_right (by norm_num)
   (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) h) (by norm_num))
 have hL:StrictMono L:=fun i j h=>
  Nat.pow_lt_pow_right (by norm_num)
   (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) h) (by norm_num))
 obtain ⟨s,s',hs,hs',hd,h1,h2⟩:=ajn_ (α:=Entry) (β:=Entry) m hm
  (fun k=>2^ k.length*(endAt k k.length+1)) (fun k=>2^ k.length*(endAt k k.length+1))
 have h16:∀ i:ℕ,(16:ℝ)^ i=4^ i*4^ i:=fun i=>by
  rw [← mul_pow]
  norm_num
 have h16n:∀ i:ℕ,(16:ℕ)^ i=4^ i*4^ i:=fun i=>by
  rw [← mul_pow]
  norm_num
 have hmc:∀ i,(m i:ℝ)=2^(20*4^ i):=fun i=>by simp [m]
 have hLc:∀ i,(L i:ℝ)=2^(60*16^ i):=fun i=>by simp [L]
 exact ⟨{
  m:=m
  L:=L
  a:=fun i=>2/3/4^ i
  sV:=s
  sF:=s'
  m_pow:=fun i=>⟨20*4^ i,rfl⟩
  m_zero:=by simp [m]
  m_succ:=fun i=>by
   change (2^(20*4^ i))^4≤2^(20*4^(i+1))
   rw [← pow_mul]
   refine le_of_eq ?_
   congr 1
   ring
  L_mono:=hL
  m_le_L:=fun i=>by
   change 2^(20*4^ i)≤2^(60*16^ i)
   refine Nat.pow_le_pow_right (by norm_num) ?_
   have:=Nat.pow_le_pow_left (show 4≤16 by norm_num) i
   omega
  a_pos:=fun i=>by positivity
  a_le:=fun i=>by
   have h5:(1:ℝ)≤4^ i:=one_le_pow₀ (by norm_num)
   exact div_le_self (by norm_num) h5
  L_a_small:=fun j i hji=>by
   rw [hLc,hmc,ae6_,ae6_]
   refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
   push_cast
   rw [h16,← mul_div_assoc,div_le_iff₀ (by positivity)]
   have h6:(4:ℝ)^(j+1)≤4^ i:=pow_le_pow_right₀ (by norm_num) hji
   rw [pow_succ] at h6
   have h7:(0:ℝ)<4^ j:=by positivity
   nlinarith [mul_le_mul_of_nonneg_left h6 h7.le]
  L_a_big:=fun i=>by
   rw [hLc,hmc,ae6_,← pow_mul,← Real.rpow_natCast]
   refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_eq ?_)
   push_cast
   rw [h16]
   field_simp
   norm_num
  sum_m:=fun t=>by
   have hb:∀ i,((m i:ℝ)^(1/2:ℝ))⁻¹≤1/16*(1/2)^(i+1):=by
    intro i
    have h0:(m i:ℝ)^(1/2:ℝ)=2^(10*4^ i):=by
     rw [hmc,show 20*4^ i=(10*4^ i)*2 by ring,pow_mul,← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)]
    have h3:(1/16:ℝ)*(1/2)^(i+1)=(2^(i+5))⁻¹:=by
     rw [one_div_pow,pow_add,pow_add]
     field_simp
     norm_num
    rw [h0,h3]
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_)
    have:=ae5_ i
    omega
   calc _≤∑ i∈t,1/16*(1/2:ℝ)^(i+1):=Finset.sum_le_sum fun i _=>hb i
    _=1/16*∑ i∈t,(1/2:ℝ)^(i+1):=(Finset.mul_sum _ _ _).symm
    _≤1/16:=by linarith [ahu_ t]
  sum_L:=fun t=>by
   have hb:∀ i,phiLog (L i)/ m i≤1/1024*(1/2)^(i+1):=by
    intro i
    have h0:phiLog (L i)=1+60*16^ i:=by
     rw [phiLog,hLc,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
     push_cast
     ring
    have h3:(1/1024:ℝ)*(1/2)^(i+1)=(2^(i+11))⁻¹:=by
     rw [one_div_pow,pow_add,pow_add]
     field_simp
     norm_num
    have h4:(16:ℝ)^ i=2^(4* i):=by
     rw [pow_mul]
     norm_num
    have h5:(1:ℝ)≤2^(4* i):=one_le_pow₀ (by norm_num)
    have h6:(1:ℝ)+60*16^ i≤2^(4* i+6):=by
     rw [h4,pow_add]
     norm_num
     linarith
    have h7:(2:ℝ)^(4* i+6)*2^(i+11)≤2^(20*4^ i):=by
     rw [← pow_add]
     refine pow_le_pow_right₀ (by norm_num) ?_
     have:=ae5_ i
     omega
    rw [h0,h3,hmc,div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right h6 (by positivity)).trans h7
   calc _≤256*∑ i∈t,1/1024*(1/2:ℝ)^(i+1):=
         mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hb i) (by norm_num)
    _=1/4*∑ i∈t,(1/2:ℝ)^(i+1):=by
         rw [← Finset.mul_sum]
         ring
    _≤1/4:=by linarith [ahu_ t]
  hpar:=fun k _=>by
   refine ⟨k,20*4^ k+1,?_,?_⟩
   ·change k^(20*4^ k+1)≤2^(60*16^ k)
    have h5:k≤2^ k:=Nat.lt_two_pow_self.le
    have h6:k≤4^ k:=by
     have:=ae5_ k
     omega
    have h7:1≤4^ k:=Nat.one_le_pow _ _ (by norm_num)
    calc k^(20*4^ k+1)≤(2^ k)^(20*4^ k+1):=Nat.pow_le_pow_left h5 _
     _=2^(k*(20*4^ k+1)):=(pow_mul _ _ _).symm
     _≤2^(60*16^ k):=by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      rw [h16n]
      nlinarith [Nat.mul_le_mul_right (20*4^ k+1) h6]
   ·exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  sV_inj:=hs
  sF_inj:=hs'
  disj:=hd
  sV_growth:=fun h k hp hne=>(h1 h k hp hne).2
  sF_growth:=fun h k hp hne=>(h2 h k hp hne).2 }⟩
lemma am3_ (P:Par) (r:ℕ):2≤ P.m r∧r≤ P.m r:=by
 induction r with
 | zero=>exact ⟨le_trans (by norm_num) P.m_zero,Nat.zero_le _⟩
 | succ r ih=>
   have h1:=P.m_succ r
   have h2:P.m r*2≤ P.m r^4:=by
    calc P.m r*2≤ P.m r* P.m r^3:=
          Nat.mul_le_mul_left _ (ih.1.trans (Nat.le_self_pow (by norm_num) _))
     _=P.m r^4:=by ring
   omega
theorem ahv_ (P:Par) (X G:ℕ→ Arr) (bl bh:ℕ→ℕ) (hb:∀ r,bl r< bh r)
  (hsep:∀ r,bh r≤ bl (r+1))
  (hX:∀ r,∀ i∈(X r).support,bl r≤ i∧i< bh r)
  (hG:∀ r,∀ i∈(G r).support,bl r≤ i∧i< bh r)
  (hball:∀ r,InBall (WW P) (X r)) (hGW:∀ r,G r∈WW P)
  (havg:∀ r,∃ (q:ℕ→ℕ) (y:ℕ→ Arr),Monotone q∧
   (∀ e< P.L r,(∀ i∈(y e).support,q e≤ i∧i< q (e+1))∧
    ∀ f∈WW P,|pair f (y e)|≤2)∧
   X r=(P.L r:ℝ)⁻¹•∑ e∈Finset.range (P.L r),y e) (i:ℕ):
  ∃ ρ:ℕ→ℕ,StrictMono ρ∧
   RIS P (fun l=>X (ρ l)) ρ (fun l=>bl (ρ l)) (fun l=>bh (ρ l))∧
   (∃ v,PathEst P (P.L i) (fun l=>X (ρ l)) v)∧
   ∀ N≤ P.L i,∃ n ν,
    Wn P n (some i) ((P.m i:ℝ)⁻¹•∑ d∈Finset.range N,(-1:ℝ)^ d• G (ρ d)) ν:=by
 have hbl:StrictMono bl:=strictMono_nat_of_lt_succ fun r=>(hb r).trans_le (hsep r)
 have hbb:∀ {r r':ℕ},r< r'→ bh r≤ bl r':=fun {r r'} h=>
  (hsep r).trans (hbl.monotone h)
 have hev:∀ n:ℕ,∀ᶠ r in (hyperfilter ℕ:Filter ℕ),n≤ r:=fun n=>
  Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
 have hlim:∀ p:ℕ→ Entry,∃ a:ℝ,p∈Gam P→
   Tendsto (fun r=>brVal p (X r)) (hyperfilter ℕ:Filter ℕ) (𝓝 a):=by
  intro p
  by_cases hp:p∈Gam P
  ·have h1:((hyperfilter ℕ).map (fun r=>brVal p (X r)):Filter ℝ)≤
     𝓟 (Set.Icc (-1:ℝ) 1):=by
    rw [le_principal_iff]
    change ∀ᶠ r in (hyperfilter ℕ:Filter ℕ),brVal p (X r)∈Set.Icc (-1:ℝ) 1
    exact Eventually.of_forall fun r=>abs_le.1 (ae0_ hp (hball r))
   obtain ⟨a,_,ha⟩:=isCompact_Icc.ultrafilter_le_nhds _ h1
   exact ⟨a,fun _=>ha⟩
  ·exact ⟨0,fun h=>absurd h hp⟩
 choose v hv using hlim
 obtain ⟨R,hR1,hR2⟩:=ahk_ P (hyperfilter ℕ) X bl bh hb hX hball
  (fun n=>(hev n).mono fun r hr=>hr.trans hbl.le_apply) (P.L i) v (fun p hp=>hv p hp)
 let S:ℕ→ℕ→ Prop:=fun r r'=>r< r'∧R r r'∧
  (∑ i∈(X r).support,|X r i|)*4^(r+2)≤ P.m r'
 have hS:∀ r,∀ᶠ r' in (hyperfilter ℕ:Filter ℕ),S r r':=by
  intro r
  obtain ⟨M,hM⟩:=exists_nat_ge ((∑ i∈(X r).support,|X r i|)*4^(r+2))
  filter_upwards [hev (r+1),hR1 r,hev M] with r' h1 h2 h3
  refine ⟨h1,h2,hM.trans ?_⟩
  exact_mod_cast h3.trans (am3_ P r').2
 obtain ⟨ρ0,_,hρ0⟩:=exists_seq_of_forall_finset_exists (fun _:ℕ=>True) S
  (fun s _=>by
   obtain ⟨y,hy⟩:=((eventually_all_finset s).2 fun x _=>hS x).exists
   exact ⟨y,trivial,hy⟩)
 have hm0:StrictMono ρ0:=fun a b h=>(hρ0 a b h).1
 obtain ⟨r,hr,hr2⟩:=ag5_ P (fun k=>bl (ρ0 k)) (fun k=>G (ρ0 k))
  (hbl.comp hm0) (fun k j hj=>by
   have h1:=hG (ρ0 k) j hj
   have h2:=hbb (hm0 (Nat.lt_succ_self k))
   exact Finset.mem_Ico.2 ⟨h1.1,h1.2.trans_le h2⟩) (fun k=>hGW _) i
 have hρ:StrictMono fun l=>ρ0 (r l):=hm0.comp hr
 refine ⟨fun l=>ρ0 (r l),hρ,?_,⟨v,?_⟩,hr2⟩
 ·exact {
   lt:=fun l=>hb _
   sep:=fun l=>hbb (hρ (Nat.lt_succ_self l))
   supp:=fun l=>hX _
   mono:=hρ
   ball:=fun l=>hball _
   avg:=fun l=>havg _
   small:=fun l l' h=>by
    refine le_trans ?_ (hρ0 _ _ (hr h)).2.2
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _=>abs_nonneg _)
    have h1:l≤ρ0 (r l):=hρ.le_apply (x:=l)
    exact pow_le_pow_right₀ (by norm_num) (by omega) }
 ·exact hR2 (fun l=>ρ0 (r l)) (fun l l' h=>(hρ0 _ _ (hr h)).2.1) (fun l l' h=>hbb (hρ h))
end SelectMod
section InteriorMod
lemma abo_ (c:ℝ) (f x:Arr):pair (c• f) x=c* pair f x:=by
 rw [aab_,aaf_,aab_]
lemma am4_ (f g x:Arr):pair (f - g) x=pair f x - pair g x:=by
 rw [aab_,acc_,aab_ x f,aab_ x g]
lemma ahw_ {ι:Type*} (s:Finset ι) (f:ι→ Arr) (x:Arr):
  pair (∑ j∈s,f j) x=∑ j∈s,pair (f j) x:=by
 rw [aab_,aai_]
 exact Finset.sum_congr rfl fun j _=>aab_ _ _
lemma am5_ (P:Par):(0:Arr)∈WW P:=by
 have h:=(aaa_ P).coord 0
 have h1:=aen_ P h (ww_neg h) (by norm_num:(0:ℝ)≤1/2)
  (by norm_num:(0:ℝ)≤1/2) (by norm_num)
 rwa [smul_neg,add_neg_cancel] at h1
lemma am6_ (P:Par) {ι:Type*} (s:Finset ι) (c:ι→ℝ) (f:ι→ Arr)
  (hf:∀ i∈s,f i∈WW P) (hc:∀ i∈s,0≤ c i) (h:∑ i∈s,c i≤1):
  ∑ i∈s,c i• f i∈WW P:=by
 have h1:=(aen_ P).sum_mem (t:=Finset.insertNone s)
  (w:=fun o:Option ι=>o.elim (1 - ∑ i∈s,c i) c)
  (z:=fun o:Option ι=>o.elim 0 f) (by
   intro o ho
   cases o with
   | none=>simpa using h
   | some i=>exact hc i (by simpa using ho)) (by
   rw [Finset.sum_insertNone]
   simp) (by
   intro o ho
   cases o with
   | none=>exact am5_ P
   | some i=>exact hf i (by simpa using ho))
 rw [Finset.sum_insertNone] at h1
 simpa using h1
noncomputable def aas_ (n:ℕ):(Fin n→ℝ) →ₗ[ℝ] Arr where
 toFun a:=∑ i:Fin n,a i• Finsupp.single (i:ℕ) (1:ℝ)
 map_add' a b:=by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
 map_smul' c a:=by
  simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]
lemma ac4_ (n:ℕ) (a:Fin n→ℝ):
 aas_ n a=∑ i:Fin n,a i• Finsupp.single (i:ℕ) (1:ℝ):=rfl
lemma am7_ (n:ℕ) (a:Fin n→ℝ) (x:Arr):
  pair (aas_ n a) x=∑ i:Fin n,a i* x i:=by
 rw [ac4_,ahw_]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [abo_,aaz_,one_mul]
lemma ae7_ (n:ℕ) (f:Arr):
  aas_ n (fun i=>f i)=cr 0 n f:=by
 ext j
 rw [ac4_,Finsupp.finset_sum_apply,cr,Finsupp.filter_apply]
 simp only [Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
  Nat.zero_le,true_and]
 by_cases hj:j< n
 ·rw [if_pos hj,Finset.sum_eq_single (⟨j,hj⟩:Fin n)]
  ·simp
  ·intro b _ hb
   rw [if_neg]
   intro h
   exact hb (Fin.ext h)
  ·simp
 ·rw [if_neg hj]
  refine Finset.sum_eq_zero fun b _=>?_
  rw [if_neg]
  intro h
  exact hj (h ▸ b.2)
lemma am8_ {n:ℕ} (f x:Arr) (hx:∀ i∈x.support,i< n):
  pair (cr 0 n f) x=pair f x:=by
 rw [cr,aam_]
 congr 1
 rw [Finsupp.filter_eq_self_iff]
 intro i hi
 exact ⟨Nat.zero_le _,hx i (Finsupp.mem_support_iff.2 hi)⟩
lemma am9_ (P:Par) (n:ℕ):
  (0:Fin n→ℝ)∈interior (aas_ n ⁻¹' WW P):=by
 rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
 refine ⟨1/(n+1),by positivity,fun a ha=>?_⟩
 rw [mem_ball_zero_iff] at ha
 have h1:∀ i,|a i|≤1/(n+1):=fun i=>(norm_le_pi_norm a i).trans ha.le
 have h2:=am6_ P (Finset.univ:Finset (Fin n)) (fun i=>|a i|)
  (fun i=>if 0≤ a i then Finsupp.single (i:ℕ) (1:ℝ) else -Finsupp.single (i:ℕ) (1:ℝ))
  (by
   intro i _
   split_ifs
   ·exact (aaa_ P).coord i
   ·exact ww_neg ((aaa_ P).coord i)) (fun i _=>abs_nonneg _) (by
   refine (Finset.sum_le_sum fun i _=>h1 i).trans ?_
   rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,
    div_le_one (by positivity)]
   linarith)
 change aas_ n a∈WW P
 convert h2 using 1
 rw [ac4_]
 refine Finset.sum_congr rfl fun i _=>?_
 split_ifs with h
 ·rw [abs_of_nonneg h]
 ·rw [abs_of_neg (not_le.1 h),smul_neg,neg_smul,neg_neg]
theorem ahx_ (P:Par) {u:Arr} (hu:∀ x,InBall (WW P) x→|pair u x|≤1) {θ:ℝ}
  (h0:0≤θ) (h1:θ<1):θ• u∈WW P:=by
 obtain ⟨n,hn⟩:∃ n,∀ i∈u.support,i< n:=
  ⟨u.support.sup id+1,fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)⟩
 have hC:Convex ℝ (aas_ n ⁻¹' WW P):=(aen_ P).linear_preimage (aas_ n)
 have hz:=am9_ P n
 have huJ:aas_ n (fun i=>u i)=u:=by
  rw [ae7_,cr,Finsupp.filter_eq_self_iff]
  intro i hi
  exact ⟨Nat.zero_le _,hn i (Finsupp.mem_support_iff.2 hi)⟩
 have hcl:(fun i:Fin n=>u i)∈closure (aas_ n ⁻¹' WW P):=by
  by_contra hnot
  obtain ⟨f,s,hf,hs⟩:=geometric_hahn_banach_closed_point hC.closure isClosed_closure hnot
  have hs0:0< s:=by
   have:=hf 0 (subset_closure (interior_subset hz))
   rwa [map_zero] at this
  have hfe:∀ a:Fin n→ℝ,f a=∑ i,a i* f (Pi.single i 1):=by
   intro a
   conv_lhs=>rw [← Finset.univ_sum_single a,map_sum]
   refine Finset.sum_congr rfl fun i _=>?_
   have:(Pi.single i (a i):Fin n→ℝ)=a i• Pi.single i 1:=by
    rw [← Pi.single_smul,smul_eq_mul,mul_one]
   rw [this,map_smul,smul_eq_mul]
  set x:Arr:=aas_ n (fun i=>s⁻¹* f (Pi.single i 1)) with hx
  have hxs:∀ i∈x.support,i< n:=by
   intro i hi
   by_contra hin
   apply Finsupp.mem_support_iff.1 hi
   rw [hx,ac4_,Finsupp.finset_sum_apply]
   refine Finset.sum_eq_zero fun b _=>?_
   rw [Finsupp.smul_apply,Finsupp.single_apply,if_neg,smul_zero]
   intro h
   exact hin (h ▸ b.2)
  have hpx:∀ a:Fin n→ℝ,pair (aas_ n a) x=s⁻¹* f a:=by
   intro a
   rw [aab_,hx,am7_,hfe a,Finset.mul_sum]
   refine Finset.sum_congr rfl fun i _=>?_
   have:aas_ n a i=a i:=by
    rw [ac4_,Finsupp.finset_sum_apply,Finset.sum_eq_single i]
    ·simp
    ·intro b _ hb
     rw [Finsupp.smul_apply,Finsupp.single_apply,if_neg,smul_zero]
     intro h
     exact hb (Fin.ext h)
    ·simp
   rw [this]
   ring
  have hle:∀ g∈WW P,pair g x≤1:=by
   intro g hg
   rw [← am8_ g x hxs,← ae7_,hpx]
   have h2:=hf (fun i=>g i) (subset_closure (by
    change aas_ n _∈WW P
    rw [ae7_]
    exact ado_ hg 0 n))
   rw [inv_mul_le_iff₀ hs0,mul_one]
   exact h2.le
  have hball:InBall (WW P) x:=by
   intro g hg
   refine abs_le.2 ⟨?_,hle g hg⟩
   have h2:=hle (-g) (ww_neg hg)
   rw [aab_,acd_,aab_] at h2
   linarith
  have h3:=(le_abs_self _).trans (hu x hball)
  rw [← huJ,hpx,inv_mul_le_iff₀ hs0,mul_one] at h3
  linarith
 have h4:=hC.combo_interior_closure_mem_interior hz hcl (sub_pos.2 h1) h0 (by ring)
 have h5:=interior_subset h4
 rw [smul_zero,zero_add] at h5
 change aas_ n _∈WW P at h5
 rwa [map_smul,huJ] at h5
theorem ahy_ (P:Par):LegalSums (WW P) P.m P.L:=by
 intro p g hp hs hg j
 obtain ⟨r,hr,h⟩:=ag5_ P p g hp hs hg j
 refine ⟨r,hr,fun N hN=>?_⟩
 obtain ⟨n,ν,hn⟩:=h N hN
 exact ⟨n,some j,ν,hn⟩
lemma ae8_ (P:Par) (i:ℕ):2^20≤ P.m i:=by
 induction i with
 | zero=>exact P.m_zero
 | succ i ih=>exact (ih.trans (Nat.le_self_pow (by norm_num) _)).trans (P.m_succ i)
lemma ae9_ (z:ℕ →₀ ℚ) (i:ℕ):toR z i=(z i:ℝ):=by
 rw [toR,Finsupp.mapRange_apply]
lemma afa_ {ι:Type*} (s:Finset ι) (f:ι→ Arr) (I:Finset ℕ)
  (h:∀ j∈s,(f j).support⊆ I):(∑ j∈s,f j).support⊆ I:=by
 intro i hi
 by_contra hn
 apply Finsupp.mem_support_iff.1 hi
 rw [Finsupp.finset_sum_apply]
 refine Finset.sum_eq_zero fun j hj=>?_
 by_contra h'
 exact hn (h j hj (Finsupp.mem_support_iff.2 h'))
lemma ana_ (g:ℕ→ Arr) (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:StrictMono q) (K:ℕ):
  ∑ e∈Finset.range K,blockSum g q a e=∑ k∈Finset.Ico (q 0) (q K),a k• g k:=by
 induction K with
 | zero=>simp
 | succ K ih=>
   rw [Finset.sum_range_succ,ih,blockSum]
   exact Finset.sum_Ico_consecutive _ (hq.monotone (Nat.zero_le _)) (hq.monotone (Nat.le_succ _))
lemma anb_ (g:ℕ→ Arr) (N k0 k1:ℕ) (lo hi:ℕ→ℕ) (A:ℕ→ℕ→ℝ)
  (h:∀ d< N,k0≤ lo d∧hi d≤ k1):
  ∃ a:ℕ→ℝ,∑ k∈Finset.Ico k0 k1,a k• g k=
   ∑ d∈Finset.range N,∑ k∈Finset.Ico (lo d) (hi d),A d k• g k:=by
 refine ⟨fun k=>∑ d∈Finset.range N,if k∈Finset.Ico (lo d) (hi d) then A d k else 0,?_⟩
 simp only [Finset.sum_smul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun d hd=>?_
 have hd:=h d (Finset.mem_range.1 hd)
 simp only [ite_smul,zero_smul]
 rw [← Finset.sum_filter]
 refine Finset.sum_congr ?_ fun _ _=>rfl
 ext k
 simp only [Finset.mem_filter,Finset.mem_Ico]
 constructor
 ·exact fun h=>h.2
 ·exact fun h=>⟨⟨hd.1.trans h.1,h.2.trans_le hd.2⟩,h⟩
lemma anc_ (P:Par) (W:Arr) (E:ℕ) (hE:∀ i∈W.support,i< E):
  ∃ R:ℕ →₀ ℚ,(toR R).support⊆ W.support∧(∀ i,∃ z:ℤ,toR R i*4^ E=z)∧
   ∀ x,InBall (WW P) x→|pair (toR R - W) x|≤(1/2)^ E:=by
 have h4:(0:ℝ)<4^ E:=by positivity
 set R:ℕ →₀ ℚ:=W.mapRange (fun t=>((⌊t*4^ E⌋:ℤ):ℚ)/4^ E) (by simp) with hR
 have hv:∀ i,toR R i=(⌊W i*4^ E⌋:ℝ)/4^ E:=by
  intro i
  rw [ae9_,hR,Finsupp.mapRange_apply]
  push_cast
  rfl
 have hsup:(toR R).support⊆ W.support:=by
  intro i hi
  rw [Finsupp.mem_support_iff] at hi ⊢
  intro h
  apply hi
  rw [hv,h]
  simp
 refine ⟨R,hsup,fun i=>⟨⌊W i*4^ E⌋,?_⟩,fun x hx=>?_⟩
 ·rw [hv,div_mul_cancel₀ _ h4.ne']
 have hD:(toR R - W).support⊆ Finset.range E:=by
  intro i hi
  rw [Finset.mem_range]
  by_contra hn
  have h0:W i=0:=by
   by_contra h'
   exact hn (hE i (Finsupp.mem_support_iff.2 h'))
  apply Finsupp.mem_support_iff.1 hi
  rw [Finsupp.sub_apply,hv,h0]
  simp
 have hDi:∀ i,|(toR R - W) i|≤1/4^ E:=by
  intro i
  rw [Finsupp.sub_apply,hv]
  have e1:(⌊W i*4^ E⌋:ℝ)/4^ E - W i=(⌊W i*4^ E⌋ - W i*4^ E)/4^ E:=by
   field_simp
  have e2:=Int.floor_le (W i*4^ E)
  have e3:=Int.lt_floor_add_one (W i*4^ E)
  rw [e1,abs_div,abs_of_pos h4]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith,by linarith⟩) h4.le
 have hxi:∀ i,|x i|≤1:=by
  intro i
  have:=hx _ ((aaa_ P).coord i)
  rwa [aaz_,one_mul] at this
 rw [aar_ x hD]
 refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
 have h5:∑ i∈Finset.range E,|(toR R - W) i* x i|≤∑ i∈Finset.range E,1/(4:ℝ)^ E:=by
  refine Finset.sum_le_sum fun i _=>?_
  rw [abs_mul]
  exact (mul_le_mul (hDi i) (hxi i) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
 refine h5.trans ?_
 rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div,one_div_pow,
  div_le_div_iff₀ h4 (by positivity),one_mul]
 have e4:(4:ℝ)^ E=2^ E*2^ E:=by
  rw [← mul_pow]
  norm_num
 rw [e4]
 refine mul_le_mul_of_nonneg_right ?_ (by positivity)
 exact_mod_cast (Nat.lt_two_pow_self (n:=E)).le
lemma and_ (P:Par) (p:ℕ→ℕ) (g:ℕ→ Arr) (hp:StrictMono p)
  (hs:∀ k,(g k).support⊆ Finset.Ico (p k) (p (k+1)))
  (h2:∀ k x,InBall (WW P) x→|pair (g k) x|≤2)
  (h8:∀ k,∃ x:Arr,x.support⊆ Finset.Ico (p k) (p (k+1))∧InBall (WW P) x∧
   1/8≤ pair (g k) x) (r N:ℕ):
  ∃ (κ κ':ℕ) (A:ℕ→ℝ) (R:ℕ →₀ ℚ) (X:Arr),N≤κ∧κ<κ'∧
   (∀ i∈(toR R).support,p κ≤ i∧i< p κ')∧
   (∀ i∈X.support,p κ≤ i∧i< p κ')∧
   InBall (WW P) X∧toR R∈WW P∧(∀ i,∃ z:ℤ,toR R i*4^ p κ'=z)∧
   (∀ x,InBall (WW P) x→
    |pair (toR R - ∑ k∈Finset.Ico κ κ',A k• g k) x|≤(1/2)^κ')∧
   1/8≤ pair (toR R) X∧
   ∃ (q:ℕ→ℕ) (y:ℕ→ Arr),Monotone q∧
    (∀ e< P.L r,(∀ i∈(y e).support,q e≤ i∧i< q (e+1))∧
     ∀ f∈WW P,|pair f (y e)|≤2)∧
    X=(P.L r:ℝ)⁻¹•∑ e∈Finset.range (P.L r),y e:=by
 have hW:=aaa_ P
 have hL:2≤ P.L r:=by
  have h1:=ae8_ P r
  have h2:=P.m_le_L r
  omega
 have hg'W:∀ k,(1/4:ℝ)• g k∈WW P:=by
  intro k
  have h:=ahx_ P (u:=(1/2:ℝ)• g k) (fun x hx=>by
   have:=h2 k x hx
   rw [abo_,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
   linarith) (θ:=1/2) (by norm_num) (by norm_num)
  rw [smul_smul] at h
  have e:(1/2:ℝ)*(1/2)=1/4:=by norm_num
  rwa [e] at h
 have hg'1:∀ k,(1/32:ℝ)≤‖dvec hW ((1/4:ℝ)• g k)‖:=by
  intro k
  obtain ⟨x,-,hx,h⟩:=h8 k
  have h1:=aec_ hW ((1/4:ℝ)• g k) hx
  have h3:=le_abs_self (pair ((1/4:ℝ)• g k) x)
  rw [abo_] at h1 h3
  linarith
 have hg's:∀ k,((1/4:ℝ)• g k).support⊆ Finset.Ico (p k) (p (k+1)):=
  fun k=>Finsupp.support_smul.trans (hs k)
 obtain ⟨q,a,y,hq,hN,-,hlt,hys,hyb,h3⟩:=ajm_ hW
  (fun j=>lt_of_lt_of_le (by norm_num) (ae8_ P j)) P.hpar (ahy_ P) hp hg's hg'W
  (by norm_num:(0:ℝ)<1/32) hg'1 hL (max N 3)
 rw [ana_ _ _ _ hq] at hlt h3
 set K:=P.L r with hK
 set W:Arr:=∑ k∈Finset.Ico (q 0) (q K),a k•(1/4:ℝ)• g k with hWdef
 have hKpos:(0:ℝ)< K:=by exact_mod_cast (by omega:0< K)
 have hqK:q 0< q K:=hq (by omega)
 have hWsupp:W.support⊆ Finset.Ico (p (q 0)) (p (q K)):=by
  refine afa_ _ _ _ fun k hk=>?_
  rw [Finset.mem_Ico] at hk
  refine (Finsupp.support_smul.trans (hg's k)).trans ?_
  exact Finset.Ico_subset_Ico (hp.monotone hk.1) (hp.monotone hk.2)
 have hW1:∀ x,InBall (WW P) x→|pair W x|≤1:=fun x hx=>
  (aec_ hW W hx).trans hlt.le
 have hW'supp:((3/4:ℝ)• W).support⊆ Finset.Ico (p (q 0)) (p (q K)):=
  Finsupp.support_smul.trans hWsupp
 obtain ⟨R,hRs,hRz,hRe⟩:=anc_ P ((3/4:ℝ)• W) (p (q K))
  fun i hi=>(Finset.mem_Ico.1 (hW'supp hi)).2
 have hE:∀ x,InBall (WW P) x→|pair (toR R - (3/4:ℝ)• W) x|≤(1/2)^ q K:=fun x hx=>
  (hRe x hx).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp.le_apply)
 have hE8:((1:ℝ)/2)^ q K≤1/8:=by
  have h5:3≤ q K:=by
   have:=le_max_right N 3
   omega
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) h5).trans (by norm_num)
 have hRx:∀ x,InBall (WW P) x→|pair (toR R) x - 3/4* pair W x|≤1/8:=by
  intro x hx
  have:=(hE x hx).trans hE8
  rwa [am4_,abo_] at this
 have hXball:InBall (WW P) ((K:ℝ)⁻¹•∑ e∈Finset.range K,y e):=by
  intro f hf
  rw [aaf_,aai_,abs_mul,abs_of_pos (inv_pos.2 hKpos),inv_mul_le_iff₀ hKpos,mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun e _=>hyb e f hf).trans ?_
  simp
 refine ⟨q 0,q K,fun k=>3/4*(a k*(1/4)),R,(K:ℝ)⁻¹•∑ e∈Finset.range K,y e,
  (le_max_left _ _).trans hN,hqK,fun i hi=>Finset.mem_Ico.1 (hW'supp (hRs hi)),
  fun i hi=>Finset.mem_Ico.1 ?_,hXball,?_,hRz,?_,?_,?_⟩
 ·refine afa_ _ _ _ (fun e he=>?_) (Finsupp.support_smul hi)
  have he:=Finset.mem_range.1 he
  exact (hys e).trans (Finset.Ico_subset_Ico (hp.monotone (hq.monotone (Nat.zero_le _)))
   (hp.monotone (hq.monotone he)))
 ·have h:=ahx_ P (u:=(8/7:ℝ)• toR R) (fun x hx=>by
   have e1:=abs_le.1 (hRx x hx)
   have e2:=abs_le.1 (hW1 x hx)
   rw [abo_,abs_le]
   constructor <;> linarith [e1.1,e1.2,e2.1,e2.2]) (θ:=7/8) (by norm_num) (by norm_num)
  rw [smul_smul] at h
  have e:(7/8:ℝ)*(8/7)=1:=by norm_num
  rwa [e,one_smul] at h
 ·intro x hx
  have e:∑ k∈Finset.Ico (q 0) (q K),(3/4*(a k*(1/4)):ℝ)• g k=
    (3/4:ℝ)• W:=by
   rw [hWdef,Finset.smul_sum]
   refine Finset.sum_congr rfl fun k _=>?_
   rw [smul_smul,smul_smul,mul_assoc]
  rw [e]
  exact hE x hx
 ·have e1:=abs_le.1 (hRx _ hXball)
  linarith [e1.1,e1.2]
 ·exact ⟨fun e=>p (q e),y,hp.monotone.comp hq.monotone,fun e _=>
   ⟨fun i hi=>Finset.mem_Ico.1 (hys e hi),fun f hf=>(hyb e f hf).trans (by norm_num)⟩,rfl⟩
theorem ane_ (P:Par) (p:ℕ→ℕ) (g:ℕ→ Arr) (hp:StrictMono p)
  (hs:∀ k,(g k).support⊆ Finset.Ico (p k) (p (k+1)))
  (h2:∀ k x,InBall (WW P) x→|pair (g k) x|≤2)
  (h8:∀ k,∃ x:Arr,x.support⊆ Finset.Ico (p k) (p (k+1))∧InBall (WW P) x∧
   1/8≤ pair (g k) x) (s:Hist) (M:ℕ):
  ∃ (k0 k1:ℕ) (a:ℕ→ℝ) (ψ:ℕ →₀ ℚ),M≤ k0∧k0< k1∧
   (∀ i∈(toR ψ).support,p k0≤ i∧i< p k1)∧
   (∀ i,|toR ψ i|≤1∧∃ z:ℤ,toR ψ i*(4^ p k1* P.m (P.sF s))=z)∧
   (∃ n ν,Wn P n (some (P.sF s)) (toR ψ) ν)∧
   (∀ x,InBall (WW P) x→
    |pair (toR ψ - ∑ k∈Finset.Ico k0 k1,a k• g k) x|≤10*(1/2)^ k0)∧
   ∃ x,InBall (WW P) x∧1/1000≤ pair (toR ψ) x:=by
 choose κ κ' A R X hN hlt hRs hXs hXb hRW hRz hRe hRX havg using
  fun r N=>and_ P p g hp hs h2 h8 r N
 obtain ⟨n,hn0,hn1⟩:∃ n:ℕ→ℕ,n 0=M∧∀ r,n (r+1)=κ' r (n r):=
  ⟨fun r=>Nat.rec (motive:=fun _=>ℕ) M (fun r x=>κ' r x) r,rfl,fun r=>rfl⟩
 have hsep:∀ r,κ' r (n r)≤κ (r+1) (n (r+1)):=fun r=>by
  rw [← hn1 r]
  exact hN _ _
 have hkmono:StrictMono fun r=>κ r (n r):=
  strictMono_nat_of_lt_succ fun r=>(hlt r (n r)).trans_le (hsep r)
 have hk'mono:Monotone fun r=>κ' r (n r):=
  monotone_nat_of_le_succ fun r=>(hsep r).trans (hlt _ _).le
 obtain ⟨ρ,hρ,hRIS,⟨v,hv⟩,hleg⟩:=ahv_ P (fun r=>X r (n r))
  (fun r=>toR (R r (n r))) (fun r=>p (κ r (n r))) (fun r=>p (κ' r (n r)))
  (fun r=>hp (hlt _ _)) (fun r=>hp.monotone (hsep r)) (fun r=>hXs _ _) (fun r=>hRs _ _)
  (fun r=>hXb _ _) (fun r=>hRW _ _) (fun r=>havg _ _) (P.sF s)
 set i:=P.sF s with hi
 have hm:2^20≤ P.m i:=ae8_ P i
 have hmR:(1:ℝ)≤ P.m i:=by exact_mod_cast (le_trans (by norm_num) hm)
 have hLpos:0< P.L i:=lt_of_lt_of_le (by norm_num) (hm.trans (P.m_le_L i))
 have hLR:(0:ℝ)< P.L i:=by exact_mod_cast hLpos
 set ψ:ℕ →₀ ℚ:=(P.m i:ℚ)⁻¹•∑ d∈Finset.range (P.L i),(-1:ℚ)^ d• R (ρ d) (n (ρ d))
  with hψdef
 have hψ:toR ψ=(P.m i:ℝ)⁻¹•∑ d∈Finset.range (P.L i),
   (-1:ℝ)^ d• toR (R (ρ d) (n (ρ d))):=by
  ext j
  rw [ae9_,hψdef]
  simp only [Finsupp.smul_apply,Finsupp.finset_sum_apply,ae9_,smul_eq_mul]
  push_cast
  rfl
 have hWψ:∃ n ν,Wn P n (some i) (toR ψ) ν:=by
  rw [hψ]
  exact hleg _ le_rfl
 have hψW:toR ψ∈WW P:=by
  obtain ⟨n,ν,h⟩:=hWψ
  exact ⟨n,_,ν,h⟩
 have hlo:∀ d,κ (ρ 0) (n (ρ 0))≤κ (ρ d) (n (ρ d)):=fun d=>
  hkmono.monotone (hρ.monotone (Nat.zero_le d))
 have hhi:∀ d< P.L i,κ' (ρ d) (n (ρ d))≤κ' (ρ (P.L i - 1)) (n (ρ (P.L i - 1))):=
  fun d hd=>hk'mono (hρ.monotone (by omega))
 obtain ⟨a,ha⟩:=anb_ g (P.L i) (κ (ρ 0) (n (ρ 0))) (κ' (ρ (P.L i - 1)) (n (ρ (P.L i - 1))))
  (fun d=>κ (ρ d) (n (ρ d))) (fun d=>κ' (ρ d) (n (ρ d)))
  (fun d k=>(P.m i:ℝ)⁻¹*((-1)^ d* A (ρ d) (n (ρ d)) k)) fun d hd=>⟨hlo d,hhi d hd⟩
 refine ⟨κ (ρ 0) (n (ρ 0)),κ' (ρ (P.L i - 1)) (n (ρ (P.L i - 1))),a,ψ,?_,?_,?_,?_,hWψ,?_,?_⟩
 ·have e1:M≤κ 0 (n 0):=by
   have:=hN 0 (n 0)
   rwa [hn0] at this ⊢
  exact e1.trans (hkmono.monotone (Nat.zero_le _))
 ·exact (hlo (P.L i - 1)).trans_lt (hlt _ _)
 ·intro j hj
  have h5:(toR ψ).support⊆ Finset.Ico (p (κ (ρ 0) (n (ρ 0))))
    (p (κ' (ρ (P.L i - 1)) (n (ρ (P.L i - 1))))):=by
   rw [hψ]
   refine Finsupp.support_smul.trans (afa_ _ _ _ fun d hd=>?_)
   refine Finsupp.support_smul.trans fun l hl=>?_
   have h6:=hRs _ _ l hl
   exact Finset.mem_Ico.2 ⟨(hp.monotone (hlo d)).trans h6.1,
    h6.2.trans_le (hp.monotone (hhi d (Finset.mem_range.1 hd)))⟩
  exact Finset.mem_Ico.1 (h5 hj)
 ·intro j
  refine ⟨(aaa_ P).bound _ hψW j,?_⟩
  choose z hz using fun d=>hRz (ρ d) (n (ρ d)) j
  refine ⟨∑ d∈Finset.range (P.L i),(-1)^ d*(z d *
   4^(p (κ' (ρ (P.L i - 1)) (n (ρ (P.L i - 1)))) - p (κ' (ρ d) (n (ρ d))))),?_⟩
  rw [hψ]
  simp only [Finsupp.smul_apply,Finsupp.finset_sum_apply,smul_eq_mul]
  push_cast
  have hm0:(P.m i:ℝ)≠0:=by positivity
  rw [mul_comm ((4:ℝ)^_) (P.m i:ℝ),← mul_assoc,mul_comm (P.m i:ℝ)⁻¹,
   inv_mul_cancel_right₀ hm0,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd=>?_
  rw [← hz d,mul_assoc,mul_assoc,← pow_add,
   Nat.add_sub_cancel' (hp.monotone (hhi d (Finset.mem_range.1 hd)))]
 ·intro x hx
  have e1:toR ψ - ∑ k∈Finset.Ico (κ (ρ 0) (n (ρ 0))) (κ' (ρ (P.L i - 1)) (n (ρ (P.L i - 1)))),
    a k• g k=(P.m i:ℝ)⁻¹•∑ d∈Finset.range (P.L i),(-1:ℝ)^ d•
     (toR (R (ρ d) (n (ρ d))) - ∑ k∈Finset.Ico (κ (ρ d) (n (ρ d))) (κ' (ρ d) (n (ρ d))),
      A (ρ d) (n (ρ d)) k• g k):=by
   rw [ha,hψ]
   simp only [smul_sub,Finset.sum_sub_distrib,Finset.smul_sum,smul_smul]
  rw [e1,abo_,ahw_,abs_mul,abs_of_pos (by positivity)]
  have hd:∀ d,κ (ρ 0) (n (ρ 0))+ d≤κ (ρ d) (n (ρ d)):=by
   intro d
   induction d with
   | zero=>exact le_rfl
   | succ d ih=>
     have:=hkmono (hρ (Nat.lt_add_one d))
     dsimp only at this
     omega
  have e2:|∑ d∈Finset.range (P.L i),pair ((-1:ℝ)^ d•
     (toR (R (ρ d) (n (ρ d))) - ∑ k∈Finset.Ico (κ (ρ d) (n (ρ d))) (κ' (ρ d) (n (ρ d))),
      A (ρ d) (n (ρ d)) k• g k)) x|≤2*(1/2)^κ (ρ 0) (n (ρ 0)):=by
   refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
   have e3:∀ d∈Finset.range (P.L i),|pair ((-1:ℝ)^ d•
     (toR (R (ρ d) (n (ρ d))) - ∑ k∈Finset.Ico (κ (ρ d) (n (ρ d))) (κ' (ρ d) (n (ρ d))),
      A (ρ d) (n (ρ d)) k• g k)) x|≤(1/2)^κ (ρ 0) (n (ρ 0))*(1/2)^ d:=by
    intro d _
    rw [abo_,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,← pow_add]
    refine (hRe _ _ x hx).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
    exact (hd d).trans (hlt _ _).le
   refine (Finset.sum_le_sum e3).trans ?_
   rw [← Finset.mul_sum,mul_comm]
   exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
  have e4:(P.m i:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ hmR
  have e5:(0:ℝ)< (1/2)^κ (ρ 0) (n (ρ 0)):=by positivity
  refine (mul_le_mul e4 e2 (abs_nonneg _) zero_le_one).trans ?_
  linarith
 ·refine ⟨(1/90:ℝ)•(((P.m i:ℝ)/ P.L i)•
   ∑ l∈Finset.range (P.L i),(-1:ℝ)^ l• X (ρ l) (n (ρ l))),?_,?_⟩
  ·intro f hf
   have:=am1_ hRIS hv hf
   rw [aaf_,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<1/90)]
   linarith
  ·have hbl:StrictMono fun d=>p (κ (ρ d) (n (ρ d))):=hp.comp (hkmono.comp hρ)
   have hnext:∀ d,p (κ' (ρ d) (n (ρ d)))≤ p (κ (ρ (d+1)) (n (ρ (d+1)))):=fun d=>
    hp.monotone ((hsep _).trans (hkmono.monotone (hρ (Nat.lt_succ_self d))))
   have hsum:=aee_ (Finset.range (P.L i)) (fun d=>toR (R (ρ d) (n (ρ d))))
    (fun d=>X (ρ d) (n (ρ d))) fun d d' hdd=>adf_ hbl hdd
     (fun l hl=>Finset.mem_Ico.2 ⟨(hRs _ _ l hl).1,(hRs _ _ l hl).2.trans_le (hnext d)⟩)
     (fun l hl=>Finset.mem_Ico.2 ⟨(hXs _ _ l hl).1,(hXs _ _ l hl).2.trans_le (hnext d')⟩)
   rw [aaf_,aaf_,hψ,abo_,hsum]
   have h7:(P.L i:ℝ)*(1/8)≤∑ d∈Finset.range (P.L i),
     pair (toR (R (ρ d) (n (ρ d)))) (X (ρ d) (n (ρ d))):=by
    have:=Finset.sum_le_sum fun d (_:d∈Finset.range (P.L i))=>hRX (ρ d) (n (ρ d))
    rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at this
   set T:=∑ d∈Finset.range (P.L i),pair (toR (R (ρ d) (n (ρ d)))) (X (ρ d) (n (ρ d)))
   have hm0:(P.m i:ℝ)≠0:=by positivity
   have e6:1/90*((P.m i:ℝ)/ P.L i*((P.m i:ℝ)⁻¹* T))=1/90*(T/ P.L i):=by
    field_simp
   have e7:1/8≤ T/ P.L i:=by
    rw [le_div_iff₀ hLR]
    linarith
   rw [e6]
   linarith
end InteriorMod
section VecBlockMod
lemma ac5_ (P:Par) (i:ℕ):0< P.m i:=by
 obtain ⟨e,he⟩:=P.m_pow i
 rw [he]
 positivity
lemma anf_ (P:Par) (i:ℕ):2≤ P.m i:=by
 induction i with
 | zero=>exact le_trans (by norm_num) P.m_zero
 | succ i ih=>exact ih.trans ((Nat.le_self_pow (by norm_num) _).trans (P.m_succ i))
lemma ahz_ (P:Par) (t:Hist):0< epsV P t:=by
 have h:(0:ℝ)< P.m (P.sV t):=by exact_mod_cast ac5_ P _
 unfold epsV
 positivity
lemma ang_ (P:Par) (t:Hist):epsV P t≤1:=by
 have h:(1:ℝ)≤ P.m (P.sV t):=by exact_mod_cast ac5_ P _
 unfold epsV
 rw [div_le_one (by linarith)]
 exact h
lemma anh_ {ν:Mass} (h:MassOK ν) (S:Set Hist):ν S≤2:=by
 have h1:=h.flat ({([]:Hist)}:Finset Hist) (fun _=>S) (by
  intro r hr r' hr' hne
  exact absurd ((Finset.mem_singleton.1 hr).trans (Finset.mem_singleton.1 hr').symm) hne)
 simpa [phiLog] using h1
lemma ani_ (f x:Arr):pair (-f) x = -pair f x:=by
 rw [aab_,acd_,aab_]
lemma anj_ (f x:Arr) {s e:ℕ} (hx:∀ i∈x.support,s≤ i∧i< e):
  pair (cr s e f) x=pair f x:=by
 have h:x.filter (fun i=>s≤ i∧i< e)=x:=
  (Finsupp.filter_eq_self_iff _ _).2 fun i hi=>hx i (Finsupp.mem_support_iff.2 hi)
 unfold cr
 rw [aam_,h]
lemma ank_ (f:Arr) (s e:ℕ):∀ i∈(cr s e f).support,s≤ i∧i< e:=by
 intro i hi
 unfold cr at hi
 rw [Finsupp.support_filter,Finset.mem_filter] at hi
 exact hi.2
lemma ah0_ (P:Par) {u:Arr} {s e:ℕ} (hu:∀ i∈u.support,s≤ i∧i< e) {c:ℝ}
  (h0:0≤ c) (hc:c<‖vec (aaa_ P) u‖):
  ∃ g∈WW P,(∀ i∈g.support,s≤ i∧i< e)∧c≤ pair g u:=by
 by_contra hcon
 have key:∀ f∈WW P,pair f u≤ c:=by
  intro f hf
  by_contra h
  exact hcon ⟨cr s e f,ado_ hf s e,ank_ f s e,by
   rw [anj_ f u hu]
   exact (not_le.1 h).le⟩
 have h1:‖vec (aaa_ P) u‖≤ c:=by
  refine (abi_ _ u h0).2 fun f hf=>abs_le.2 ⟨?_,key f hf⟩
  have:=key (-f) (ww_neg hf)
  rw [ani_] at this
  linarith
 linarith
lemma anl_ (z:Arr) {δ:ℝ} (hδ:0<δ):
  ∃ z':ℕ →₀ ℚ,(toR z').support⊆ z.support∧
   ∀ f:Arr,(∀ i,|f i|≤1)→|pair f (toR z' - z)|≤δ:=by
 have hc:0<δ/(z.support.card+1):=by positivity
 choose q hq using fun i=>exists_rat_near (z i) hc
 let z':ℕ →₀ ℚ:=Finsupp.onFinset z.support (fun i=>if i∈z.support then q i else 0)
  (by
   intro i hi
   by_contra h
   exact hi (if_neg h))
 have hz':∀ i,toR z' i=if i∈z.support then (q i:ℝ) else 0:=by
  intro i
  by_cases h:i∈z.support
  ·simp only [toR,Finsupp.mapRange_apply,z',Finsupp.onFinset_apply,if_pos h]
  ·simp only [toR,Finsupp.mapRange_apply,z',Finsupp.onFinset_apply,if_neg h,Rat.cast_zero]
 have hsub:(toR z').support⊆ z.support:=by
  intro i hi
  by_contra h
  rw [Finsupp.mem_support_iff,hz',if_neg h] at hi
  exact hi rfl
 refine ⟨z',hsub,fun f hf=>?_⟩
 have hs:(toR z' - z).support⊆ z.support:=by
  intro i hi
  by_contra h
  rw [Finsupp.mem_support_iff,Finsupp.sub_apply,hz',if_neg h,
   Finsupp.notMem_support_iff.1 h,sub_zero] at hi
  exact hi rfl
 rw [aab_,aar_ f hs]
 calc |∑ i∈z.support,(toR z' - z) i* f i|
   ≤ ∑ i∈z.support,|(toR z' - z) i* f i|:=Finset.abs_sum_le_sum_abs _ _
  _≤∑ i∈z.support,δ/(z.support.card+1):=by
       refine Finset.sum_le_sum fun i hi=>?_
       rw [abs_mul,Finsupp.sub_apply,hz',if_pos hi]
       have h1:=hq i
       rw [abs_sub_comm] at h1
       calc |(q i:ℝ) - z i| *|f i|≤|(q i:ℝ) - z i| *1:=
             mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
        _≤_:=by rw [mul_one]; exact h1.le
  _=z.support.card*(δ/(z.support.card+1)):=by rw [Finset.sum_const,nsmul_eq_mul]
  _≤δ:=by
       rw [mul_div_assoc',div_le_iff₀ (by positivity)]
       nlinarith
lemma anm_ {q:ℕ→ℕ} (hq:Monotone q) (F:ℕ→ Arr) (n:ℕ):
  ∑ e∈Finset.range n,∑ i∈Finset.Ico (q e) (q (e+1)),F i=
   ∑ i∈Finset.Ico (q 0) (q n),F i:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [Finset.sum_range_succ,ih,
    Finset.sum_Ico_consecutive F (hq (Nat.zero_le n)) (hq (Nat.le_succ n))]
lemma ah1_ {p:ℕ→ℕ} {x:ℕ→ Arr} (hp:StrictMono p)
  (hs:∀ k,(x k).support⊆ Finset.Ico (p k) (p (k+1))) (b:ℕ→ℝ) (K0 K1:ℕ):
  ∀ i∈(∑ k∈Finset.Ico K0 K1,b k• x k).support,p K0≤ i∧i< p K1:=by
 intro i hi
 obtain ⟨k,hk,hki⟩:=Finset.mem_biUnion.1 (Finsupp.support_finsetSum hi)
 have h1:=Finset.mem_Ico.1 (hs k (Finsupp.support_smul hki))
 have h2:=Finset.mem_Ico.1 hk
 exact ⟨(hp.monotone h2.1).trans h1.1,h1.2.trans_le (hp.monotone h2.2)⟩
lemma ann_ (P:Par) {p:ℕ→ℕ} {x:ℕ→ Arr} (hp:StrictMono p)
  (hs:∀ k,(x k).support⊆ Finset.Ico (p k) (p (k+1)))
  (h4:∀ k,∃ f∈WW P,1/4≤|pair f (x k)|) (r N:ℕ):
  ∃ (K0 K1:ℕ) (b:ℕ→ℝ) (G:Arr),N≤ K0∧K0< K1∧G∈WW P∧
   (∀ i∈(∑ k∈Finset.Ico K0 K1,b k• x k).support,p K0≤ i∧i< p K1)∧
   (∀ i∈G.support,p K0≤ i∧i< p K1)∧
   InBall (WW P) (∑ k∈Finset.Ico K0 K1,b k• x k)∧
   1/3≤ pair G (∑ k∈Finset.Ico K0 K1,b k• x k)∧
   ∃ (q:ℕ→ℕ) (y:ℕ→ Arr),Monotone q∧
    (∀ e< P.L r,(∀ i∈(y e).support,q e≤ i∧i< q (e+1))∧
     ∀ f∈WW P,|pair f (y e)|≤2)∧
    ∑ k∈Finset.Ico K0 K1,b k• x k=
     (P.L r:ℝ)⁻¹•∑ e∈Finset.range (P.L r),y e:=by
 have hL:2≤ P.L r:=(anf_ P r).trans (P.m_le_L r)
 have hL0:(0:ℝ)< P.L r:=by exact_mod_cast (by omega:0< P.L r)
 have hn:∀ k,0<‖vec (aaa_ P) (x k)‖:=by
  intro k
  obtain ⟨f,hf,h⟩:=h4 k
  have:=abw_ (aaa_ P) (x k) hf
  linarith
 let c:ℕ→ℝ:=fun k=>‖vec (aaa_ P) (x k)‖⁻¹
 let x':ℕ→ Arr:=fun k=>c k• x k
 have hx':∀ k,(x' k).support⊆ Finset.Ico (p k) (p (k+1)):=
  fun k=>Finsupp.support_smul.trans (hs k)
 have hnx:∀ k,‖vec (aaa_ P) (x' k)‖=1:=by
  intro k
  simp only [x',c,map_smul,norm_smul,norm_inv,norm_norm]
  exact inv_mul_cancel₀ (hn k).ne'
 have hg:∀ k,∃ g∈WW P,(∀ i∈g.support,p k≤ i∧i< p (k+1))∧
   1/2≤ pair g (x' k):=fun k=>
  ah0_ P (fun i hi=>Finset.mem_Ico.1 (hx' k hi)) (by norm_num)
   (by rw [hnx k]; norm_num)
 choose g hgW hgs hgx using hg
 obtain ⟨q,a,hq,hN,hb1,hb2⟩:=aji_ (aaa_ P) (ac5_ P)
  P.hpar (ahy_ P) hp hx' (fun r i hi=>Finset.mem_Ico.2 (hgs r i hi)) hgW
  (fun k=>(hnx k).le) hgx hL N
 have hsum:∑ k∈Finset.Ico (q 0) (q (P.L r)),((P.L r:ℝ)⁻¹*(a k* c k))• x k=
   (P.L r:ℝ)⁻¹•∑ e∈Finset.range (P.L r),blockSum x' q a e:=by
  have h1:∑ e∈Finset.range (P.L r),blockSum x' q a e=
    ∑ k∈Finset.Ico (q 0) (q (P.L r)),a k• x' k:=
   anm_ hq.monotone (fun k=>a k• x' k) _
  rw [h1,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _=>?_
  simp only [x',smul_smul]
 have hnX:‖vec (aaa_ P)
   (∑ k∈Finset.Ico (q 0) (q (P.L r)),((P.L r:ℝ)⁻¹*(a k* c k))• x k)‖=
   (P.L r:ℝ)⁻¹ *
    ‖vec (aaa_ P) (∑ e∈Finset.range (P.L r),blockSum x' q a e)‖:=by
  rw [hsum,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hL0.le)]
 have hub:‖vec (aaa_ P) (∑ e∈Finset.range (P.L r),blockSum x' q a e)‖≤ P.L r:=by
  rw [map_sum]
  calc _≤∑ e∈Finset.range (P.L r),‖vec (aaa_ P) (blockSum x' q a e)‖:=
        norm_sum_le _ _
   _≤∑ e∈Finset.range (P.L r),(1:ℝ):=
        Finset.sum_le_sum fun e he=>hb1 e (Finset.mem_range.1 he)
   _=P.L r:=by simp
 have hX1:‖vec (aaa_ P)
   (∑ k∈Finset.Ico (q 0) (q (P.L r)),((P.L r:ℝ)⁻¹*(a k* c k))• x k)‖≤1:=by
  rw [hnX,inv_mul_le_iff₀ hL0]
  linarith
 have hX2:1/3<‖vec (aaa_ P)
   (∑ k∈Finset.Ico (q 0) (q (P.L r)),((P.L r:ℝ)⁻¹*(a k* c k))• x k)‖:=by
  rw [hnX]
  have h1:=mul_le_mul_of_nonneg_left hb2 (inv_nonneg.2 hL0.le)
  have h3:(P.L r:ℝ)⁻¹*((P.L r:ℝ)/2)=1/2:=by field_simp
  linarith
 have hsupp:=ah1_ hp hs (fun k=>(P.L r:ℝ)⁻¹*(a k* c k)) (q 0) (q (P.L r))
 obtain ⟨G,hGW,hGs,hGX⟩:=ah0_ P hsupp (by norm_num) hX2
 refine ⟨q 0,q (P.L r),fun k=>(P.L r:ℝ)⁻¹*(a k* c k),G,hN,hq (by omega),hGW,hsupp,
  hGs,fun f hf=>(abw_ _ _ hf).trans hX1,hGX,fun e=>p (q e),
  fun e=>blockSum x' q a e,fun e e' h=>hp.monotone (hq.monotone h),fun e he=>⟨?_,?_⟩,
  hsum⟩
 ·exact fun i hi=>Finset.mem_Ico.1 (af2_ hp hx' q a e hi)
 ·intro f hf
  have h1:=abw_ (aaa_ P) (blockSum x' q a e) hf
  have h2:=hb1 e he
  linarith
theorem ano_ (P:Par) (p:ℕ→ℕ) (x:ℕ→ Arr) (hp:StrictMono p)
  (hs:∀ k,(x k).support⊆ Finset.Ico (p k) (p (k+1)))
  (h2:∀ k,∀ f∈WW P,|pair f (x k)|≤2)
  (h4:∀ k,∃ f∈WW P,1/4≤|pair f (x k)|) (t:Hist) (M:ℕ):
  ∃ (k0 k1:ℕ) (a:ℕ→ℝ),M≤ k0∧k0< k1∧
   (∀ n w f ν,Wn P n w f ν→
    |pair f (∑ k∈Finset.Ico k0 k1,a k• x k)|≤90*(ν {t}+ epsV P t))∧
   ∃ f∈WW P,1/4≤|pair f (∑ k∈Finset.Ico k0 k1,a k• x k)|:=by
 choose K0 K1 b G h1 h2' hGW hXs hGs hball hGX havg using ann_ P hp hs h4
 let Nq:ℕ→ℕ:=fun r=>Nat.rec M (fun r N=>K1 r N) r
 let A:ℕ→ℕ:=fun r=>K0 r (Nq r)
 let B:ℕ→ℕ:=fun r=>K1 r (Nq r)
 let X:ℕ→ Arr:=fun r=>∑ k∈Finset.Ico (A r) (B r),b r (Nq r) k• x k
 have hAB:∀ r,A r< B r:=fun r=>h2' r (Nq r)
 have hBA:∀ r,B r≤ A (r+1):=fun r=>h1 (r+1) (Nq (r+1))
 have hA:StrictMono A:=strictMono_nat_of_lt_succ fun r=>(hAB r).trans_le (hBA r)
 have hMA:∀ r,M≤ A r:=fun r=>(h1 0 M).trans (hA.monotone (Nat.zero_le r))
 obtain ⟨ρ,hρ,hR,⟨v,hE⟩,hleg⟩:=ahv_ P X (fun r=>G r (Nq r))
  (fun r=>p (A r)) (fun r=>p (B r)) (fun r=>hp (hAB r)) (fun r=>hp.monotone (hBA r))
  (fun r=>hXs r (Nq r)) (fun r=>hGs r (Nq r)) (fun r=>hball r (Nq r))
  (fun r=>hGW r (Nq r)) (fun r=>havg r (Nq r)) (P.sV t)
 have hLpos:0< P.L (P.sV t):=
  (ac5_ P (P.sV t)).trans_le (P.m_le_L (P.sV t))
 have hL0:(0:ℝ)< P.L (P.sV t):=by exact_mod_cast hLpos
 have hm0:(0:ℝ)< P.m (P.sV t):=by exact_mod_cast ac5_ P (P.sV t)
 have hBρ:∀ l l',l< l'→ B (ρ l)≤ A (ρ l'):=fun l l' hl=>
  (hBA _).trans (hA.monotone (Nat.succ_le_of_lt (hρ hl)))
 let a:ℕ→ℝ:=fun k=>∑ l∈Finset.range (P.L (P.sV t)),
  if k∈Finset.Ico (A (ρ l)) (B (ρ l)) then
   ((P.m (P.sV t):ℝ)/ P.L (P.sV t)*(-1)^ l)* b (ρ l) (Nq (ρ l)) k else 0
 have hz:∑ k∈Finset.Ico (A (ρ 0)) (A (ρ (P.L (P.sV t)))),a k• x k=
   ((P.m (P.sV t):ℝ)/ P.L (P.sV t))•
     ∑ l∈Finset.range (P.L (P.sV t)),(-1:ℝ)^ l• X (ρ l):=by
  simp only [a,Finset.sum_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl=>?_
  have hsub:Finset.Ico (A (ρ l)) (B (ρ l)) ⊆
    Finset.Ico (A (ρ 0)) (A (ρ (P.L (P.sV t)))):=
   Finset.Ico_subset_Ico (hA.monotone (hρ.monotone (Nat.zero_le l)))
    (hBρ l _ (Finset.mem_range.1 hl))
  rw [← Finset.sum_subset hsub (fun k _ hk=>by rw [if_neg hk,zero_smul])]
  simp only [X,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun k hk=>?_
  rw [if_pos hk]
  congr 1
  ring
 refine ⟨A (ρ 0),A (ρ (P.L (P.sV t))),a,hMA _,hA (hρ hLpos),?_,?_⟩
 ·intro n w f ν hf
  rw [hz]
  exact am0_ hR hE hf
 ·obtain ⟨n,ν,hf⟩:=hleg _ le_rfl
  have hcross:∀ d e,d≠ e→ pair (G (ρ d) (Nq (ρ d))) (X (ρ e))=0:=by
   intro d e hde
   have hpp:StrictMono fun l=>p (A (ρ l)):=hp.comp (hA.comp hρ)
   have hin:∀ l,p (B (ρ l))≤ p (A (ρ (l+1))):=fun l=>
    hp.monotone (hBρ l _ (Nat.lt_succ_self l))
   refine adf_ hpp hde ?_ ?_
   ·intro j hj
    have h:=hGs _ _ j hj
    exact Finset.mem_Ico.2 ⟨h.1,h.2.trans_le (hin d)⟩
   ·intro j hj
    have h:=hXs _ _ j hj
    exact Finset.mem_Ico.2 ⟨h.1,h.2.trans_le (hin e)⟩
  have hpair:=aee_ (Finset.range (P.L (P.sV t)))
   (fun d=>G (ρ d) (Nq (ρ d))) (fun d=>X (ρ d)) hcross
  have hs3:(P.L (P.sV t):ℝ)*(1/3)≤
    ∑ d∈Finset.range (P.L (P.sV t)),pair (G (ρ d) (Nq (ρ d))) (X (ρ d)):=by
   calc (P.L (P.sV t):ℝ)*(1/3)=∑ d∈Finset.range (P.L (P.sV t)),(1/3:ℝ):=by
         rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _≤_:=Finset.sum_le_sum fun d _=>hGX _ _
  refine ⟨_,⟨n,_,ν,hf⟩,?_⟩
  have hval:∀ F Z:Arr,pair ((P.m (P.sV t):ℝ)⁻¹• F)
    (((P.m (P.sV t):ℝ)/ P.L (P.sV t))• Z)=pair F Z/ P.L (P.sV t):=by
   intro F Z
   rw [aaf_,aab_,aaf_,aab_]
   field_simp
  rw [hz,hval]
  refine le_trans ?_ (le_abs_self _)
  rw [le_div_iff₀ hL0,hpair]
  linarith
lemma anp_ (t:Hist) (e:Entry):
  endAt (t ++ [e]) (t ++ [e]).length=e.1:=by
 have h:(t ++ [e]).length=t.length+1:=by simp
 rw [h]
 change ((t ++ [e]).getD t.length (0,0)).1=e.1
 rw [List.getD_append_right _ _ _ _ le_rfl]
 simp
lemma anq_ (t:Hist) (e:Entry):
  seg (t ++ [e]) 0 (t.length+1)=seg t 0 t.length+ toR e.2:=by
 unfold seg
 rw [Finset.sum_Ico_succ_top (Nat.zero_le _)]
 congr 1
 ·refine Finset.sum_congr rfl fun k hk=>?_
  unfold vecAt
  rw [List.getD_append _ _ _ _ (Finset.mem_Ico.1 hk).2]
 ·unfold vecAt
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp
lemma anr_ (P:Par) {p:ℕ→ℕ} {x:ℕ→ Arr} (hp:StrictMono p)
  (hs:∀ k,(x k).support⊆ Finset.Ico (p k) (p (k+1)))
  (h2:∀ k,∀ f∈WW P,|pair f (x k)|≤2)
  (h4:∀ k,∃ f∈WW P,1/4≤|pair f (x k)|) (n:ℕ) {t:Hist} (ht:t∈VTree P)
  {K:ℕ} (hK:endAt t t.length≤ p K):
  ∃ (K1:ℕ) (a:ℕ→ℝ) (z:ℕ →₀ ℚ),K< K1∧t ++ [(p K1,z)]∈VTree P∧
   (∀ f∈WW P,|pair f (toR z - ∑ k∈Finset.Ico K K1,a k• x k)|≤(1/2)^ n)∧
   ∃ f∈WW P,1/4≤|pair f (∑ k∈Finset.Ico K K1,a k• x k)|:=by
 obtain ⟨k0,k1,a,hk0,hk1,hcert,hnorm⟩:=ano_ P p x hp hs h2 h4 t K
 let a':ℕ→ℝ:=fun k=>if k0≤ k then a k else 0
 have hsum:∑ k∈Finset.Ico K k1,a' k• x k=∑ k∈Finset.Ico k0 k1,a k• x k:=by
  rw [← Finset.sum_Ico_consecutive _ hk0 hk1.le,Finset.sum_eq_zero,zero_add]
  ·refine Finset.sum_congr rfl fun k hk=>?_
   simp only [a',if_pos (Finset.mem_Ico.1 hk).1]
  ·intro k hk
   simp only [a',if_neg (not_le.2 (Finset.mem_Ico.1 hk).2),zero_smul]
 obtain ⟨z,hz1,hz2⟩:=anl_ (∑ k∈Finset.Ico k0 k1,a k• x k)
  (lt_min (ahz_ P t) (pow_pos (by norm_num:(0:ℝ)<1/2) n))
 have hsupp:=ah1_ hp hs a k0 k1
 have hpk:p K≤ p k0:=hp.monotone hk0
 refine ⟨k1,a',z,hk0.trans_lt hk1,?_,?_,?_⟩
 ·refine akd_ ht (hK.trans_lt (hp (hk0.trans_lt hk1))) (fun i hi=>?_)
   (fun m w f ν hf=>?_)
  ·have h:=hsupp i (hz1 hi)
   exact ⟨hK.trans (hpk.trans h.1),h.2⟩
  ·have h1:=hcert m w f ν hf
   have h3:=(hz2 f ((aaa_ P).bound f ⟨m,w,ν,hf⟩)).trans (min_le_left _ _)
   have h5:=(aah_ hf).nonneg {t}
   have h7:=ahz_ P t
   rw [acc_] at h3
   have h8:=abs_le.1 h1
   have h9:=abs_le.1 h3
   exact abs_le.2 ⟨by linarith [h8.1,h9.1],by linarith [h8.2,h9.2]⟩
 ·rw [hsum]
  exact fun f hf=>(hz2 f ((aaa_ P).bound f hf)).trans (min_le_right _ _)
 ·rw [hsum]
  exact hnorm
abbrev afb_ (P:Par) (p:ℕ→ℕ):Type:=
 {s:Hist × ℕ // s.1∈VTree P∧endAt s.1 s.1.length≤ p s.2}
theorem ans_ (P:Par):ArrayBlockCondition (WW P):=by
 intro p x hp hs h2 h4
 have hstep:=fun (n:ℕ) (s:afb_ P p)=>
  anr_ P hp hs h2 h4 n s.2.1 s.2.2
 choose K1 a z hlt hmem herr hnorm using hstep
 let S:ℕ→ afb_ P p:=fun n=>Nat.rec
  (⟨([],0),ake_,Nat.zero_le _⟩:afb_ P p)
  (fun n s=>⟨(s.1.1 ++ [(p (K1 n s),z n s)],K1 n s),hmem n s,
   (anp_ s.1.1 (p (K1 n s),z n s)).le⟩) n
 let q:ℕ→ℕ:=fun n=>(S n).1.2
 have hq:StrictMono q:=strictMono_nat_of_lt_succ fun n=>hlt n (S n)
 obtain ⟨a',ha'⟩:=ac8_ q hq (fun n=>a n (S n))
 have hblock:∀ n,blockSum x q a' n=
   ∑ k∈Finset.Ico (S n).1.2 (K1 n (S n)),a n (S n) k• x k:=fun n=>
  Finset.sum_congr rfl fun k hk=>by rw [ha' n k hk]
 have hT:∀ N,(S N).1.1.length=N∧
   seg (S N).1.1 0 N=∑ n∈Finset.range N,toR (z n (S n)):=by
  intro N
  induction N with
  | zero=>exact ⟨rfl,by simp [seg]⟩
  | succ N ih=>
    have e:(S (N+1)).1.1=(S N).1.1 ++ [(p (K1 N (S N)),z N (S N))]:=rfl
    have h:=anq_ (S N).1.1 (p (K1 N (S N)),z N (S N))
    rw [ih.1] at h
    refine ⟨by rw [e,List.length_append,ih.1]; rfl,?_⟩
    rw [e,Finset.sum_range_succ,← ih.2]
    exact h
 refine ⟨q,a',hq,⟨1/4,by norm_num,fun n=>?_⟩,4502,fun N f hf=>?_⟩
 ·rw [hblock]
  exact hnorm n (S n)
 have hsplit:∑ k∈Finset.range N,blockSum x q a' k=seg (S N).1.1 0 N -
   ∑ n∈Finset.range N,(toR (z n (S n)) -
    ∑ k∈Finset.Ico (S n).1.2 (K1 n (S n)),a n (S n) k• x k):=by
  rw [(hT N).2,Finset.sum_sub_distrib,sub_sub_cancel]
  exact Finset.sum_congr rfl fun n _=>hblock n
 have hB:|pair f (∑ n∈Finset.range N,(toR (z n (S n)) -
   ∑ k∈Finset.Ico (S n).1.2 (K1 n (S n)),a n (S n) k• x k))|≤2:=by
  rw [aai_]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun n _=>herr n (S n) f hf).trans (sum_geometric_two_le N)
 have hA:|pair f (seg (S N).1.1 0 N)|≤4500:=by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  ·subst h0
   simp [seg,aap_]
  ·obtain ⟨m,w,ν,hν⟩:=hf
   have hcr:cr 0 ((seg (S N).1.1 0 N).support.sup id+1) (seg (S N).1.1 0 N)=
     seg (S N).1.1 0 N:=by
    refine (Finsupp.filter_eq_self_iff _ _).2 fun i hi=>⟨Nat.zero_le i,?_⟩
    exact Nat.lt_succ_of_le
     (Finset.le_sup (f:=id) (Finsupp.mem_support_iff.2 hi))
   have h:=aeq_ (S N).2.1 h0 (hT N).1.ge 0
    ((seg (S N).1.1 0 N).support.sup id+1) hν
   rw [hcr] at h
   have h1:=anh_ (aah_ hν) (segS (S N).1.1 0 N)
   have h3:=ang_ P ((S N).1.1.take 0)
   linarith
 rw [hsplit,acc_]
 have h8:=abs_le.1 hA
 have h9:=abs_le.1 hB
 exact abs_le.2 ⟨by linarith [h8.1,h9.2],by linarith [h8.2,h9.1]⟩
end VecBlockMod
section FunBlockMod
variable {P:Par}
lemma ah2_ (p:ℕ→ Entry) {k j:ℕ} (hj:j< k):(pre p k).getD j (0,0)=p j:=by
 simp [pre,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj]
def aa3_ (p:ℕ→ Entry):ℕ→ℕ
 | 0=>0
 | k+1=>(p k).1
lemma ah3_ (p:ℕ→ Entry) {k j:ℕ} (hj:j≤ k):endAt (pre p k) j=aa3_ p j:=by
 cases j with
 | zero=>rfl
 | succ j=>
   simp only [endAt,aa3_]
   rw [ah2_ p (by omega)]
lemma ad4_ {p:ℕ→ Entry} (hp:p∈Gam P) (k:ℕ):
  aa3_ p k< aa3_ p (k+1)∧
   ∀ i∈(toR (p k).2).support,aa3_ p k≤ i∧i< aa3_ p (k+1):=by
 have h:=(hp (k+1)).1.1 k (by simp [pre])
 have h2:vecAt (pre p (k+1)) k=toR (p k).2:=by
  simp only [vecAt]
  rw [ah2_ p (by omega)]
 rw [ah3_ p (by omega),ah3_ p (by omega),h2] at h
 exact h
lemma afc_ {p:ℕ→ Entry} (hp:p∈Gam P):StrictMono (aa3_ p):=
 strictMono_nat_of_lt_succ fun k=>(ad4_ hp k).1
lemma ah4_ {f x:Arr} {n:ℕ} (hf:∀ i∈f.support,n≤ i)
  (hx:∀ i∈x.support,i< n):pair f x=0:=by
 rw [aar_ x (Finset.Subset.refl f.support)]
 refine Finset.sum_eq_zero fun i hi=>?_
 have h1:x i=0:=by
  by_contra h
  have h2:=hx i (Finsupp.mem_support_iff.2 h)
  have h3:=hf i hi
  omega
 rw [h1,mul_zero]
lemma ant_ {p:ℕ→ Entry} (hp:p∈Gam P) {x:Arr} {K:ℕ}
  (hK:∀ k,K≤ k→∀ i∈x.support,i< aa3_ p k):
  brVal p x=∑ k∈Finset.range K,(-1:ℝ)^ k* pair (toR (p k).2) x:=by
 have hz:∀ k,x.support.sup (· + 1)≤ k→ pair (toR (p k).2) x=0:=by
  intro k hk
  refine ah4_ (n:=aa3_ p k) (fun i hi=>((ad4_ hp k).2 i hi).1) fun i hi=>?_
  have h1:i+1≤ x.support.sup (· + 1):=Finset.le_sup (f:=fun i:ℕ=>i+1) hi
  have h2:=(afc_ hp).id_le k
  simp only [id] at h2
  omega
 have hz':∀ k,K≤ k→ pair (toR (p k).2) x=0:=fun k hk=>
  ah4_ (n:=aa3_ p k) (fun i hi=>((ad4_ hp k).2 i hi).1) (hK k hk)
 unfold brVal
 have key:∀ A B:ℕ,(∀ k,A≤ k→ pair (toR (p k).2) x=0)→
   ∑ k∈Finset.range A,(-1:ℝ)^ k* pair (toR (p k).2) x=
    ∑ k∈Finset.range (max A B),(-1:ℝ)^ k* pair (toR (p k).2) x:=by
  intro A B hA
  refine Finset.sum_subset (Finset.range_mono (le_max_left A B)) fun k _ hk=>?_
  rw [hA k (by simpa using hk),mul_zero]
 rw [key _ K hz,key K (x.support.sup (· + 1)) hz',max_comm]
lemma anu_ {p:ℕ→ Entry} (hp:p∈Gam P) {x:Arr} (hx:InBall (WW P) x) (K:ℕ):
  |∑ k∈Finset.range K,(-1:ℝ)^ k* pair (toR (p k).2) x|≤1:=by
 have hx':InBall (WW P) (x.filter (· < aa3_ p K)):=by
  intro f hf
  rw [← aam_]
  exact hx _ ((aaa_ P).crop f hf _)
 have h1:=ae0_ hp hx'
 rw [ant_ hp (K:=K)] at h1
 ·convert h1 using 2
  refine Finset.sum_congr rfl fun k hk=>?_
  rw [← aam_]
  congr 2
  symm
  rw [Finsupp.filter_eq_self_iff]
  intro i hi
  have h2:=((ad4_ hp k).2 i (Finsupp.mem_support_iff.2 hi)).2
  have h3:=(afc_ hp).monotone (show k+1≤ K from Finset.mem_range.1 hk)
  omega
 ·intro k hk i hi
  rw [Finsupp.support_filter,Finset.mem_filter] at hi
  exact lt_of_lt_of_le hi.2 ((afc_ hp).monotone hk)
lemma anv_ (p:ℕ→ Entry) (k:ℕ):pre p (k+1)=pre p k ++ [p k]:=by
 simp [pre,List.range_succ]
lemma afd_ (s:Hist) (x:Entry) {j:ℕ} (hj:j< s.length):
  (s ++ [x]).getD j (0,0)=s.getD j (0,0):=by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hj]
lemma afe_ (s:Hist) (x:Entry):(s ++ [x]).getD s.length (0,0)=x:=by
 simp [List.getD_eq_getElem?_getD]
lemma ad5_ (s:Hist) (x:Entry) {j:ℕ} (hj:j≤ s.length):
  endAt (s ++ [x]) j=endAt s j:=by
 cases j with
 | zero=>rfl
 | succ j=>
   simp only [endAt]
   rw [afd_ s x (by omega)]
lemma aff_ (s:Hist) (x:Entry):endAt (s ++ [x]) (s.length+1)=x.1:=by
 simp only [endAt]
 rw [afe_]
lemma anw_ {s:Hist} {e:ℕ} {z:ℕ →₀ ℚ} (hF:FNode P s)
  (he:endAt s s.length< e)
  (hz:∀ i∈(toR z).support,endAt s s.length≤ i∧i< e)
  (hg:∀ i,|toR z i|≤1∧∃ Z:ℤ,toR z i*(4^ e* P.m (P.sF s))=Z):
  FNode P (s ++ [(e,z)]):=by
 have hc:∀ k< (s ++ [(e,z)]).length,k< s.length∨ k=s.length:=by
  intro k hk
  simp only [List.length_append,List.length_cons,List.length_nil] at hk
  omega
 constructor
 ·intro k hk
  rcases hc k hk with h | rfl
  ·have h1:=hF.1 k h
   simp only [vecAt] at h1 ⊢
   rw [ad5_ _ _ h.le,ad5_ _ _ h,afd_ _ _ h]
   exact h1
  ·simp only [vecAt]
   rw [ad5_ _ _ le_rfl,aff_,afe_]
   exact ⟨he,hz⟩
 ·intro k hk i
  rcases hc k hk with h | rfl
  ·have h1:=hF.2 k h i
   simp only [vecAt] at h1 ⊢
   rw [ad5_ _ _ h,afd_ _ _ h,List.take_append_of_le_length h.le]
   exact h1
  ·simp only [vecAt]
   rw [aff_,afe_,List.take_left]
   exact hg i
lemma anx_ (K k0:ℕ→ℕ) (c:ℕ→ℕ→ℝ) (h0:∀ n,K n≤ k0 n)
  (h1:∀ n,k0 n< K (n+1)):
  ∃ a:ℕ→ℝ,∀ (g:ℕ→ℕ →₀ ℝ) (n:ℕ),blockSum g K a n=
   ∑ k∈Finset.Ico (k0 n) (K (n+1)),c n k• g k:=by
 have hK:StrictMono K:=strictMono_nat_of_lt_succ fun n=>(h0 n).trans_lt (h1 n)
 refine ⟨fun i=>∑ n∈Finset.range (i+1),
  if k0 n≤ i∧i< K (n+1) then c n i else 0,fun g n=>?_⟩
 have ha:∀ i∈Finset.Ico (K n) (K (n+1)),(∑ m∈Finset.range (i+1),
   if k0 m≤ i∧i< K (m+1) then c m i else 0)=if k0 n≤ i then c n i else 0:=by
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [Finset.sum_eq_single n]
  ·simp [hi.2]
  ·intro m _ hmn
   rw [if_neg]
   rintro ⟨h2,h3⟩
   rcases lt_or_gt_of_ne hmn with h | h
   ·have h4:=hK.monotone (show m+1≤ n from h)
    omega
   ·have h4:=hK.monotone (show n+1≤ m from h)
    have h5:=h0 m
    omega
  ·intro h
   exfalso
   apply h
   have h2:=hK.id_le n
   simp only [id] at h2
   rw [Finset.mem_range]
   omega
 unfold blockSum
 refine (Finset.sum_congr rfl (g:=fun i=>(if k0 n≤ i then c n i else 0)• g i)
  fun i hi=>by beta_reduce; rw [ha i hi]).trans ?_
 symm
 refine (Finset.sum_congr rfl fun i hi=>?_).trans
  (Finset.sum_subset (Finset.Ico_subset_Ico_left (h0 n)) fun i hi hi'=>?_)
 ·rw [if_pos (Finset.mem_Ico.1 hi).1]
 ·rw [if_neg,zero_smul]
  intro h
  apply hi'
  rw [Finset.mem_Ico]
  refine ⟨h,?_⟩
  exact (Finset.mem_Ico.1 hi).2
theorem any_ (P:Par):ArrayDualBlockCondition (WW P):=by
 intro p g hp hs h2 h8
 choose k0 k1 a ψ hM hlt hsupp hgrid hW hclose hnorm using ane_ P p g hp hs h2 h8
 obtain ⟨st,hst0,hst⟩:∃ st:ℕ→ Hist × ℕ,st 0=([],0)∧∀ n,st (n+1)=
   ((st n).1 ++ [(p (k1 (st n).1 ((st n).2+ n+20)),ψ (st n).1 ((st n).2+ n+20))],
     k1 (st n).1 ((st n).2+ n+20)):=
  ⟨fun n=>Nat.rec ([],0) (fun n q=>(q.1 ++ [(p (k1 q.1 (q.2+ n+20)),
   ψ q.1 (q.2+ n+20))],k1 q.1 (q.2+ n+20))) n,rfl,fun _=>rfl⟩
 obtain ⟨S,hS⟩:∃ S:ℕ→ Hist,∀ n,S n=(st n).1:=⟨_,fun _=>rfl⟩
 obtain ⟨K,hKd⟩:∃ K:ℕ→ℕ,∀ n,K n=(st n).2:=⟨_,fun _=>rfl⟩
 obtain ⟨M,hMd⟩:∃ M:ℕ→ℕ,∀ n,M n=K n+ n+20:=⟨_,fun _=>rfl⟩
 have hS0:S 0=[]:=by rw [hS,hst0]
 have hK1:∀ n,K (n+1)=k1 (S n) (M n):=by
  intro n
  rw [hKd,hst,hMd,hS,hKd]
 obtain ⟨en,hen⟩:∃ en:ℕ→ Entry,∀ n,en n=(p (K (n+1)),ψ (S n) (M n)):=
  ⟨_,fun _=>rfl⟩
 have hS1:∀ n,S (n+1)=S n ++ [en n]:=by
  intro n
  rw [hen,hK1,hS (n+1),hst,hMd,hS,hKd]
 have hpre:∀ n,pre en n=S n:=by
  intro n
  induction n with
  | zero=>rw [hS0]; rfl
  | succ n ih=>rw [anv_,ih,hS1]
 have hKk0:∀ n,K n+ n+20≤ k0 (S n) (M n):=by
  intro n
  have h:=hM (S n) (M n)
  rw [hMd] at h ⊢
  exact h
 have hk0K:∀ n,k0 (S n) (M n)< K (n+1):=by
  intro n
  rw [hK1]
  exact hlt _ _
 have hKmono:StrictMono K:=strictMono_nat_of_lt_succ fun n=>by
  have h3:=hKk0 n
  have h4:=hk0K n
  omega
 have hnode:∀ n,FNode P (S n)∧endAt (S n) (S n).length≤ p (K n):=by
  intro n
  induction n with
  | zero=>
    rw [hS0]
    refine ⟨⟨?_,?_⟩,?_⟩
    ·intro k hk
     simp at hk
    ·intro k hk
     simp at hk
    ·simp [endAt]
  | succ n ih=>
    have h3:p (K n)≤ p (k0 (S n) (M n)):=hp.monotone (by have:=hKk0 n; omega)
    have h4:p (k0 (S n) (M n))< p (K (n+1)):=hp (hk0K n)
    rw [hS1,hen]
    constructor
    ·refine anw_ ih.1 (by omega) ?_ ?_
     ·intro i hi
      have h5:=hsupp (S n) (M n) i hi
      rw [← hK1] at h5
      omega
     ·intro i
      have h5:=hgrid (S n) (M n) i
      rw [← hK1] at h5
      exact h5
    ·rw [List.length_append,List.length_singleton,aff_]
 have hG:en∈Gam P:=by
  intro k
  rw [hpre,hen]
  exact ⟨(hnode k).1,hW (S k) (M k)⟩
 obtain ⟨A,hA⟩:=anx_ K (fun n=>k0 (S n) (M n))
  (fun n k=>(-1:ℝ)^ n* a (S n) (M n) k) (fun n=>by have:=hKk0 n; omega) hk0K
 obtain ⟨w,hw⟩:∃ w:ℕ→ Arr,∀ n,w n=
   ∑ k∈Finset.Ico (k0 (S n) (M n)) (k1 (S n) (M n)),a (S n) (M n) k• g k:=
  ⟨_,fun _=>rfl⟩
 have hblock:∀ n x,pair (blockSum g K A n) x=(-1:ℝ)^ n* pair (w n) x:=by
  intro n x
  rw [hA,hw,hK1,aab_ _ x,aab_ _ x,← aaf_,Finset.smul_sum]
  simp only [smul_smul]
 have herr:∀ n x,InBall (WW P) x→
   |pair (toR (en n).2) x - pair (w n) x|≤10*(1/2)^(n+20):=by
  intro n x hx
  have h3:=hclose (S n) (M n) x hx
  rw [← hw,aab_,acc_,aab_ x,aab_ x] at h3
  rw [hen]
  refine h3.trans ?_
  have h4:((1:ℝ)/2)^ k0 (S n) (M n)≤(1/2)^(n+20):=
   pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have:=hKk0 n; omega)
  linarith
 refine ⟨K,A,hKmono,⟨1/2000,by norm_num,fun n=>?_⟩,21,fun n x hx=>?_⟩
 ·obtain ⟨x,hx,hx1⟩:=hnorm (S n) (M n)
  refine ⟨x,hx,?_⟩
  rw [hblock,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have h3:=herr n x hx
  rw [hen] at h3
  have h4:((1:ℝ)/2)^(n+20)≤(1/2)^20:=
   pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h5:((1:ℝ)/2)^20≤1/20000:=by norm_num
  have h6:=(abs_le.1 h3).2
  have h7:=le_abs_self (pair (w n) x)
  simp only at h6
  linarith
 ·have h3:pair (∑ k∈Finset.range n,blockSum g K A k) x=
    ∑ k∈Finset.range n,(-1:ℝ)^ k* pair (toR (en k).2) x -
     ∑ k∈Finset.range n,(-1:ℝ)^ k*(pair (toR (en k).2) x - pair (w k) x):=by
   rw [aab_,aai_,← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun k _=>?_
   rw [aab_,hblock]
   ring
  have h4:=anu_ hG hx n
  have h5:|∑ k∈Finset.range n,(-1:ℝ)^ k*(pair (toR (en k).2) x - pair (w k) x)|≤
    20:=by
   calc _≤∑ k∈Finset.range n,|(-1:ℝ)^ k*(pair (toR (en k).2) x - pair (w k) x)|:=
         Finset.abs_sum_le_sum_abs _ _
    _≤∑ k∈Finset.range n,10*((1:ℝ)/2)^ k:=by
         refine Finset.sum_le_sum fun k _=>?_
         rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
         refine (herr k x hx).trans ?_
         have h6:((1:ℝ)/2)^(k+20)≤(1/2)^ k:=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
         linarith
    _=10*∑ k∈Finset.range n,((1:ℝ)/2)^ k:=by rw [Finset.mul_sum]
    _≤20:=by
         have h6:=sum_geometric_two_le n
         linarith
  rw [h3]
  refine (abs_sub _ _).trans ?_
  linarith
end FunBlockMod
section BrFunMod
variable {P:Par}
lemma ah5_ (p:ℕ→ Entry) {k j:ℕ} (hj:j< k):(pre p k).getD j (0,0)=p j:=by
 simp [pre,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj]
def aa4_ (p:ℕ→ Entry):ℕ→ℕ
 | 0=>0
 | k+1=>(p k).1
lemma ah6_ (p:ℕ→ Entry) {k j:ℕ} (hj:j≤ k):endAt (pre p k) j=aa4_ p j:=by
 cases j with
 | zero=>rfl
 | succ j=>
   simp only [endAt,aa4_]
   rw [ah5_ p (by omega)]
lemma ad6_ {p:ℕ→ Entry} (hp:p∈Gam P) (k:ℕ):
  aa4_ p k< aa4_ p (k+1)∧
   ∀ i∈(toR (p k).2).support,aa4_ p k≤ i∧i< aa4_ p (k+1):=by
 have h:=(hp (k+1)).1.1 k (by simp [pre])
 have h2:vecAt (pre p (k+1)) k=toR (p k).2:=by
  simp only [vecAt]
  rw [ah5_ p (by omega)]
 rw [ah6_ p (by omega),ah6_ p (by omega),h2] at h
 exact h
lemma ad7_ {p:ℕ→ Entry} (hp:p∈Gam P):StrictMono (aa4_ p):=
 strictMono_nat_of_lt_succ fun k=>(ad6_ hp k).1
lemma ah7_ {f x:Arr} {n:ℕ} (hf:∀ i∈f.support,n≤ i)
  (hx:∀ i∈x.support,i< n):pair f x=0:=by
 rw [aar_ x (Finset.Subset.refl f.support)]
 refine Finset.sum_eq_zero fun i hi=>?_
 have h1:x i=0:=by
  by_contra h
  have h2:=hx i (Finsupp.mem_support_iff.2 h)
  have h3:=hf i hi
  omega
 rw [h1,mul_zero]
lemma ah8_ {p:ℕ→ Entry} (hp:p∈Gam P) {x:Arr} {K:ℕ}
  (hK:∀ k,K≤ k→∀ i∈x.support,i< aa4_ p k):
  brVal p x=∑ k∈Finset.range K,(-1:ℝ)^ k* pair (toR (p k).2) x:=by
 have hz:∀ k,x.support.sup (· + 1)≤ k→ pair (toR (p k).2) x=0:=by
  intro k hk
  refine ah7_ (n:=aa4_ p k) (fun i hi=>((ad6_ hp k).2 i hi).1) fun i hi=>?_
  have h1:i+1≤ x.support.sup (· + 1):=Finset.le_sup (f:=fun i:ℕ=>i+1) hi
  have h2:=(ad7_ hp).id_le k
  simp only [id] at h2
  omega
 have hz':∀ k,K≤ k→ pair (toR (p k).2) x=0:=fun k hk=>
  ah7_ (n:=aa4_ p k) (fun i hi=>((ad6_ hp k).2 i hi).1) (hK k hk)
 unfold brVal
 have key:∀ A B:ℕ,(∀ k,A≤ k→ pair (toR (p k).2) x=0)→
   ∑ k∈Finset.range A,(-1:ℝ)^ k* pair (toR (p k).2) x=
    ∑ k∈Finset.range (max A B),(-1:ℝ)^ k* pair (toR (p k).2) x:=by
  intro A B hA
  refine Finset.sum_subset (Finset.range_mono (le_max_left A B)) fun k _ hk=>?_
  rw [hA k (by simpa using hk),mul_zero]
 rw [key _ K hz,key K (x.support.sup (· + 1)) hz',max_comm]
lemma anz_ {p:ℕ→ Entry} (hp:p∈Gam P) {x:Arr} (hx:InBall (WW P) x) (K:ℕ):
  |∑ k∈Finset.range K,(-1:ℝ)^ k* pair (toR (p k).2) x|≤1:=by
 have hx':InBall (WW P) (x.filter (· < aa4_ p K)):=by
  intro f hf
  rw [← aam_]
  exact hx _ ((aaa_ P).crop f hf _)
 have h1:=ae0_ hp hx'
 rw [ah8_ hp (K:=K)] at h1
 ·convert h1 using 2
  refine Finset.sum_congr rfl fun k hk=>?_
  rw [← aam_]
  congr 2
  symm
  rw [Finsupp.filter_eq_self_iff]
  intro i hi
  have h2:=((ad6_ hp k).2 i (Finsupp.mem_support_iff.2 hi)).2
  have h3:=(ad7_ hp).monotone (show k+1≤ K from Finset.mem_range.1 hk)
  omega
 ·intro k hk i hi
  rw [Finsupp.support_filter,Finset.mem_filter] at hi
  exact lt_of_lt_of_le hi.2 ((ad7_ hp).monotone hk)
theorem an0_ {p:ℕ→ Entry} (hp:p∈Gam P):
  ∃ b:StrongDual ℝ (normedBy (aaa_ P)),
   ∀ x,b (vec (aaa_ P) x)=brVal p x:=by
 have hpair:∀ (K:ℕ) (x:Arr),
   pair (∑ k∈Finset.range K,(-1:ℝ)^ k• toR (p k).2) x=
    ∑ k∈Finset.range K,(-1:ℝ)^ k* pair (toR (p k).2) x:=by
  intro K x
  rw [aab_,aai_]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [aaf_,aab_]
 obtain ⟨φ,L,hφ,-,hL⟩:=ajc_ (aaa_ P)
  (fun K=>dvec (aaa_ P) (∑ k∈Finset.range K,(-1:ℝ)^ k• toR (p k).2))
  zero_le_one (fun K=>(aby_ (aaa_ P) _ zero_le_one).2 fun x hx=>by
   rw [hpair]
   exact anz_ hp hx K)
 refine ⟨L,fun x=>?_⟩
 refine tendsto_nhds_unique (hL (vec (aaa_ P) x)) ?_
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [eventually_ge_atTop (x.support.sup (· + 1))] with K hK
 rw [adb_,hpair]
 refine ah8_ hp fun k hk i hi=>?_
 have h1:i+1≤ x.support.sup (· + 1):=Finset.le_sup (f:=fun i:ℕ=>i+1) hi
 have h2:=(ad7_ hp).id_le k
 have h3:=hφ.id_le K
 simp only [id] at h2 h3
 omega
end BrFunMod
section Core3Mod
variable {P:Par}
theorem ah9_ (P:Par):∀ k,k+2≤ P.m k:=by
 intro k
 induction k with
 | zero=>
   have h1:=P.m_zero
   have h2:(2:ℕ)≤2^20:=by norm_num
   omega
 | succ k ih=>
   have h:=P.m_succ k
   have hm:2≤ P.m k:=by omega
   have h3:P.m k*2≤ P.m k^4:=by
    calc P.m k*2≤ P.m k* P.m k^3:=
          Nat.mul_le_mul_left _ (hm.trans (Nat.le_self_pow (by norm_num) _))
     _=P.m k^4:=by ring
   omega
theorem aia_ (L:ℕ) (hL:0< L) (a:ℕ→ℝ) (c δ:ℝ)
  (h:∀ e< L,|a e - c|≤δ):|(L:ℝ)⁻¹*∑ e∈Finset.range L,a e - c|≤δ:=by
 have hL':(0:ℝ)< L:=Nat.cast_pos.2 hL
 have e1:(L:ℝ)⁻¹*∑ e∈Finset.range L,a e - c=
   (L:ℝ)⁻¹*∑ e∈Finset.range L,(a e - c):=by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
   mul_sub,← mul_assoc,inv_mul_cancel₀ hL'.ne',one_mul]
 rw [e1,abs_mul,abs_inv,abs_of_pos hL']
 have h2:∑ e∈Finset.range L,|a e - c|≤ L*δ:=by
  calc ∑ e∈Finset.range L,|a e - c|≤∑ e∈Finset.range L,δ:=
        Finset.sum_le_sum fun e he=>h e (Finset.mem_range.1 he)
   _=L*δ:=by simp
 calc (L:ℝ)⁻¹*|∑ e∈Finset.range L,(a e - c)|≤(L:ℝ)⁻¹*(L*δ):=
       mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans h2)
        (inv_nonneg.2 hL'.le)
  _=δ:=by rw [← mul_assoc,inv_mul_cancel₀ hL'.ne',one_mul]
noncomputable def aa5_ (pk:ℕ→ Arr) (n:ℕ):ℕ→ℕ
 | 0=>n
 | e+1=>max (aa5_ pk n e) ((pk (aa5_ pk n e)).support.sup (· + 1))
theorem an1_ (pk:ℕ→ Arr) (n:ℕ):Monotone (aa5_ pk n):=
 monotone_nat_of_le_succ fun _=>le_max_left _ _
theorem an2_ (pk:ℕ→ Arr) (n:ℕ) (hpk:∀ m,∀ i∈(pk m).support,m≤ i)
  (e:ℕ):∀ i∈(pk (aa5_ pk n e)).support,
   aa5_ pk n e≤ i∧i< aa5_ pk n (e+1):=by
 intro i hi
 refine ⟨hpk _ i hi,?_⟩
 have h1:i+1≤(pk (aa5_ pk n e)).support.sup (· + 1):=
  Finset.le_sup (f:=(· + 1)) hi
 have h2:aa5_ pk n (e+1)=
  max (aa5_ pk n e) ((pk (aa5_ pk n e)).support.sup (· + 1)):=rfl
 rw [h2]
 exact lt_max_of_lt_right (by omega)
theorem an3_ (c:ℝ) (s:Finset ℕ) (y:ℕ→ Arr) (Q:ℕ→ Prop)
  (h:∀ e∈s,∀ i∈(y e).support,Q i):∀ i∈(c•∑ e∈s,y e).support,Q i:=by
 classical
 intro i hi
 have h1:=Finsupp.support_smul hi
 have h2:=Finsupp.support_finset_sum h1
 rw [Finset.mem_biUnion] at h2
 obtain ⟨e,he,hie⟩:=h2
 exact h e he i hie
theorem an4_ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Φ:StrongDual ℝ E →ₗ[ℝ] ℝ) (hΦ:∀ g,|Φ g|≤‖g‖)
  (A:Finset (StrongDual ℝ E)) {η:ℝ} (hη:0<η):
  ∃ z:E,‖z‖≤1∧∀ ψ∈A,|ψ z - Φ ψ| <η:=by
 classical
 let T:E →ₗ[ℝ] (A→ℝ):=
  {toFun:=fun z ψ=>ψ.1 z
   map_add':=fun z z'=>by funext ψ; simp
   map_smul':=fun c z=>by funext ψ; simp }
 let K:Set (A→ℝ):=T '' Metric.closedBall 0 1
 have hK:Convex ℝ K:=(convex_closedBall 0 1).linear_image T
 let t:A→ℝ:=fun ψ=>Φ ψ.1
 by_cases ht:t∈closure K
 ·obtain ⟨k,⟨z,hz,rfl⟩,hd⟩:=Metric.mem_closure_iff.1 ht η hη
  refine ⟨z,mem_closedBall_zero_iff.1 hz,fun ψ hψ=>?_⟩
  have h1:=dist_le_pi_dist t (T z) ⟨ψ,hψ⟩
  rw [Real.dist_eq] at h1
  have h2:|ψ z - Φ ψ|=|t ⟨ψ,hψ⟩ - T z ⟨ψ,hψ⟩|:=by
   rw [abs_sub_comm]
   rfl
  rw [h2]
  exact lt_of_le_of_lt h1 hd
 ·exfalso
  obtain ⟨ℓ,u,hℓ,hu⟩:=geometric_hahn_banach_closed_point hK.closure isClosed_closure ht
  let c:A→ℝ:=fun ψ=>ℓ (fun j=>if ψ=j then 1 else 0)
  have hg:∀ z,(∑ ψ:A,c ψ•ψ.1) z=ℓ (T z):=by
   intro z
   have e:=LinearMap.pi_apply_eq_sum_univ (ℓ:(A→ℝ) →ₗ[ℝ] ℝ) (T z)
   simp only [ContinuousLinearMap.coe_coe] at e
   rw [e,ContinuousLinearMap.sum_apply]
   refine Finset.sum_congr rfl fun i _=>?_
   simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
   exact mul_comm _ _
  have hgt:Φ (∑ ψ:A,c ψ•ψ.1)=ℓ t:=by
   have e:=LinearMap.pi_apply_eq_sum_univ (ℓ:(A→ℝ) →ₗ[ℝ] ℝ) t
   simp only [ContinuousLinearMap.coe_coe] at e
   rw [e,map_sum]
   refine Finset.sum_congr rfl fun i _=>?_
   simp only [map_smul,smul_eq_mul]
   exact mul_comm _ _
  have hball:∀ z:E,‖z‖≤1→(∑ ψ:A,c ψ•ψ.1) z< u:=by
   intro z hz
   rw [hg]
   exact hℓ _ (subset_closure ⟨z,mem_closedBall_zero_iff.2 hz,rfl⟩)
  have hu0:0< u:=by
   have h1:=hball 0 (by rw [norm_zero]; exact zero_le_one)
   rw [map_zero] at h1
   exact h1
  have hnorm:‖(∑ ψ:A,c ψ•ψ.1)‖≤ u:=by
   refine ContinuousLinearMap.opNorm_le_of_unit_norm hu0.le fun z hz=>?_
   rw [Real.norm_eq_abs,abs_le]
   constructor
   ·have h1:=hball (-z) (by rw [norm_neg,hz])
    rw [map_neg] at h1
    linarith
   ·exact (hball z hz.le).le
  have h1:=hΦ (∑ ψ:A,c ψ•ψ.1)
  have h2:=le_abs_self (Φ (∑ ψ:A,c ψ•ψ.1))
  linarith
set_option maxHeartbeats 1000000 in
theorem an5_
  (Φ:StrongDual ℝ (normedBy (aaa_ P)) →ₗ[ℝ] ℝ) (hΦ:∀ g,|Φ g|≤‖g‖)
  (A:Finset (StrongDual ℝ (normedBy (aaa_ P)))) {η:ℝ} (hη:0<η):
  ∃ x:Arr,InBall (WW P) x∧∀ ψ∈A,|ψ (vec (aaa_ P) x) - Φ ψ|≤η:=by
 classical
 obtain ⟨z,hz,hzA⟩:=an4_ Φ hΦ A (half_pos hη)
 have hev:∀ᶠ N in atTop,∀ ψ∈A,
   |ψ (normingProj (aaa_ P) N z) - ψ z| <η/2:=by
  rw [Filter.eventually_all_finset]
  intro ψ _
  have h1:=(ψ.continuous.tendsto z).comp (abj_ (aaa_ P) z)
  have h2:=(Metric.tendsto_nhds.1 h1) (η/2) (by positivity)
  filter_upwards [h2] with N hN
  rw [Real.dist_eq] at hN
  exact hN
 obtain ⟨N,hN⟩:=hev.exists
 obtain ⟨x,-,hx⟩:=abx_ (aaa_ P) N z
 refine ⟨x,?_,fun ψ hψ=>?_⟩
 ·rw [adc_ (aaa_ P),hx]
  calc ‖normingProj (aaa_ P) N z‖
    ≤ ‖normingProj (aaa_ P) N‖*‖z‖:=ContinuousLinearMap.le_opNorm _ _
   _≤1*1:=mul_le_mul (abv_ _ N) hz (norm_nonneg _) zero_le_one
   _=1:=one_mul 1
 ·rw [hx]
  have h1:=hN ψ hψ
  have h2:=hzA ψ hψ
  calc |ψ (normingProj (aaa_ P) N z) - Φ ψ|
    ≤ |ψ (normingProj (aaa_ P) N z) - ψ z| +|ψ z - Φ ψ|:=abs_sub_le _ _ _
   _≤η:=by linarith
theorem an6_
  (Φ:StrongDual ℝ (normedBy (aaa_ P)) →ₗ[ℝ] ℝ)
  (h0:∀ i,Φ (coordFn (aaa_ P) i)=0)
  (ψ:StrongDual ℝ (normedBy (aaa_ P))) (n:ℕ):
  Φ (ψ.comp (normingProj (aaa_ P) n))=0:=by
 have e:ψ.comp (normingProj (aaa_ P) n)=
   ∑ i∈Finset.range n,ψ (vec (aaa_ P) (Finsupp.single i 1))•
    coordFn (aaa_ P) i:=by
  apply aeb_ (aaa_ P)
  intro i
  rw [ContinuousLinearMap.comp_apply,add_,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply,acg_,smul_eq_mul,Finsupp.single_apply,
   mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_range]
  split_ifs <;> simp
 rw [e,map_sum]
 simp [map_smul,h0]
theorem an7_
  (Φ:StrongDual ℝ (normedBy (aaa_ P)) →ₗ[ℝ] ℝ) (hΦ:∀ g,|Φ g|≤‖g‖)
  (h0:∀ i,Φ (coordFn (aaa_ P) i)=0)
  (A:Finset (StrongDual ℝ (normedBy (aaa_ P)))) {η:ℝ} (hη:0<η) (n:ℕ):
  ∃ x:Arr,InBall (WW P) x∧(∀ i∈x.support,n≤ i)∧
   ∀ ψ∈A,|ψ (vec (aaa_ P) x) - Φ ψ|≤η:=by
 classical
 obtain ⟨x,hx,hA⟩:=an5_ Φ hΦ
  (A.image fun ψ=>ψ - ψ.comp (normingProj (aaa_ P) n)) hη
 refine ⟨x.filter fun i=>n≤ i,?_,?_,fun ψ hψ=>?_⟩
 ·intro f hf
  rw [← aam_]
  exact hx _ (aem_ f hf n)
 ·intro i hi
  rw [Finsupp.support_filter,Finset.mem_filter] at hi
  exact hi.2
 ·have h1:=hA (ψ - ψ.comp (normingProj (aaa_ P) n)) (Finset.mem_image_of_mem _ hψ)
  have e1:x.filter (fun i=>n≤ i)=x - x.filter (· < n):=by
   ext i
   simp only [Finsupp.filter_apply,Finsupp.coe_sub,Pi.sub_apply]
   split_ifs <;> first | omega | simp
  have e2:vec (aaa_ P) (x.filter (· < n))=
    normingProj (aaa_ P) n (vec (aaa_ P) x):=
   (acf_ _ n x).symm
  rw [e1,map_sub,map_sub,e2]
  rw [map_sub,an6_ Φ h0,sub_zero,ContinuousLinearMap.sub_apply,
   ContinuousLinearMap.comp_apply] at h1
  exact h1
abbrev aat_ (P:Par):=Finset (StrongDual ℝ (normedBy (aaa_ P))) × ℕ
theorem core3 (b:Gam P→ StrongDual ℝ (normedBy (aaa_ P)))
  (hb:∀ p x,b p (vec (aaa_ P) x)=brVal p.1 x)
  (Φ:StrongDual ℝ (normedBy (aaa_ P)) →ₗ[ℝ] ℝ) (hΦ:∀ g,|Φ g|≤‖g‖)
  (hΦ1:∀ η:ℝ,0<η→∃ g,‖g‖≤1∧1 - η≤Φ g)
  (h0:∀ i,Φ (coordFn (aaa_ P) i)=0):
  ¬ ∀ F:Finset (Gam P),∑ p∈F,|Φ (b p)|≤3/4:=by
 classical
 intro H
 obtain ⟨g,hg1,hg⟩:=hΦ1 (1/100) (by norm_num)
 have hap:∀ (A:Finset (StrongDual ℝ (normedBy (aaa_ P)))) (k m:ℕ),∃ y:Arr,
   InBall (WW P) y∧(∀ i∈y.support,m≤ i)∧
    ∀ ψ∈A,|ψ (vec (aaa_ P) y) - Φ ψ|≤1/((k:ℝ)+1):=
  fun A k m=>an7_ Φ hΦ h0 A (by positivity) m
 choose pk hpkB hpkS hpkA using hap
 have hL0:∀ k,0< P.L k:=fun k=>by
  have h1:=P.m_le_L k
  have h2:=ah9_ P k
  omega
 let st:aat_ P→ℕ→ℕ:=fun α=>aa5_ (pk α.1 α.2) α.2
 let y:aat_ P→ℕ→ Arr:=fun α e=>pk α.1 α.2 (st α e)
 let x:aat_ P→ Arr:=fun α=>
  ((P.L α.2:ℝ)⁻¹)•∑ e∈Finset.range (P.L α.2),y α e
 let bl:aat_ P→ℕ:=fun α=>α.2
 let bh:aat_ P→ℕ:=fun α=>st α (P.L α.2)+1
 have hy_supp:∀ α e,∀ i∈(y α e).support,st α e≤ i∧i< st α (e+1):=
  fun α e=>an2_ (pk α.1 α.2) α.2 (hpkS α.1 α.2) e
 have hst_mono:∀ α,Monotone (st α):=fun α=>an1_ _ _
 have hx_supp:∀ α,∀ i∈(x α).support,bl α≤ i∧i< bh α:=by
  intro α
  apply an3_
  intro e he i hi
  have h1:=hy_supp α e i hi
  have h2:st α 0≤ st α e:=hst_mono α (Nat.zero_le e)
  have h3:st α (e+1)≤ st α (P.L α.2):=
   hst_mono α (Finset.mem_range.1 he)
  have h4:st α 0=α.2:=rfl
  refine ⟨?_,?_⟩
  ·show α.2≤ i
   omega
  ·show i< st α (P.L α.2)+1
   omega
 have hblh:∀ α,bl α< bh α:=by
  intro α
  have h2:st α 0≤ st α (P.L α.2):=hst_mono α (Nat.zero_le _)
  have h4:st α 0=α.2:=rfl
  show α.2< st α (P.L α.2)+1
  omega
 have hball:∀ α,InBall (WW P) (x α):=by
  intro α f hf
  show |pair f (((P.L α.2:ℝ)⁻¹)•∑ e∈Finset.range (P.L α.2),y α e)|≤1
  rw [aaf_,aai_]
  have h1:=aia_ (P.L α.2) (hL0 _) (fun e=>pair f (y α e)) 0 1
   (fun e _=>by rw [sub_zero]; exact hpkB _ _ _ f hf)
  rw [sub_zero] at h1
  exact h1
 have happ:∀ α:aat_ P,∀ ψ∈α.1,
   |ψ (vec (aaa_ P) (x α)) - Φ ψ|≤1/((α.2:ℝ)+1):=by
  intro α ψ hψ
  show |ψ (vec (aaa_ P) (((P.L α.2:ℝ)⁻¹)•
   ∑ e∈Finset.range (P.L α.2),y α e)) - Φ ψ|≤_
  simp only [map_smul,map_sum,smul_eq_mul]
  exact aia_ (P.L α.2) (hL0 _) (fun e=>ψ (vec (aaa_ P) (y α e))) _ _
   (fun e _=>hpkA _ _ _ ψ hψ)
 haveI:(atTop:Filter (aat_ P)).NeBot:=atTop_neBot
 let 𝒰:Ultrafilter (aat_ P):=Ultrafilter.of atTop
 have hU:∀ (ψ:StrongDual ℝ (normedBy (aaa_ P))) (N:ℕ),
   ∀ᶠ α in (𝒰:Filter (aat_ P)),ψ∈α.1∧N≤α.2:=by
  intro ψ N
  exact Ultrafilter.of_le (atTop:Filter (aat_ P)) (Filter.eventually_atTop.2
   ⟨({ψ},N),fun β hβ=>⟨Finset.le_iff_subset.1 hβ.1 (Finset.mem_singleton_self ψ),hβ.2⟩⟩)
 let v:(ℕ→ Entry)→ℝ:=fun p=>if hp:p∈Gam P then Φ (b ⟨p,hp⟩) else 0
 have hv:∀ p∈Gam P,
   Tendsto (fun α=>brVal p (x α)) (𝒰:Filter (aat_ P)) (𝓝 (v p)):=by
  intro p hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_one_div_lt hε
  filter_upwards [hU (b ⟨p,hp⟩) N] with α hα
  rw [Real.dist_eq]
  have e1:brVal p (x α)=b ⟨p,hp⟩ (vec (aaa_ P) (x α)):=(hb ⟨p,hp⟩ (x α)).symm
  have e2:v p=Φ (b ⟨p,hp⟩):=dif_pos hp
  rw [e1,e2]
  have hN':(N:ℝ)≤α.2:=Nat.cast_le.2 hα.2
  calc _≤1/((α.2:ℝ)+1):=happ α _ hα.1
   _≤1/((N:ℝ)+1):=one_div_le_one_div_of_le (by positivity) (by linarith)
   _<ε:=hN
 have hfar:∀ n,∀ᶠ α in (𝒰:Filter (aat_ P)),n≤ bl α:=
  fun n=>(hU 0 n).mono fun α h=>h.2
 obtain ⟨R,hR1,hR2⟩:=ahk_ P 𝒰 x bl bh hblh hx_supp hball hfar 1000 v hv
 obtain ⟨s,hsP,hsr⟩:=exists_seq_of_forall_finset_exists
  (fun α:aat_ P=>g∈α.1∧100≤α.2)
  (fun α α'=>R α α'∧bh α≤ bl α'∧α.2<α'.2∧
   (∑ i∈(x α).support,|x α i|)*4^(α.2+2)≤ P.m α'.2) (by
  intro S _
  have h1:∀ᶠ α' in (𝒰:Filter (aat_ P)),(g∈α'.1∧100≤α'.2)∧
    ∀ α∈S,R α α'∧bh α≤ bl α'∧α.2<α'.2∧
     (∑ i∈(x α).support,|x α i|)*4^(α.2+2)≤ P.m α'.2:=by
   refine (hU g 100).and ?_
   rw [Filter.eventually_all_finset]
   intro α _
   obtain ⟨K,hK⟩:=exists_nat_ge ((∑ i∈(x α).support,|x α i|)*4^(α.2+2))
   filter_upwards [hR1 α,hU 0 (max (bh α) (max (α.2+1) K))] with α' h1 h2
   have h3:bh α≤α'.2:=(le_max_left _ _).trans h2.2
   have h4:α.2+1≤α'.2:=((le_max_left _ _).trans (le_max_right _ _)).trans h2.2
   have h5:K≤α'.2:=((le_max_right _ _).trans (le_max_right _ _)).trans h2.2
   have h6:=ah9_ P α'.2
   refine ⟨h1,h3,by omega,?_⟩
   calc _≤(K:ℝ):=hK
    _≤ P.m α'.2:=by exact_mod_cast (show K≤ P.m α'.2 by omega)
  exact h1.exists)
 have hω:StrictMono fun l=>(s l).2:=fun l l' h=>(hsr l l' h).2.2.1
 have hRIS:RIS P (fun l=>x (s l)) (fun l=>(s l).2) (fun l=>bl (s l))
   (fun l=>bh (s l)):=
  {lt:=fun l=>hblh (s l)
   sep:=fun l=>(hsr l (l+1) (Nat.lt_succ_self l)).2.1
   supp:=fun l=>hx_supp (s l)
   mono:=hω
   ball:=fun l=>hball (s l)
   avg:=fun l=>⟨st (s l),y (s l),hst_mono (s l),fun e _=>
    ⟨hy_supp (s l) e,fun f hf=>(hpkB _ _ _ f hf).trans (by norm_num)⟩,rfl⟩
   small:=fun l l' h=>by
    have h1:l≤(s l).2:=hω.id_le l
    calc (∑ i∈(x (s l)).support,|x (s l) i|)*4^(l+2)
      ≤ (∑ i∈(x (s l)).support,|x (s l) i|)*4^((s l).2+2):=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
           (Finset.sum_nonneg fun i _=>abs_nonneg _)
     _≤ P.m (s l').2:=(hsr l l' h).2.2.2 }
 have hE:PathEst P 1000 (fun l=>x (s l)) v:=
  hR2 s (fun l l' h=>(hsr l l' h).1) (fun l l' h=>(hsr l l' h).2.1)
 have hv':∀ F:Finset (ℕ→ Entry),(∀ p∈F,p∈Gam P)→∑ p∈F,|v p|≤3/4:=by
  intro F hF
  have h1:=H (F.subtype (· ∈ Gam P))
  calc ∑ p∈F,|v p|=∑ p∈F.subtype (· ∈ Gam P),|v p.1|:=by
        rw [Finset.sum_subtype_eq_sum_filter (f:=fun p=>|v p|),
         Finset.filter_true_of_mem hF]
   _=∑ p∈F.subtype (· ∈ Gam P),|Φ (b p)|:=by
        refine Finset.sum_congr rfl fun p _=>?_
        have e:v p.1=Φ (b p):=by simp only [v,dif_pos p.2]
        rw [e]
   _≤3/4:=h1
 have hnorm:‖vec (aaa_ P) (∑ l∈Finset.range 1000,x (s l))‖≤895:=by
  rw [abi_ (aaa_ P) _ (by norm_num)]
  intro f hf
  have h1:=amn_ hRIS hE (by norm_num:(0:ℝ)≤3/4) hv' (le_refl 1000) hf
  calc _≤20+(3/4+1/8)*((1000:ℕ):ℝ):=h1
   _=895:=by norm_num
 have hlow:∀ l,Φ g - 1/101≤ g (vec (aaa_ P) (x (s l))):=by
  intro l
  have h1:=happ (s l) g (hsP l).1
  have h2:(100:ℝ)≤(s l).2:=by exact_mod_cast (hsP l).2
  have h3:1/(((s l).2:ℝ)+1)≤1/101:=
   one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4:=neg_abs_le (g (vec (aaa_ P) (x (s l))) - Φ g)
  linarith
 have hsumg:g (vec (aaa_ P) (∑ l∈Finset.range 1000,x (s l)))=
   ∑ l∈Finset.range 1000,g (vec (aaa_ P) (x (s l))):=by
  simp only [map_sum]
 have hge:∑ l∈Finset.range 1000,(Φ g - 1/101)≤
   ∑ l∈Finset.range 1000,g (vec (aaa_ P) (x (s l))):=
  Finset.sum_le_sum fun l _=>hlow l
 have hc:∑ l∈Finset.range 1000,(Φ g - 1/101)=1000*(Φ g - 1/101):=by
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] <;> norm_num
 have hle:g (vec (aaa_ P) (∑ l∈Finset.range 1000,x (s l)))≤895:=by
  calc _≤‖g (vec (aaa_ P) (∑ l∈Finset.range 1000,x (s l)))‖:=Real.le_norm_self _
   _≤‖g‖*‖vec (aaa_ P) (∑ l∈Finset.range 1000,x (s l))‖:=g.le_opNorm _
   _≤1*895:=mul_le_mul hg1 hnorm (norm_nonneg _) zero_le_one
   _=895:=one_mul _
 linarith
end Core3Mod
section FinalMod
theorem afg_ (p:ℕ→ Entry) {k K:ℕ} (hk:k< K):(pre p K).getD k (0,0)=p k:=by
 simp [pre,List.getD_eq_getElem?_getD,hk]
theorem afh_ (p:ℕ→ Entry) {k K:ℕ} (hk:k< K):
  vecAt (pre p K) k=toR (p k).2:=by
 simp only [vecAt,afg_ p hk]
theorem aib_ (p:ℕ→ Entry) {k K:ℕ} (hk:k≤ K):
  endAt (pre p K) k=endAt (pre p k) k:=by
 rw [← acw_ p k K hk,aa0_ _ le_rfl]
theorem aic_ (γ:ℕ→ Entry) {K c:ℕ} (hc:c≤ K):
  pc (pre γ K) (toR (γ K).2) c=toR (γ c).2:=by
 rcases hc.lt_or_eq with hc | hc
 ·rw [acp_ _ (by rw [aax_]; exact hc),afh_ _ hc]
 ·rw [hc]
  have:=aej_ (pre γ K) (toR (γ K).2)
  rwa [aax_] at this
theorem an8_ {α:Type*} (F:Finset α) (q:α→ℕ→ Entry)
  (hq:∀ γ∈F,∀ γ'∈F,γ≠γ'→ q γ≠ q γ'):
  ∃ K,∀ γ∈F,∀ γ'∈F,γ≠γ'→∀ K',K≤ K'→ pre (q γ) K'≠ pre (q γ') K':=by
 classical
 have hex:∀ γ γ':α,∃ k,γ∈F→γ'∈F→γ≠γ'→ q γ k≠ q γ' k:=by
  intro γ γ'
  by_cases h:γ∈F∧γ'∈F∧γ≠γ'
  ·obtain ⟨k,hk⟩:=Function.ne_iff.1 (hq γ h.1 γ' h.2.1 h.2.2)
   exact ⟨k,fun _ _ _=>hk⟩
  ·exact ⟨0,fun h1 h2 h3=>absurd ⟨h1,h2,h3⟩ h⟩
 choose k hk using hex
 refine ⟨(F ×ˢ F).sup (fun z=>k z.1 z.2+1),?_⟩
 intro γ hγ γ' hγ' hne K' hK' heq
 have hle:k γ γ'+1≤ K':=
  le_trans (Finset.le_sup (f:=fun z:α × α=>k z.1 z.2+1)
   (Finset.mem_product.2 ⟨hγ,hγ'⟩:(γ,γ')∈F ×ˢ F)) hK'
 apply hk γ γ' hγ hγ' hne
 have h1:=afg_ (q γ) (show k γ γ'< K' by omega)
 have h2:=afg_ (q γ') (show k γ γ'< K' by omega)
 rw [← h1,← h2,heq]
theorem an9_ {P:Par} {γ:ℕ→ Entry} (hγ:γ∈Gam P) {x:Arr} {k:ℕ}
  (hk:x.support.sup (· + 1)≤ k):pair (toR (γ k).2) x=0:=by
 have hE:=((hγ (k+1)).1).1
 rw [pair,Finsupp.sum]
 apply Finset.sum_eq_zero
 intro i hi
 have h1:=(hE k (by rw [aax_]; omega)).2 i (by rwa [afh_ _ (Nat.lt_succ_self k)])
 have h2:=aj1_ hE (k:=k) (by rw [aax_]; omega)
 have hx:x i=0:=by
  by_contra hne
  have h3:i+1≤ x.support.sup (· + 1):=
   Finset.le_sup (f:=(· + 1)) (Finsupp.mem_support_iff.2 hne)
  have h4:=h1.1
  omega
 simp [hx]
theorem aoa_ {P:Par} {γ:ℕ→ Entry} (hγ:γ∈Gam P) (x:Arr) {K:ℕ}
  (hK:x.support.sup (· + 1)≤ K):
  pair (pathVal (pre γ K) (toR (γ K).2)) x=brVal γ x:=by
 rw [pathVal,aab_,aai_,aax_]
 have hterm:∀ c∈Finset.range (K+1),
   pair x ((-1:ℝ)^ c• pc (pre γ K) (toR (γ K).2) c)=(-1:ℝ)^ c* pair (toR (γ c).2) x:=by
  intro c hc
  rw [aaf_,aic_ γ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)),aab_]
 rw [Finset.sum_congr rfl hterm,brVal]
 symm
 apply Finset.sum_subset
 ·intro c hc
  rw [Finset.mem_range] at hc ⊢
  omega
 ·intro c _ hc
  rw [Finset.mem_range,not_lt] at hc
  rw [an9_ hγ hc,mul_zero]
theorem aob_ {P:Par} (F:Finset (Gam P)) (a:Gam P→ℝ) (ha:∀ γ∈F,|a γ|≤1):
  ∃ n:ℕ,∀ x:Arr,InBall (WW P) x→(∀ i∈x.support,n≤ i)→
   |∑ γ∈F,a γ* brVal γ.1 x|≤1:=by
 classical
 obtain ⟨K,hK⟩:=an8_ F (fun γ=>γ.1) (fun γ _ γ' _ h e=>h (Subtype.ext e))
 obtain ⟨n0,hn0⟩:∃ n0,n0=max F.card (F.sup fun γ=>endAt (pre γ.1 K) K):=⟨_,rfl⟩
 refine ⟨n0,?_⟩
 intro x hx hxs
 rcases F.eq_empty_or_nonempty with hF | ⟨γ0,hγ0⟩
 ·simp [hF]
 obtain ⟨M,hM⟩:∃ M,M=x.support.sup (· + 1):=⟨_,rfl⟩
 obtain ⟨K',hK'⟩:∃ K',K'=max K M:=⟨_,rfl⟩
 have hKK':K≤ K':=by rw [hK']; exact le_max_left _ _
 have hMK':x.support.sup (· + 1)≤ K':=by rw [← hM,hK']; exact le_max_right _ _
 let e:ℕ→ Gam P:=fun b=>if h:b< F.card then F.equivFin.symm ⟨b,h⟩ else γ0
 have he:∀ b< F.card,e b∈F:=by
  intro b hb
  simp only [e,dif_pos hb]
  exact Finset.coe_mem _
 have hinj:∀ b< F.card,∀ b'< F.card,b≠ b'→ e b≠ e b':=by
  intro b hb b' hb' hne heq
  simp only [e,dif_pos hb,dif_pos hb'] at heq
  have:=F.equivFin.symm.injective (Subtype.ext heq)
  exact hne (Fin.mk.inj_iff.1 this)
 have hsum:∑ γ∈F,a γ* brVal γ.1 x=
   ∑ b∈Finset.range F.card,a (e b)* brVal (e b).1 x:=by
  calc ∑ γ∈F,a γ* brVal γ.1 x=∑ γ:F,a γ* brVal γ.1.1 x:=
        (Finset.sum_coe_sort F (fun γ=>a γ* brVal γ.1 x)).symm
   _=∑ i:Fin F.card,a (F.equivFin.symm i)* brVal (F.equivFin.symm i).1.1 x:=
        (Equiv.sum_comp F.equivFin.symm (fun γ:F=>a γ* brVal γ.1.1 x)).symm
   _=∑ i:Fin F.card,a (e i)* brVal (e i).1 x:=by
        refine Finset.sum_congr rfl (fun i _=>?_)
        simp only [e,dif_pos i.2,Fin.eta]
   _=∑ b∈Finset.range F.card,a (e b)* brVal (e b).1 x:=
        Fin.sum_univ_eq_sum_range (fun b=>a (e b)* brVal (e b).1 x) F.card
 have hG:∀ (γ:Gam P) (c:ℕ),∃ n ν,Wn P n (some (P.sF (pre γ.1 c))) (toR (γ.1 c).2) ν:=
  fun γ c=>(γ.2 c).2
 choose nn μ hμ using hG
 let D:PD:=PD.mk F.card n0 (fun b=>a (e b)) (fun _=>n0) (fun _=>M) (fun _=>K)
  (fun b=>pre (e b).1 K') (fun b=>toR ((e b).1 K').2) (fun b c=>μ (e b) c)
 have hSyn:D.Syn P:={
  N_le:=by
   show F.card≤ n0+1
   rw [hn0]; exact Nat.le_succ_of_le (le_max_left _ _)
  a_le:=fun b hb=>ha _ (he b hb)
  lo_ge:=fun b _=>le_rfl
  node:=fun b _=>((e b).2 K').1
  r_le:=fun b _=>by
   show K≤(pre (e b).1 K').length
   rw [aax_]; exact hKK'
  r_end:=fun b hb=>by
   show endAt (pre (e b).1 K') K≤ n0
   rw [aib_ _ hKK',hn0]
   exact le_trans (Finset.le_sup (f:=fun γ:Gam P=>endAt (pre γ.1 K) K) (he b hb))
    (le_max_right _ _)
  inc:=fun b hb b' hb' hne=>by
   show ¬ (pre (e b).1 K').take K <+: (pre (e b').1 K').take K
   rw [acw_ _ _ _ hKK',acw_ _ _ _ hKK']
   intro hpre
   have:=hpre.eq_of_length (by rw [aax_,aax_])
   exact hK (e b) (he b hb) (e b') (he b' hb') (hinj b hb b' hb' hne) K le_rfl this
  last:=fun b _ i hi=>by
   show endAt (pre (e b).1 K') (pre (e b).1 K').length≤ i
   have hE:=(((e b).2 (K'+1)).1).1
   have h1:=(hE K' (by rw [aax_]; omega)).2 i
    (by rw [afh_ _ (Nat.lt_succ_self K')]; exact hi)
   rw [aax_,← aib_ _ (Nat.le_succ K')]
   exact h1.1 }
 have hMem:∀ b< D.N,∀ c≤(D.h b).length,∃ n,
   Wn P n (some (P.sF ((D.h b).take c))) (pc (D.h b) (D.φ b) c) (D.μ b c):=by
  intro b _ c hc
  have hc':c≤ K':=by
   have h2:c≤(pre (e b).1 K').length:=hc
   rwa [aax_] at h2
  show ∃ n,Wn P n (some (P.sF ((pre (e b).1 K').take c)))
   (pc (pre (e b).1 K') (toR ((e b).1 K').2) c) (μ (e b) c)
  rw [acw_ _ _ _ hc',aic_ _ hc']
  exact ⟨nn (e b) c,hμ (e b) c⟩
 obtain ⟨n1,hn1⟩:=acq_ hSyn hMem
 have hval:=hx D.val ⟨n1,none,D.mass,hn1⟩
 have hcrx:cr n0 M x=x:=by
  apply adh_
  intro i hi
  refine ⟨hxs i hi,?_⟩
  have h3:i+1≤ x.support.sup (· + 1):=Finset.le_sup (f:=(· + 1)) hi
  omega
 have hpair:pair D.val x=∑ b∈Finset.range F.card,a (e b)* brVal (e b).1 x:=by
  show pair (∑ b∈Finset.range F.card,a (e b)• cr n0 M (pathVal (pre (e b).1 K')
   (toR ((e b).1 K').2))) x=_
  rw [aab_,aai_]
  refine Finset.sum_congr rfl (fun b _=>?_)
  rw [aaf_,aab_,aa6_,hcrx,aoa_ (e b).2 x hMK']
 rw [hsum,← hpair]
 exact hval
theorem aoc_ {P:Par} (b:Gam P→ StrongDual ℝ (normedBy (aaa_ P)))
  (hb:∀ p x,b p (vec (aaa_ P) x)=brVal p.1 x)
  (F:Finset (Gam P)) (a:Gam P→ℝ) (ha:∀ γ∈F,|a γ|≤1):
  ∃ n:ℕ,‖(∑ γ∈F,a γ• b γ) -
   dualProj (normingProj (aaa_ P) n) (∑ γ∈F,a γ• b γ)‖≤1:=by
 classical
 obtain ⟨n,hn⟩:∃ n:ℕ,∀ x:Arr,InBall (WW P) x→(∀ i∈x.support,n≤ i)→
  |∑ γ∈F,a γ* brVal γ.1 x|≤1:=aob_ F a ha
 refine ⟨n,ajb_ (aaa_ P) aem_ _ n zero_le_one ?_⟩
 intro x hx hxs
 have hval:(∑ γ∈F,a γ• b γ) (vec (aaa_ P) x)=∑ γ∈F,a γ* brVal γ.1 x:=by
  simp [hb]
 rw [hval]
 exact hn x hx hxs
theorem aod_ {W:Set (ℕ →₀ ℝ)} (hW:IsNorming W) (i:ℕ):
  coordFn hW i∈coordDual (normingProj hW) (abv_ hW):=by
 have he:dualProj (normingProj hW (i+1)) (coordFn hW i)=coordFn hW i:=by
  apply aeb_ hW
  intro k
  rw [aed_,add_]
  split_ifs with hk
  ·rfl
  ·rw [map_zero,acg_,Finsupp.single_apply,if_neg (by omega)]
 rw [← he]
 exact ada_ (acb_ hW) (abv_ hW) _ _
open Pointwise in
theorem aoe_ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Pr:ℕ→ E →L[ℝ] E) (hPr:∀ n,‖Pr n‖≤1) (cf:ℕ→ StrongDual ℝ E)
  (hcf:∀ i,cf i∈coordDual Pr hPr) {Γ:Type*}
  (b:Γ→ StrongDual ℝ E) (g:StrongDual ℝ E) (hg:‖g‖≤1)
  (hcore:∀ Φ:StrongDual ℝ E →ₗ[ℝ] ℝ,(∀ g,|Φ g|≤‖g‖)→
   (∀ η:ℝ,0<η→∃ g,‖g‖≤1∧1 - η≤Φ g)→
   (∀ i,Φ (cf i)=0)→¬ ∀ F:Finset Γ,∑ p∈F,|Φ (b p)|≤3/4):
  ∃ (F:Finset Γ) (a:Γ→ℝ) (n:ℕ),(∀ γ,|a γ|≤1)∧
   ‖(g - ∑ γ∈F,a γ• b γ) - dualProj (Pr n) (g - ∑ γ∈F,a γ• b γ)‖≤1/2:=by
 classical
 by_contra H
 push_neg at H
 let A:Set (StrongDual ℝ E):=
  {k | ∃ (F:Finset Γ) (a:Γ→ℝ),(∀ γ,|a γ|≤1)∧k=∑ γ∈F,a γ• b γ}
 have hA:Convex ℝ A:=by
  rintro _ ⟨F1,a1,ha1,rfl⟩ _ ⟨F2,a2,ha2,rfl⟩ s t hs ht hst
  refine ⟨F1 ∪ F2,fun γ=>s*(if γ∈F1 then a1 γ else 0) +
   t*(if γ∈F2 then a2 γ else 0),?_,?_⟩
  ·intro γ
   have h1:|(if γ∈F1 then a1 γ else 0)|≤1:=by
    split_ifs
    ·exact ha1 γ
    ·simp
   have h2:|(if γ∈F2 then a2 γ else 0)|≤1:=by
    split_ifs
    ·exact ha2 γ
    ·simp
   calc _≤|s*(if γ∈F1 then a1 γ else 0)| +|t*(if γ∈F2 then a2 γ else 0)|:=
         abs_add_le _ _
    _=s*|(if γ∈F1 then a1 γ else 0)| + t*|(if γ∈F2 then a2 γ else 0)|:=by
     rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]
    _≤ s*1+ t*1:=by gcongr
    _=1:=by linarith
  ·simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,ite_smul,
    zero_smul]
   rw [Finset.sum_ite_mem,Finset.sum_ite_mem,Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right]
 have hdisj:Disjoint (Metric.ball g (1/4))
   (A+(coordDual Pr hPr:Set (StrongDual ℝ E))):=by
  rw [Set.disjoint_left]
  rintro k hk ⟨_,⟨F,a,ha,rfl⟩,j,hj,rfl⟩
  rw [Metric.mem_ball] at hk
  change dist ((∑ γ∈F,a γ• b γ)+ j) g<1/4 at hk
  rw [dist_eq_norm] at hk
  obtain ⟨e,he⟩:∃ e,e=g - (∑ γ∈F,a γ• b γ) - j:=⟨_,rfl⟩
  have hke:‖e‖<1/4:=by
   have:e = -((∑ γ∈F,a γ• b γ)+ j - g):=by rw [he]; abel
   rw [this,norm_neg]; exact hk
  have hj':=ac9_.1 hj
  rw [Metric.tendsto_atTop] at hj'
  obtain ⟨n,hn⟩:=hj' (1/2 - 2*‖e‖) (by linarith)
  have h1:=hn n le_rfl
  rw [dist_eq_norm] at h1
  have h2:=H F a n ha
  have h3:=ad8_ (hPr n) e
  have hsplit:(g - ∑ γ∈F,a γ• b γ) -
    dualProj (Pr n) (g - ∑ γ∈F,a γ• b γ)
    = -(dualProj (Pr n) j - j)+(e - dualProj (Pr n) e):=by
   have:g - ∑ γ∈F,a γ• b γ=j+ e:=by rw [he]; abel
   rw [this,map_add]; abel
  rw [hsplit] at h2
  have h4:=norm_add_le (-(dualProj (Pr n) j - j))
   (e - dualProj (Pr n) e)
  have h5:=norm_sub_le e (dualProj (Pr n) e)
  rw [norm_neg] at h4
  linarith
 obtain ⟨f,u,hfs,hft⟩:=geometric_hahn_banach_open (convex_ball g (1/4))
  Metric.isOpen_ball (hA.add (Submodule.convex _)) hdisj
 have hA0:(0:StrongDual ℝ E)∈A:=⟨∅,0,by simp,by simp⟩
 have hgu:f g< u:=hfs g (Metric.mem_ball_self (by norm_num))
 have hu0:u≤0:=by
  have:=hft 0 ⟨0,hA0,0,Submodule.zero_mem _,by simp⟩
  simpa using this
 have hfQ:∀ j∈coordDual Pr hPr,f j=0:=by
  intro j hj
  by_contra hne
  have:=hft (((u - 1)/ f j)• j) ⟨0,hA0,((u - 1)/ f j)• j,
   Submodule.smul_mem _ _ hj,by simp⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne] at this
  linarith
 have hfA:∀ (F:Finset Γ) (a:Γ→ℝ),(∀ γ,|a γ|≤1)→
   u≤ f (∑ γ∈F,a γ• b γ):=by
  intro F a ha
  exact hft _ ⟨_,⟨F,a,ha,rfl⟩,0,Submodule.zero_mem _,add_zero _⟩
 have hball:∀ y,‖y‖<1/4→ f y< u - f g:=by
  intro y hy
  have:=hfs (g+ y) (by rw [Metric.mem_ball,dist_eq_norm]; simpa using hy)
  rw [map_add] at this
  linarith
 have hnorm:‖f‖≤4*(u - f g):=by
  by_contra hc
  push_neg at hc
  obtain ⟨x,hx1,hx2⟩:=f.exists_lt_apply_of_lt_opNorm hc
  rw [Real.norm_eq_abs] at hx2
  rcases le_or_gt 0 (f x) with hpos | hneg
  ·have h:=hball ((1/4:ℝ)• x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<1/4)]
    linarith)
   rw [map_smul,smul_eq_mul] at h
   rw [abs_of_nonneg hpos] at hx2
   linarith
  ·have h:=hball ((-1/4:ℝ)• x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_neg (by norm_num:(-1/4:ℝ)<0)]
    linarith)
   rw [map_smul,smul_eq_mul] at h
   rw [abs_of_neg hneg] at hx2
   linarith
 have hf0:0<‖f‖:=by
  rcases (norm_nonneg f).eq_or_lt with h | h
  ·exfalso
   have h1:|f g|≤‖f‖*‖g‖:=by
    have:=f.le_opNorm g
    rwa [Real.norm_eq_abs] at this
   rw [← h,zero_mul] at h1
   have h2:=neg_le_abs (f g)
   linarith
  ·exact h
 obtain ⟨Φ,hΦdef⟩:∃ Φ:StrongDual ℝ E →ₗ[ℝ] ℝ,∀ y,Φ y=‖f‖⁻¹* f y:=
  ⟨((‖f‖⁻¹• f:StrongDual ℝ (StrongDual ℝ E)):StrongDual ℝ E →ₗ[ℝ] ℝ),
    fun y=>by simp⟩
 apply hcore Φ
 ·intro y
  rw [hΦdef,abs_mul,abs_inv,abs_of_pos hf0,inv_mul_le_iff₀ hf0]
  have:=f.le_opNorm y
  rwa [Real.norm_eq_abs] at this
 ·intro η hη
  obtain ⟨x,hx1,hx2⟩:=f.exists_lt_apply_of_lt_opNorm
   (show ‖f‖*(1 - η)<‖f‖ by nlinarith)
  rw [Real.norm_eq_abs] at hx2
  rcases le_or_gt 0 (f x) with hpos | hneg
  ·refine ⟨x,hx1.le,?_⟩
   rw [abs_of_nonneg hpos] at hx2
   rw [hΦdef,le_inv_mul_iff₀ hf0]
   linarith
  ·refine ⟨-x,by rw [norm_neg]; exact hx1.le,?_⟩
   rw [abs_of_neg hneg] at hx2
   rw [hΦdef,map_neg,le_inv_mul_iff₀ hf0]
   linarith
 ·intro i
  rw [hΦdef,hfQ _ (hcf i),mul_zero]
 ·intro F
  have:=hfA F (fun γ=>if 0≤ f (b γ) then -1 else 1) (fun γ=>by split_ifs <;> simp)
  simp only [map_sum,map_smul,smul_eq_mul] at this
  have hterm:∀ γ,(if 0≤ f (b γ) then (-1:ℝ) else 1)* f (b γ) = -|f (b γ)|:=by
   intro γ
   split_ifs with h
   ·rw [abs_of_nonneg h]; ring
   ·rw [abs_of_neg (not_le.1 h)]; ring
  rw [Finset.sum_congr rfl (fun γ _=>hterm γ),Finset.sum_neg_distrib] at this
  have hΦb:∀ p,|Φ (b p)|=‖f‖⁻¹*|f (b p)|:=by
   intro p
   rw [hΦdef,abs_mul,abs_inv,abs_of_pos hf0]
  rw [Finset.sum_congr rfl (fun p _=>hΦb p),← Finset.mul_sum,inv_mul_le_iff₀ hf0]
  have hfg : -(f g)≤‖f‖:=by
   have h1:|f g|≤‖f‖*‖g‖:=by
    have:=f.le_opNorm g
    rwa [Real.norm_eq_abs] at this
   have h2:=neg_le_abs (f g)
   have h3:‖f‖*‖g‖≤‖f‖:=mul_le_of_le_one_right (norm_nonneg f) hg
   linarith
  linarith
theorem aof_ {P:Par} (b:Gam P→ StrongDual ℝ (normedBy (aaa_ P)))
  (hb:∀ p x,b p (vec (aaa_ P) x)=brVal p.1 x)
  (g:StrongDual ℝ (normedBy (aaa_ P))) (hg:‖g‖≤1):
  ∃ (F:Finset (Gam P)) (a:Gam P→ℝ) (n:ℕ),(∀ γ,|a γ|≤1)∧
   ‖(g - ∑ γ∈F,a γ• b γ) -
     dualProj (normingProj (aaa_ P) n) (g - ∑ γ∈F,a γ• b γ)‖≤1/2:=
 aoe_ (normingProj (aaa_ P)) (abv_ (aaa_ P))
  (coordFn (aaa_ P)) (aod_ (aaa_ P)) b g hg
  (fun Φ h1 h2 h3=>core3 b hb Φ h1 h2 h3)
theorem final_main:
  ∃ (X:Type) (_:NormedAddCommGroup X) (_:NormedSpace ℝ X) (_:CompleteSpace X),
   ¬ FiniteDimensional ℝ X∧
   ¬ HasBoundedlyCompleteBasicSequence X∧
   ¬ HasBoundedlyCompleteBasicSequence (StrongDual ℝ X):=by
 obtain ⟨P⟩:=am2_
 choose b hb using fun p:Gam P=>an0_ p.2
 exact aja_ (aaa_ P) (ans_ P) (any_ P) b
  (fun F a ha=>aoc_ b hb F a ha) (fun g hg=>aof_ b hb g hg)
end FinalMod
end OMA.S_mo_480495
open OMA.S_mo_480495
theorem OMA.solution:type_of% @OMA.S_mo_480495.main:=
 OMA.S_mo_480495.final_main

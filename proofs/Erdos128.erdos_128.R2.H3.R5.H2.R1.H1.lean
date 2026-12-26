import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # The structural dichotomy behind the four-negative finite reduction

Independent-neighborhood Schur tests bound the number of short distinguishing
coordinates. A twin-free core with degree at least seven realizes seven
corners of a three-dimensional cube; its contact masks produce the fifteen
explicit sites. If every degree is at most six, the independent-center
cover bounds the core by forty. All inertia counts refer to the real
adjacency matrix, rather than a Boolean surrogate. -/
-- Credit: @damred
namespace Erdos128FourCore25
-- ErdosSpectralForm
section
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem qeval (A:Matrix V V ℝ)(x:V→ℝ):A.toQuadraticForm' x=x ⬝ᵥ A *ᵥ x:=by
 rw[Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
theorem negative_eigenvalue_count (A:Matrix V V ℝ)(h:A.IsHermitian):
 sigNeg A.toQuadraticForm'={i|h.eigenvalues i<0}.ncard:=by
 let U:Matrix V V ℝ:=h.eigenvectorUnitary
 have starU:star U=U.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial U
 have inv1:Uᵀ*U=1:=by rw[←starU];exact Unitary.coe_star_mul_self h.eigenvectorUnitary
 have inv2:U*Uᵀ=1:=by rw[←starU];exact Unitary.coe_mul_star_self h.eigenvectorUnitary
 let isom:(V→ℝ)≃ₗ[ℝ](V→ℝ):=LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
   (by rw[←Matrix.mulVecLin_mul,inv2];simp) (by rw[←Matrix.mulVecLin_mul,inv1];simp)
 have diag:Uᵀ*A*U=diagonal h.eigenvalues:=by
   have e:=h.conjStarAlgAut_star_eigenvectorUnitary
   rw[Unitary.conjStarAlgAut_star_apply]at e
   simpa only[←starU,RCLike.ofReal_real_eq_id,Function.id_comp] using e
 let w:=weightedSumSquares ℝ h.eigenvalues
 have ident:w.IsometryEquiv A.toQuadraticForm':=
  {toLinearEquiv:=isom
   map_app':=by
    intro x
    change A.toQuadraticForm' (U*ᵥ x)=w x
    rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec U x (A*ᵥ (U*ᵥ x)),mulVec_mulVec,mulVec_mulVec,diag]
    unfold w;rw[weightedSumSquares_apply];unfold dotProduct
    apply sum_congr rfl;intro i _
    simp only[Matrix.mulVec_diagonal,smul_eq_mul];ring}
 exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨ident.symm⟩
end ErdosSparseInertia
end

-- ErdosSpectralWitness
section
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem countWitness {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(hn:∀x:Fin k→ℝ,x≠0→ A.toQuadraticForm' (L x)<0):
 k≤{i|h.eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have inj:Function.Injective L:=by
   intro x y he
   by_contra ne
   have n:=hn (x-y) (sub_ne_zero.mpr ne)
   rw[map_sub,he,sub_self,map_zero]at n
   exact lt_irrefl _ n
 let B:=LinearEquiv.ofInjective L inj
 have dim:Module.finrank ℝ (LinearMap.range L)=k:=by
   rw[←B.finrank_eq,Module.finrank_pi,Fintype.card_fin]
 have ok:((-A.toQuadraticForm').restrict (LinearMap.range L)).PosDef:=by
  intro x hx;obtain ⟨z,hz⟩:=x.2
  have nz:z≠0:=by
   intro e;rw[e,map_zero]at hz;exact hx (Subtype.ext hz.symm)
  change 0< -A.toQuadraticForm' x.val
  rw[←hz];exact neg_pos.mpr (hn z nz)
 rw[←dim];exact le_sigNeg_of_negDef A.toQuadraticForm' ok
theorem formCongr {k:Type*}[Fintype k][DecidableEq k](A:Matrix V V ℝ)(B:Matrix V k ℝ)(x:k→ℝ):
 A.toQuadraticForm' (B *ᵥ x)=x ⬝ᵥ (Bᵀ*A*B) *ᵥ x:=by
 rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec B x (A*ᵥ (B*ᵥ x)),mulVec_mulVec,mulVec_mulVec]
theorem countMatrix {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(B:Matrix V (Fin k) ℝ)
 (hn:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Bᵀ*A*B) *ᵥ x<0):k≤{i|h.eigenvalues i<0}.ncard:=by
 apply countWitness A h B.mulVecLin
 intro x hx;simpa only[Matrix.mulVecLin_apply,formCongr] using hn x hx
end ErdosSparseInertia
end

-- ErdosIsotropicCross
section
namespace ErdosIsotropicCross
open Matrix Finset ErdosSparseInertia
variable {V:Type*}[Fintype V][DecidableEq V]{k:ℕ}
theorem lower(A:Matrix V V ℝ)(h:A.IsHermitian)(X Y:Matrix V (Fin k) ℝ)
 (xx:Xᵀ*A*X=0)(xy:Xᵀ*A*Y=1):k≤{i|h.eigenvalues i<0}.ncard:=by
 have sy:Aᵀ=A:=by rw[←conjTranspose_eq_transpose_of_trivial,h.eq]
 have yx:Yᵀ*A*X=1:=by
  calc
   _=(Xᵀ*A*Y)ᵀ:=by simp only[Matrix.transpose_mul,Matrix.transpose_transpose,sy,Matrix.mul_assoc]
   _=_:=by rw[xy,Matrix.transpose_one]
 let L:=Yᵀ*A*Y+1
 have sl:Lᵀ=L:=by simp only[L,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,sy,Matrix.transpose_transpose,Matrix.mul_assoc]
 have e1:(X*L)ᵀ*A*Y=L:=by
  calc
   _=Lᵀ*(Xᵀ*A*Y):=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   _=_:=by rw[xy,Matrix.mul_one,sl]
 have e2:Yᵀ*A*(X*L)=L:=by rw[←Matrix.mul_assoc,yx,Matrix.one_mul]
 have e3:(X*L)ᵀ*A*(X*L)=0:=by
  calc
   _=Lᵀ*(Xᵀ*A*X)*L:=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   _=_:=by rw[xx,Matrix.mul_zero,Matrix.zero_mul]
 let W:=Y+Y-X*L
 have gram:Wᵀ*A*W= -(1+1+1+1):=by
  simp only[W,Matrix.transpose_sub,Matrix.transpose_add,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,e1,e2,e3]
  dsimp only[L]
  abel
 apply countMatrix A h W
 intro x nz;rw[gram]
 have sq:0<x ⬝ᵥ x:=by
  obtain ⟨i,hi⟩:∃i,x i≠0:=by by_contra! h;exact nz (funext h)
  exact sum_pos' (fun j _=>mul_self_nonneg (x j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
 simp only[Matrix.neg_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_neg,dotProduct_add]
 linarith only[sq]
def E(e:Fin k→ V):Matrix V (Fin k) ℝ:=fun x i=>if x=e i then 1 else 0
theorem cross(A:Matrix V V ℝ)(e f:Fin k→ V):(E e)ᵀ*A*E f=A.submatrix e f:=by
 ext i j;simp [E,Matrix.mul_apply,Matrix.transpose_apply,mul_ite,ite_mul]
end ErdosIsotropicCross
end

-- ErdosPrivateCoordinates
section
namespace ErdosPrivateCoordinates
open Matrix Finset SimpleGraph ErdosIsotropicCross
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]{k:ℕ}
noncomputable abbrev index:ℕ:={i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard
theorem noneBlock(u v:Fin k→ V)(no:∀i j,¬G.Adj (u i) (v j)):(E u)ᵀ*(G.adjMatrix ℝ)*E v=0:=by
 rw[cross];ext i j;simp [SimpleGraph.adjMatrix_apply,no]
theorem privateHits(u t:Fin k→ V)(ind:∀i j,¬G.Adj (u i) (u j))
 (pr:∀i j,G.Adj (u i) (t j) ↔ i=j):k≤ index G:=by
 apply ErdosIsotropicCross.lower _ (G.isHermitian_adjMatrix ℝ) (E u) (E t) (noneBlock G u u ind)
 rw[cross];ext i j;simp [SimpleGraph.adjMatrix_apply,pr,Matrix.one_apply]
theorem differences(a b t:Fin k→ V)(aa:∀i j,¬G.Adj (a i) (a j))(ab:∀i j,¬G.Adj (a i) (b j))(bb:∀i j,¬G.Adj (b i) (b j))
 (hit:∀i,G.Adj (a i) (t i) ∧ ¬G.Adj (b i) (t i)) (off:∀i j,i≠j → (G.Adj (a i) (t j) ↔ G.Adj (b i) (t j))):k≤ index G:=by
 apply ErdosIsotropicCross.lower _ (G.isHermitian_adjMatrix ℝ) (E a-E b) (E t)
 · have ba:=noneBlock G b a (fun i j e=>ab j i e.symm)
   simp only[Matrix.transpose_sub,Matrix.sub_mul,Matrix.mul_sub,noneBlock G a a aa,noneBlock G a b ab,noneBlock G b b bb,ba,sub_zero]
 · rw[Matrix.transpose_sub,Matrix.sub_mul,Matrix.sub_mul,cross,cross]
   ext i j;by_cases eq:i=j
   · subst j;simp [SimpleGraph.adjMatrix_apply,(hit i).1,(hit i).2]
   · simp [SimpleGraph.adjMatrix_apply,eq,off i j eq]
end ErdosPrivateCoordinates
end

-- ErdosIsotropicInterpolation
section
namespace ErdosIsotropicInterpolation
open Matrix Finset SimpleGraph ErdosIsotropicCross ErdosPrivateCoordinates
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem lowerAny {I:Type*}[Fintype I][DecidableEq I](u v:I→ V)(ind:∀i j,¬G.Adj (u i) (u j))
 (non:IsUnit ((G.adjMatrix ℝ).submatrix u v).det):Fintype.card I ≤ index G:=by
 classical
 let e:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
 let M:Matrix I I ℝ:=(G.adjMatrix ℝ).submatrix u v
 let D:=(M⁻¹).submatrix e e
 apply lower _ (G.isHermitian_adjMatrix ℝ) (E (u∘e)) (E (v∘e)*D)
 · exact noneBlock G _ _ (fun i j=>ind _ _)
 · rw[←Matrix.mul_assoc, cross]
   change M.submatrix e e * (M⁻¹).submatrix e e=1
   rw[Matrix.submatrix_mul_equiv,M.mul_nonsing_inv non,Matrix.submatrix_one_equiv]
noncomputable def inter{I:Type*}[Fintype I](Y:Matrix Unit I ℝ)(K:Matrix I I ℝ)(Z:Matrix I Unit ℝ):ℝ:=(Y*K*Z) () ()
theorem interpolate {I:Type*}[Fintype I][DecidableEq I](p t:I→ V)(K:Matrix I I ℝ)
 (inv:((G.adjMatrix ℝ).submatrix p t)*K=1)(ind:∀i j,¬G.Adj (p i) (p j))(cap:index G≤ Fintype.card I)
 (x y:V)(off:∀i,¬G.Adj x (p i)):
 (G.adjMatrix ℝ) x y=inter ((G.adjMatrix ℝ).submatrix (fun _:Unit=>x) t) K ((G.adjMatrix ℝ).submatrix p (fun _:Unit=>y)):=by
 classical
 let Q:=G.adjMatrix ℝ
 let M:=Q.submatrix p t
 let B:=Q.submatrix (fun _:Unit=>x) t
 let C:=Q.submatrix p (fun _:Unit=>y)
 let Z:=Q.submatrix (fun _:Unit=>x) (fun _:Unit=>y)
 let a:Unit⊕I→ V:=Sum.elim (fun _=>x) p
 let b:Unit⊕I→ V:=Sum.elim (fun _=>y) t
 have hM:IsUnit M.det:=Matrix.isUnit_det_of_right_inverse inv
 let _ :Invertible M:=(M.isUnit_iff_isUnit_det.mpr hM).invertible
 have ik:⅟ M=K:=by calc
  _=⅟ M*(M*K):=by rw[inv,Matrix.mul_one]
  _=K:=by rw[←Matrix.mul_assoc,invOf_mul_self,Matrix.one_mul]
 have form:Q.submatrix a b=fromBlocks Z B C M:=by ext (i|i) (j|j) <;> rfl
 have indep:∀i j,¬G.Adj (a i) (a j):=by
  intro i j;cases i with
  | inl i=>cases j with
    | inl j=>exact G.loopless.irrefl x
    | inr j=>exact off j
  | inr i=>cases j with
    | inl j=>exact fun he=>off i he.symm
    | inr j=>exact ind i j
 by_contra neq
 have hb:IsUnit (Q.submatrix a b).det:=by
  rw[form,det_fromBlocks₂₂,ik,Matrix.det_unique (Z-B*K*C)]
  apply hM.mul;apply isUnit_iff_ne_zero.mpr
  change Q x y-(B*K*C) () ()≠0;exact sub_ne_zero.mpr neq
 have hh:=lowerAny G a b indep hb
 simp only[Fintype.card_sum,Fintype.card_unit]at hh;omega
end ErdosIsotropicInterpolation
end

-- ErdosFiniteObstruction
section
namespace ErdosFiniteObstruction
open Matrix
def cell (a:Array ℕ)(i j:ℕ):Bool:=(a[i]?.getD 0).testBit j
def mat(n:ℕ)(a:Array ℕ):Matrix (Fin n) (Fin n) ℤ:=fun i j=>if cell a i.val j.val then 1 else 0
def ar(n m:ℕ)(a:Array (Array ℤ)):Matrix (Fin n) (Fin m) ℤ:=fun i j=>((a[i.val]?.getD #[])[j.val]?.getD 0)
def vals(n:ℕ)(a:Array ℤ)(i:Fin n):ℤ:=a[i.val]?.getD 0
def Gram (n:ℕ)(a:Array ℕ):Prop:=∃W:Matrix (Fin n) (Fin 5) ℤ, ∃d:Fin 5→ℤ,
 (∀j,0<d j) ∧ Wᵀ*mat n a*W=diagonal (fun j=> -d j)
def InvertibleMask(a:Array ℕ):Prop:=∃D:Matrix (Fin 5) (Fin 5) ℤ,∃d:ℤ,0<d ∧ mat 5 a*D=d • (1:Matrix (Fin 5) (Fin 5) ℤ)
def Border(n:ℕ)(a:Array ℕ):Prop:=∃(e f:Fin 5→ Fin n)(b:Array ℕ), InvertibleMask b ∧
 (∀i j,cell a (e i).val (e j).val=false) ∧ (∀i j,cell a (f i).val (e j).val=cell b i.val j.val)
def Bad(n:ℕ)(a:Array ℕ):Prop:=Border n a ∨ Gram n a
end ErdosFiniteObstruction
end

-- ErdosPuncturedCube
section
namespace ErdosPuncturedCube
open Matrix Finset ErdosFiniteObstruction
def anchor(d:Fin 8)(i:Fin 4):Fin 8:=((#[#[7,6,5,3],#[6,7,4,2],#[5,4,7,1],#[4,5,6,0],#[3,2,1,7],#[2,3,0,6],#[1,0,3,5],#[0,1,2,4]]:Array (Array (Fin 8)))[d.val]?.getD #[])[i.val]?.getD 0
def inv(d:Fin 8):Matrix (Fin 4) (Fin 4) ℤ:=ar 4 4 ((#[#[#[-2,1,1,1],#[1,-1,0,0],#[1,0,-1,0],#[1,0,0,-1]],#[#[-1,0,1,1],#[-1,1,0,0],#[1,0,-1,0],#[1,0,0,-1]],#[#[-1,1,0,1],#[1,-1,0,0],#[-1,0,1,0],#[1,0,0,-1]],#[#[0,0,0,1],#[-1,1,0,0],#[-1,0,1,0],#[1,0,0,-1]],#[#[-1,1,1,0],#[1,-1,0,0],#[1,0,-1,0],#[-1,0,0,1]],#[#[0,0,1,0],#[-1,1,0,0],#[1,0,-1,0],#[-1,0,0,1]],#[#[0,1,0,0],#[1,-1,0,0],#[-1,0,1,0],#[-1,0,0,1]],#[#[1,0,0,0],#[-1,1,0,0],#[-1,0,1,0],#[-1,0,0,1]]]:Array (Array (Array ℤ)))[d.val]?.getD #[])
def bit(z:Fin 16)(j:Fin 4):ℤ:=if z.val.testBit j.val then 1 else 0
def word(m:Fin 8):Fin 16:=⟨1+2*m.val,by omega⟩
def basis(d:Fin 8):Matrix (Fin 4) (Fin 4) ℤ:=fun i j=>bit (word (anchor d i)) j
def vrow(z:Fin 16):Matrix Unit (Fin 4) ℤ:=fun _ i=>bit z i
def vcol(b:Fin 16):Matrix (Fin 4) Unit ℤ:=fun i _=>bit b i
def ival(d:Fin 8)(z b:Fin 16):ℤ:=(vrow z*inv d*vcol b) () ()
def encode(f:Fin 4→ Bool):Fin 16:=⟨(f 0).toNat+2*(f 1).toNat+4*(f 2).toNat+8*(f 3).toNat,by have a:=Bool.toNat_le (f 0);have b:=Bool.toNat_le (f 1);have c:=Bool.toNat_le (f 2);have d:=Bool.toNat_le (f 3);omega⟩
def eval(z:Fin 16)(l:Fin 8):ℤ:=if l.val=0 then 0 else if l.val=1 then bit z 0 else
 let k:Fin 4:=⟨1+(l.val-2)/2,by omega⟩;if l.val%2=0 then bit z k else bit z 0-bit z k
def typeCode(d l:Fin 8):Fin 16:=encode (fun i=>decide (eval (word (anchor d i)) l=1))
def Lit(l:Fin 8):Fin 15:=((#[0,0,2,1,4,3,6,5]:Array (Fin 15))[l.val]?.getD 0)
def Word(z:Fin 16):Fin 15:=⟨7+z.val/2,by omega⟩
def target:Array ℕ:=#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]
def entry(d:Fin 8)(i j:Fin 4):ℤ:=(basis d*inv d) i j
def unit(d:Fin 8):Prop:=∀i j:Fin 4,entry d i j=if i=j then (1:ℤ) else 0
instance(d:Fin 8):Decidable (unit d):=by unfold unit;infer_instance
def hull(d:Fin 8):Prop:=∀b:Fin 16,(∀m:Fin 8,m≠d → ival d (word m) b=0 ∨ ival d (word m) b=1) → ∃l:Fin 8,typeCode d l=b
instance(d:Fin 8):Decidable (hull d):=by unfold hull;infer_instance
def linear(d:Fin 8):Prop:=∀z:Fin 16,∀l:Fin 8,ival d z (typeCode d l)=eval z l
instance(d:Fin 8):Decidable (linear d):=by unfold linear;infer_instance
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem bits:∀(f:Fin 4→ Bool)(i:Fin 4),(encode f).val.testBit i.val=f i:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem restore:∀m:Fin 16,encode (fun i=>m.val.testBit i.val)=m:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem absent:∀d i,anchor d i≠d:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem coord:∀(m:Fin 8)(i:Fin 3),(word m).val.testBit i.succ.val=m.val.testBit i.val:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem z1:∀m:Fin 8,(word m).val.testBit 0=true:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem zeroAt:∀(d l:Fin 8),typeCode d l=0 ↔ l=0:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem zeroHit:∀z l,eval z l=1 → cell target (Word z).val (Lit l).val=true:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem anti:∀(d l k:Fin 8),l≠0→ k≠0→(∀m:Fin 8,m≠d → ¬(eval (word m) l=1 ∧ eval (word m) k=1)) → cell target (Lit l).val (Lit k).val=true:=by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem symm:∀i j:Fin 15,cell target i.val j.val=cell target j.val i.val:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosP10
section
namespace ErdosSparseInertia
open Finset Matrix
def pathZ(i j:Fin 10):ℤ:=if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0
def witnessZ(i:Fin 10)(k:Fin 5):ℤ:=if i.val%2=0 then (if i.val/2=k.val then 1 else 0)
 else if k.val ≤ i.val/2 then (if (i.val/2-k.val)%2=0 then -1 else 1) else 0
def P:Matrix (Fin 10) (Fin 10) ℤ:=pathZ
def W:Matrix (Fin 10) (Fin 5) ℤ:=witnessZ
theorem finiteCertificate:W.transpose*P*W=diagonal (fun _:Fin 5=>(-2:ℤ)):=by decide +kernel
def realMat {n m:Type*}(A:Matrix n m ℤ):Matrix n m ℝ:=fun i j=>(A i j:ℝ)
theorem realMul {m n o:Type*}[Fintype n](X:Matrix m n ℤ)(Y:Matrix n o ℤ):realMat (X*Y)=realMat X*realMat Y:=by
 ext i j;simp [realMat,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
theorem realCert:(realMat W).transpose*realMat P*realMat W=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
 have h:=congrArg realMat finiteCertificate
 rw[realMul,realMul]at h
 change (realMat W).transpose*realMat P*realMat W=realMat (diagonal (fun _:Fin 5=>(-2:ℤ))) at h
 refine h.trans ?_
 ext i j;by_cases eq:i=j <;> simp [realMat,Matrix.diagonal,eq]
variable {V:Type*} [Fintype V] [DecidableEq V]
def columns{n:ℕ}(e:Fin n→ V):Matrix V (Fin n) ℝ:=fun v i=>if v=e i then 1 else 0
theorem principal{n:ℕ}(e:Fin n→ V)(A:Matrix V V ℝ):
 (columns e).transpose*A*columns e=A.submatrix e e:=by
 ext i j;simp [Matrix.mul_apply,columns,Matrix.transpose_apply,mul_ite,ite_mul]
theorem neg2(x:Fin 5→ℝ)(hx:x≠0):x ⬝ᵥ (diagonal (fun _:Fin 5=>(-2:ℝ))) *ᵥ x<0:=by
 have ne:∃i,x i≠0:=by by_contra! h;exact hx (funext h)
 obtain ⟨i,hi⟩:=ne
 have gt:0<∑j,x j^2:=sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
 have eq:x ⬝ᵥ diagonal (fun _:Fin 5=>(-2:ℝ)) *ᵥ x=(-2)*∑j,x j^2:=by
  unfold dotProduct;rw[mul_sum];apply sum_congr rfl;intro j _
  rw[mulVec_diagonal];ring
 rw[eq];linarith
theorem path10_count(A:Matrix V V ℝ)(h:A.IsHermitian)(e:Fin 10→ V)(ind:A.submatrix e e=realMat P):
 5≤{i|h.eigenvalues i<0}.ncard:=by
 let J:=columns e
 let B:=realMat W
 apply countMatrix A h (J*B)
 intro x hx
 have pc:Jᵀ*A*J=realMat P:=(principal e A).trans ind
 have cert:(J*B)ᵀ*A*(J*B)=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
  have e:=congrArg (fun M=>Bᵀ*M*B) pc
  have t:(J*B)ᵀ*A*(J*B)=Bᵀ*realMat P*B:=by simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using e
  exact t.trans realCert
 rw[cert];exact neg2 x hx
end ErdosSparseInertia
end

-- ErdosPuncturedGraphProto
section
namespace ErdosPuncturedGraph
open SimpleGraph Matrix ErdosPuncturedCube ErdosIsotropicInterpolation ErdosPrivateCoordinates ErdosSparseInertia ErdosFiniteObstruction
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
structure Frame where
 d:Fin 8
 s:V
 t:Fin 3→ V
 p:Fin 8→ V
 common:∀m,m≠d → G.Adj (p m) s
 contacts:∀m,m≠d → ∀i,G.Adj (p m) (t i) ↔ m.val.testBit i.val=true
structure CubeTables where
 units:∀d:Fin 8,unit d
 hulls:∀d:Fin 8,hull d
 linear:∀d:Fin 8,ErdosPuncturedCube.linear d
namespace Frame
variable {G}(F:Frame G)
def R:Fin 4→ V:=Fin.cases F.s F.t
def E(i:Fin 4):V:=F.p (anchor F.d i)
def row(x:V):Fin 16:=encode (fun i=>decide (G.Adj x (F.R i)))
def col(y:V):Fin 16:=encode (fun i=>decide (G.Adj (F.E i) y))
omit [Fintype V] [DecidableRel G.Adj] in
lemma noPair(tr:G.CliqueFree 3){u v:V}(x:G.Adj u F.s)(y:G.Adj v F.s):¬G.Adj u v:=by
 intro h;exact tr {u,v,F.s} (is3Clique_triple_iff.mpr ⟨h,x,y⟩)
omit [Fintype V] [DecidableEq V] in
lemma rowP(m:Fin 8)(hm:m≠F.d):F.row (F.p m)=word m:=by
 rw[row,←restore (word m)];congr 1;funext i
 induction i using Fin.cases with
 | zero=>change decide (G.Adj (F.p m) F.s)=(word m).val.testBit 0;rw[decide_eq_true (F.common m hm),z1]
 | succ i=>change decide (G.Adj (F.p m) (F.t i))=(word m).val.testBit i.succ.val
           rw[coord];exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (F.contacts m hm i))
omit [Fintype V] [DecidableEq V] in
lemma qr(x:V)(i:Fin 4):(G.adjMatrix ℝ) x (F.R i)=(bit (F.row x) i:ℝ):=by
 unfold row bit;rw[bits];by_cases h:G.Adj x (F.R i) <;> simp [SimpleGraph.adjMatrix_apply,h]
omit [Fintype V] [DecidableEq V] in
lemma qc(y:V)(i:Fin 4):(G.adjMatrix ℝ) (F.E i) y=(bit (F.col y) i:ℝ):=by
 unfold col bit;rw[bits];by_cases h:G.Adj (F.E i) y <;> simp [SimpleGraph.adjMatrix_apply,h]
lemma valueAt(T:CubeTables)(tr:G.CliqueFree 3)(cap:index G≤4)(x y:V)(off:∀i,¬G.Adj x (F.E i)):
 (if G.Adj x y then (1:ℤ) else 0)=ival F.d (F.row x) (F.col y):=by
 let Q:=G.adjMatrix ℝ
 have M:Q.submatrix F.E F.R=realMat (basis F.d):=by
  ext i j;change (G.adjMatrix ℝ) (F.p (anchor F.d i)) (F.R j)=(bit (word (anchor F.d i)) j:ℝ)
  rw[F.qr,F.rowP _ (absent _ _)]
 have IK:Q.submatrix F.E F.R*realMat (inv F.d)=1:=by
  rw[M,←realMul,show basis F.d*inv F.d=1 from Matrix.ext (fun i j=>by simpa only[Matrix.one_apply,ErdosPuncturedCube.entry] using T.units F.d i j)]
  ext i j;by_cases eq:i=j <;> simp [realMat,Matrix.one_apply,eq]
 have independent(i j:Fin 4):¬G.Adj (F.E i) (F.E j):=F.noPair tr (F.common _ (absent _ _)) (F.common _ (absent _ _))
 let B:Matrix Unit (Fin 4) ℤ:=fun _ i=>bit (F.row x) i
 let C:Matrix (Fin 4) Unit ℤ:=fun i _=>bit (F.col y) i
 have b:Q.submatrix (fun _:Unit=>x) F.R=realMat B:=by ext i j;exact F.qr x j
 have c:Q.submatrix F.E (fun _:Unit=>y)=realMat C:=by ext i j;exact F.qc y i
 have eq:=interpolate G F.E F.R (realMat (inv F.d)) IK independent (by simpa using cap) x y off
 change Q x y=inter (Q.submatrix (fun _:Unit=>x) F.R) (realMat (inv F.d)) (Q.submatrix F.E (fun _:Unit=>y)) at eq
 rw[b,c,inter,←realMul,←realMul]at eq
 change (if G.Adj x y then (1:ℝ) else 0)=((ival F.d (F.row x) (F.col y):ℤ):ℝ) at eq
 split <;> rename_i hh <;> simp only[hh,if_true,if_false]at eq <;> exact_mod_cast eq
lemma label(T:CubeTables)(tr:G.CliqueFree 3)(cap:index G≤4)(y:V):∃l:Fin 8,typeCode F.d l=F.col y:=by
 apply T.hulls F.d (F.col y)
 intro m hm
 have e:=F.valueAt T tr cap (F.p m) y (fun i=>F.noPair tr (F.common m hm) (F.common _ (absent _ _)))
 rw[F.rowP _ hm]at e
 by_cases h:G.Adj (F.p m) y
 · exact Or.inr (by simpa only[h,if_true] using e.symm)
 · exact Or.inl (by simpa only[h,if_false] using e.symm)
theorem fromTables(F:Frame G)(T:CubeTables)(tr:G.CliqueFree 3)(cap:index G≤4):∃f:V→ Fin 15,∀x y,G.Adj x y → cell target (f x).val (f y).val=true:=by
 classical
 choose typ rep using F.label T tr cap
 let f(x:V):Fin 15:=if typ x=0 then Word (F.row x) else Lit (typ x)
 have common(m:Fin 8)(hm:m≠F.d)(v:V)(on:eval (word m) (typ v)=1):G.Adj (F.p m) v:=by
  have h:=F.valueAt T tr cap (F.p m) v (fun i=>F.noPair tr (F.common m hm) (F.common _ (absent _ _)))
  rw[F.rowP _ hm,←rep v,T.linear F.d _ _,on]at h
  by_contra no;simp only[no,if_false]at h;norm_num at h
 have zero(x y:V)(z:typ x=0)(edge:G.Adj x y):typ y≠0 ∧ cell target (Word (F.row x)).val (Lit (typ y)).val=true:=by
  have off(i:Fin 4):¬G.Adj x (F.E i):=by
   intro ed;have b0:=F.qc x i
   have c0:F.col x=0:=(rep x).symm.trans ((zeroAt _ _).mpr z)
   rw[c0]at b0
   change (if G.Adj (F.E i) x then (1:ℝ) else 0)=(bit 0 i:ℝ) at b0
   have ZZ:∀j:Fin 4,bit 0 j=0:=by decide +kernel
   rw[if_pos ed.symm,ZZ]at b0;norm_num at b0
  have h:=F.valueAt T tr cap x y off
  rw[if_pos edge,←rep y,T.linear F.d _ _]at h
  refine ⟨?_,zeroHit _ _ h.symm⟩;intro k;rw[k]at h;exact (by decide : (1:ℤ)≠0) h
 refine ⟨f,fun x y edge=>?_⟩
 by_cases zx:typ x=0
 · obtain ⟨nz,h⟩:=zero x y zx edge;simpa only[f,if_pos zx,if_neg nz]using h
 · by_cases zy:typ y=0
   · obtain ⟨_,h⟩:=zero y x zy edge.symm
     simp only[f,if_neg zx,if_pos zy];exact (ErdosPuncturedCube.symm _ _).trans h
   · simp only[f,if_neg zx,if_neg zy];apply anti _ _ _ zx zy
     rintro m hm ⟨a,b⟩
     exact tr {F.p m,x,y} (is3Clique_triple_iff.mpr ⟨common m hm x a,common m hm y b,edge⟩)
end Frame
end ErdosPuncturedGraph
end

-- ErdosPuncturedCube0
section
namespace ErdosPuncturedCube
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem unit0:unit 0:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem hull0:hull 0:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem linear0:linear 0:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosPuncturedCube1
section
namespace ErdosPuncturedCube
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem unit1:unit 1:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem hull1:hull 1:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem linear1:linear 1:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosPuncturedCube2
section
namespace ErdosPuncturedCube
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem unit2:unit 2:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem hull2:hull 2:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem linear2:linear 2:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosPuncturedCube3
section
namespace ErdosPuncturedCube
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem unit3:unit 3:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem hull3:hull 3:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem linear3:linear 3:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosPuncturedCube4
section
namespace ErdosPuncturedCube
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem unit4:unit 4:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem hull4:hull 4:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem linear4:linear 4:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosPuncturedCube5
section
namespace ErdosPuncturedCube
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem unit5:unit 5:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem hull5:hull 5:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem linear5:linear 5:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosPuncturedCube6
section
namespace ErdosPuncturedCube
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem unit6:unit 6:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem hull6:hull 6:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem linear6:linear 6:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosPuncturedCube7
section
namespace ErdosPuncturedCube
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem unit7:unit 7:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem hull7:hull 7:=by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem linear7:linear 7:=by decide +kernel
end ErdosPuncturedCube
end

-- ErdosPuncturedCubeTables
section
namespace ErdosPuncturedCube
theorem unitAll(d:Fin 8):unit d:=by
 fin_cases d
 · exact unit0
 · exact unit1
 · exact unit2
 · exact unit3
 · exact unit4
 · exact unit5
 · exact unit6
 · exact unit7
theorem hullAll(d:Fin 8):hull d:=by
 fin_cases d
 · exact hull0
 · exact hull1
 · exact hull2
 · exact hull3
 · exact hull4
 · exact hull5
 · exact hull6
 · exact hull7
theorem linearAll(d:Fin 8):linear d:=by
 fin_cases d
 · exact linear0
 · exact linear1
 · exact linear2
 · exact linear3
 · exact linear4
 · exact linear5
 · exact linear6
 · exact linear7
end ErdosPuncturedCube
end

-- ErdosPuncturedGraph
section
namespace ErdosPuncturedGraph
open SimpleGraph ErdosPuncturedCube ErdosPrivateCoordinates ErdosFiniteObstruction
variable {V:Type*}[Fintype V][DecidableEq V]{G:SimpleGraph V}[DecidableRel G.Adj]
theorem Frame.classify(F:Frame G)(tr:G.CliqueFree 3)(cap:index G≤4):∃f:V→ Fin 15,∀x y,G.Adj x y → cell target (f x).val (f y).val=true:=
 F.fromTables ⟨unitAll,hullAll,linearAll⟩ tr cap
end ErdosPuncturedGraph
end

-- ErdosTestSelection
section
namespace ErdosTestSelection
open Finset
theorem minimal{V:Type*}[DecidableEq V](B:Finset V)(P:Finset V→ Prop)(h:P B):
 ∃S⊆B,P S ∧ ∀v∈S,¬P (S.erase v):=by
 classical
 let L:=B.powerset.filter P
 have mem(T:Finset V):T∈L ↔ T⊆B ∧ P T:=by simp[L]
 obtain ⟨S,hs,low⟩:=exists_min_image L card ⟨B,(mem B).mpr ⟨Subset.rfl,h⟩⟩
 obtain ⟨sub,ok⟩:=(mem S).mp hs
 refine ⟨S,sub,ok,?_⟩
 intro v hv er
 exact (not_lt.mpr (low _ ((mem _).mpr ⟨(erase_subset _ _).trans sub,er⟩))) (card_erase_lt_of_mem hv)
end ErdosTestSelection
end

-- ErdosIndependentTests
section
namespace ErdosIndependentTests
open Finset SimpleGraph ErdosPrivateCoordinates
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
def Indep(I:Finset V):Prop:=∀x∈I,∀y∈I,¬G.Adj x y
def Agree(S:Finset V)(x y:V):Prop:=∀t∈S,G.Adj x t ↔ G.Adj y t
def Separates(I S:Finset V):Prop:=∀x∈I,∀y∈I,Agree G S x y → Agree G univ x y
def TwinFree:Prop:=∀x y:V,(∀t,G.Adj x t ↔ G.Adj y t) → x=y
theorem tests(I:Finset V)(ind:Indep G I):∃S:Finset V,S.card≤ index G ∧ Separates G I S:=by
 classical
 have un:Separates G I univ:=fun _ _ _ _ a=>a
 obtain ⟨S,_,sep,red⟩:=ErdosTestSelection.minimal univ (Separates G I) un
 have priv(t:V)(ht:t∈S):∃a∈I,∃b∈I,(G.Adj a t ∧ ¬G.Adj b t) ∧ Agree G (S.erase t) a b:=by
  obtain ⟨a,ha,b,hb,rest,other⟩:∃a∈I,∃b∈I,Agree G (S.erase t) a b ∧ ¬Agree G S a b:=by
   by_contra! h
   apply red t ht
   intro a ha b hb rest;exact sep a ha b hb (h a ha b hb rest)
  have neq:¬(G.Adj a t ↔ G.Adj b t):=by
   intro yes;apply other;intro u hu
   by_cases eq:u=t
   · subst u;exact yes
   · exact rest u (mem_erase.mpr ⟨eq,hu⟩)
  by_cases ea:G.Adj a t
  · exact ⟨a,ha,b,hb,⟨ea,fun eb=>neq ⟨fun _=>eb,fun _=>ea⟩⟩,rest⟩
  · have eb:G.Adj b t:=by by_contra n;exact neq ⟨fun s=>False.elim (ea s),fun s=>False.elim (n s)⟩
    exact ⟨b,hb,a,ha,⟨eb,ea⟩,fun u hu=>(rest u hu).symm⟩
 let e:Fin (Fintype.card ↥S)≃↥S:=(Fintype.equivFin ↥S).symm
 choose a ha b hb hit same using fun i:Fin (Fintype.card ↥S)=>priv (e i).val (e i).property
 have bound:=differences G a b (fun i=>(e i).val) (fun i j=>ind _ (ha i) _ (ha j)) (fun i j=>ind _ (ha i) _ (hb j)) (fun i j=>ind _ (hb i) _ (hb j)) hit (fun i j ne=>same i _ (mem_erase.mpr ⟨fun eq=>ne (e.injective (Subtype.ext eq)).symm,(e j).property⟩))
 exact ⟨S,by simpa only[Fintype.card_coe]using bound,sep⟩
theorem independentSize(I:Finset V)(ind:Indep G I)(tf:TwinFree G):I.card≤2^index G:=by
 classical
 obtain ⟨S,n,sep⟩:=tests G I ind
 let f(i:↥I)(j:↥S):Bool:=decide (G.Adj i.val j.val)
 have inj:Function.Injective f:=by
  intro u v eq;apply Subtype.ext;apply tf;intro x
  apply sep _ u.property _ v.property _ x (mem_univ _)
  intro t ht
  have b:=congrFun eq (⟨t,ht⟩:↥S)
  change decide (G.Adj u.val t)=decide (G.Adj v.val t) at b
  exact ⟨fun h=>of_decide_eq_true (b.symm.trans (decide_eq_true h)),fun h=>of_decide_eq_true (b.trans (decide_eq_true h))⟩
 have cnt:=Fintype.card_le_of_injective f inj
 simp only[Fintype.card_coe,Fintype.card_fun,Fintype.card_bool]at cnt
 exact cnt.trans (Nat.pow_le_pow_right (by decide) n)
end ErdosIndependentTests
end

-- ErdosAnchoredRows
section
namespace ErdosAnchoredRows
open Matrix Finset SimpleGraph ErdosIndependentTests ErdosPrivateCoordinates ErdosIsotropicCross
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]{k:ℕ}
omit [DecidableEq V] in
theorem replaceBlocks {n m:ℕ}(Q:Matrix V V ℝ)(A:Matrix V (Fin n) ℝ)(B:Matrix V (Fin m) ℝ)
 (C:Matrix (Fin n) (Fin n) ℝ)(D:Matrix (Fin m) (Fin m) ℝ):
 (A*C)ᵀ*Q*(B*D)=Cᵀ*(Aᵀ*Q*B)*D:=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
theorem anchor(c s:V)(a b t:Fin k→ V)(I:Finset V)(ind:Indep G I)(hc:c∈I)
 (inA:∀i,a i∈I)(inB:∀i,b i∈I)(common:∀x∈I,G.Adj x s)
 (hit:∀i,G.Adj (a i) (t i) ∧ ¬G.Adj (b i) (t i))
 (off:∀i j,i≠j → (G.Adj (a i) (t j) ↔ G.Adj (b i) (t j))):k+1≤ index G:=by
 classical
 let A:Fin (k+1)→ V:=Fin.cases c a
 let B:Fin (k+1)→ V:=Fin.cases c b
 let T:Fin (k+1)→ V:=Fin.cases s t
 let del:Fin (k+1)→ ℝ:=Fin.cases 0 (fun _=>1)
 let D:Matrix (Fin (k+1)) (Fin (k+1)) ℝ:=diagonal del
 let Q:=G.adjMatrix ℝ
 let X:=E A*(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)-E B*D
 let Y:=E T*(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
 have ia(i:Fin (k+1)):A i∈I:=by induction i using Fin.cases with
  | zero=>exact hc
  | succ i=>exact inA i
 have ib(i:Fin (k+1)):B i∈I:=by induction i using Fin.cases with
  | zero=>exact hc
  | succ i=>exact inB i
 have zero(u v:Fin (k+1)→ V)(hu:∀i,u i∈I)(hv:∀i,v i∈I):(E u)ᵀ*Q*E v=0:=
  noneBlock G u v (fun i j=>ind _ (hu i) _ (hv j))
 have xx:Xᵀ*Q*X=0:=by
  dsimp only[X];simp only[Matrix.transpose_sub,Matrix.sub_mul,Matrix.mul_sub,replaceBlocks,zero A A ia ia,zero B A ib ia,zero A B ia ib,zero B B ib ib,Matrix.mul_zero,Matrix.zero_mul,sub_zero]
 have block:Xᵀ*Q*Y=Q.submatrix A T-Dᵀ*(Q.submatrix B T):=by
  dsimp only[X,Y];rw[Matrix.transpose_sub,Matrix.sub_mul,Matrix.sub_mul,replaceBlocks Q (E A) (E T) 1 1,replaceBlocks Q (E B) (E T) D 1,cross,cross]
  simp
 have entry(i j:Fin (k+1)):(Xᵀ*Q*Y) i j=Q (A i) (T j)-del i*Q (B i) (T j):=by
  rw[block];simp only[D,Matrix.diagonal_transpose,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.submatrix_apply]
 have bot(i:Fin k)(j:Fin (k+1)):(Xᵀ*Q*Y) i.succ j=(1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ) i.succ j:=by
  rw[entry]
  induction j using Fin.cases with
  | zero=>simp [A,B,T,del,Q,SimpleGraph.adjMatrix_apply,common _ (inA i),common _ (inB i)]
  | succ j=>
   by_cases e:i=j
   · subst j;simp [A,B,T,del,Q,SimpleGraph.adjMatrix_apply,(hit i).1,(hit i).2]
   · simp [A,B,T,del,Q,SimpleGraph.adjMatrix_apply,off i j e,e]
 have first:(Xᵀ*Q*Y) 0 0=1:=by rw[entry];simp [A,B,T,del,Q,SimpleGraph.adjMatrix_apply,common c hc]
 let N:=Xᵀ*Q*Y-1
 have nz:N 0 0=0:=by simp [N,first]
 have ni(i:Fin k)(j:Fin (k+1)):N i.succ j=0:=by simp only[N,Matrix.sub_apply,bot,sub_self]
 have nn:N*N=0:=by
  ext i j;rw[Matrix.mul_apply,Fin.sum_univ_succ];induction i using Fin.cases with
  | zero=>simp [nz,ni]
  | succ i=>simp [ni]
 have inv:(Xᵀ*Q*Y)*(1-N)=1:=by
  have eq:Xᵀ*Q*Y=1+N:=by dsimp only[N];abel
  rw[eq];simp only[Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,nn];abel
 exact lower Q (G.isHermitian_adjMatrix ℝ) X (Y*(1-N)) xx (by rw[←Matrix.mul_assoc];exact inv)
end ErdosAnchoredRows
end

-- ErdosAnchoredTests
section
namespace ErdosAnchoredRows
open Finset SimpleGraph ErdosIndependentTests ErdosPrivateCoordinates
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem tests(I:Finset V)(ind:Indep G I)(c s:V)(hc:c∈I)(common:∀x∈I,G.Adj x s):∃S:Finset V,S.card+1≤ index G ∧ Separates G I S:=by
 classical
 have un:Separates G I univ:=fun _ _ _ _ a=>a
 obtain ⟨S,_,sep,red⟩:=ErdosTestSelection.minimal univ (Separates G I) un
 have priv(t:V)(ht:t∈S):∃a∈I,∃b∈I,(G.Adj a t ∧ ¬G.Adj b t) ∧ Agree G (S.erase t) a b:=by
  obtain ⟨a,ha,b,hb,rest,other⟩:∃a∈I,∃b∈I,Agree G (S.erase t) a b ∧ ¬Agree G S a b:=by
   by_contra! h
   apply red t ht
   intro a ha b hb rest;exact sep a ha b hb (h a ha b hb rest)
  have neq:¬(G.Adj a t ↔ G.Adj b t):=by
   intro yes;apply other;intro u hu
   by_cases eq:u=t
   · subst u;exact yes
   · exact rest u (mem_erase.mpr ⟨eq,hu⟩)
  by_cases ea:G.Adj a t
  · exact ⟨a,ha,b,hb,⟨ea,fun eb=>neq ⟨fun _=>eb,fun _=>ea⟩⟩,rest⟩
  · have eb:G.Adj b t:=by by_contra n;exact neq ⟨fun s=>False.elim (ea s),fun s=>False.elim (n s)⟩
    exact ⟨b,hb,a,ha,⟨eb,ea⟩,fun u hu=>(rest u hu).symm⟩
 let e:Fin (Fintype.card ↥S)≃↥S:=(Fintype.equivFin ↥S).symm
 choose a ha b hb hit same using fun i:Fin (Fintype.card ↥S)=>priv (e i).val (e i).property
 have bound:=anchor G c s a b (fun i=>(e i).val) I ind hc ha hb common hit (fun i j ne=>same i _ (mem_erase.mpr ⟨fun eq=>ne (e.injective (Subtype.ext eq)).symm,(e j).property⟩))
 exact ⟨S,by simpa only[Fintype.card_coe]using bound,sep⟩
theorem small(I:Finset V)(ind:Indep G I)(tf:TwinFree G)(s:V)(common:∀x∈I,G.Adj x s):I.card≤2^(index G-1):=by
 classical
 by_cases non:I.Nonempty
 · obtain ⟨c,hc⟩:=non
   obtain ⟨S,n,sep⟩:=tests G I ind c s hc common
   let f(i:↥I)(j:↥S):Bool:=decide (G.Adj i.val j.val)
   have inj:Function.Injective f:=by
    intro u v eq;apply Subtype.ext;apply tf;intro x
    apply sep _ u.property _ v.property _ x (mem_univ _)
    intro t ht
    have b:=congrFun eq (⟨t,ht⟩:↥S)
    change decide (G.Adj u.val t)=decide (G.Adj v.val t) at b
    exact ⟨fun h=>of_decide_eq_true (b.symm.trans (decide_eq_true h)),fun h=>of_decide_eq_true (b.trans (decide_eq_true h))⟩
   have cnt:=Fintype.card_le_of_injective f inj
   simp only[Fintype.card_coe,Fintype.card_fun,Fintype.card_bool]at cnt
   exact cnt.trans (Nat.pow_le_pow_right (by decide) (by omega))
 · rw[not_nonempty_iff_eq_empty.mp non,card_empty];exact Nat.zero_le _
end ErdosAnchoredRows
end

-- ErdosCenters
section
namespace ErdosCenters
open Finset SimpleGraph ErdosIndependentTests ErdosPrivateCoordinates
universe u
variable {V:Type u}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
def Covers(I S:Finset V):Prop:=∀z,z∉I → ∃u∈S,G.Adj u z
theorem maximal:∃I:Finset V,Indep G I ∧ Covers G I I:=by
 classical
 let L:=univ.powerset.filter (Indep G)
 have member(S:Finset V):S∈L ↔ Indep G S:=by simp[L]
 have mt:Indep G ∅:=by simp[Indep]
 obtain ⟨I,mi,maxi⟩:=exists_max_image L card ⟨∅,(member _).mpr mt⟩
 refine ⟨I,(member I).mp mi,?_⟩
 intro z nz;by_contra! h
 have add:Indep G (insert z I):=by
  intro x hx y hy e
  by_cases a:x=z
  · subst x
    by_cases b:y=z
    · exact e.ne b.symm
    · exact h y (mem_of_mem_insert_of_ne hy b) e.symm
  · by_cases b:y=z
    · subst y;exact h x (mem_of_mem_insert_of_ne hx a) e
    · exact (member _).mp mi _ (mem_of_mem_insert_of_ne hx a) _ (mem_of_mem_insert_of_ne hy b) e
 have big:=maxi _ ((member _).mpr add);rw[card_insert_of_notMem nz]at big;omega
theorem centers:∃I S:Finset V,Indep G I ∧ S⊆I ∧ Covers G I S ∧ S.card≤ index G:=by
 classical
 obtain ⟨I,ind,all⟩:=maximal G
 obtain ⟨S,sub,cover,minimal⟩:=ErdosTestSelection.minimal I (Covers G I) all
 have priv(t:V)(ht:t∈S):∃y:V,∀u∈S,G.Adj u y ↔ u=t:=by
  obtain ⟨z,nz,out⟩:∃z,z∉I ∧ ∀j∈S.erase t,¬G.Adj j z:=by
   by_contra! no;apply minimal t ht;exact no
  obtain ⟨j,hj,e⟩:=cover z nz
  have eq:j=t:=by by_contra ne;exact out j (mem_erase.mpr ⟨ne,hj⟩) e
  subst j;refine ⟨z,fun u hu=>⟨?_,?_⟩⟩
  · intro h;by_contra ne;exact out u (mem_erase.mpr ⟨ne,hu⟩) h
  · rintro rfl;exact e
 let e:Fin (Fintype.card ↥S)≃↥S:=(Fintype.equivFin ↥S).symm
 choose t rel using fun j:Fin (Fintype.card ↥S)=>priv (e j).val (e j).property
 have bound:=privateHits G (fun i=>(e i).val) t (fun i j=>ind _ (sub (e i).property) _ (sub (e j).property)) (fun i j=>((rel j _ (e i).property).trans ⟨fun h=>e.injective (Subtype.ext h),fun h=>congrArg (fun z=>(e z).val) h⟩))
 exact ⟨I,S,ind,sub,cover,by simpa only[Fintype.card_coe]using bound⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem independentNeighborhood(tr:G.CliqueFree 3)(u x y:V)(a:G.Adj u x)(b:G.Adj u y):¬G.Adj x y:=by
 classical
 intro ed;exact tr {u,x,y} (is3Clique_triple_iff.mpr ⟨a,b,ed⟩)
theorem colours(tr:G.CliqueFree 3):∃(K:Type u)(fi:Fintype K),@Fintype.card K fi ≤ index G+1 ∧ Nonempty (G.Coloring K):=by
 classical
 obtain ⟨I,S,ind,_,covers,cap⟩:=centers G
 let sel(v:V)(h:v∉I):↥S:=⟨(covers v h).choose,(covers v h).choose_spec.1⟩
 have own(v:V)(h:v∉I):G.Adj (sel v h).val v:=(covers v h).choose_spec.2
 let f(v:V):Option ↥S:=if h:v∈I then none else some (sel v h)
 have valid(u v:V)(ed:G.Adj u v):f u≠f v:=by
  intro e
  by_cases hu:u∈I <;> by_cases hv:v∈I
  · exact ind u hu v hv ed
  · simp [f,hu,hv]at e
  · simp [f,hu,hv]at e
  · have eq:sel u hu=sel v hv:=by simpa only[f,dif_neg hu,dif_neg hv,Option.some.injEq]using e
    exact independentNeighborhood G tr (sel v hv).val u v (eq ▸ own u hu) (own v hv) ed
 exact ⟨Option ↥S,inferInstance,by simpa only[Fintype.card_option,Fintype.card_coe]using Nat.add_le_add_right cap 1,⟨SimpleGraph.Coloring.mk f (fun ed=>valid _ _ ed)⟩⟩
end ErdosCenters
end

-- ErdosSpectralSchur
section
namespace ErdosSparseInertia
open Finset Matrix
variable {V:Type*}[Fintype V][DecidableEq V]
omit [DecidableEq V] in
theorem symmForm(A:Matrix V V ℝ)(h:A.IsHermitian)(x y:V→ℝ):
 x ⬝ᵥ A *ᵥ y=y ⬝ᵥ A *ᵥ x:=by
 simpa only[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq] using dotProduct_transpose_mulVec A x y
def extend {k:ℕ}(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(y:V→ℝ):
 (Fin (k+1)→ℝ)→ₗ[ℝ](V→ℝ) where
 toFun u:=u 0 • y+L (fun i=>u i.succ)
 map_add' u v:=by
  change (u 0+v 0) • y+L ((fun i=>u i.succ)+(fun i=>v i.succ))=_
  rw[add_smul,map_add];abel
 map_smul' r u:=by
  change (r*u 0) • y+L (r • (fun i=>u i.succ))=r • (u 0 • y+L (fun i=>u i.succ))
  rw[mul_smul,map_smul,smul_add]
theorem saturated {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))
 (neg:∀x:Fin k→ℝ,x≠0→ A.toQuadraticForm' (L x)<0)(y:V→ℝ)(orth:∀x,(L x) ⬝ᵥ A *ᵥ y=0):0≤ y ⬝ᵥ A *ᵥ y:=by
 by_contra! ny
 suffices lower:k+1≤{i|h.eigenvalues i<0}.ncard by omega
 apply countWitness A h (extend L y)
 intro u nz
 let v:Fin k→ℝ:=fun i=>u i.succ
 change A.toQuadraticForm' (u 0 • y+L v)<0
 rw[qeval,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,orth,symmForm A h y (L v),orth]
 simp only[smul_eq_mul,mul_zero,zero_add,add_zero]
 by_cases zv:v=0
 · have nu:u 0≠0:=by
    intro e;apply nz;funext i;refine Fin.cases (by simpa using e) (fun j=>?_) i
    exact congrFun zv j
   rw[zv,map_zero,zero_dotProduct,add_zero]
   nlinarith only[mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nu) ny]
 · have ng:=neg v zv;rw[qeval]at ng
   nlinarith only[ng,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u 0)) ny.le]
variable {m:Type*}[Fintype m][DecidableEq m]
theorem schurPSD {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(T:Matrix V m ℝ)
 (K:Matrix m m ℝ)(inv:(Tᵀ*A*T)*K=1)(W:Matrix m (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(x:V→ℝ):
 0≤ x ⬝ᵥ (A-A*T*K*Tᵀ*A) *ᵥ x:=by
 let P:Matrix V V ℝ:=1-T*K*Tᵀ*A
 have ort:Tᵀ*A*P=0:=by
  unfold P;rw[Matrix.mul_sub,Matrix.mul_one]
  have v:(Tᵀ*A)*(T*K*Tᵀ*A)=((Tᵀ*A*T)*K)*(Tᵀ*A):=by simp only[Matrix.mul_assoc]
  rw[v,inv,Matrix.one_mul,sub_self]
 have full:A*P=A-A*T*K*Tᵀ*A:=by unfold P;rw[Matrix.mul_sub,Matrix.mul_one];simp only[Matrix.mul_assoc]
 have pt:Pᵀ*A*P=A*P:=by
  change (1-T*K*Tᵀ*A)ᵀ*A*P=A*P
  rw[Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
  have z:(T*K*Tᵀ*A)ᵀ*A*P=0:=by
    simp only[Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
     _=(Aᵀ*T*Kᵀ)*(Tᵀ*A*P):=by simp only[Matrix.mul_assoc]
     _=0:=by rw[ort,Matrix.mul_zero]
  rw[z,sub_zero]
 have nw:∀u:Fin k→ℝ,u≠0→ A.toQuadraticForm' ((T*W).mulVecLin u)<0:=by
  intro u un;rw[Matrix.mulVecLin_apply,formCongr]
  simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using neg u un
 have ow:∀u,(T*W).mulVecLin u ⬝ᵥ A *ᵥ (P *ᵥ x)=0:=by
  intro u
  rw[Matrix.mulVecLin_apply,dotProduct_comm,←dotProduct_transpose_mulVec (T*W) u,
     mulVec_mulVec,mulVec_mulVec,Matrix.transpose_mul]
  have z:Wᵀ*Tᵀ*A*P=0:=by rw[show Wᵀ*Tᵀ*A*P=Wᵀ*(Tᵀ*A*P) by simp only[Matrix.mul_assoc],ort,Matrix.mul_zero]
  rw[z,Matrix.zero_mulVec,dotProduct_zero]
 have ok:=saturated A h cap _ nw _ ow
 rw[←qeval,formCongr,pt,full]at ok
 exact ok
end ErdosSparseInertia
end

-- ErdosSchurTwinsBase
section
namespace SchurTwins
open Finset
variable {V : Type*} [Fintype V]
noncomputable def form (K:V→ V→ℝ) (x y:V→ℝ) := ∑i,∑j,x i*K i j*y j
private lemma left (K:V→ V→ℝ) (x y z:V→ℝ) (r:ℝ) :
  form K (fun i=>x i+r*y i) z=form K x z+r*form K y z:=by
  unfold form
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _;ring
private lemma symmetric (K:V→ V→ℝ) (h:∀i j,K i j=K j i) (x y:V→ℝ):
  form K x y=form K y x:=by
  unfold form;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;rw [h j i];ring
private lemma right (K:V→ V→ℝ) (h:∀i j,K i j=K j i) (x y z:V→ℝ) (r:ℝ):
  form K z (fun i=>x i+r*y i)=form K z x+r*form K z y:=by
  rw [symmetric K h z _,left,symmetric K h x z,symmetric K h y z]
theorem null_orthogonal (K:V→ V→ℝ) (hs:∀i j,K i j=K j i)
  (pos:∀x,0≤ form K x x) (x y:V→ℝ) (hn:form K x x=0):form K x y=0:=by
  by_contra hnz
  let r:= -(form K y y+1)/(2*form K x y)
  have he:0≤ form K (fun i=>y i+r*x i) (fun i=>y i+r*x i):=pos _
  rw [left,right _ hs,right _ hs,hn,symmetric K hs y x] at he
  have no:2*form K x y≠0:=mul_ne_zero (by norm_num) hnz
  have hr:r*(2*form K x y)= -(form K y y+1):=div_mul_cancel₀ _ no
  nlinarith only [he,hr]
noncomputable def point [DecidableEq V] (i j:V):ℝ:=if i=j then 1 else 0
private lemma on_points [DecidableEq V] (K:V→ V→ℝ) (i j:V):form K (point i) (point j)=K i j:=by
  unfold form point
  simp [ite_mul,mul_ite]
theorem duplicate (K:V→ V→ℝ) (hs:∀i j,K i j=K j i) (pos:∀x,0≤ form K x x)
    (u v:V) (h1:K u u=K u v) (h2:K u v=K v v):∀w,K u w=K v w:=by
  classical
  let z:= fun i=>point u i+(-1:ℝ)*point v i
  have hz:form K z z=0:=by
    dsimp [z];rw [left,right _ hs,right _ hs]
    simp only [on_points];rw [hs v u,h1,h2];ring
  intro w
  have e:=null_orthogonal K hs pos z (point w) hz
  dsimp [z] at e;rw [left,on_points,on_points] at e;linarith
/-- `P (c i) (c j)` can be the contact block `cᵢᵀ B⁻¹ cⱼ`. No rank hypothesis is
needed beyond semidefiniteness of its remainder. -/
theorem contact_twins {T:Type*} (A:V→ V→ℝ) (c:V→ T) (P:T→ T→ℝ)
    (s:∀i j,A i j-P (c i) (c j)=A j i-P (c j) (c i))
    (positive:∀x,0≤ form (fun i j=>A i j-P (c i) (c j)) x x)
    (u v:V) (h:c u=c v) (a:A u u=0) (b:A u v=0) (d:A v v=0):∀w,A u w=A v w:=by
  let K:=fun i j=>A i j-P (c i) (c j)
  have one:K u u=K u v:=by simp [K,h,a,b]
  have two:K u v=K v v:=by simp [K,h,b,d]
  intro w
  have eq:=duplicate K s positive u v one two w
  dsimp [K] at eq;rw [h] at eq;linarith
end SchurTwins
end

-- ErdosSpectralTwins
section
namespace ErdosSparseInertia
open Matrix Finset SimpleGraph
theorem rowsMul{a b d:Type*}[Fintype b](M:Matrix a b ℝ)(N:Matrix b d ℝ){u v:a}
 (same:M u=M v):(M*N) u=(M*N) v:=by
 funext w
 exact congrArg (fun x:b→ℝ=>x ⬝ᵥ fun j=>N j w) same
theorem dotted{a:Type*}[Fintype a](M:Matrix a a ℝ)(x y:a→ℝ):
 SchurTwins.form M x y=x ⬝ᵥ M *ᵥ y:=by
 unfold SchurTwins.form dotProduct mulVec
 apply sum_congr rfl;intro i _
 change ∑j,x i*M i j*y j=x i*(∑j,M i j*y j)
 rw[mul_sum];simp only[mul_assoc]
variable {a b:Type*}[Fintype a][DecidableEq a][Fintype b][DecidableEq b]
theorem spectralTwins{k:ℕ}(A:Matrix a a ℝ)(h:A.IsHermitian)(T:Matrix a b ℝ)
 (K:Matrix b b ℝ)(ks:Kᵀ=K)(inv:(Tᵀ*A*T)*K=1)(W:Matrix b (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(u v:a)(same:(A*T) u=(A*T) v)
 (zu:A u u=0)(zuv:A u v=0)(zv:A v v=0):A u=A v:=by
 let Q:=A*T*K*Tᵀ*A
 have atp:Aᵀ=A:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
 have qtp:Qᵀ=Q:=by dsimp[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have qs(i j:a):Q i j=Q j i:=congrFun (congrFun qtp j) i
 have asy(i j:a):A i j=A j i:=congrFun (congrFun atp j) i
 have qr:Q u=Q v:=rowsMul _ _ (rowsMul _ _ (rowsMul _ _ same))
 have ps(x:a→ℝ):0≤ SchurTwins.form (A-Q) x x:=by
  rw[dotted];exact schurPSD A h T K inv W neg cap x
 have ss(i j:a):(A-Q) i j=(A-Q) j i:=by change A i j-Q i j=A j i-Q j i;rw[asy i j,qs i j]
 have a0:(A-Q) u u=(A-Q) u v:=by change A u u-Q u u=A u v-Q u v;rw[zu,zuv,congrFun qr u,qs v u]
 have a1:(A-Q) u v=(A-Q) v v:=by change A u v-Q u v=A v v-Q v v;rw[zuv,zv,congrFun qr v]
 have fold:=SchurTwins.duplicate (A-Q) ss ps u v a0 a1
 funext w
 have e:=fold w;change A u w-Q u w=A v w-Q v w at e
 rw[congrFun qr w] at e;linarith

theorem gateContacts{n:ℕ}(G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)(u v:a)
 (ct:∀j,G.Adj u (e j) ↔ G.Adj v (e j)):
 ((G.adjMatrix ℝ)*columns e) u=((G.adjMatrix ℝ)*columns e) v:=by
 funext j
 simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,SimpleGraph.adjMatrix_apply]
 by_cases h:G.Adj u (e j)
 · simp only[if_pos h,if_pos ((ct j).mp h)]
 · simp only[if_neg h,if_neg (mt (ct j).mpr h)]

theorem graphContactTwins{n k:ℕ}(G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)(K:Matrix (Fin n) (Fin n) ℝ)
 (ks:Kᵀ=K)(inv:((columns e)ᵀ*(G.adjMatrix ℝ)*columns e)*K=1)(W:Matrix (Fin n) (Fin k) ℝ)
 (negative:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*((columns e)ᵀ*(G.adjMatrix ℝ)*columns e)*W) *ᵥ x<0)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)(u v:a)
 (ct:∀j,G.Adj u (e j) ↔ G.Adj v (e j))(uv:¬G.Adj u v):∀w,G.Adj u w ↔ G.Adj v w:=by
 have h:=spectralTwins (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (columns e) K ks inv W negative cap u v (gateContacts G e u v ct) (by simp) (by simp[SimpleGraph.adjMatrix_apply,uv]) (by simp)
 intro w;have eq:=congrFun h w
 by_cases a:G.Adj u w <;> by_cases b:G.Adj v w <;> simp_all [SimpleGraph.adjMatrix_apply]
end ErdosSparseInertia
end

-- ErdosShortestOdd
section
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
def OddLength(n:ℕ):Prop:=Odd n ∧ ∃v:V,∃p:G.Walk v v,p.length=n
theorem existsMinimal (h:¬G.Colorable 2):∃v:V,∃p:G.Walk v v,Odd p.length ∧ ∀n,OddLength G n→ p.length≤ n:=by
 classical
 rw[SimpleGraph.two_colorable_iff_forall_loop_even]at h
 push Not at h
 obtain ⟨v,p,he⟩:=h
 have ex:∃n,OddLength G n:=⟨p.length,Nat.not_even_iff_odd.mp he,v,p,rfl⟩
 obtain ⟨odd,u,w,hw⟩:=Nat.find_spec ex
 refine ⟨u,w,hw ▸ odd,?_⟩
 intro n hn;rw[hw];exact Nat.find_min' ex hn
theorem noChord {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n){i j:ℕ}(gap:i+1<j)(inrange:j≤ p.length)(inside:j-i+1<p.length):
 ¬G.Adj (p.getVert i) (p.getVert j):=by
 intro e
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i) = p.getVert j := by
   rw[drop_getVert,off]
 let a:=(((p.drop i).take (j-i)).copy rfl last).concat e.symm
 let b:=((p.take i).concat e).append (p.drop j)
 have la:a.length=j-i+1:=by simp[a,inf_eq_left.mpr (show j-i≤ p.length-i by omega)]
 have lb:b.length=i+1+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤ p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases ev:Even (j-i)
 · obtain ⟨d,hd⟩:=ev
   have oa:Odd a.length:=⟨d,by omega⟩
   have le:=hm _ ⟨oa,_,a,rfl⟩
   omega
 · have od:=Nat.not_even_iff_odd.mp ev
   obtain ⟨d,hd⟩:=od
   have ob:Odd b.length:=⟨q-d,by omega⟩
   have le:=hm _ ⟨ob,_,b,rfl⟩
   omega
theorem subpath {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n)(hh:11≤ p.length)(i j:Fin 10):
 G.Adj (p.getVert i.val) (p.getVert j.val) ↔ i.val+1=j.val ∨ j.val+1=i.val:=by
 constructor
 · intro h
   by_contra! no
   have ne:i.val≠j.val:=fun e=>G.irrefl (e ▸ h)
   rcases lt_or_gt_of_ne ne with a|a
   · exact noChord G p ho hm (by omega:i.val+1<j.val) (by omega) (by omega) h
   · exact noChord G p ho hm (by omega:j.val+1 < i.val) (by omega) (by omega) h.symm
 · rintro (eq|eq)
   · exact eq ▸ p.adj_getVert_succ (by omega:i.val<p.length)
   · exact eq ▸ (p.adj_getVert_succ (by omega:j.val<p.length)).symm
end ErdosShortestOdd
end

-- ErdosOddCycle
section
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
def Step(n i j:ℕ):Prop:=i+1=j ∨ (i+1=n ∧ j=0)
def CycleAdj(n i j:ℕ):Prop:=Step n i j ∨ Step n j i
theorem distinct {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n){i j:ℕ}(gap:i<j)(inside:j<p.length):
 p.getVert i≠p.getVert j:=by
 intro same
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i)=p.getVert i:=by rw[drop_getVert,off,same]
 let a:=((p.drop i).take (j-i)).copy rfl last
 let b:=(p.take i).append ((p.drop j).copy same.symm rfl)
 have la:a.length=j-i:=by simp[a,inf_eq_left.mpr (show j-i≤ p.length-i by omega)]
 have lb:b.length=i+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤ p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases od:Odd (j-i)
 · have le:=hm _ ⟨la ▸ od,_,a,rfl⟩;omega
 · obtain ⟨k,hk⟩:=Nat.not_odd_iff_even.mp od
   have bOdd:Odd b.length:=⟨q-k,by omega⟩
   have le:=hm _ ⟨bOdd,_,b,rfl⟩;omega
theorem closedEmbedding {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n):
 ∃e:Fin p.length ↪ V,∀i j,G.Adj (e i) (e j) ↔ CycleAdj p.length i.val j.val:=by
 let e:Fin p.length ↪ V:=⟨fun i=>p.getVert i.val,by
   intro i j h;apply Fin.ext
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact (distinct G p ho hm a j.isLt h).elim
   · exact a
   · exact (distinct G p ho hm a i.isLt h.symm).elim⟩
 refine ⟨e,fun i j=>?_⟩
 change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
 have forward(i j:Fin p.length)(a:Step p.length i.val j.val):G.Adj (p.getVert i.val) (p.getVert j.val):=by
   rcases a with a|⟨a,b⟩
   · exact a ▸ p.adj_getVert_succ i.isLt
   · have ed:=p.adj_getVert_succ i.isLt
     rw[a,p.getVert_length]at ed;simpa only[b,p.getVert_zero] using ed
 constructor
 · intro h
   by_contra no
   have short(i j:Fin p.length)(lt:i.val<j.val)(ea:G.Adj (p.getVert i.val) (p.getVert j.val))
    (notf:¬Step p.length i.val j.val)(notb:¬Step p.length j.val i.val):False:=by
     unfold Step at notf notb;push Not at notf notb
     exact noChord G p ho hm (by omega:i.val+1<j.val) j.isLt.le (by omega) ea
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact short i j a h (fun f=>no (Or.inl f)) (fun b=>no (Or.inr b))
   · exact G.irrefl (a ▸ h)
   · exact short j i a h.symm (fun b=>no (Or.inr b)) (fun f=>no (Or.inl f))
 · rintro (f|b)
   · exact forward i j f
   · exact (forward j i b).symm
end ErdosShortestOdd
end

-- ErdosOddContacts
section
namespace ErdosOddContacts
open SimpleGraph ErdosShortestOdd
def encode:{n:ℕ}→(Fin n→ Bool)→ℕ
|0,_=>0
|n+1,f=>Nat.bit (f 0) (encode (n:=n) fun i=>f i.succ)
theorem bound{n:ℕ}(f:Fin n→ Bool):encode f<2^n:=by
 induction n with
 | zero=>simp[encode]
 | succ n ih=>rw[encode,Nat.bit_lt_two_pow_succ_iff];exact ih _
theorem recover{n:ℕ}(f:Fin n→ Bool)(i:Fin n):(encode f).testBit i.val=f i:=by
 induction n with
 | zero=>exact i.elim0
 | succ n ih=>
    refine Fin.cases (by rw[encode];exact Nat.testBit_bit_zero _ _) (fun j=>?_) i
    rw[encode,Fin.val_succ,Nat.testBit_bit_succ];exact ih _ j
def Guard(n j c d:ℕ):Prop:=∀a k:Fin n,k.val+j<n→ Odd (k.val+j)→ c.testBit a.val=true→ d.testBit ((a.val+k.val)%n)=true→ False
instance(n j c d:ℕ):Decidable (Guard n j c d):=by unfold Guard;infer_instance
instance(n i j:ℕ):Decidable (CycleAdj n i j):=by unfold CycleAdj Step;infer_instance
variable {V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj]
def number{n:ℕ}(e:Fin n→ V)(u:V):ℕ:=encode (fun t=>decide (G.Adj (e t) u))
theorem bit{n:ℕ}(e:Fin n→ V)(u:V)(t:Fin n):
 (number G e u).testBit t.val=true ↔ G.Adj (e t) u:=by rw[number,recover,decide_eq_true_eq]
def site{n:ℕ}(hn:0<n)(e:Fin n→ V)(i:ℕ):V:=e ⟨i%n,Nat.mod_lt _ hn⟩
theorem fwd{n:ℕ}(hn:0<n)(i:ℕ):Step n (i%n) ((i+1)%n):=by
 have l:=Nat.mod_lt i hn
 by_cases a:i%n+1<n
 · left;rw[←Nat.mod_add_mod i n 1,Nat.mod_eq_of_lt a]
 · right;have eq:i%n+1=n:=by omega
   exact ⟨eq,by rw[←Nat.mod_add_mod i n 1,eq,Nat.mod_self]⟩ 
omit [DecidableRel G.Adj] in
theorem siteAdj{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(i:ℕ):
 G.Adj (site hn e i) (site hn e (i+1)):=by
 apply (ed _ _).mpr;exact Or.inl (fwd hn i)
omit [DecidableRel G.Adj] in
def line(f:ℕ→ V)(ed:∀i,G.Adj (f i) (f (i+1)))(s:ℕ) : (k : ℕ) → G.Walk (f s) (f (s+k))
 | 0 => Walk.nil
 | k+1 =>(line f ed s k).concat (ed _)
omit [DecidableRel G.Adj] in
theorem len(f:ℕ→ V)(ed:∀i,G.Adj (f i) (f (i+1)))(s k:ℕ):(line G f ed s k).length=k:=by
 induction k with
 |zero=>rfl
 |succ k ih=>rw[line,SimpleGraph.Walk.length_concat,ih]
theorem siteBit{n:ℕ}(hn:0<n)(e:Fin n→ V)(u:V)(i:ℕ):
 (number G e u).testBit (i%n)=true ↔ G.Adj (site hn e i) u:=bit G e u ⟨_,Nat.mod_lt _ hn⟩
theorem guardOne{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→ n≤ k)(u:V):Guard n 2 (number G e u) (number G e u):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e u (a.val+k.val)).mp bc
 let w:=((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat qa.symm
 have ln:w.length=k.val+2:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
theorem guardTwo{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→ n≤ k)(u v:V)(uv:G.Adj u v):Guard n 3 (number G e u) (number G e v):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e v (a.val+k.val)).mp bc
 let w:=(((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat uv.symm).concat qa.symm
 have ln:w.length=k.val+3:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
end ErdosOddContacts
end

-- ErdosContactClasses
section
namespace ErdosSparseInertia
open Finset Matrix SimpleGraph ErdosOddContacts
variable {a b d:Type*}[Fintype a][DecidableEq a][Fintype b][DecidableEq b]
omit [Fintype a] [DecidableEq a] [DecidableEq b] in
theorem zeroRowMul(M:Matrix a b ℝ)(N:Matrix b d ℝ)(u:a)(zero:∀j,M u j=0):∀q,(M*N) u q=0:=by
 intro q;simp [Matrix.mul_apply,zero]
theorem pointEval(K:Matrix a a ℝ)(u v:a):SchurTwins.form K (SchurTwins.point u) (SchurTwins.point v)=K u v:=by
 unfold SchurTwins.form SchurTwins.point;simp [ite_mul,mul_ite]
theorem spectralEmpty{k:ℕ}(A:Matrix a a ℝ)(h:A.IsHermitian)(T:Matrix a b ℝ)
 (K:Matrix b b ℝ)(ks:Kᵀ=K)(inv:(Tᵀ*A*T)*K=1)(W:Matrix b (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤ k)(u:a)(zero:∀j,(A*T) u j=0)(zu:A u u=0):∀w,A u w=0:=by
 let Q:=A*T*K*Tᵀ*A
 have qr:∀w,Q u w=0:=zeroRowMul _ _ _ (zeroRowMul _ _ _ (zeroRowMul _ _ _ zero))
 have atp:Aᵀ=A:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
 have qtp:Qᵀ=Q:=by dsimp[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have st:(A-Q)ᵀ=A-Q:=by rw[Matrix.transpose_sub,atp,qtp]
 have sy(i j:a):(A-Q) i j=(A-Q) j i:=congrFun (congrFun st j) i
 have pos(x:a→ℝ):0≤ SchurTwins.form (A-Q) x x:=by rw[dotted];exact schurPSD A h T K inv W neg cap x
 have z0:(A-Q) u u=0:=by change A u u-Q u u=0;rw[zu,qr,sub_zero]
 have hn:=(pointEval (A-Q) u u).trans z0
 intro w
 have z:=SchurTwins.null_orthogonal (A-Q) sy pos (SchurTwins.point u) (SchurTwins.point w) hn
 have z2:=(pointEval (A-Q) u w).symm.trans z
 change A u w-Q u w=0 at z2;rwa[qr,sub_zero]at z2
variable {n k:ℕ} (G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)
def baseMatrix:Matrix (Fin n) (Fin n) ℝ:=(columns e)ᵀ*(G.adjMatrix ℝ)*columns e
structure Saturated (k:ℕ):Prop where
 witness:∃(K:Matrix (Fin n) (Fin n) ℝ)(W:Matrix (Fin n) (Fin k) ℝ), Kᵀ=K ∧ baseMatrix G e*K=1 ∧
  ∀x:Fin k→ℝ,x≠0 → x ⬝ᵥ (Wᵀ*baseMatrix G e*W) *ᵥ x<0
theorem graphEmptyContact(st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)
 (u:a)(empty:∀i,¬G.Adj u (e i)):∀w,¬G.Adj u w:=by
 obtain ⟨K,W,ks,inv,neg⟩:=st.witness
 have no(j:Fin n):((G.adjMatrix ℝ)*columns e) u j=0:=by
  simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,adjMatrix_apply,if_neg (empty j)]
 have z:=spectralEmpty (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (columns e) K ks inv W neg cap u no (by simp)
 intro w edge;have h:=z w;simp [SimpleGraph.adjMatrix_apply,edge]at h
theorem contactFibres(st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)(tri:G.CliqueFree 3)
 (u v:a)(same:number G e u=number G e v):∀w,G.Adj u w ↔ G.Adj v w:=by
 classical
 have ct(i):G.Adj u (e i) ↔ G.Adj v (e i):=by
  rw[G.adj_comm u,G.adj_comm v,←bit G e u i,←bit G e v i,same]
 by_cases hit:∃i,G.Adj u (e i)
 · obtain ⟨i,ui⟩:=hit
   have uv:¬G.Adj u v:=fun edge=>tri {u,v,e i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨edge,ui,(ct i).mp ui⟩)
   obtain ⟨K,W,ks,inv,neg⟩:=st.witness
   exact graphContactTwins G e K ks inv W neg cap u v ct uv
 · have nu:∀i,¬G.Adj u (e i):=fun i h=>hit ⟨i,h⟩
   have nv:∀i,¬G.Adj v (e i):=fun i h=>nu i ((ct i).mpr h)
   intro w;exact iff_of_false (graphEmptyContact G e st cap u nu w) (graphEmptyContact G e st cap v nv w)
theorem contactRetract(st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤ k)(tri:G.CliqueFree 3):
 ∃r:Set.range (number G e)→ a,(∀p,number G e (r p)=p.val) ∧
 ∀u v,G.Adj u v ↔ G.Adj (r ⟨number G e u,Set.mem_range_self u⟩) (r ⟨number G e v,Set.mem_range_self v⟩):=by
 classical
 let r(p:Set.range (number G e)):=Classical.choose p.property
 have hr(p:Set.range (number G e)):number G e (r p)=p.val:=Classical.choose_spec p.property
 refine ⟨r,hr,?_⟩
 intro u v
 let pp(w:a):Set.range (number G e):=⟨_,Set.mem_range_self w⟩
 have eh(w):∀z,G.Adj (r (pp w)) z ↔ G.Adj w z:=contactFibres G e st cap tri _ _ (hr (pp w))
 exact (eh u v).symm.trans ((G.adj_comm _ _).trans ((eh v _).symm.trans (G.adj_comm _ _)))
end ErdosSparseInertia
end

-- ErdosRelativeInertia
section
namespace ErdosRelativeInertia
open Finset Matrix QuadraticMap ErdosSparseInertia
variable {n:ℕ}
theorem negativeBasis(A:Matrix (Fin n) (Fin n) ℝ):
 ∃W:Matrix (Fin n) (Fin (sigNeg A.toQuadraticForm')) ℝ,∀x:Fin (sigNeg A.toQuadraticForm')→ℝ,x≠0 →
 x ⬝ᵥ (Wᵀ*A*W) *ᵥ x<0:=by
 classical
 obtain ⟨U,dim,neg⟩:=exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
 let T:=(Fin (sigNeg A.toQuadraticForm')→ℝ)
 let E:T≃ₗ[ℝ]U:=LinearEquiv.ofFinrankEq _ _ (by dsimp only[T];rw[Module.finrank_pi,Fintype.card_fin];exact dim.symm)
 let L:T→ₗ[ℝ](Fin n→ℝ):=U.subtype.comp E.toLinearMap
 refine ⟨LinearMap.toMatrix' L,fun x nz=>?_⟩
 rw[←formCongr,LinearMap.toMatrix'_mulVec]
 have pos:=neg (E x) (by exact fun eq=>nz (E.injective (eq.trans E.map_zero.symm)))
 change 0< -A.toQuadraticForm' (E x).val at pos
 exact neg_pos.mp pos
theorem saturated{V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (e:Fin n→ V)(K:Matrix (Fin n) (Fin n) ℝ)(ks:Kᵀ=K)(inv:baseMatrix G e*K=1):
 Saturated G e (sigNeg (baseMatrix G e).toQuadraticForm'):=by
 obtain ⟨W,ng⟩:=negativeBasis (baseMatrix G e);exact ⟨K,W,ks,inv,ng⟩
end ErdosRelativeInertia
end

-- ErdosPrincipalInertia
section
namespace ErdosPrincipalInertia
open Finset Matrix QuadraticMap ErdosSparseInertia SimpleGraph
variable {V U:Type*}[Fintype V][DecidableEq V][Fintype U][DecidableEq U]
theorem basisFor(A:Matrix U U ℝ):
 ∃W:Matrix U (Fin (sigNeg A.toQuadraticForm')) ℝ,∀x:Fin (sigNeg A.toQuadraticForm')→ℝ,x≠0 →
 x ⬝ᵥ (Wᵀ*A*W) *ᵥ x<0:=by
 classical
 obtain ⟨S,dim,neg⟩:=exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
 let T:=(Fin (sigNeg A.toQuadraticForm')→ℝ)
 let E:T≃ₗ[ℝ]S:=LinearEquiv.ofFinrankEq _ _ (by dsimp only[T];rw[Module.finrank_pi,Fintype.card_fin];exact dim.symm)
 let L:T→ₗ[ℝ](U→ℝ):=S.subtype.comp E.toLinearMap
 refine ⟨LinearMap.toMatrix' L,fun x nz=>?_⟩
 rw[←formCongr,LinearMap.toMatrix'_mulVec]
 have pos:=neg (E x) (by exact fun eq=>nz (E.injective (eq.trans E.map_zero.symm)))
 change 0< -A.toQuadraticForm' (E x).val at pos
 exact neg_pos.mp pos
theorem compression(A:Matrix V V ℝ)(h:A.IsHermitian)(e:U→ V):
 sigNeg (A.submatrix e e).toQuadraticForm'≤{i|h.eigenvalues i<0}.ncard:=by
 classical
 let T:Matrix V U ℝ:=fun v j=>if v=e j then 1 else 0
 have cp:Tᵀ*A*T=A.submatrix e e:=by
  ext i j
  change (∑k:V,(∑l:V,(if l=e i then (1:ℝ) else 0)*A l k)*(if k=e j then 1 else 0))=A (e i) (e j)
  simp [mul_ite,ite_mul]
 obtain ⟨W,ng⟩:=basisFor (A.submatrix e e)
 apply countMatrix A h (T*W)
 intro x nz
 have eq:(T*W)ᵀ*A*(T*W)=Wᵀ*(A.submatrix e e)*W:=by
  calc
   _=Wᵀ*(Tᵀ*A*T)*W:=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   _=Wᵀ*(A.submatrix e e)*W:=congrArg (fun M:Matrix U U ℝ=>Wᵀ*M*W) cp
 rw[eq];exact ng x nz
theorem induced(G:SimpleGraph V)[DecidableRel G.Adj](s:Set V)[Fintype s][DecidableEq s][DecidableRel (G.induce s).Adj]:
 {i|((G.induce s).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ≤ {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have eq:(G.induce s).adjMatrix ℝ=(G.adjMatrix ℝ).submatrix (fun v:s=>v.val) (fun v:s=>v.val):=by
  ext i j;rw[Matrix.submatrix_apply];simp only[SimpleGraph.adjMatrix_apply]
  by_cases a:G.Adj i.val j.val
  · rw[if_pos a,if_pos (show (G.induce s).Adj i j from a)]
  · rw[if_neg a,if_neg (show ¬(G.induce s).Adj i j from a)]
 rw[eq];exact compression _ (G.isHermitian_adjMatrix ℝ) _
end ErdosPrincipalInertia
end

-- ErdosBoundedCore
section
namespace ErdosBoundedCore
open Finset SimpleGraph ErdosIndependentTests ErdosPrivateCoordinates
universe u
variable {V:Type u}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem reducedBound(tr:G.CliqueFree 3)(red:TwinFree G):Fintype.card V≤(index G+1)*2^index G:=by
 classical
 obtain ⟨K,fi,cap,⟨col⟩⟩:=ErdosCenters.colours G tr
 let :Fintype K:=fi
 let fiber(i:K):Finset V:=univ.filter fun v=>col v=i
 have small(i:K):(fiber i).card≤2^index G:=by
  apply independentSize G _ _ red
  intro x hx y hy ed
  exact col.valid ed (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
 have all:(univ:Finset V).card=∑i:K,(fiber i).card:=card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=col) fun x _=>mem_univ _
 calc
  Fintype.card V=∑i:K,(fiber i).card:=by simpa only[card_univ]using all
  _≤∑_i:K,2^index G:=Finset.sum_le_sum fun i _=>small i
  _=Fintype.card K*2^index G:=by simp
  _≤_:=Nat.mul_le_mul_right _ cap
def EqRow(v w:V):Prop:=∀x,G.Adj v x ↔ G.Adj w x
def Reps(S:Finset V):Prop:=∀v,∃w∈S,EqRow G v w
omit [DecidableRel G.Adj] in
theorem quotient:∃S:Finset V,Reps G S ∧ TwinFree (G.induce (S:Set V)) ∧
 ∃f:G →g G.induce (S:Set V),∀s:↥S,f s.val=s:=by
 classical
 obtain ⟨S,_,rep,irred⟩:=ErdosTestSelection.minimal univ (Reps G) (fun v=>⟨v,mem_univ _,fun _=>Iff.rfl⟩)
 have diff(u v:V)(hu:u∈S)(hv:v∈S)(eq:EqRow G u v):u=v:=by
  by_contra ne;apply irred u hu
  intro x;obtain ⟨r,hr,er⟩:=rep x
  by_cases same:r=u
  · subst r;exact ⟨v,mem_erase.mpr ⟨Ne.symm ne,hv⟩,fun j=>(er j).trans (eq j)⟩
  · exact ⟨r,mem_erase.mpr ⟨same,hr⟩,er⟩
 have rf:TwinFree (G.induce (S:Set V)):=by
  intro x y he;apply Subtype.ext;apply diff _ _ x.property y.property
  intro v;obtain ⟨z,hz,es⟩:=rep v
  have t:=he (⟨z,hz⟩:↥S)
  change G.Adj x.val z ↔ G.Adj y.val z at t
  exact (G.adj_comm _ _).trans ((es x.val).trans ((G.adj_comm _ _).trans (t.trans ((G.adj_comm _ _).trans ((es y.val).symm.trans (G.adj_comm _ _))))))
 let f(v:V):↥S:=if h:v∈S then ⟨v,h⟩ else ⟨(rep v).choose,(rep v).choose_spec.1⟩
 have same(v):EqRow G v (f v).val:=by
  by_cases h:v∈S
  · simp only[f,dif_pos h];exact fun _=>Iff.rfl
  · simp only[f,dif_neg h];exact (rep v).choose_spec.2
 let h:G →g G.induce (S:Set V):=⟨f,by
   intro i j e
   exact ((same j _).mp ((same i _).mp e).symm).symm⟩
 exact ⟨S,rep,rf,h,fun s=>by change f s.val=s;simp[f,s.property]⟩
theorem finiteKernel(tr:G.CliqueFree 3):∃S:Finset V,S.card≤(index G+1)*2^index G ∧
 TwinFree (G.induce (S:Set V)) ∧ ∃f:G →g G.induce (S:Set V),∀s:↥S,f s.val=s:=by
 classical
 obtain ⟨S,_,red,f,fix⟩:=quotient G
 have tr':(G.induce (S:Set V)).CliqueFree 3:=tr.comap ((Embedding.induce (S:Set V)).isContained)
 have small:=reducedBound (G.induce (S:Set V)) tr' red
 have h:index (G.induce (S:Set V))≤ index G:=ErdosPrincipalInertia.induced G (S:Set V)
 have cardEq:Fintype.card (S:Set V)=S.card:=Fintype.card_coe S
 rw[cardEq]at small
 exact ⟨S,small.trans (Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.pow_le_pow_right (by decide) h)),red,f,fix⟩
end ErdosBoundedCore
end

-- ErdosPuncturedArise
section
namespace ErdosPuncturedGraph
open SimpleGraph Finset ErdosPuncturedCube ErdosPrivateCoordinates ErdosIndependentTests ErdosFiniteObstruction
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
def word3(f:Fin 3→ Bool):Fin 8:=⟨(f 0).toNat+2*(f 1).toNat+4*(f 2).toNat,by have a:=Bool.toNat_le (f 0);have b:=Bool.toNat_le (f 1);have c:=Bool.toNat_le (f 2);omega⟩
lemma word3spec:∀f i,(word3 f).val.testBit i.val=f i:=by decide +kernel
lemma nearlyAll{S:Finset (Fin 8)}(h:7≤ S.card):∃d,∀i,i≠d → i∈S:=by
 classical
 let O:Finset (Fin 8):=univ\S
 have c:O.card≤1:=by dsimp only[O];rw[card_sdiff_of_subset (subset_univ _),card_univ];simp;omega
 by_cases some:O.Nonempty
 · obtain ⟨d,hd⟩:=some;refine ⟨d,fun i ne=>?_⟩
   by_contra no;exact ne (card_le_one.mp c i (mem_sdiff.mpr ⟨mem_univ _,no⟩) d hd)
 · refine ⟨0,fun i _=>?_⟩;by_contra no;exact some ⟨i,mem_sdiff.mpr ⟨mem_univ _,no⟩⟩
theorem ofDegree(tr:G.CliqueFree 3)(cap:index G≤4)(tf:TwinFree G)(s:V)(hd:7≤(univ.filter (G.Adj s)).card):Nonempty (Frame G):=by
 classical
 let H:=univ.filter (G.Adj s)
 have common:∀x∈H,G.Adj x s:=fun x hx=>(mem_filter.mp hx).2.symm
 have ind:Indep G H:=fun x hx y hy=>ErdosCenters.independentNeighborhood G tr s x y (common x hx).symm (common y hy).symm
 obtain ⟨q,hq⟩:=Finset.card_pos.mp (show 0<H.card by change 0<(univ.filter (G.Adj s)).card;omega)
 obtain ⟨S,k,sep⟩:=ErdosAnchoredRows.tests G H ind q s hq common
 let bits(x:↥H)(j:↥S):Bool:=decide (G.Adj x.val j.val)
 have inj:Function.Injective bits:=by
  intro u v eq;apply Subtype.ext;apply tf;intro x
  apply sep _ u.property _ v.property _ x (mem_univ _)
  intro t ht;have b:=congrFun eq (⟨t,ht⟩:↥S)
  change decide (G.Adj u.val t)=decide (G.Adj v.val t) at b
  exact ⟨fun h=>of_decide_eq_true (b.symm.trans (decide_eq_true h)),fun h=>of_decide_eq_true (b.trans (decide_eq_true h))⟩
 have cnt:=Fintype.card_le_of_injective bits inj
 simp only[Fintype.card_coe,Fintype.card_fun,Fintype.card_bool]at cnt
 have nhi:7≤ H.card:=hd
 have card:S.card=3:=by
  have le:S.card≤3:=by omega
  by_contra ne;have h:S.card≤2:=by omega
  have hh:=Nat.pow_le_pow_right (by decide :0<2) h;omega
 let e:Fin 3≃↥S:=Fintype.equivOfCardEq (by simp only[Fintype.card_fin,Fintype.card_coe,card])
 let enc(x:↥H):Fin 8:=word3 (bits x ∘ e)
 have encinj:Function.Injective enc:=by
  intro x y he;apply inj;funext i
  obtain ⟨j,rfl⟩:=e.surjective i
  have cmp:=congrArg (fun z:Fin 8=>z.val.testBit j.val) he
  simpa only[enc,word3spec,Function.comp_apply]using cmp
 let pts:=univ.image enc
 have enough:7≤ pts.card:=by rw[show pts=univ.image enc from rfl,card_image_of_injective _ encinj,card_univ,Fintype.card_coe];exact nhi
 obtain ⟨d,hd⟩:=nearlyAll enough
 have obtainPt(m:Fin 8)(hm:m≠d):∃z:↥H,enc z=m:=by
  obtain ⟨z,_,e⟩:=mem_image.mp (hd m hm);exact ⟨z,e⟩
 let p(m:Fin 8):V:=if h:m=d then s else (obtainPt m h).choose.val
 refine ⟨⟨d,s,(fun i=>(e i).val),p,?_,?_⟩⟩
 · intro m hm;simp only[p,dif_neg hm];exact common _ (obtainPt m hm).choose.property
 · intro m hm i;simp only[p,dif_neg hm]
   have b:=congrArg (fun z:Fin 8=>z.val.testBit i.val) (obtainPt m hm).choose_spec
   simp only[enc,word3spec,Function.comp_apply] at b
   change decide (G.Adj _ _) = m.val.testBit i.val at b
   exact ⟨fun h=>b.symm.trans (decide_eq_true h),fun h=>of_decide_eq_true (b.trans h)⟩
theorem reducedOrCube(tr:G.CliqueFree 3)(cap:index G≤4):
 (∃f:V→ Fin 15,∀x y,G.Adj x y → cell target (f x).val (f y).val=true) ∨ ∃S:Finset V,S.card≤40 ∧ TwinFree (G.induce (S:Set V)) ∧ (∀x:↥S,(univ.filter ((G.induce (S:Set V)).Adj x)).card≤6) ∧ ∃f:G →g G.induce (S:Set V),∀s:↥S,f s.val=s:=by
 classical
 obtain ⟨S,_,tf,f,fix⟩:=ErdosBoundedCore.quotient G
 let J:=G.induce (S:Set V)
 have cj:index J≤4:=(ErdosPrincipalInertia.induced G (S:Set V)).trans cap
 have tj:J.CliqueFree 3:=tr.comap ((Embedding.induce (S:Set V)).isContained)
 by_cases large:∃x:↥S,7≤(univ.filter (J.Adj x)).card
 · obtain ⟨x,hx⟩:=large;obtain ⟨F⟩:=ofDegree J tj cj tf x hx
   obtain ⟨u,ep⟩:=F.classify tj cj
   exact Or.inl ⟨u∘f,fun x y e=>ep (f x) (f y) (f.map_rel' e)⟩
 · have small(x:↥S):(univ.filter (J.Adj x)).card≤6:=by have no:¬7≤(univ.filter (J.Adj x)).card:=fun h=>large ⟨x,h⟩;omega
   obtain ⟨I,K,ind,_,co,n⟩:=ErdosCenters.centers J
   let U(x:↥S):Finset ↥S:=univ.filter (J.Adj x)
   have inc:(univ:Finset ↥S)⊆I∪K.biUnion U:=by
    intro x _;by_cases hx:x∈I
    · exact mem_union_left _ hx
    · obtain ⟨s,hs,ed⟩:=co x hx;exact mem_union_right _ (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,ed⟩⟩)
   have h:=(card_le_card inc).trans (card_union_le _ _)
   rw[card_univ,Fintype.card_coe]at h
   have c:=independentSize J I ind tf
   have a:=Nat.pow_le_pow_right (by decide : 0<2) cj
   have b:=card_biUnion_le_card_mul K U 6 (fun x _=>small x)
   exact Or.inr ⟨S,by omega,tf,small,f,fix⟩
end ErdosPuncturedGraph
end
end Erdos128FourCore25
open SimpleGraph Erdos128FourCore25
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1.H1 := by
 intro V _ _ G _ tri four
 rcases ErdosPuncturedGraph.reducedOrCube G tri four.le with h|⟨S,sz,tf,deg,f,_⟩
 · exact Or.inl h
 · exact Or.inr ⟨S,sz,tf,deg,(ErdosPrincipalInertia.induced G _).trans four.le,⟨f⟩⟩

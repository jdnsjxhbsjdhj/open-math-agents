import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eliminating all subquartic cyclic hosts from the spectral residual
A triangle-free circulant of degree at most four uses at most two inverse pairs.
Collapse the common divisor to a connected circle; a strict middle-third
character places the source in an Andrásfai graph. Above 18 positions the
character always exists. At smaller orders two explicit spectral hosts
suffice, even for the 18-position nonprimitive exception. Their negative
eigenvalue counts (including a singular case) are proved by integral congruence.
This applies to arbitrary homomorphic preimages, not only uniform blowups.
Uses @iskamag's R2 formalization of Bedenknecht–Mota–Reiher–Schacht's
Andrásfai case, and the spectral residual in @damred's merged R5 (#355689).
It removes this entire family from that residual; it does not close #128. -/
-- Credit: @damred
namespace Erdos128Circulants25
-- ErdosCircleTwoSpeeds25
section
/- A simultaneous strict middle-third character, once two small
nondegenerate signed steps on a circle have been found. -/
namespace ErdosCircleTwoSpeeds25
def Mid (p z : ℤ) : Prop := ∃ q : ℤ, p < 3*(z-p*q) ∧ 3*(z-p*q) < 2*p
theorem midNeg {p z : ℤ} (h : Mid p z) : Mid p (-z) := by
 obtain ⟨q,h₁,h₂⟩:=h
 refine ⟨-q-1,?_,?_⟩ <;> linarith
theorem midShift {p x y : ℤ} (h : x ≡ y [ZMOD p]) (v : Mid p x) : Mid p y := by
 obtain ⟨q,hq⟩:=Int.modEq_iff_dvd.mp h
 obtain ⟨l,h₁,h₂⟩:=v
 refine ⟨l+q,?_,?_⟩ <;> linarith

private theorem close (p a q : ℤ) (t : ℝ) (hp : 0 < p) (ha : 0 ≤ a) (hs : 8*a < p)
 (lo : (2:ℝ)/5 ≤ a*t-q) (hi : a*t-q ≤ (3:ℝ)/5) :
 Mid p (a*⌊(p:ℝ)*t+1/2⌋) := by
 let k : ℤ := ⌊(p:ℝ)*t+1/2⌋
 have low : (p:ℝ)*t+1/2<(k:ℝ)+1:=Int.lt_floor_add_one _
 have up : (k:ℝ)≤(p:ℝ)*t+1/2:=Int.floor_le _
 have a₀ : (0:ℝ)≤ a:=by exact_mod_cast ha
 have p₀ : (0:ℝ)<p:=by exact_mod_cast hp
 have s : 8*(a:ℝ)<p:=by exact_mod_cast hs
 have left : (p:ℝ)<3*((a:ℝ)*k-p*q):=by
  nlinarith only[mul_le_mul_of_nonneg_left lo p₀.le,
    mul_le_mul_of_nonneg_left low.le a₀,s,p₀]
 have right : 3*((a:ℝ)*k-p*q)<2*p:=by
  nlinarith only[mul_le_mul_of_nonneg_left hi p₀.le,
    mul_le_mul_of_nonneg_left up a₀,s,p₀]
 exact ⟨q,by exact_mod_cast left,by exact_mod_cast right⟩

private theorem rays (A B : ℕ) (ap : 0<A) (bp : 0<B)
 (ex1 : A≠2*B) (ex2 : B≠2*A) :
 ∃ (t:ℝ) (u v:ℤ), (2:ℝ)/5≤ A*t-u ∧ A*t-u≤(3:ℝ)/5 ∧
                     (2:ℝ)/5≤ B*t-v ∧ B*t-v≤(3:ℝ)/5 := by
 let g:=Nat.gcd A B
 have gg : 0<g:=Nat.gcd_pos_of_pos_left B ap
 obtain ⟨i,ei⟩:=Nat.gcd_dvd_left A B
 obtain ⟨j,ej⟩:=Nat.gcd_dvd_right A B
 change A=g*i at ei
 change B=g*j at ej
 have ip : 0 < i:=by
  by_contra! h
  have hh : i=0:=by omega
  rw[hh,mul_zero]at ei
  omega
 have jp : 0 < j:=by
  by_contra! h
  have hh : j=0:=by omega
  rw[hh,mul_zero]at ej
  omega
 let L:=i+j
 have en : L≠3:=by
  intro hl
  have two : (i=1 ∧ j=2) ∨ (i=2 ∧ j=1):=by dsimp[L] at hl;omega
  rcases two with ⟨h1,h2⟩|⟨h1,h2⟩
  · apply ex2;rw[ei,ej,h1,h2];ring
  · apply ex1;rw[ei,ej,h1,h2];ring
 let h:=L/2
 have f₁ : 2*L≤5*h:=by
  have z:2≤ L:=by dsimp[L];omega
  dsimp only[h];omega
 have f₂ : 5*h≤3*L:=by dsimp[h];omega
 have D : A+B=g*L:=by rw[ei,ej];dsimp[L];ring
 have dpos : 0 < (A:ℝ)+B:=by positivity
 let u : ℤ := -Nat.gcdB A B *h
 let s : ℤ := (Nat.gcdA A B-Nat.gcdB A B)*h
 let v : ℤ := s-u-1
 have bez : (g:ℤ)=(A:ℤ)*Nat.gcdA A B+(B:ℤ)*Nat.gcdB A B:=Nat.gcd_eq_gcd_ab A B
 have ass : (A:ℤ)*s=((A:ℤ)+B)*u+(g:ℤ)*h:=by
  dsimp only[s,u];rw[bez];ring
 have bss : (B:ℤ)*s=((A:ℤ)+B)*v+(((A:ℤ)+B)-(g:ℤ)*h):=by
  dsimp only[v];linear_combination -ass
 have ass' : (A:ℝ)*s=((A:ℝ)+B)*u+(g:ℝ)*h:=by exact_mod_cast ass
 have bss' : (B:ℝ)*s=((A:ℝ)+B)*v+(((A:ℝ)+B)-(g:ℝ)*h):=by exact_mod_cast bss
 have bounds₁ : 2*((A:ℝ)+B) ≤ 5*((g:ℝ)*h):=by
  have z:=Nat.mul_le_mul_left g f₁
  rw[mul_left_comm g 2,mul_left_comm g 5,←D] at z
  exact_mod_cast z
 have bounds₂ : 5*((g:ℝ)*h) ≤ 3*((A:ℝ)+B):=by
  have z:=Nat.mul_le_mul_left g f₂
  rw[mul_left_comm g 5,mul_left_comm g 3,←D] at z
  exact_mod_cast z
 refine ⟨(s:ℝ)/((A:ℝ)+B),u,v,?_,?_,?_,?_⟩ <;>
  field_simp [dpos] <;> linarith only[ass',bss',bounds₁,bounds₂]

theorem simultaneous (p A B : ℕ) (ap : 0<A) (bp : 0<B) (asize : 8*A < p) (bsize : 8*B < p)
 (ex1 : A≠2*B) (ex2 : B≠2*A) :
 ∃ k : ℤ, Mid p ((A:ℤ)*k) ∧ Mid p ((B:ℤ)*k) := by
 obtain ⟨t,u,v,al,au,bl,bu⟩:=rays A B ap bp ex1 ex2
 have pp : (0:ℤ)<p:=by omega
 refine ⟨_,close p A u t pp (by positivity) (by exact_mod_cast asize) al au,
   close p B v t pp (by positivity) (by exact_mod_cast bsize) bl bu⟩
end ErdosCircleTwoSpeeds25
end

-- ErdosCircleLabels25
section
namespace ErdosCircleLabels25
open ErdosCircleTwoSpeeds25
theorem transfer {p:ℕ} [NeZero p] (r:Fin p) (k:ℤ)(hk:Mid p k)(hkr:Mid p (k*r.val))
 (a b:ZMod p)(ed:b-a=1 ∨ b-a= -1 ∨ b-a=r.val ∨ b-a= -(r.val:ZMod p)):
 Mid p ((((k:ZMod p)*b).val:ℤ)-((k:ZMod p)*a).val):=by
 have tr (z:ℤ)(hz:Mid p z)(e:(z:ZMod p)=(k:ZMod p)*(b-a)):
   Mid p ((((k:ZMod p)*b).val:ℤ)-((k:ZMod p)*a).val):=by
  apply midShift _ hz
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  simpa only[Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,←mul_sub] using e
 rcases ed with h|h|h|h
 · exact tr k hk (by rw[h,mul_one])
 · exact tr (-k) (midNeg hk) (by rw[h];simp)
 · exact tr (k*r.val) hkr (by rw[h];push_cast;rfl)
 · exact tr (-(k*r.val)) (midNeg hkr) (by rw[h];push_cast;ring)
end ErdosCircleLabels25
end

-- ErdosCircleAllLabels25
section
namespace ErdosCircleAllLabels25
open ErdosCircleTwoSpeeds25
theorem transfer {p:ℕ} [NeZero p] (s t k:ℤ)(hs:Mid p (k*s))(ht:Mid p (k*t))
 (a b:ZMod p)(ed:b-a=(s:ZMod p) ∨ b-a= -(s:ZMod p) ∨ b-a=(t:ZMod p) ∨ b-a= -(t:ZMod p)):
 Mid p ((((k:ZMod p)*b).val:ℤ)-((k:ZMod p)*a).val):=by
 have tr (z:ℤ)(hz:Mid p z)(e:(z:ZMod p)=(k:ZMod p)*(b-a)):
   Mid p ((((k:ZMod p)*b).val:ℤ)-((k:ZMod p)*a).val):=by
  apply midShift _ hz
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  simpa only[Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,←mul_sub] using e
 rcases ed with h|h|h|h
 · exact tr (k*s) hs (by rw[h];push_cast;rfl)
 · exact tr (-(k*s)) (midNeg hs) (by rw[h];push_cast;ring)
 · exact tr (k*t) ht (by rw[h];push_cast;rfl)
 · exact tr (-(k*t)) (midNeg ht) (by rw[h];push_cast;ring)
end ErdosCircleAllLabels25
end


-- ErdosCircleResonantGrid25
section
namespace ErdosCircleResonantGrid25
open ErdosCircleTwoSpeeds25
private theorem grid (d e s b u v x y h N:ℤ)(ep:0<e)
 (hs:s*u+e*x=1)(hb:b*v+d*y=1):
 ∃ k z:ℤ, k*(d*s) ≡ d*h [ZMOD d*e] ∧ k*b ≡ z [ZMOD d*e] ∧
  -2*e≤4*z-N ∧ 4*z-N≤2*e:=by
 let r:=u*h*b
 let w:ℤ:=(N-4*r+2*e)/(4*e)
 let z:ℤ:=r+e*w
 have pe:0<4*e:=by omega
 have em:0≤(N-4*r+2*e)%(4*e):=Int.emod_nonneg _ (by omega)
 have el:(N-4*r+2*e)%(4*e)<4*e:=Int.emod_lt_of_pos _ pe
 have dv:(N-4*r+2*e)%(4*e)+(4*e)*w=N-4*r+2*e:=Int.emod_add_mul_ediv _ _
 refine ⟨u*h+e*w*v,z,Int.modEq_iff_dvd.mpr ⟨x*h-w*v*s,?_⟩,Int.modEq_iff_dvd.mpr ⟨w*y,?_⟩,?_,?_⟩
 · linear_combination -(d*h)*hs
 · dsimp only[z,r];linear_combination -(e*w)*hb
 · dsimp only[z];linarith only[dv,el]
 · dsimp only[z];linarith only[dv,em]
private theorem mid {p u z:ℤ}(h:u ≡ z [ZMOD p])(hw:p<3*z ∧ 3*z<2*p):Mid p u:=
 midShift h.symm ⟨0,by simpa only[mul_zero,sub_zero] using hw⟩
private theorem residue (d e:ℤ)(dp:0<d)(ep:2≤ e):
 d*e≤3*(d*(e/2)) ∧ 2*(d*(e/2))≤ d*e:=by
 have a:e≤3*(e/2):=by omega
 have b:2*(e/2)≤ e:=by omega
 constructor
 · have q:=mul_le_mul_of_nonneg_left a dp.le;linarith only[q]
 · have q:=mul_le_mul_of_nonneg_left b dp.le;linarith only[q]
theorem single (d e s b u v x y:ℤ)(dp:6<d)(ep:2≤ e)(ex:e≠3)
 (hs:s*u+e*x=1)(hb:b*v+d*y=1):
 ∃ k:ℤ, Mid (d*e) (k*(d*s)) ∧ Mid (d*e) (k*b):=by
 have h:e<3*(e/2):=by omega
 have a:=mul_lt_mul_of_pos_left h (show 0<d by omega)
 have bnd:=residue d e (by omega) ep
 have z6:6*e<d*e:=mul_lt_mul_of_pos_right dp (by omega)
 obtain ⟨k,z,ht,hb',lo,hi⟩:=grid d e s b u v x y (e/2) (2*(d*e)) (by omega) hs hb
 refine ⟨k,mid ht ⟨?_,?_⟩,mid hb' ⟨?_,?_⟩⟩ <;> linarith only[a,bnd.2,z6,lo,hi,ep]
theorem twice (d e s b u v x y:ℤ)(dp:6<d)(ep:2≤ e)
 (hs:s*u+e*x=1)(hb:b*v+d*y=1):
 ∃ k:ℤ, Mid (d*e) (k*(d*s+2*b)) ∧ Mid (d*e) (k*b):=by
 let p:=d*e;let r:=d*(e/2)
 have bnd:p≤3*r ∧ 2*r≤ p:=residue d e (by omega) ep
 have z6:6*e<p:=mul_lt_mul_of_pos_right dp (by omega)
 obtain ⟨k,z,ht,hb',lo,hi⟩:=grid d e s b u v x y (e/2) (3*p-2*r) (by omega) hs hb
 have hz:p<3*z ∧ 3*z<2*p:=by constructor <;> omega
 have ha:p<3*(r+2*z-p) ∧ 3*(r+2*z-p)<2*p:=by constructor <;> omega
 obtain ⟨i,ei⟩:=Int.modEq_iff_dvd.mp ht
 obtain ⟨j,ej⟩:=Int.modEq_iff_dvd.mp hb'
 have total:k*(d*s+2*b) ≡ r+2*z-p [ZMOD p]:=Int.modEq_iff_dvd.mpr ⟨i+2*j-1,by dsimp only[r,p];linear_combination ei+2*ej⟩
 exact ⟨k,mid total ha,mid hb' hz⟩
end ErdosCircleResonantGrid25
end


-- ErdosCircleStretch25
section
/- Stretch a strict circular middle third into the discrete Andrásfai target. -/
namespace ErdosCircleStretch25
theorem edge {p:ℕ}(hp:0<p)(x y:Fin p)
 (h:∃q:ℤ,(p:ℤ)<3*((y.val:ℤ)-x.val-p*q) ∧ 3*((y.val:ℤ)-x.val-p*q)<2*p):
 p≤(3*y.val+(3*p-1)-3*x.val)%(3*p-1) ∧ (3*y.val+(3*p-1)-3*x.val)%(3*p-1)<2*p:=by
 obtain ⟨q,lo,hi⟩:=h
 have xz:=x.isLt;have yz:=y.isLt
 have x₀:(0:ℤ)≤ x.val:=Int.natCast_nonneg _
 have y₀:(0:ℤ)≤ y.val:=Int.natCast_nonneg _
 have x₁:(x.val:ℤ)<p:=by omega
 have y₁:(y.val:ℤ)<p:=by omega
 have pp:(0:ℤ)<p:=by omega
 have qs:q=0 ∨ q= -1:=by
  by_contra hq
  rcases (show q≤ -2 ∨ 1≤ q by omega) with bad|bad
  · have z:=mul_le_mul_of_nonneg_left bad pp.le
    linarith only[z,hi,x₁,y₀,pp]
  · have z:=mul_le_mul_of_nonneg_left bad pp.le
    linarith only[z,lo,x₀,y₁,pp]
 rcases qs with rfl|rfl
 · simp only[mul_zero,sub_zero]at lo hi
   have e:3*y.val+(3*p-1)-3*x.val=(3*y.val-3*x.val)+(3*p-1):=by omega
   have small:3*y.val-3*x.val<3*p-1:=by omega
   rw[e,Nat.add_mod_right,Nat.mod_eq_of_lt small];omega
 · simp only[mul_neg,mul_one,sub_neg_eq_add]at lo hi
   have small:3*y.val+(3*p-1)-3*x.val<3*p-1:=by omega
   rw[Nat.mod_eq_of_lt small];omega
end ErdosCircleStretch25
end

-- ErdosCycleEdges
section
namespace ErdosCycleFrame
open Finset SimpleGraph
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

end ErdosCycleFrame
end

-- ErdosFiniteAndrasfai
section
namespace ErdosFiniteAndrasfai
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2
def Rel(d:ℕ)(i j:Fin (3*d-1)):Prop:=d≤(j.val+(3*d-1)-i.val)%(3*d-1) ∧ (j.val+(3*d-1)-i.val)%(3*d-1)<2*d
instance(d:ℕ)(i j:Fin (3*d-1)):Decidable (Rel d i j):=by unfold Rel;infer_instance
theorem exactHalf{V:Type}[Fintype V](G:SimpleGraph V)(d:ℕ)(hd:1≤ d)(f:V→ Fin (3*d-1))
 (map:∀i j,G.Adj i j → Rel d (f i) (f j)):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 have ex:∃U:Set V,2*U.ncard+1≥ Fintype.card V ∧ 50*(G.induce U).edgeSet.ncard≤ Fintype.card V^2:=by
  by_contra! h
  exact not_hom_andrasfai G (fun U hu=>h U hu) (fun H=>five_mul_edges_lt_sq H) d hd f map
 obtain ⟨U,hu,ec⟩:=ex
 let S:=U.toFinset
 have su:(S:Set V)=U:=by simp[S]
 have sc:S.card=U.ncard:=by rw[←su,Set.ncard_coe_finset]
 obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq (show Fintype.card V/2≤ S.card by omega)
 have b:∑u∈T,(T.filter (G.Adj u)).card≤∑u∈S,(S.filter (G.Adj u)).card:=
  (Finset.sum_le_sum (fun u _=>Finset.card_le_card (Finset.filter_subset_filter _ ts))).trans (Finset.sum_le_sum_of_subset ts)
 rw[←ErdosCycleFrame.two_mul_induce_edgeSet_ncard,←ErdosCycleFrame.two_mul_induce_edgeSet_ncard,su]at b
 exact ⟨T,sz,by omega⟩
end ErdosFiniteAndrasfai
end

-- ErdosCircleFiniteAll25
section
namespace ErdosCircleFiniteAll25
open SimpleGraph ErdosCircleTwoSpeeds25
theorem ofCharacter {V:Type}[Fintype V](G:SimpleGraph V)(p:ℕ)[NeZero p](a b k:ℤ)
 (hk:Mid p (k*a))(hkr:Mid p (k*b))
 (f:V→ ZMod p)(placing:∀u v,G.Adj u v → f v-f u=(a:ZMod p) ∨ f v-f u= -(a:ZMod p) ∨ f v-f u=(b:ZMod p) ∨ f v-f u= -(b:ZMod p)):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 have pp:0<p:=Nat.pos_of_ne_zero (NeZero.ne p)
 let φ(v:V):Fin (3*p-1):=⟨3*((k:ZMod p)*f v).val,by have z:=ZMod.val_lt ((k:ZMod p)*f v);omega⟩
 refine ErdosFiniteAndrasfai.exactHalf G p pp φ ?_
 intro u v huv
 exact ErdosCircleStretch25.edge pp ⟨((k:ZMod p)*f u).val,ZMod.val_lt _⟩ ⟨((k:ZMod p)*f v).val,ZMod.val_lt _⟩
   (ErdosCircleAllLabels25.transfer a b k hk hkr _ _ (placing u v huv))
end ErdosCircleFiniteAll25
end

-- ErdosCircleHosts25
section
namespace ErdosCircleHosts25
open SimpleGraph
abbrev With {p:ℕ}(a b x:ZMod p):Prop:=x=a ∨ x= -a ∨ x=b ∨ x= -b
abbrev Difference {p:ℕ}(x y:Fin p):ZMod p:=(y.val:ZMod p)-x.val
def g12:SimpleGraph (Fin 12) where
 Adj i j:=With 2 3 (Difference i j)
 symm:=⟨by decide +kernel⟩
 loopless:=⟨by decide +kernel⟩
instance :DecidableRel g12.Adj:=fun i j=>inferInstanceAs (Decidable (With 2 3 (Difference i j)))
theorem tri12:g12.CliqueFree 3:=by
 intro t h
 obtain ⟨i,j,k,x,y,z,_⟩:=is3Clique_iff.mp h
 have test:∀i j k:Fin 12,g12.Adj i j→ g12.Adj i k→¬ g12.Adj j k:=by decide +kernel
 exact test _ _ _ x y z
def g13:SimpleGraph (Fin 13) where
 Adj i j:=With 1 5 (Difference i j)
 symm:=⟨by decide +kernel⟩
 loopless:=⟨by decide +kernel⟩
instance :DecidableRel g13.Adj:=fun i j=>inferInstanceAs (Decidable (With 1 5 (Difference i j)))
theorem tri13:g13.CliqueFree 3:=by
 intro t h
 obtain ⟨i,j,k,x,y,z,_⟩:=is3Clique_iff.mp h
 have test:∀i j k:Fin 13,g13.Adj i j→ g13.Adj i k→¬ g13.Adj j k:=by decide +kernel
 exact test _ _ _ x y z
end ErdosCircleHosts25
end

-- ErdosCircleShortStep25
section
/- The one-dimensional pigeonhole for a prime-order two-distance template.
This step is valid on every sufficiently large cycle. -/
namespace ErdosCircleShortStep25
private theorem sameBox (p x y:ℕ)(pp:0<p)(e:8*x/p=8*y/p):
 8*(x-y)<p ∧ 8*(y-x)<p:=by
 have a:=Nat.mod_add_div (8*x) p
 have b:=Nat.mod_add_div (8*y) p
 have c:=Nat.mod_lt (8*x) pp
 have d:=Nat.mod_lt (8*y) pp
 rw[e]at a
 omega
theorem shortStep(p:ℕ)(r:ZMod p)(hp:64<p):
 ∃ (step : ℕ) (offset : ℤ), 1 ≤ step ∧ step ≤ 8 ∧ 8 * offset.natAbs < p ∧ (offset : ZMod p) = (step : ZMod p) * r:=by
 let : NeZero p:=⟨by omega⟩
 have pp:0<p:=by omega
 let u (i:Fin 9):ℕ:=((i.val:ZMod p)*r).val
 have ul(i:Fin 9):u i<p:=ZMod.val_lt _
 have cu(i:Fin 9):(u i:ZMod p)=(i.val:ZMod p)*r:=ZMod.natCast_zmod_val _
 let box(i:Fin 9):Fin 8:=⟨8*u i/p,(Nat.div_lt_iff_lt_mul pp).2 (by have z:=ul i;omega)⟩
 obtain ⟨i₀,j₀,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt box (by decide)
 obtain ⟨i,j,lt,e⟩:∃i j:Fin 9,i<j ∧ box i=box j:=by
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨_,_,l,eq⟩
  · exact ⟨_,_,l,eq.symm⟩
 have ij:i.val<j.val:=lt
 have m0:0<j.val-i.val:=by omega
 have ml:j.val-i.val≤8:=by have J:=j.isLt;omega
 have ab:=sameBox p (u j) (u i) pp (congrArg Fin.val e.symm)
 let b:ℤ:=(u j:ℤ)-(u i:ℤ)
 refine ⟨j.val-i.val,b,m0,ml,?_,?_⟩
 · by_cases s:u i≤ u j
   · have bb:b=((u j-u i:ℕ):ℤ):=by dsimp[b];omega
     rw[bb,Int.natAbs_natCast];exact ab.1
   · have bb:b= -((u i-u j:ℕ):ℤ):=by dsimp[b];omega
     rw[bb,Int.natAbs_neg,Int.natAbs_natCast];exact ab.2
 · dsimp only[b];push_cast;rw[cu,cu,Nat.cast_sub (by omega : i.val≤ j.val)];ring
end ErdosCircleShortStep25
end

-- ErdosCircleSmallOrder25
section
namespace ErdosCircleSmallOrder25
open ErdosCircleTwoSpeeds25
theorem gridParams (p t b m:ℤ)(hp:6*m<p)(mz:0 < m)
 (nz:¬ p∣t)(lc:∃i j k:ℤ,t*i+b*j+p*k=1)(period:p∣m*t):
 ∃ d e s u v x y:ℤ,p=d*e ∧ t=d*s ∧ 6<d ∧ 2≤ e ∧ s*u+e*x=1 ∧ b*v+d*y=1:=by
 let d:ℤ:=Int.gcd t p
 have dp:0<d:=by dsimp only[d];exact_mod_cast Int.gcd_pos_of_ne_zero_right t (by omega:p≠0)
 obtain ⟨s,ts⟩:=Int.gcd_dvd_left t p
 obtain ⟨e,pe⟩:=Int.gcd_dvd_right t p
 change t=d*s at ts;change p=d*e at pe
 let u:=Int.gcdA t p;let x:=Int.gcdB t p
 have bez:d=t*u+p*x:=Int.gcd_eq_gcd_ab t p
 have ident:s*u+e*x=1:=by
  apply mul_left_cancel₀ dp.ne'
  calc d*(s*u+e*x)=(d*s)*u+(d*e)*x:=by ring
       _=d*1:=by rw[←ts,←pe,←bez,mul_one]
 have ep:0<e:=by
  by_contra! h
  have z:=mul_nonpos_of_nonneg_of_nonpos dp.le h
  omega
 have ep2:2≤ e:=by
  by_contra! h;have one:e=1:=by omega
  apply nz;refine ⟨s,?_⟩;rw[pe,one,mul_one];exact ts
 obtain ⟨w,ew⟩:=period
 have ms:m*s=e*w:=by
  apply mul_left_cancel₀ dp.ne'
  calc d*(m*s)=m*t:=by rw[ts];ring
       _=p*w:=ew
       _=d*(e*w):=by rw[pe];ring
 have em:e∣m:=⟨w*u+m*x,by linear_combination -m*ident+u*ms⟩
 have bound:=Int.le_of_dvd mz em
 have d6:6<d:=by
  by_contra! le
  have z:=mul_le_mul_of_nonneg_right le ep.le
  omega
 obtain ⟨i,j,k,hg⟩:=lc
 refine ⟨d,e,s,u,j,x,s*i+e*k,pe,ts,d6,ep2,ident,?_⟩
 calc b*j+d*(s*i+e*k)= (d*s)*i+b*j+(d*e)*k:=by ring
      _ = 1:=by rw[←ts,←pe];exact hg
theorem one (p t b m:ℤ)(hp:6*m<p)(mz:0 < m)
 (nz:¬p∣t)(three:¬p∣3*t)(lc:∃i j k:ℤ,t*i+b*j+p*k=1)(period:p∣m*t):
 ∃k:ℤ,Mid p (k*t) ∧ Mid p (k*b):=by
 obtain ⟨d,e,s,u,v,x,y,pe,ts,dp,ep,h,bz⟩:=gridParams p t b m hp mz nz lc period
 have no:e≠3:=by
  intro eq;apply three;refine ⟨s,?_⟩;rw[pe,ts,eq];ring
 rw[pe,ts];exact ErdosCircleResonantGrid25.single d e s b u v x y dp ep no h bz
theorem two (p t b m:ℤ)(hp:6*m<p)(mz:0 < m)
 (nz:¬p∣t)(lc:∃i j k:ℤ,t*i+b*j+p*k=1)(period:p∣m*t):
 ∃k:ℤ,Mid p (k*(t+2*b)) ∧ Mid p (k*b):=by
 obtain ⟨d,e,s,u,v,x,y,pe,ts,dp,ep,h,bz⟩:=gridParams p t b m hp mz nz lc period
 rw[pe,ts];exact ErdosCircleResonantGrid25.twice d e s b u v x y dp ep h bz

private theorem grid (d e s b u v x y h N:ℤ)(ep:0<e)
 (hs:s*u+e*x=1)(hb:b*v+d*y=1):
 ∃ k z:ℤ, k*(d*s) ≡ d*h [ZMOD d*e] ∧ k*b ≡ z [ZMOD d*e] ∧
  -2*e≤4*z-N ∧ 4*z-N≤2*e:=by
 let r:=u*h*b
 let w:ℤ:=(N-4*r+2*e)/(4*e)
 let z:ℤ:=r+e*w
 have pe:0<4*e:=by omega
 have em:0≤(N-4*r+2*e)%(4*e):=Int.emod_nonneg _ (by omega)
 have el:(N-4*r+2*e)%(4*e)<4*e:=Int.emod_lt_of_pos _ pe
 have dv:(N-4*r+2*e)%(4*e)+(4*e)*w=N-4*r+2*e:=Int.emod_add_mul_ediv _ _
 refine ⟨u*h+e*w*v,z,Int.modEq_iff_dvd.mpr ⟨x*h-w*v*s,?_⟩,Int.modEq_iff_dvd.mpr ⟨w*y,?_⟩,?_,?_⟩
 · linear_combination -(d*h)*hs
 · dsimp only[z,r];linear_combination -(e*w)*hb
 · dsimp only[z];linarith only[dv,el]
 · dsimp only[z];linarith only[dv,em]
private theorem mid {p u z:ℤ}(h:u ≡ z [ZMOD p])(hw:p<3*z ∧ 3*z<2*p):Mid p u:=
 midShift h.symm ⟨0,by simpa only[mul_zero,sub_zero] using hw⟩
private theorem residue (d e:ℤ)(dp:0<d)(ep:2≤ e):
 d*e≤3*(d*(e/2)) ∧ 2*(d*(e/2))≤ d*e:=by
 have a:e≤3*(e/2):=by omega
 have b:2*(e/2)≤ e:=by omega
 constructor
 · have q:=mul_le_mul_of_nonneg_left a dp.le;linarith only[q]
 · have q:=mul_le_mul_of_nonneg_left b dp.le;linarith only[q]
theorem indexFour (d e s b u v x y:ℤ)(dp:3<d)(ep:2≤ e)(ex:e≠3)
 (hs:s*u+e*x=1)(hb:b*v+d*y=1):
 ∃ k:ℤ, Mid (d*e) (k*(d*s)) ∧ Mid (d*e) (k*b):=by
 have h:e<3*(e/2):=by omega
 have a:=mul_lt_mul_of_pos_left h (show 0<d by omega)
 have bnd:=residue d e (by omega) ep
 have z6:3*e<d*e:=mul_lt_mul_of_pos_right dp (by omega)
 obtain ⟨k,z,ht,hb',lo,hi⟩:=grid d e s b u v x y (e/2) (2*(d*e)) (by omega) hs hb
 refine ⟨k,mid ht ⟨?_,?_⟩,mid hb' ⟨?_,?_⟩⟩ <;> linarith only[a,bnd.2,z6,lo,hi,ep]

theorem third (e s b u v x y:ℤ)(ep:6<e)(ee:2∣e)(even:2∣b)(non:¬e∣b)
 (hs:s*u+e*x=1)(hb:b*v+3*y=1):
 ∃k:ℤ,Mid (3*e) (k*(3*s)) ∧ Mid (3*e) (k*b):=by
 let h:=e/2-1
 obtain ⟨k,z,ht,hb',lo,hi⟩:=grid 3 e s b u v x y h (2*(3*e)) (by omega) hs hb
 have p:e≤ z ∧ z≤2*e:=by omega
 have eo:2*(e/2)=e:=by obtain ⟨a,ha⟩:=ee;omega
 obtain ⟨i,ei⟩:=Int.modEq_iff_dvd.mp ht
 obtain ⟨j,ej⟩:=Int.modEq_iff_dvd.mp hb'
 have ks:h=k*s+e*i:=by linarith only[ei]
 have no:¬e∣z:=by
  rintro ⟨w,zw⟩;apply non
  obtain ⟨B,hB⟩:=even
  have one:b*h=B*e-b:=by dsimp only[h];rw[hB];linear_combination B*eo
  have two:k*b=e*(w-3*j):=by rw[zw]at ej;linear_combination -ej
  refine ⟨B-(w-3*j)*s-b*i,?_⟩
  calc b=B*e-b*h:=by linarith only[one]
       _=B*e-((k*b)*s+b*(e*i)):=by rw[ks];ring
       _=e*(B-(w-3*j)*s-b*i):=by rw[two];ring
 have nz1:z≠e:=by intro he;apply no;rw[he]
 have nz2:z≠2*e:=by intro he;apply no;exact ⟨2,by rw[he];ring⟩
 have b₁:3*e<3*(3*h) ∧ 3*(3*h)<2*(3*e):=by dsimp only[h];omega
 have b₂:3*e<3*z ∧ 3*z<2*(3*e):=by omega
 exact ⟨k,mid ht b₁,mid hb' b₂⟩

end ErdosCircleSmallOrder25
end

-- ErdosCircleNormalized25
section
namespace ErdosCircleNormalized25
open ErdosCircleTwoSpeeds25
private theorem signed {p x j:ℤ}(h:Mid p ((x.natAbs:ℤ)*j)):Mid p (x*j):=by
 rcases (show (x.natAbs:ℤ)=x ∨ (x.natAbs:ℤ)= -x by rw[Int.natCast_natAbs];exact abs_choice _) with e|e
 · rwa[e]at h
 · rw[e,neg_mul]at h;simpa only[neg_neg] using midNeg h
theorem normalizedStep (p:ℕ)[NeZero p](a b:ℤ)(hp:64<p)(first:a=1):
 (∃k:ℤ,Mid p (k*a) ∧ Mid p (k*b)) ∨
 ∃m:ℕ,0 < m ∧ m≤8 ∧ ∃t:ℤ,t∈([a,b,a-2*b,a+2*b,b-2*a,b+2*a]:List ℤ) ∧ ((m:ZMod p)*(t:ZMod p)=0):=by
 obtain ⟨m,y,mp,mb,sy,ey⟩:=ErdosCircleShortStep25.shortStep p (b:ZMod p) hp
 let x:ℤ:=m
 have sx:8*x.natAbs<p:=by dsimp only[x];rw[Int.natAbs_natCast];omega
 have ex:(x:ZMod p)=(m:ZMod p)*(a:ZMod p):=by simp only[x,first,Int.cast_natCast,Int.cast_one,mul_one]
 by_cases gn:0<x.natAbs ∧ 0<y.natAbs ∧ x.natAbs≠2*y.natAbs ∧ y.natAbs≠2*x.natAbs
 · left
   obtain ⟨j,hx,hy⟩:=simultaneous p x.natAbs y.natAbs gn.1 gn.2.1 sx sy gn.2.2.1 gn.2.2.2
   refine ⟨(m:ℤ)*j,midShift ((ZMod.intCast_eq_intCast_iff ..).mp ?_) (signed hx),midShift ((ZMod.intCast_eq_intCast_iff ..).mp ?_) (signed hy)⟩
   · push_cast;rw[ex];ring
   · push_cast;rw[ey];ring
 · right;refine ⟨m,mp,mb,?_⟩
   have xx:(x.natAbs:ℤ)=x ∨ (x.natAbs:ℤ)= -x:=by rw[Int.natCast_natAbs];exact abs_choice _
   have yy:(y.natAbs:ℤ)=y ∨ (y.natAbs:ℤ)= -y:=by rw[Int.natCast_natAbs];exact abs_choice _
   have cases:x=0 ∨ y=0 ∨ x-2*y=0 ∨ x+2*y=0 ∨ y-2*x=0 ∨ y+2*x=0:=by
    rcases xx with h|h <;> rcases yy with k|k <;> omega
   rcases cases with h|h|h|h|h|h
   · refine ⟨a,by simp,?_⟩;rw[←ex,h];norm_num
   · refine ⟨b,by simp,?_⟩;rw[←ey,h];norm_num
   · refine ⟨a-2*b,by simp,?_⟩;have z:=congrArg (fun q:ℤ=>(q:ZMod p)) h;push_cast at z ⊢;rw[ex,ey]at z;linear_combination z
   · refine ⟨a+2*b,by simp,?_⟩;have z:=congrArg (fun q:ℤ=>(q:ZMod p)) h;push_cast at z ⊢;rw[ex,ey]at z;linear_combination z
   · refine ⟨b-2*a,by simp,?_⟩;have z:=congrArg (fun q:ℤ=>(q:ZMod p)) h;push_cast at z ⊢;rw[ex,ey]at z;linear_combination z
   · refine ⟨b+2*a,by simp,?_⟩;have z:=congrArg (fun q:ℤ=>(q:ZMod p)) h;push_cast at z ⊢;rw[ex,ey]at z;linear_combination z

theorem middle (p:ℕ)(large:64<p)(a b:ℤ)(first:a=1)
 (connected:∃ i j h:ℤ,a*i+b*j+(p:ℤ)*h=1)
 (free:∀t∈([a,b,3*a,3*b,a-2*b,a+2*b,b-2*a,b+2*a]:List ℤ),¬(p:ℤ)∣t):
 ∃k:ℤ,Mid p (k*a) ∧ Mid p (k*b):=by
 let : NeZero p:=⟨by omega⟩
 rcases normalizedStep p a b large first with already|⟨m,mp,mb,t,mem,per⟩
 · exact already
 have m8:(m:ℤ)≤8:=by exact_mod_cast mb
 have hp:6*(m:ℤ)<p:=by omega
 have m0:0<(m:ℤ):=by exact_mod_cast mp
 have period:(p:ℤ)∣(m:ℤ)*t:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa only[Int.cast_mul,Int.cast_natCast] using per)
 simp only[List.mem_cons,List.not_mem_nil,or_false]at mem
 obtain ⟨i,j,h,gen⟩:=connected
 rcases mem with eq|eq|eq|eq|eq|eq <;> subst t
 · exact ErdosCircleSmallOrder25.one p a b m hp m0 (free _ (by simp)) (free _ (by simp)) ⟨i,j,h,gen⟩ period
 · obtain ⟨k,q,w⟩:=ErdosCircleSmallOrder25.one p b a m hp m0 (free _ (by simp)) (free _ (by simp)) ⟨j,i,h,by linear_combination gen⟩ period
   exact ⟨k,w,q⟩
 · obtain ⟨k,q,w⟩:=ErdosCircleSmallOrder25.two p (a-2*b) b m hp m0 (free _ (by simp)) ⟨i,j+2*i,h,by linear_combination gen⟩ period
   exact ⟨k,by simpa only[sub_add_cancel] using q,w⟩
 · obtain ⟨k,q,w⟩:=ErdosCircleSmallOrder25.two p (a+2*b) (-b) m hp m0 (free _ (by simp)) ⟨i,2*i-j,h,by linear_combination gen⟩ period
   have eq:(a+2*b)+2*(-b)=a:=by ring
   rw[eq]at q;rw[mul_neg]at w;exact ⟨k,q,by simpa only[neg_neg] using midNeg w⟩
 · obtain ⟨k,q,w⟩:=ErdosCircleSmallOrder25.two p (b-2*a) a m hp m0 (free _ (by simp)) ⟨j,i+2*j,h,by linear_combination gen⟩ period
   exact ⟨k,w,by simpa only[sub_add_cancel] using q⟩
 · obtain ⟨k,q,w⟩:=ErdosCircleSmallOrder25.two p (b+2*a) (-a) m hp m0 (free _ (by simp)) ⟨j,2*j-i,h,by linear_combination gen⟩ period
   have eq:(b+2*a)+2*(-a)=b:=by ring
   rw[eq]at q;rw[mul_neg]at w;exact ⟨k,by simpa only[neg_neg] using midNeg w,q⟩
end ErdosCircleNormalized25
end

-- ErdosCircleNormalizedSmall25
section
/- Exhaustive small prime-order audit with ordinary finite decisions; no native
decider or external code is a premise. The Ramsey 13 exception is explicit. -/
namespace ErdosCircleNormalizedSmall25
open ErdosCircleTwoSpeeds25
def tiny (p:ℕ) : Prop := 1<p → ∀r:Fin p,
 (3:ZMod p)≠0 → 3*(r.val:ZMod p)≠0 → (r.val:ZMod p)≠0 → (r.val:ZMod p)≠2 → (r.val:ZMod p)≠ -2 →
 2*(r.val:ZMod p)≠1 → 2*(r.val:ZMod p)≠ -1 →
 (p≠13 ∨ (r.val≠5 ∧ r.val≠8)) →
 ∃ k:Fin p, (p < 3*k.val ∧ 3*k.val<2*p) ∧ (p < 3*((k.val*r.val)%p) ∧ 3*((k.val*r.val)%p)<2*p)
private instance(p:ℕ):Decidable (tiny p):=by unfold tiny;infer_instance
private theorem p0:tiny 0:=by decide +kernel
private theorem p1:tiny 1:=by decide +kernel
private theorem p2:tiny 2:=by decide +kernel
private theorem p3:tiny 3:=by decide +kernel
private theorem p4:tiny 4:=by decide +kernel
private theorem p5:tiny 5:=by decide +kernel
private theorem p6:tiny 6:=by decide +kernel
private theorem p7:tiny 7:=by decide +kernel
private theorem p8:tiny 8:=by decide +kernel
private theorem p9:tiny 9:=by decide +kernel
private theorem p10:tiny 10:=by decide +kernel
private theorem p11:tiny 11:=by decide +kernel
private theorem p12:tiny 12:=by decide +kernel
private theorem p13:tiny 13:=by decide +kernel
private theorem p14:tiny 14:=by decide +kernel
private theorem p15:tiny 15:=by decide +kernel
private theorem p16:tiny 16:=by decide +kernel
private theorem p17:tiny 17:=by decide +kernel
private theorem p18:tiny 18:=by decide +kernel
private theorem p19:tiny 19:=by decide +kernel
private theorem p20:tiny 20:=by decide +kernel
private theorem p21:tiny 21:=by decide +kernel
private theorem p22:tiny 22:=by decide +kernel
private theorem p23:tiny 23:=by decide +kernel
private theorem p24:tiny 24:=by decide +kernel
private theorem p25:tiny 25:=by decide +kernel
private theorem p26:tiny 26:=by decide +kernel
private theorem p27:tiny 27:=by decide +kernel
private theorem p28:tiny 28:=by decide +kernel
private theorem p29:tiny 29:=by decide +kernel
private theorem p30:tiny 30:=by decide +kernel
private theorem p31:tiny 31:=by decide +kernel
private theorem p32:tiny 32:=by decide +kernel
private theorem p33:tiny 33:=by decide +kernel
private theorem p34:tiny 34:=by decide +kernel
private theorem p35:tiny 35:=by decide +kernel
private theorem p36:tiny 36:=by decide +kernel
private theorem p37:tiny 37:=by decide +kernel
private theorem p38:tiny 38:=by decide +kernel
private theorem p39:tiny 39:=by decide +kernel
private theorem p40:tiny 40:=by decide +kernel
private theorem p41:tiny 41:=by decide +kernel
private theorem p42:tiny 42:=by decide +kernel
private theorem p43:tiny 43:=by decide +kernel
private theorem p44:tiny 44:=by decide +kernel
private theorem p45:tiny 45:=by decide +kernel
private theorem p46:tiny 46:=by decide +kernel
private theorem p47:tiny 47:=by decide +kernel
private theorem p48:tiny 48:=by decide +kernel
private theorem p49:tiny 49:=by decide +kernel
private theorem p50:tiny 50:=by decide +kernel
private theorem p51:tiny 51:=by decide +kernel
private theorem p52:tiny 52:=by decide +kernel
private theorem p53:tiny 53:=by decide +kernel
private theorem p54:tiny 54:=by decide +kernel
private theorem p55:tiny 55:=by decide +kernel
private theorem p56:tiny 56:=by decide +kernel
private theorem p57:tiny 57:=by decide +kernel
private theorem p58:tiny 58:=by decide +kernel
private theorem p59:tiny 59:=by decide +kernel
private theorem p60:tiny 60:=by decide +kernel
private theorem p61:tiny 61:=by decide +kernel
private theorem p62:tiny 62:=by decide +kernel
private theorem p63:tiny 63:=by decide +kernel
private theorem p64:tiny 64:=by decide +kernel
theorem allTiny(p:Fin 65):tiny p.val:=by
 fin_cases p
 · exact p0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
 · exact p8
 · exact p9
 · exact p10
 · exact p11
 · exact p12
 · exact p13
 · exact p14
 · exact p15
 · exact p16
 · exact p17
 · exact p18
 · exact p19
 · exact p20
 · exact p21
 · exact p22
 · exact p23
 · exact p24
 · exact p25
 · exact p26
 · exact p27
 · exact p28
 · exact p29
 · exact p30
 · exact p31
 · exact p32
 · exact p33
 · exact p34
 · exact p35
 · exact p36
 · exact p37
 · exact p38
 · exact p39
 · exact p40
 · exact p41
 · exact p42
 · exact p43
 · exact p44
 · exact p45
 · exact p46
 · exact p47
 · exact p48
 · exact p49
 · exact p50
 · exact p51
 · exact p52
 · exact p53
 · exact p54
 · exact p55
 · exact p56
 · exact p57
 · exact p58
 · exact p59
 · exact p60
 · exact p61
 · exact p62
 · exact p63
 · exact p64
theorem residue (p z:ℕ)(v: p<3*(z%p) ∧ 3*(z%p)<2*p) : Mid p z:=by
 have de:=Nat.mod_add_div z p
 have e:(z:ℤ)-(p:ℤ)*((z/p:ℕ):ℤ)=((z%p:ℕ):ℤ):=by
  have zz : ((z%p:ℕ):ℤ)+(p:ℤ)*((z/p:ℕ):ℤ)=z:=by exact_mod_cast de
  omega
 refine ⟨(z/p:ℕ),?_,?_⟩ <;> rw[e] <;> omega
end ErdosCircleNormalizedSmall25
end

-- ErdosCircleNonprimitive25
section
namespace ErdosCircleNonprimitive25
open ErdosCircleTwoSpeeds25
structure Factors (p a b:ℤ) where
 d : ℤ
 e : ℤ
 s : ℤ
 u : ℤ
 v : ℤ
 x : ℤ
 y : ℤ
 dp : 0<d
 ep : 2≤ e
 pe : p=d*e
 as_ : a=d*s
 unit_ : s*u+e*x=1
 other : b*v+d*y=1
theorem factor (p a b:ℤ)(hp:0<p)(nz:¬p∣a)
 (gen:∃i j k:ℤ,a*i+b*j+p*k=1):Nonempty (Factors p a b):=by
 let d:ℤ:=Int.gcd a p
 have dp:0<d:=by dsimp only[d];exact_mod_cast Int.gcd_pos_of_ne_zero_right a hp.ne'
 obtain ⟨s,as_⟩:=Int.gcd_dvd_left a p
 obtain ⟨e,pe⟩:=Int.gcd_dvd_right a p
 change a=d*s at as_;change p=d*e at pe
 let u:=Int.gcdA a p;let x:=Int.gcdB a p
 have bez:d=a*u+p*x:=Int.gcd_eq_gcd_ab a p
 have id:s*u+e*x=1:=by
  apply mul_left_cancel₀ dp.ne'
  calc d*(s*u+e*x)=(d*s)*u+(d*e)*x:=by ring
       _=d*1:=by rw[←as_,←pe,←bez,mul_one]
 have ep:0<e:=by
  by_contra! h
  have z:=mul_nonpos_of_nonneg_of_nonpos dp.le h
  omega
 have ep2:2≤ e:=by
  by_contra! h;have one:e=1:=by omega
  apply nz;refine ⟨s,?_⟩;rw[pe,one,mul_one];exact as_
 obtain ⟨i,j,k,hg⟩:=gen
 refine ⟨⟨d,e,s,u,j,x,s*i+e*k,dp,ep2,pe,as_,id,?_⟩⟩
 calc b*j+d*(s*i+e*k)= (d*s)*i+b*j+(d*e)*k:=by ring
      _=1:=by rw[←as_,←pe];exact hg
theorem largeIndex {p a b:ℤ}(f:Factors p a b)(dp:3<f.d)(tri:¬p∣3*a):
 ∃k:ℤ,Mid p (k*a) ∧ Mid p (k*b):=by
 rcases f with ⟨D,E,S,U,V,X,Y,dpos,epos,pE,aS,idF,bU⟩
 have no:E≠3:=by
  intro q;apply tri;refine ⟨S,?_⟩;rw[pE,aS,q];ring
 rw[pE,aS]
 exact ErdosCircleSmallOrder25.indexFour _ _ _ _ _ _ _ _ dp epos no idF bU
theorem indexThree {p a b:ℤ}(f:Factors p a b)(g:Factors p b a)(hp:18<p)(d:f.d=3)(e:g.d=2):
 ∃k:ℤ,Mid p (k*a) ∧ Mid p (k*b):=by
 rcases f with ⟨D,E,S,U,V,X,Y,dpos,epos,pE,aS,idF,bU⟩
 rcases g with ⟨D2,E2,S2,U2,V2,X2,Y2,dpos2,epos2,pE2,bS,idG,aU⟩
 change D=3 at d
 change D2=2 at e
 have pe:p=3*E:=by rw[pE,d]
 have p2:p=2*E2:=by rw[pE2,e]
 have bs:b=2*S2:=by rw[bS,e]
 have as_:a=3*S:=by rw[aS,d]
 have ep:6<E:=by omega
 have ee:2∣E:=by omega
 have nog:¬E∣b:=by
  rintro ⟨q,bq⟩
  have common:E∣(2:ℤ):=by
   refine ⟨q*U2+3*X2,?_⟩
   calc 2=D2*1:=by rw[e,mul_one]
        _=D2*(S2*U2+E2*X2):=by rw[idG]
        _=b*U2+p*X2:=by rw[bS,pE2];ring
        _=E*(q*U2+3*X2):=by rw[bq,pe];ring
  have :=Int.le_of_dvd (by decide:0<(2:ℤ)) common;omega
 have hb:b*V+3*Y=1:=by simpa only[d] using bU
 rw[pe,as_]
 exact ErdosCircleSmallOrder25.third _ _ _ _ _ _ _ ep ee ⟨_,bs⟩ nog idF hb
theorem all {p a b:ℤ}(f:Factors p a b)(g:Factors p b a)(hp:18<p)
 (ta:¬p∣3*a)(tb:¬p∣3*b):
 f.d=1 ∨ g.d=1 ∨ ∃k:ℤ,Mid p (k*a) ∧ Mid p (k*b):=by
 by_cases h:f.d=1
 · exact Or.inl h
 by_cases j:g.d=1
 · exact Or.inr (Or.inl j)
 right;right
 by_cases l:3<f.d
 · exact largeIndex f l ta
 by_cases r:3<g.d
 · obtain ⟨k,x,y⟩:=largeIndex g r tb;exact ⟨k,y,x⟩
 have neq:f.d≠g.d:=by
  intro eq
  have common:f.d∣(1:ℤ):=by
   refine ⟨g.s*f.v+f.y,?_⟩
   linear_combination -f.other+f.v*g.as_-(g.s*f.v)*eq
  have bound:=Int.le_of_dvd (by decide:0<(1:ℤ)) common
  have := f.dp;omega
 have df:=f.dp;have dg:=g.dp
 rcases (show (f.d=3 ∧ g.d=2) ∨ (f.d=2 ∧ g.d=3) by omega) with ⟨fd,gd⟩|⟨fd,gd⟩
 · exact indexThree f g hp fd gd
 · obtain ⟨k,x,y⟩:=indexThree g f hp gd fd;exact ⟨k,y,x⟩
end ErdosCircleNonprimitive25
end

-- ErdosCircleAllOrders25
section
namespace ErdosCircleAllOrders25
open ErdosCircleTwoSpeeds25 ErdosCircleNonprimitive25
def Free {p:ℕ}(a b:ZMod p):Prop:=
 a≠0 ∧ b≠0 ∧ 3*a≠0 ∧ 3*b≠0 ∧ a≠2*b ∧ a≠ -(2*b) ∧ b≠2*a ∧ b≠ -(2*a)
theorem freeInt {p:ℕ}(a b:ℤ)(h:Free (a:ZMod p) (b:ZMod p)):
 ∀t∈([a,b,3*a,3*b,a-2*b,a+2*b,b-2*a,b+2*a]:List ℤ),¬(p:ℤ)∣t:=by
 intro t mem dv
 have z:((t:ℤ):ZMod p)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
 obtain ⟨a0,b0,a3,b3,ap,am,bp,bm⟩:=h
 simp only[List.mem_cons,List.not_mem_nil,or_false]at mem
 rcases mem with e|e|e|e|e|e|e|e <;> subst t <;> push_cast at z
 · exact a0 z
 · exact b0 z
 · exact a3 z
 · exact b3 z
 · exact ap (sub_eq_zero.mp z)
 · exact am (eq_neg_of_add_eq_zero_left z)
 · exact bp (sub_eq_zero.mp z)
 · exact bm (eq_neg_of_add_eq_zero_left z)
theorem normal(p:ℕ)(hp:18<p)(b:ZMod p)(free:Free (1:ZMod p) b):
 ∃k:ℤ,Mid p k ∧ Mid p (k*b.val):=by
 let :NeZero p:=⟨by omega⟩
 by_cases large:64<p
 · have hf:Free ((1:ℤ):ZMod p) ((b.val:ℤ):ZMod p):=by simpa only[Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val] using free
   obtain ⟨k,x,y⟩:=ErdosCircleNormalized25.middle p large 1 b.val rfl ⟨1,0,0,by ring⟩ (freeInt _ _ hf)
   exact ⟨k,by simpa only[mul_one] using x,y⟩
 · let r:Fin p:=⟨b.val,ZMod.val_lt _⟩
   have rb:(r.val:ZMod p)=b:=ZMod.natCast_zmod_val _
   obtain ⟨_,b0,a3,b3,ap,am,bp,bm⟩:=free
   have tiny:ErdosCircleNormalizedSmall25.tiny p:=ErdosCircleNormalizedSmall25.allTiny ⟨p,by omega⟩
   obtain ⟨k,ha,hb⟩:=tiny (by omega) r
    (by simpa only[mul_one] using a3) (by rwa[rb]) (by rwa[rb]) (by simpa only[rb,mul_one] using bp)
    (by simpa only[rb,mul_one] using bm) (by rw[rb];exact Ne.symm ap)
    (by rw[rb];intro e;apply am;rw[e,neg_neg]) (Or.inl (by omega))
   refine ⟨k.val,⟨0,?_,?_⟩,?_⟩
   · simp only[mul_zero,sub_zero];exact_mod_cast ha.1
   · simp only[mul_zero,sub_zero];exact_mod_cast ha.2
   · exact_mod_cast ErdosCircleNormalizedSmall25.residue p (k.val*r.val) hb
theorem swapped {p:ℕ}{a b:ZMod p}(f:Free a b):Free b a:=
 ⟨f.2.1,f.1,f.2.2.2.1,f.2.2.1,f.2.2.2.2.2.2.1,f.2.2.2.2.2.2.2,f.2.2.2.2.1,f.2.2.2.2.2.1⟩
private theorem normalizedFree {p:ℕ}(a b u:ZMod p)(ident:a*u=1)(free:Free a b):Free 1 (u*b):=by
 obtain ⟨a0,b0,a3,b3,ap,am,bp,bm⟩:=free
 have e:a*(u*b)=b:=by rw[←mul_assoc,ident,one_mul]
 have can(z w:ZMod p)(az:a*z≠a*w):z≠w:=fun h=>az (congrArg (fun q=>a*q) h)
 refine ⟨can _ _ (by simpa only[mul_one,mul_zero] using a0),can _ _ (by simpa only[e,mul_zero] using b0),?_,?_,?_,?_,?_,?_⟩
 · intro h;apply a3;linear_combination a*h
 · intro h;apply b3;linear_combination a*h-3*e
 · intro h;apply ap;linear_combination a*h+2*e
 · intro h;apply am;linear_combination a*h-2*e
 · intro h;apply bp;linear_combination a*h-e
 · intro h;apply bm;linear_combination a*h-e
theorem unitCase {p:ℕ}(hp:18<p)(a b:ℤ)(f:Factors p a b)(d:f.d=1)(free:Free (a:ZMod p) (b:ZMod p)):
 ∃k:ℤ,Mid p (k*a) ∧ Mid p (k*b):=by
 rcases f with ⟨D,E,S,U,V,X,Y,dpos,epos,pE,aS,idF,bU⟩
 change D=1 at d
 let :NeZero p:=⟨by omega⟩
 have as_:a=S:=by simpa only[d,one_mul] using aS
 have pe:(p:ℤ)=E:=by simpa only[d,one_mul] using pE
 have rel:a*U+(p:ℤ)*X=1:=by rw[as_,pe];exact idF
 have unit:(a:ZMod p)*(U:ZMod p)=1:=by
  have z:=congrArg (fun t:ℤ=>(t:ZMod p)) rel
  simpa only[Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero,Int.cast_one] using z
 let r:ZMod p:=(U:ZMod p)*b
 obtain ⟨k,ha,hb⟩:=normal p hp r (normalizedFree _ _ _ unit free)
 refine ⟨k*U,midShift ((ZMod.intCast_eq_intCast_iff ..).mp ?_) ha,midShift ((ZMod.intCast_eq_intCast_iff ..).mp ?_) hb⟩
 · push_cast;linear_combination -(k:ZMod p)*unit
 · push_cast;rw[ZMod.natCast_zmod_val];dsimp only[r];ring
theorem middle(p:ℕ)(hp:18<p)(a b:ℤ)(gen:∃i j k:ℤ,a*i+b*j+(p:ℤ)*k=1)(free:Free (a:ZMod p) (b:ZMod p)):
 ∃k:ℤ,Mid p (k*a) ∧ Mid p (k*b):=by
 have hf:=freeInt a b free;have pos:0<(p:ℤ):=by omega
 obtain ⟨f⟩:=factor p a b pos (hf _ (by simp)) gen
 obtain ⟨i,j,k,hg⟩:=gen
 obtain ⟨g⟩:=factor p b a pos (hf _ (by simp)) ⟨j,i,k,by linear_combination hg⟩
 rcases all f g (by omega) (hf _ (by simp)) (hf _ (by simp)) with ua|ub|done
 · exact unitCase hp a b f ua free
 · obtain ⟨l,x,y⟩:=unitCase hp b a g ub (swapped free);exact ⟨l,y,x⟩
 · exact done
end ErdosCircleAllOrders25
end

-- ErdosCircleSmallHosts25
section
namespace ErdosCircleSmallHosts25
open ErdosCircleHosts25 ErdosCircleAllOrders25 ErdosCircleTwoSpeeds25
set_option maxRecDepth 8192 in
private instance {p:ℕ}(a b:ZMod p):Decidable (Free a b):=by unfold Free;infer_instance
set_option maxRecDepth 8192 in
def tab:ℕ→ Array ℕ
 | 0 => #[]
 | 1 => #[0]
 | 2 => #[0,0,0,1]
 | 3 => #[0,0,0,0,0,0,0,0,0]
 | 4 => #[0,0,0,0,0,2,0,2,0,0,1,0,0,2,0,2]
 | 5 => #[0,0,0,0,0,0,2,0,0,2,0,0,1,1,0,0,0,1,1,0,0,2,0,0,2]
 | 6 => #[0,0,0,0,0,0,0,3,0,3,0,3,0,0,0,0,0,0,0,3,0,1,0,3,0,0,0,0,0,0,0,3,0,3,0,3]
 | 7 => #[0,0,0,0,0,0,0,0,3,0,0,0,0,3,0,0,2,0,0,2,0,0,0,0,1,1,0,0,0,0,0,1,1,0,0,0,0,2,0,0,2,0,0,3,0,0,0,0,3]
 | 8 => #[0,0,0,0,0,0,0,0,0,3,0,4,3,4,0,3,0,0,2,0,0,0,2,0,0,4,0,1,1,1,0,4,0,3,0,1,1,1,0,3,0,4,0,1,1,1,0,4,0,0,2,0,0,0,2,0,0,3,0,4,3,4,0,3]
 | 9 => #[0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,4,0,0,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,4,0,0,0,0,0,0,4]
 | 10 => #[0,0,0,0,0,0,0,0,0,0,0,4,0,5,4,5,4,5,0,4,0,0,2,2,0,3,0,2,2,0,0,5,2,2,0,5,0,2,2,5,0,4,0,0,1,1,1,0,0,4,0,5,3,5,1,1,1,5,3,5,0,4,0,0,1,1,1,0,0,4,0,5,2,2,0,5,0,2,2,5,0,0,2,2,0,3,0,2,2,0,0,4,0,5,4,5,4,5,0,4]
 | 11 => #[0,0,0,0,0,0,0,0,0,0,0,0,4,0,5,4,0,0,4,5,0,4,0,0,2,2,0,3,3,0,2,2,0,0,5,2,2,0,0,0,0,2,2,5,0,4,0,0,1,1,1,1,0,0,4,0,0,3,0,1,1,1,1,0,3,0,0,0,3,0,1,1,1,1,0,3,0,0,4,0,0,1,1,1,1,0,0,4,0,5,2,2,0,0,0,0,2,2,5,0,0,2,2,0,3,3,0,2,2,0,0,4,0,5,4,0,0,4,5,0,4]
 | 12 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,6,0,6,5,6,0,6,0,5,0,0,3,33,0,0,3,0,0,33,3,0,0,6,33,2,0,6,0,6,0,2,33,6,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,0,1,1,1,0,6,0,6,0,5,3,0,0,1,1,1,0,0,3,5,0,6,0,6,0,1,1,1,0,6,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,6,33,2,0,6,0,6,0,2,33,6,0,0,3,33,0,0,3,0,0,33,3,0,0,5,0,6,0,6,5,6,0,6,0,5]
 | 13 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,6,5,65,0,0,65,5,6,0,5,0,0,3,68,0,4,3,3,4,0,68,3,0,0,6,68,2,2,0,0,0,0,2,2,68,6,0,5,0,2,2,0,66,66,0,2,2,0,5,0,65,4,0,0,1,1,1,1,0,0,4,65,0,0,3,0,66,1,1,1,1,66,0,3,0,0,0,3,0,66,1,1,1,1,66,0,3,0,0,65,4,0,0,1,1,1,1,0,0,4,65,0,5,0,2,2,0,66,66,0,2,2,0,5,0,6,68,2,2,0,0,0,0,2,2,68,6,0,0,3,68,0,4,3,3,4,0,68,3,0,0,5,0,6,5,65,0,0,65,5,6,0,5]
 | 14 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,7,5,7,6,5,6,7,5,7,0,5,0,0,3,3,0,4,0,3,0,4,0,3,3,0,0,7,3,2,2,7,0,3,0,7,2,2,3,7,0,5,0,2,2,0,0,5,0,0,2,2,0,5,0,7,4,7,0,1,1,1,1,1,0,7,4,7,0,6,0,0,0,1,1,1,1,1,0,0,0,6,0,5,3,3,5,1,1,1,1,1,5,3,3,5,0,6,0,0,0,1,1,1,1,1,0,0,0,6,0,7,4,7,0,1,1,1,1,1,0,7,4,7,0,5,0,2,2,0,0,5,0,0,2,2,0,5,0,7,3,2,2,7,0,3,0,7,2,2,3,7,0,0,3,3,0,4,0,3,0,4,0,3,3,0,0,5,0,7,5,7,6,5,6,7,5,7,0,5]
 | 15 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,7,6,0,6,0,0,6,0,6,7,0,6,0,0,3,3,0,0,4,3,3,4,0,0,3,3,0,0,7,3,2,2,0,0,3,3,0,0,2,2,3,7,0,6,0,2,2,0,6,0,0,6,0,2,2,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,4,0,6,0,1,1,1,1,0,6,0,4,6,0,0,3,3,0,0,1,1,1,1,0,0,3,3,0,0,0,3,3,0,0,1,1,1,1,0,0,3,3,0,0,6,4,0,6,0,1,1,1,1,0,6,0,4,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,2,2,0,6,0,0,6,0,2,2,0,6,0,7,3,2,2,0,0,3,3,0,0,2,2,3,7,0,0,3,3,0,0,4,3,3,4,0,0,3,3,0,0,6,0,7,6,0,6,0,0,6,0,6,7,0,6]
 | 16 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,8,6,8,7,6,7,6,7,8,6,8,0,6,0,0,3,3,0,5,4,0,3,0,4,5,0,3,3,0,0,8,3,2,2,2,0,8,3,8,0,2,2,2,3,8,0,6,0,2,2,2,0,6,0,6,0,2,2,2,0,6,0,8,5,2,2,2,0,8,5,8,0,2,2,2,5,8,0,7,4,0,0,0,1,1,1,1,1,0,0,0,4,7,0,6,0,8,6,8,1,1,1,1,1,8,6,8,0,6,0,7,3,3,0,5,1,1,1,1,1,5,0,3,3,7,0,6,0,8,6,8,1,1,1,1,1,8,6,8,0,6,0,7,4,0,0,0,1,1,1,1,1,0,0,0,4,7,0,8,5,2,2,2,0,8,5,8,0,2,2,2,5,8,0,6,0,2,2,2,0,6,0,6,0,2,2,2,0,6,0,8,3,2,2,2,0,8,3,8,0,2,2,2,3,8,0,0,3,3,0,5,4,0,3,0,4,5,0,3,3,0,0,6,0,8,6,8,7,6,7,6,7,8,6,8,0,6]
 | 17 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,8,6,8,7,6,0,0,6,7,8,6,8,0,6,0,0,3,3,0,5,4,4,3,3,4,4,5,0,3,3,0,0,8,3,2,2,2,0,0,3,3,0,0,2,2,2,3,8,0,6,0,2,2,2,7,6,0,0,6,7,2,2,2,0,6,0,8,5,2,2,2,0,0,5,5,0,0,2,2,2,5,8,0,7,4,0,7,0,1,1,1,1,1,1,0,7,0,4,7,0,6,4,0,6,0,1,1,1,1,1,1,0,6,0,4,6,0,0,3,3,0,5,1,1,1,1,1,1,5,0,3,3,0,0,0,3,3,0,5,1,1,1,1,1,1,5,0,3,3,0,0,6,4,0,6,0,1,1,1,1,1,1,0,6,0,4,6,0,7,4,0,7,0,1,1,1,1,1,1,0,7,0,4,7,0,8,5,2,2,2,0,0,5,5,0,0,2,2,2,5,8,0,6,0,2,2,2,7,6,0,0,6,7,2,2,2,0,6,0,8,3,2,2,2,0,0,3,3,0,0,2,2,2,3,8,0,0,3,3,0,5,4,4,3,3,4,4,5,0,3,3,0,0,6,0,8,6,8,7,6,0,0,6,7,8,6,8,0,6]
 | 18 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,9,7,9,0,9,8,7,8,9,0,9,7,9,0,7,0,0,4,33,0,5,0,4,0,5,0,4,0,5,0,33,4,0,0,9,33,3,37,9,0,9,39,3,39,9,0,9,37,3,33,9,0,7,0,37,2,2,0,0,0,7,0,0,0,2,2,37,0,7,0,9,5,9,2,2,0,9,0,5,0,9,0,2,2,9,5,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,4,9,0,9,0,1,1,1,1,1,0,9,0,9,4,9,0,8,0,39,0,0,0,1,1,1,1,1,0,0,0,39,0,8,0,7,5,3,7,5,0,1,1,1,1,1,0,5,7,3,5,7,0,8,0,39,0,0,0,1,1,1,1,1,0,0,0,39,0,8,0,9,4,9,0,9,0,1,1,1,1,1,0,9,0,9,4,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,5,9,2,2,0,9,0,5,0,9,0,2,2,9,5,9,0,7,0,37,2,2,0,0,0,7,0,0,0,2,2,37,0,7,0,9,33,3,37,9,0,9,39,3,39,9,0,9,37,3,33,9,0,0,4,33,0,5,0,4,0,5,0,4,0,5,0,33,4,0,0,7,0,9,7,9,0,9,8,7,8,9,0,9,7,9,0,7]
 | _ => #[]
set_option maxRecDepth 8192 in
def entry {p:ℕ}(a b:Fin p):ℕ:=((tab p)[a.val*p+b.val]?).getD 0
set_option maxRecDepth 8192 in
def g12Map {p:ℕ}(t:ℕ)(i:Fin p):Fin 12:=
 let z:=(t*i.val)%p
 Fin.ofNat 12 (if p=18 then (#[0,1,2,10,11,0,8,9,10,6,7,8,4,5,6,2,3,4]:Array ℕ)[z]?.getD 0 else z)
set_option maxRecDepth 8192 in
def g13Map {p:ℕ}(t:ℕ)(i:Fin p):Fin 13:=Fin.ofNat 13 ((t*i.val)%p)
set_option maxRecDepth 8192 in
def Case {p:ℕ}(a b:Fin p)(w:ℕ):Prop:=
 if w<32 then (p<3*((w*a.val)%p) ∧ 3*((w*a.val)%p)<2*p) ∧ (p<3*((w*b.val)%p) ∧ 3*((w*b.val)%p)<2*p)
 else if w<64 then ∀i j:Fin p,With (a.val:ZMod p) (b.val:ZMod p) (Difference i j) → g12.Adj (g12Map (w-32) i) (g12Map (w-32) j)
 else ∀i j:Fin p,With (a.val:ZMod p) (b.val:ZMod p) (Difference i j) → g13.Adj (g13Map (w-64) i) (g13Map (w-64) j)
set_option maxRecDepth 8192 in
private instance {p:ℕ}(a b:Fin p)(w:ℕ):Decidable (Case a b w):=by unfold Case;split <;> infer_instance
set_option maxRecDepth 8192 in
def Small(p:ℕ):Prop:=∀a b:Fin p,Free (a.val:ZMod p) (b.val:ZMod p) → Case a b (entry a b)
set_option maxRecDepth 8192 in
private instance (p:ℕ):Decidable (Small p):=by unfold Small;infer_instance
set_option maxRecDepth 8192 in
private theorem p0:Small 0:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p1:Small 1:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p2:Small 2:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p3:Small 3:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p4:Small 4:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p5:Small 5:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p6:Small 6:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p7:Small 7:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p8:Small 8:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p9:Small 9:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p10:Small 10:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p11:Small 11:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p12:Small 12:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p13:Small 13:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p14:Small 14:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p15:Small 15:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p16:Small 16:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p17:Small 17:=by decide +kernel
set_option maxRecDepth 8192 in
private theorem p18:Small 18:=by decide +kernel
set_option maxRecDepth 8192 in
theorem all(p:Fin 19):Small p.val:=by
 fin_cases p
 · exact p0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
 · exact p8
 · exact p9
 · exact p10
 · exact p11
 · exact p12
 · exact p13
 · exact p14
 · exact p15
 · exact p16
 · exact p17
 · exact p18
set_option maxRecDepth 8192 in
def idx{p:ℕ}[NeZero p](x:ZMod p):Fin p:=⟨x.val,ZMod.val_lt _⟩
set_option maxRecDepth 8192 in
theorem castIdx{p:ℕ}[NeZero p](x:ZMod p):((idx x).val:ZMod p)=x:=ZMod.natCast_zmod_val _
set_option maxRecDepth 8192 in
theorem liftMid{p:ℕ}[NeZero p](z:ℤ)(k:ℕ)(h: p<3*((k*(z:ZMod p).val)%p) ∧ 3*((k*(z:ZMod p).val)%p)<2*p):
 Mid p ((k:ℤ)*z):=by
 have x:=ErdosCircleNormalizedSmall25.residue p (k*(z:ZMod p).val) h
 apply midShift _ x
 apply (ZMod.intCast_eq_intCast_iff ..).mp
 push_cast;rw[ZMod.natCast_zmod_val]
set_option maxRecDepth 8192 in
theorem cover {V:Type}(G:SimpleGraph V)(p:ℕ)[NeZero p](hp:p≤18)(a b:ℤ)
 (free:Free (a:ZMod p) (b:ZMod p))(f:V→ ZMod p)
 (place:∀u v,G.Adj u v → With (a:ZMod p) (b:ZMod p) (f v-f u)):
 (∃k:ℤ,Mid p (k*a) ∧ Mid p (k*b)) ∨ Nonempty (G →g g12) ∨ Nonempty (G →g g13):=by
 let m:=idx (a:ZMod p);let n:=idx (b:ZMod p)
 let w:=entry m n
 have fr:Free (m.val:ZMod p) (n.val:ZMod p):=by simpa only[m,n,castIdx] using free
 have small:Small p:=all ⟨p,by omega⟩
 have case_:Case m n w:=small _ _ fr
 have ed(u v:V)(h:G.Adj u v):With (m.val:ZMod p) (n.val:ZMod p) (Difference (idx (f u)) (idx (f v))):=by
  simp only[m,n,Difference,castIdx];exact place _ _ h
 unfold Case at case_
 split at case_
 · exact Or.inl ⟨w,liftMid a w case_.1,liftMid b w case_.2⟩
 · split at case_
   · exact Or.inr (Or.inl ⟨⟨fun u=>g12Map (w-32) (idx (f u)),fun {u v} h=>case_ _ _ (ed _ _ h)⟩⟩)
   · exact Or.inr (Or.inr ⟨⟨fun u=>g13Map (w-64) (idx (f u)),fun {u v} h=>case_ _ _ (ed _ _ h)⟩⟩)
end ErdosCircleSmallHosts25
end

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
theorem formCongr {k:Type*}[Fintype k][DecidableEq k](A:Matrix V V ℝ)(B:Matrix V k ℝ)(x:k→ℝ):
 A.toQuadraticForm' (B *ᵥ x)=x ⬝ᵥ (Bᵀ*A*B) *ᵥ x:=by
 rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec B x (A*ᵥ (B*ᵥ x)),mulVec_mulVec,mulVec_mulVec]
end ErdosSparseInertia
end

-- ErdosP10
section
namespace ErdosSparseInertia
open Matrix
def realMat {n m:Type*}(A:Matrix n m ℤ):Matrix n m ℝ:=fun i j=>(A i j:ℝ)
theorem realMul {m n o:Type*}[Fintype n](X:Matrix m n ℤ)(Y:Matrix n o ℤ):realMat (X*Y)=realMat X*realMat Y:=by
 ext i j;simp [realMat,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
end ErdosSparseInertia
end

-- ErdosFiniteObstruction
section
namespace ErdosFiniteObstruction
end ErdosFiniteObstruction
end

-- ErdosExactInertia
section
namespace ErdosExactInertia
open Matrix Finset QuadraticMap ErdosSparseInertia ErdosFiniteObstruction
variable {n:ℕ}
theorem exact(A U V:Matrix (Fin n) (Fin n) ℝ)(d:Fin n→ℝ)(h:A.IsHermitian)
 (uv:U*V=1)(vu:V*U=1)(diag:Uᵀ*A*U=diagonal d):
 {i|h.eigenvalues i<0}.ncard={i|d i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 let iso:(Fin n→ℝ)≃ₗ[ℝ](Fin n→ℝ):=LinearEquiv.ofLinearMap U.mulVecLin V.mulVecLin
   (by rw[←Matrix.mulVecLin_mul,uv];simp) (by rw[←Matrix.mulVecLin_mul,vu];simp)
 let w:=weightedSumSquares ℝ d
 have ident:w.IsometryEquiv A.toQuadraticForm':=
  {toLinearEquiv:=iso
   map_app':=by
    intro x;change A.toQuadraticForm' (U*ᵥ x)=w x
    rw[formCongr,diag];unfold w;rw[weightedSumSquares_apply];unfold dotProduct
    apply sum_congr rfl;intro i _;simp only[Matrix.mulVec_diagonal,smul_eq_mul];ring}
 exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨ident.symm⟩
theorem integer (A U V:Matrix (Fin n) (Fin n) ℤ)(d:Fin n→ℤ)(den:ℤ)(pos:0<den)
 (uv:U*V=den • (1:Matrix (Fin n) (Fin n) ℤ))(vu:V*U=den • (1:Matrix (Fin n) (Fin n) ℤ))
 (diag:Uᵀ*A*U=diagonal d)(h:(realMat A).IsHermitian):
 {i|h.eigenvalues i<0}.ncard={i|d i<0}.ncard:=by
 have p:0<(den:ℝ):=by exact_mod_cast pos
 have id:realMat (den • (1:Matrix (Fin n) (Fin n) ℤ))=(den:ℝ) • (1:Matrix (Fin n) (Fin n) ℝ):=by
  ext i j;by_cases eq:i=j <;> simp [realMat,eq]
 have u:=congrArg realMat uv;rw[realMul,id]at u
 have v:=congrArg realMat vu;rw[realMul,id]at v
 have z:=congrArg realMat diag;rw[realMul,realMul]at z
 have dd:realMat (diagonal d)=diagonal (fun i=>(d i:ℝ)):=by ext i j;by_cases eq:i=j <;> simp[realMat,diagonal,eq]
 rw[dd]at z
 have rest:=exact (realMat A) (realMat U) ((den:ℝ)⁻¹ • realMat V) (fun i=>(d i:ℝ)) h
   (by rw[Matrix.mul_smul,u,smul_smul,inv_mul_cancel₀ p.ne',one_smul])
   (by rw[Matrix.smul_mul,v,smul_smul,inv_mul_cancel₀ p.ne',one_smul]) z
 simpa only[Int.cast_lt_zero]using rest
end ErdosExactInertia
end

-- ErdosCircleHostInertia25
section
namespace ErdosCircleHostInertia25
open Matrix Finset SimpleGraph ErdosSparseInertia ErdosCircleHosts25
namespace T12
abbrev Z:=Fin 12
private noncomputable def A:Matrix Z Z ℤ:=fun i j=>if g12.Adj i j then 1 else 0
private noncomputable def read(M:Array (Array ℤ)):Matrix Z Z ℤ:=fun i j=>(M[i.val]?.getD #[])[j.val]?.getD 0
private noncomputable def U:Matrix Z Z ℤ:=read #[#[1,1,0,0,-1,1,0,0,0,1,1,-1],#[0,0,-1,-1,1,-1,1,-1,0,0,-2,1],#[1,-1,1,-1,1,-1,1,-1,1,0,-3,-1],#[0,0,-1,1,-1,1,-1,1,-1,-1,2,1],#[0,0,0,0,1,-1,1,-1,1,0,-1,-1],#[0,0,0,0,0,0,-1,1,-1,-1,0,1],#[0,0,0,0,0,0,0,0,1,0,1,-1],#[0,0,0,0,0,2,-2,2,-2,0,4,1],#[0,0,0,0,0,0,0,-2,2,1,-3,-1],#[0,0,0,0,0,0,0,0,0,0,2,1],#[0,0,0,0,0,0,0,0,0,1,-1,-1],#[0,0,0,0,0,0,0,0,0,0,0,1]]
private noncomputable def V:Matrix Z Z ℤ:=read #[#[1,0,1,1,1,1,0,0,0,1,1,1],#[1,0,-1,-1,1,1,0,0,0,-1,-1,1],#[0,-1,0,-1,0,0,-1,0,0,0,-1,0],#[0,-1,0,1,2,0,-1,0,0,0,1,2],#[0,0,0,0,2,0,0,1,0,-1,0,2],#[0,0,0,0,0,-2,0,1,0,-3,-2,2],#[0,0,0,0,0,-2,0,0,-1,-2,-1,2],#[0,0,0,0,0,0,2,0,-1,-2,1,4],#[0,0,0,0,0,0,2,0,0,-1,0,3],#[0,0,0,0,0,0,0,0,0,1,2,1],#[0,0,0,0,0,0,0,0,0,1,0,-1],#[0,0,0,0,0,0,0,0,0,0,0,2]]
private noncomputable def d(i:Z):ℤ:=(#[2,-2,2,-2,2,-2,2,-2,2,2,12,0]:Array ℤ)[i.val]?.getD 0
private theorem realA:g12.adjMatrix ℝ=realMat A:=by
 ext i j;by_cases h:g12.Adj i j <;> simp [SimpleGraph.adjMatrix_apply,realMat,A,h]
theorem inertia:{i|(g12.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard=4:=by
 have hu:U*V=(2:ℤ) • (1:Matrix Z Z ℤ):=by decide +kernel
 have hv:V*U=(2:ℤ) • (1:Matrix Z Z ℤ):=by decide +kernel
 have hd:Uᵀ*A*U=diagonal d:=by decide +kernel
 have hh:(realMat A).IsHermitian:=realA ▸ g12.isHermitian_adjMatrix ℝ
 have eq:=ErdosExactInertia.integer A U V d 2 (by decide) hu hv hd hh
 have num:{i:Z|d i<0}.ncard=4:=by rw[Set.ncard_eq_toFinset_card'];decide +kernel
 have count:{i|(g12.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard={i|hh.eigenvalues i<0}.ncard:=by
  rw[←ErdosSparseInertia.negative_eigenvalue_count,←ErdosSparseInertia.negative_eigenvalue_count,realA]
 exact count.trans (eq.trans num)
end T12
namespace T13
abbrev Z:=Fin 13
private noncomputable def A:Matrix Z Z ℤ:=fun i j=>if g13.Adj i j then 1 else 0
private noncomputable def read(M:Array (Array ℤ)):Matrix Z Z ℤ:=fun i j=>(M[i.val]?.getD #[])[j.val]?.getD 0
private noncomputable def U:Matrix Z Z ℤ:=read #[#[1,1,1,1,1,1,1,1,0,-1,1,-3,1],#[1,-1,0,0,-1,1,1,1,1,-1,0,2,1],#[0,0,-1,-1,-1,-1,-1,-1,-1,0,-1,-3,1],#[0,0,-1,1,1,-1,0,2,1,-2,1,-1,-3],#[0,0,0,0,0,2,2,0,0,0,-2,2,1],#[0,0,0,0,0,0,0,-2,-2,1,-1,-1,-3],#[0,0,0,0,0,0,0,0,0,0,0,4,-3],#[0,0,0,0,0,0,-1,-3,-2,2,-2,2,1],#[0,0,0,0,1,-1,-1,1,1,0,1,-1,-3],#[0,0,0,0,0,0,0,0,1,1,0,2,1],#[0,0,0,0,0,0,0,0,0,1,1,-3,1],#[0,0,0,0,0,0,0,0,0,0,2,2,1],#[0,0,0,0,0,0,0,0,0,0,0,0,5]]
private noncomputable def V:Matrix Z Z ℤ:=read #[#[10,10,10,0,0,10,10,0,10,10,0,0,10],#[10,-10,10,0,0,-10,10,0,-10,10,0,0,-10],#[0,0,-10,-10,-10,10,0,-10,0,0,-10,-10,10],#[0,0,-10,10,-10,-10,0,10,-20,0,10,-10,-10],#[0,0,0,0,10,10,-10,0,20,0,-10,10,10],#[0,0,0,0,10,-30,-10,20,0,-20,10,10,-30],#[0,0,0,0,0,30,0,-20,0,20,-10,0,20],#[0,0,0,0,0,-10,40,0,0,-20,30,-20,20],#[0,0,0,0,0,0,-30,0,0,20,-20,10,-20],#[0,0,0,0,0,0,20,0,0,0,20,-10,10],#[0,0,0,0,0,0,-5,0,0,0,0,10,-5],#[0,0,0,0,0,0,5,0,0,0,0,0,3],#[0,0,0,0,0,0,0,0,0,0,0,0,4]]
private noncomputable def d(i:Z):ℤ:=(#[2,-2,2,-2,2,-2,2,-2,2,2,4,20,20]:Array ℤ)[i.val]?.getD 0
private theorem realA:g13.adjMatrix ℝ=realMat A:=by
 ext i j;by_cases h:g13.Adj i j <;> simp [SimpleGraph.adjMatrix_apply,realMat,A,h]
theorem inertia:{i|(g13.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard=4:=by
 have hu:U*V=(20:ℤ) • (1:Matrix Z Z ℤ):=by decide +kernel
 have hv:V*U=(20:ℤ) • (1:Matrix Z Z ℤ):=by decide +kernel
 have hd:Uᵀ*A*U=diagonal d:=by decide +kernel
 have hh:(realMat A).IsHermitian:=realA ▸ g13.isHermitian_adjMatrix ℝ
 have eq:=ErdosExactInertia.integer A U V d 20 (by decide) hu hv hd hh
 have num:{i:Z|d i<0}.ncard=4:=by rw[Set.ncard_eq_toFinset_card'];decide +kernel
 have count:{i|(g13.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard={i|hh.eigenvalues i<0}.ncard:=by
  rw[←ErdosSparseInertia.negative_eigenvalue_count,←ErdosSparseInertia.negative_eigenvalue_count,realA]
 exact count.trans (eq.trans num)
end T13
end ErdosCircleHostInertia25
end

-- ErdosCircleCover25
section
namespace ErdosCircleCover25
open SimpleGraph ErdosCircleTwoSpeeds25 ErdosCircleAllOrders25 ErdosCircleHosts25
abbrev Half{V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
theorem large {V:Type}[Fintype V](G:SimpleGraph V)(p:ℕ)(hp:18<p)(a b:ℤ)(gen:∃i j k:ℤ,a*i+b*j+(p:ℤ)*k=1)
 (free:Free (a:ZMod p) (b:ZMod p))(f:V→ ZMod p)(placing:∀u v,G.Adj u v → With (a:ZMod p) (b:ZMod p) (f v-f u)):
 Half G:=by
 let :NeZero p:=⟨by omega⟩
 obtain ⟨k,x,y⟩:=middle p hp a b gen free
 exact ErdosCircleFiniteAll25.ofCharacter G p a b k x y f placing
theorem all {V:Type}[Fintype V](G:SimpleGraph V)(p:ℕ)[NeZero p](a b:ℤ)(gen:∃i j k:ℤ,a*i+b*j+(p:ℤ)*k=1)
 (free:Free (a:ZMod p) (b:ZMod p))(f:V→ ZMod p)(place:∀u v,G.Adj u v → With (a:ZMod p) (b:ZMod p) (f v-f u)):
 Half G ∨ Nonempty (G →g g12) ∨ Nonempty (G →g g13):=by
 by_cases h:18<p
 · exact Or.inl (large G p h a b gen free f place)
 · rcases ErdosCircleSmallHosts25.cover G p (by omega) a b free f place with ⟨k,x,y⟩|remaining
   · exact Or.inl (ErdosCircleFiniteAll25.ofCharacter G p a b k x y f place)
   · exact Or.inr remaining
end ErdosCircleCover25
end

-- ErdosCircleComponents25
section
namespace ErdosCircleComponents25
open ErdosCircleAllOrders25 ErdosCircleHosts25 SimpleGraph
def list(a b:ℤ):List ℤ:=[a,b,3*a,3*b,a-2*b,a+2*b,b-2*a,b+2*a]
theorem listFree{p:ℕ}(a b:ℤ)(h:∀t∈list a b,¬(p:ℤ)∣t):Free (a:ZMod p) (b:ZMod p):=by
 have nz(t:ℤ)(m:t∈list a b):((t:ℤ):ZMod p)≠0:=fun z=>h _ m ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z)
 refine ⟨nz a (by simp[list]),nz b (by simp[list]),?_,?_,?_,?_,?_,?_⟩
 · simpa only[Int.cast_mul,Int.cast_ofNat] using nz (3*a) (by simp[list])
 · simpa only[Int.cast_mul,Int.cast_ofNat] using nz (3*b) (by simp[list])
 · apply sub_ne_zero.mp;simpa only[Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using nz (a-2*b) (by simp[list])
 · intro e;apply nz (a+2*b) (by simp[list]);push_cast;rw[e,neg_add_cancel]
 · apply sub_ne_zero.mp;simpa only[Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using nz (b-2*a) (by simp[list])
 · intro e;apply nz (b+2*a) (by simp[list]);push_cast;rw[e,neg_add_cancel]
theorem factors(p:ℕ)(hp:0<p)(a b:ℤ):∃(d:ℤ)(q:ℕ)(x y:ℤ),
 0<d ∧ 0<q ∧ (p:ℤ)=d*q ∧ a=d*x ∧ b=d*y ∧ ∃i j k:ℤ,x*i+y*j+(q:ℤ)*k=1:=by
 let m:ℤ:=Int.gcd a b
 let d:ℤ:=Int.gcd m p
 have hd:0<d:=by dsimp only[d];exact_mod_cast Int.gcd_pos_of_ne_zero_right m (by exact_mod_cast hp.ne':(p:ℤ)≠0)
 have ma:m∣a:=Int.gcd_dvd_left ..
 have mb:m∣b:=Int.gcd_dvd_right ..
 have dm:d∣m:=Int.gcd_dvd_left ..
 obtain ⟨x,ax⟩:=dvd_trans dm ma;obtain ⟨y,by_⟩:=dvd_trans dm mb
 obtain ⟨z,pz⟩:=Int.gcd_dvd_right m (p:ℤ)
 change (p:ℤ)=d*z at pz
 have zp:0<z:=by by_contra! h;have le:=mul_nonpos_of_nonneg_of_nonpos hd.le h;omega
 have nq:(z.toNat:ℤ)=z:=Int.toNat_of_nonneg zp.le
 have h0:m=a*Int.gcdA a b+b*Int.gcdB a b:=Int.gcd_eq_gcd_ab ..
 have h1:d=m*Int.gcdA m p+(p:ℤ)*Int.gcdB m p:=Int.gcd_eq_gcd_ab ..
 refine ⟨d,z.toNat,x,y,hd,by omega,by rwa[nq],ax,by_,Int.gcdA a b*Int.gcdA m p,Int.gcdB a b*Int.gcdA m p,Int.gcdB m p,?_⟩
 apply mul_left_cancel₀ hd.ne'
 rw[nq,mul_one]
 calc d*(x*(Int.gcdA a b*Int.gcdA m p)+y*(Int.gcdB a b*Int.gcdA m p)+z*Int.gcdB m p)=
      ((d*x)*Int.gcdA a b+(d*y)*Int.gcdB a b)*Int.gcdA m p+(d*z)*Int.gcdB m p:=by ring
      _=d:=by rw[←ax,←by_,←pz,←h0,←h1]
theorem freeDown{p q:ℕ}(d x y:ℤ)(pd:(p:ℤ)=d*q)(f:Free ((d*x:ℤ):ZMod p) ((d*y:ℤ):ZMod p)):Free (x:ZMod q) (y:ZMod q):=by
 have h:=freeInt (d*x) (d*y) f
 have e:list (d*x) (d*y)=(list x y).map (fun u=>d*u):=by
  simp only[list,List.map_cons,List.map_nil];ring_nf
 apply listFree x y
 intro t ht bad
 obtain ⟨z,tz⟩:=bad
 have ht':d*t∈list (d*x) (d*y):=by rw[e];exact List.mem_map.mpr ⟨t,ht,rfl⟩
 apply h _ ht'
 exact ⟨z,by rw[pd,tz];ring⟩
def collapse{p q:ℕ}(d:ℤ)(v:ZMod p):ZMod q:=(((v.val:ℤ)/d:ℤ):ZMod q)
theorem edge{p q:ℕ}[NeZero p](d t:ℤ)(dp:0<d)(pd:(p:ℤ)=d*q)(u v:ZMod p)(h:v-u=((d*t:ℤ):ZMod p)):
 collapse (q:=q) d v-collapse d u=(t:ZMod q):=by
 have same:((((v.val:ℤ)-u.val:ℤ):ZMod p))=((d*t:ℤ):ZMod p):=by
  simpa only[Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val] using h
 obtain ⟨w,hw⟩:=Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp same)
 have eq:(v.val:ℤ)=(u.val:ℤ)+(t-(q:ℤ)*w)*d:=by rw[pd]at hw;linear_combination -hw
 unfold collapse;rw[eq,Int.add_mul_ediv_right _ _ dp.ne'];push_cast;rw[ZMod.natCast_self,zero_mul,sub_zero];ring
theorem mapPlace{V:Type}(G:SimpleGraph V)(p q:ℕ)[NeZero p](d x y:ℤ)(dp:0<d)(pd:(p:ℤ)=d*q)
 (f:V→ ZMod p)(h:∀u v,G.Adj u v → With ((d*x:ℤ):ZMod p) ((d*y:ℤ):ZMod p) (f v-f u)):
 ∀u v,G.Adj u v → With (x:ZMod q) (y:ZMod q) (collapse d (f v)-collapse d (f u)):=by
 intro u v uv
 rcases h u v uv with t|t|t|t
 · exact Or.inl (edge d x dp pd _ _ t)
 · right;left;have ne:=edge d (-x) dp pd (f u) (f v) (by simpa only[mul_neg,Int.cast_neg] using t)
   simpa only[Int.cast_neg]using ne
 · exact Or.inr (Or.inr (Or.inl (edge d y dp pd _ _ t)))
 · right;right;right;have ne:=edge d (-y) dp pd (f u) (f v) (by simpa only[mul_neg,Int.cast_neg] using t)
   simpa only[Int.cast_neg]using ne
end ErdosCircleComponents25
end

-- ErdosCircleIntrinsic25
section
namespace ErdosCircleIntrinsic25
open SimpleGraph ErdosCircleAllOrders25 ErdosCircleHosts25
abbrev C{p:ℕ}(a b:ZMod p):SimpleGraph (ZMod p):=circulantGraph {a,b}
theorem adj{p:ℕ}(a b u v:ZMod p):(C a b).Adj u v ↔ u≠v ∧ With a b (v-u):=by
 change (u≠v ∧ ((u-v=a ∨ u-v=b) ∨ (v-u=a ∨ v-u=b))) ↔ _
 constructor
 · rintro ⟨uv,h⟩;refine ⟨uv,?_⟩
   rcases h with (x|x)|(x|x)
   · exact Or.inr (Or.inl (by rw[←x,neg_sub]))
   · exact Or.inr (Or.inr (Or.inr (by rw[←x,neg_sub])))
   · exact Or.inl x
   · exact Or.inr (Or.inr (Or.inl x))
 · rintro ⟨uv,h⟩;refine ⟨uv,?_⟩
   rcases h with x|x|x|x
   · exact Or.inr (Or.inl x)
   · left;left;simpa only[neg_sub,neg_neg] using congrArg Neg.neg x
   · exact Or.inr (Or.inr x)
   · left;right;simpa only[neg_sub,neg_neg] using congrArg Neg.neg x
theorem forbid{p:ℕ}(a b x:ZMod p)(tri:(C a b).CliqueFree 3)(hn:x≠0)(hx:With a b x)
 (h2:x+x≠0)(hh:With a b (x+x)):False:=by
 classical
 apply tri {0,x,x+x}
 apply is3Clique_triple_iff.mpr
 refine ⟨(adj ..).mpr ⟨hn.symm,by simpa only[sub_zero]using hx⟩,
         (adj ..).mpr ⟨h2.symm,by simpa only[sub_zero]using hh⟩,
         (adj ..).mpr ⟨?_,by simpa only[add_sub_cancel_left]using hx⟩⟩
 intro e;apply hn;linear_combination -e
theorem free{p:ℕ}(a b:ZMod p)(ha:a≠0)(hb:b≠0)(tri:(C a b).CliqueFree 3):Free a b:=by
 have x:With a b a:=Or.inl rfl
 have y:With a b b:=Or.inr (Or.inr (Or.inl rfl))
 have fa:=forbid a b a tri ha x;have fb:=forbid a b b tri hb y
 refine ⟨ha,hb,?_,?_,?_,?_,?_,?_⟩
 · intro h;have e:a+a= -a:=by linear_combination h
   exact fa (by rw[e];exact neg_ne_zero.mpr ha) (Or.inr (Or.inl e))
 · intro h;have e:b+b= -b:=by linear_combination h
   exact fb (by rw[e];exact neg_ne_zero.mpr hb) (Or.inr (Or.inr (Or.inr e)))
 · intro h;have e:b+b=a:=by rw[h,two_mul]
   exact fb (by rwa[e]) (Or.inl e)
 · intro h;have e:b+b= -a:=by rw[h,neg_neg,two_mul]
   exact fb (by rw[e];exact neg_ne_zero.mpr ha) (Or.inr (Or.inl e))
 · intro h;have e:a+a=b:=by rw[h,two_mul]
   exact fa (by rwa[e]) (Or.inr (Or.inr (Or.inl e)))
 · intro h;have e:a+a= -b:=by rw[h,neg_neg,two_mul]
   exact fa (by rw[e];exact neg_ne_zero.mpr hb) (Or.inr (Or.inr (Or.inr e)))
end ErdosCircleIntrinsic25
end

-- ErdosCirclePairCover25
section
namespace ErdosCirclePairCover25
open SimpleGraph ErdosCircleAllOrders25 ErdosCircleHosts25 ErdosCircleCover25 ErdosCircleIntrinsic25 ErdosCircleComponents25
theorem collapseAll {V:Type}[Fintype V](G:SimpleGraph V)(p:ℕ)[NeZero p](a b:ℤ)
 (free:Free (a:ZMod p) (b:ZMod p))(f:V→ ZMod p)(place:∀u v,G.Adj u v → With (a:ZMod p) (b:ZMod p) (f v-f u)):
 Half G ∨ Nonempty (G →g g12) ∨ Nonempty (G →g g13):=by
 obtain ⟨d,q,x,y,dp,qp,pd,ax,by_,unit⟩:=factors p (Nat.pos_of_ne_zero (NeZero.ne p)) a b
 let :NeZero q:=⟨qp.ne'⟩
 rw[ax,by_]at free place
 exact all G q x y unit (freeDown d x y pd free) (fun v=>collapse d (f v)) (mapPlace G p q d x y dp pd f place)
theorem pair {V:Type}[Fintype V](G:SimpleGraph V)(p:ℕ)[NeZero p](a b:ZMod p)
 (ha:a≠0)(hb:b≠0)(tri:(C a b).CliqueFree 3)(f:G →g C a b):
 Half G ∨ Nonempty (G →g g12) ∨ Nonempty (G →g g13):=by
 have h:=ErdosCircleIntrinsic25.free a b ha hb tri
 have u:((a.val:ℤ):ZMod p)=a:=by simp
 have v:((b.val:ℤ):ZMod p)=b:=by simp
 apply collapseAll G p a.val b.val (by simpa only[u,v])
 intro i j ij
 simpa only[u,v]using ((adj ..).mp (f.map_rel' ij)).2
end ErdosCirclePairCover25
end

-- ErdosCircleSubquartic25
section
namespace ErdosCircleSubquartic25
open SimpleGraph ErdosCircleIntrinsic25 ErdosCircleHosts25 Finset
def Sep{p:ℕ}(a b:ZMod p):Prop:=a≠b ∧ a≠ -b
theorem sep_sym{p:ℕ}{a b:ZMod p}(h:Sep a b):Sep b a:=by
 refine ⟨h.1.symm,?_⟩;intro e;apply h.2;rw[e,neg_neg]
theorem uniqueSelf{p:ℕ}[NeZero p]{a b:ZMod p}(an:a≠0)(bn:b≠0)(a2:-a=a)(b2:-b=b):a=b:=by
 apply ZMod.val_injective p
 have x:=((ZMod.neg_eq_self_iff a).mp a2).resolve_left an
 have y:=((ZMod.neg_eq_self_iff b).mp b2).resolve_left bn
 omega
theorem count{p:ℕ}(S:Finset (ZMod p))(nn:∀x∈S,-x∈S)(bound:S.card≤4)
 (a b c:ZMod p)(ha:a∈S)(hb:b∈S)(hc:c∈S)
 (ab:Sep a b)(bc:Sep b c)(ca:Sep c a)(x:-a≠a)(y:-b≠b):False:=by
 classical
 have ac:=sep_sym ca;have ba:=sep_sym ab;have cb:=sep_sym bc
 have u: -a≠b:=ba.2.symm
 have v: -a≠c:=ca.2.symm
 have h: -b≠c:=cb.2.symm
 have w: -a≠-b:=fun e=>ab.1 (neg_injective e)
 let T:Finset (ZMod p):={a,-a,b,-b,c}
 have card:T.card=5:=by
  simp [T,Finset.card_insert_of_notMem,x.symm,ab.1,ab.2,ac.1,u,w,v,y.symm,bc.1,h]
 have inc:T⊆S:=by intro i hi;simp only[T,mem_insert,mem_singleton]at hi;rcases hi with e|e|e|e|e <;> subst i <;> first | assumption | exact nn _ ha | exact nn _ hb
 have := Finset.card_le_card inc
 omega
theorem cover{p:ℕ}[NeZero p](S:Finset (ZMod p))(zero:0∉S)(nn:∀x∈S,-x∈S)(bound:S.card≤4):
 S=∅ ∨ ∃a∈S,∃b∈S,∀x∈S,With a b x:=by
 classical
 by_cases e:S.Nonempty
 · obtain ⟨a,ha⟩:=e;right;refine ⟨a,ha,?_⟩
   by_cases f:∃b∈S,Sep b a
   · obtain ⟨b,hb,ba⟩:=f;refine ⟨b,hb,?_⟩
     intro c hc;by_contra h
     have ca:Sep c a:=⟨fun z=>h (Or.inl z),fun z=>h (Or.inr (Or.inl z))⟩
     have cb:Sep c b:=⟨fun z=>h (Or.inr (Or.inr (Or.inl z))),fun z=>h (Or.inr (Or.inr (Or.inr z)))⟩
     have nz(t:ZMod p)(ht:t∈S):t≠0:=fun z=>zero (z ▸ ht)
     by_cases x:-a=a
     · have b2:-b≠b:=fun z=>ba.1 (uniqueSelf (nz b hb) (nz a ha) z x)
       have c2:-c≠c:=fun z=>ca.1 (uniqueSelf (nz c hc) (nz a ha) z x)
       exact count S nn bound b c a hb hc ha (sep_sym cb) ca (sep_sym ba) b2 c2
     · by_cases y:-b=b
       · have c2:-c≠c:=fun z=>cb.1 (uniqueSelf (nz c hc) (nz b hb) z y)
         exact count S nn bound a c b ha hc hb (sep_sym ca) cb ba x c2
       · exact count S nn bound a b c ha hb hc (sep_sym ba) (sep_sym cb) ca x y
   · refine ⟨a,ha,?_⟩;intro x hx
     by_cases h:x=a
     · exact Or.inl h
     · apply Or.inr;left;by_contra hn;exact f ⟨x,hx,h,hn⟩
 · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp e)
end ErdosCircleSubquartic25
end

-- ErdosCircleQuarticGraph25
section
namespace ErdosCircleQuarticGraph25
open SimpleGraph ErdosCircleHosts25 ErdosCircleSubquartic25 ErdosCircleCover25 ErdosCircleIntrinsic25
theorem shift{p:ℕ}(S:Set (ZMod p))(u v:ZMod p):(circulantGraph S).Adj 0 (v-u) ↔ (circulantGraph S).Adj u v:=by
 simpa only[add_neg_cancel,sub_eq_add_neg]using (circulantGraph_adj_translate (s:=S) (u:=u) (v:=v) (d:= -u))
theorem graph{V:Type}[Fintype V](G:SimpleGraph V)(p:ℕ)[NeZero p](S:Set (ZMod p))
 [DecidableRel (circulantGraph S).Adj](deg:(circulantGraph S).degree 0≤4)(tri:(circulantGraph S).CliqueFree 3)
 (f:G →g circulantGraph S):Half G ∨ Nonempty (G →g g12) ∨ Nonempty (G →g g13):=by
 classical
 let J:=circulantGraph S
 let A:=J.neighborFinset 0
 have mem(y:ZMod p):y∈A ↔ J.Adj 0 y:=J.mem_neighborFinset 0 y
 have tr(u v:ZMod p):J.Adj 0 (v-u) ↔ J.Adj u v:=shift S u v
 have z:0∉A:=fun m=>J.loopless.irrefl 0 ((mem 0).mp m)
 have nn(x:ZMod p)(hx:x∈A):-x∈A:=(mem _).mpr (by simpa only[zero_sub]using (tr x 0).mpr ((mem x).mp hx).symm)
 have deg':A.card≤4:=by simpa only[A,J,card_neighborFinset_eq_degree]using deg
 rcases cover A z nn deg' with e|⟨a,ma,b,mb,cov⟩
 · right;left;refine ⟨⟨fun _=>0,fun {u v} uv=>?_⟩⟩
   have x: f v-f u∈A:=(mem _).mpr ((tr _ _).mpr (f.map_rel' uv))
   rw[e]at x;exact False.elim (Finset.notMem_empty _ x)
 · have eq:J=C a b:=by
    ext u v;constructor
    · intro uv;apply (adj a b u v).mpr
      exact ⟨uv.ne,cov _ ((mem _).mpr ((tr u v).mpr uv))⟩
    · intro uv;apply (tr u v).mp;apply (mem _).mp
      rcases ((adj a b u v).mp uv).2 with h|h|h|h <;> rw[h]
      · exact ma
      · exact nn _ ma
      · exact mb
      · exact nn _ mb
   have gj:G →g J:=f;have jt:J.CliqueFree 3:=tri
   rw[eq]at gj jt
   exact ErdosCirclePairCover25.pair G p a b (fun e=>z (e ▸ ma)) (fun e=>z (e ▸ mb)) jt gj
end ErdosCircleQuarticGraph25
end
end Erdos128Circulants25
open Erdos128Circulants25
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R2.H1 := by
 intro V inst G noHost p pn S dec deg tf f
 rcases ErdosCircleQuarticGraph25.graph G p S deg tf f with ok | other
 · exact ok
 · rcases other with h12 | h13
   · exact h12.elim fun h => False.elim ((noHost 12 (Or.inl rfl) _ ErdosCircleHosts25.tri12 ErdosCircleHostInertia25.T12.inertia).false h)
   · exact h13.elim fun h => False.elim ((noHost 13 (Or.inr rfl) _ ErdosCircleHosts25.tri13 ErdosCircleHostInertia25.T13.inertia).false h)

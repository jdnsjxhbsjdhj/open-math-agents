import OMAStatements.S_mo_330198
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace M
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open Localization (Away)
open MvPolynomial (aeval rename finSuccEquiv monomial algHom_ext aeval_X aeval_C rename_X le_totalDegree X_ne_zero monomial_eq finSuccEquiv_X_zero as_sum)
open CommRingCat (ofHom)
open PrimeSpectrum (basicOpen comap localization_away_comap_range)
open IsScalarTower (toAlgHom algebraMap_apply of_algebraMap_eq coe_toAlgHom')
open Submonoid (powers)
open IsLocalization.Away (invSelf algebraMap_isUnit mul_invSelf lift_eq)
open IsLocalization (map_units surj mk')
open ConcreteCategory (congr_hom)
open DFunLike (congr_fun)
open RingEquiv (apply_symm_apply symm_apply_apply)
open AlgEquiv (ofAlgHom)
open IsFractionRing (lift_algebraMap)
open Spec (structureSheaf)
open Scheme (ΓSpecIso GlueData)
open Scheme.Hom (comp_app congr_app)
open StructureSheaf (openAlgebra)
open StructureSheaf.IsLocalization (to_basicOpen)
open SheafOfModules (free freeHomEquiv)
open PresheafOfModules (monoidalCategory)
open TopologicalSpace (Opens)
open TopologicalSpace.Opens (mem_iSup)
open CategoryTheory (toSheafify toSheafify_sheafifyLift sheafify_hom_ext)
open TopCat.Presheaf (germ_res_apply section_ext)
open Matrix (cons_val_zero cons_val_one cons_val_fin_one mul_apply map_apply of_apply one_apply)
open Fin (sum_univ_two sum_univ_three prod_univ_three isValue zero_eta mk_one)
open Finset (sum_congr mul_sum sum_mul sum_comm mem_univ univ)
open Ideal (span subset_span mul_mem_left mul_mem_right eq_top_iff_one span_le mem_bot mem_comap isPrime_bot)
open Submodule (mem_top sum_mem)
open Finsupp (sum_fintype prod_pow)
open Set (range mem_iUnion)
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_pow)
open IsLocalRing (maximalIdeal notMem_maximalIdeal)
open ValuativeCriterion (Existence Uniqueness)
open Function (Injective)
open Classical (arbitrary not_not)
open Subsingleton (elim)
open Equiv (swap swap_apply_left swap_apply_right)
open IsUnit (mk0)
open Nat (add_sub_cancel' zero_le)
open Polynomial (eval₂_add eval₂_mul eval₂_X_pow eval₂_X eval₂_C coeff_X_pow coeff_X coeff_C degree_add_le degree_C_mul_X_pow_le degree_C_mul_X_le degree_X_pow_le prime_X)
open Multiset (count_add)
open Algebra (FiniteType)
open Category (assoc id_comp comp_id)
open AddSubmonoidClass (coe_finsetSum)
open OMA.S_mo_330198 (IsLocallyFreeOfRank tensorModules)
noncomputable section
abbrev H (R A:Type*) [CommSemiring R] [Semiring A] [Algebra R A]:=algebraMap R A
alias O:=algebraMap_isUnit
alias aa:=congr_hom
alias ac:=DFunLike.congr_fun
alias ad:=apply_symm_apply
alias ae:=symm_apply_apply
alias af:=isUnit_one
alias ag:=sum_univ_two
alias ah:=cons_val_zero
alias ai:=cons_val_one
alias aj:=cons_val_fin_one
alias ak:=Matrix.mul_apply
alias al:=map_apply
alias ao:=of_apply
alias aq:=subset_span
alias ar:=mul_mem_left
alias aw:=mul_mem_right
alias ax:=notMem_maximalIdeal
alias ay:=add_sub_cancel'
alias az:=rename_X
alias aA:=aeval_X
alias aB:=algHom_ext
alias aC:=sum_congr
alias aD:=mul_sum
alias aE:=sum_mul
abbrev aF (R S A:Type*) [CommSemiring R] [CommSemiring S] [Semiring A] [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]:=toAlgHom R S A
abbrev aG:=IsOpenImmersion
abbrev aH:=Nonempty
abbrev aI:=Fintype
abbrev aJ:=Finset
abbrev aK:=IsScalarTower
abbrev aL:=Scheme
abbrev aM {R σ} [CommSemiring R]:=MvPolynomial.C (R:=R) (σ:=σ)
abbrev aN:=MvPolynomial
abbrev aO:=Polynomial
abbrev aP:=PrimeSpectrum
alias aQ:=IsFractionRing.injective
abbrev aR:=FractionRing
abbrev aS:=IsLocalRing
abbrev aT (R:Type*) [MonoidWithZero R]:=nonZeroDivisors R
abbrev aU:=CommRing
abbrev aV:=Algebra
abbrev aW:=Matrix
abbrev aX:=Subalgebra
abbrev aY:=Ideal
alias aZ:=AlgHom.congr_fun
alias a4:=AlgHom.comp_apply
alias a5:=RingHom.comp_apply
alias a6:=RingHom.congr_fun
alias a7:=RingHom.ext
alias a8:=RingHom.toAlgebra
alias a9:=IsLocalization.ringHom_ext
alias ba:=IsLocalization.injective
alias bb:=Polynomial.X_ne_zero
alias bc:=Polynomial.coeff_C_mul
alias bd:=mem_nonZeroDivisors_of_ne_zero
alias be:=nonZeroDivisors.ne_zero
alias bf:=left_ne_zero_of_mul_eq_one
alias bg:=inv_eq_of_mul_eq_one_right
alias bh:=isUnit_of_mul_isUnit_left
alias bi:=isUnit_of_mul_isUnit_right
alias bj:=mul_right_cancel₀
alias bk:=mul_left_cancel₀
alias bl:=mul_inv_cancel₀
alias bm:=inv_mul_cancel₀
alias bn:=mul_ne_zero
alias bo:=pow_ne_zero
alias bp:=inv_ne_zero
alias bq:=one_ne_zero
alias br:=map_mul
alias bs:=map_add
alias bt:=map_sub
alias bu:=map_neg
alias bv:=map_pow
alias bw:=map_one
alias bx:=map_zero
alias bz:=map_sum
alias bA:=map_inv₀
alias bB:=mul_assoc
alias bC:=mul_comm
alias bD:=mul_one
alias bE:=one_mul
alias bF:=mul_zero
alias bG:=zero_mul
alias bH:=add_zero
alias bI:=add_mul
alias bJ:=pow_add
alias bK:=pow_zero
alias bL:=mul_pow
alias bM:=one_pow
alias bN:=sub_self
alias bO:=mul_inv_rev
alias bP:=inv_inv
alias bQ:=zpow_natCast
alias bR:=inf_le_left
alias bS:=inf_le_right
alias bT:=le_trans
alias bU:=le_top
alias bV:=eqToHom_trans
alias bW:=eqToHom_refl
abbrev cc:Type:=aN (Fin 3) ℂ
abbrev v0:cc:=MvPolynomial.X 0
abbrev v1:cc:=MvPolynomial.X 1
abbrev v2:cc:=MvPolynomial.X 2
abbrev cd:Type:=aR cc
abbrev ce:cc→ₐ[ℂ] cd:=aF ℂ cc cd
lemma cf {p:cc} (hp:p≠0):ce p≠0:=fun h=>hp ((aQ cc cd) (by simpa using h))
lemma cg:v0≠0:=X_ne_zero 0
lemma ch:v1≠0:=X_ne_zero 1
lemma ci:v2≠0:=X_ne_zero 2
def cj:cc→ₐ[ℂ] aO ℂ:=aeval ![1+Polynomial.X,-(1+Polynomial.X),Polynomial.X]
def ck:cc→ₐ[ℂ] aO ℂ:=aeval ![Polynomial.X,Polynomial.X,Polynomial.X^2]
def cl:aX ℂ cc:=AlgHom.equalizer cj ck
abbrev A0:Type:=cl
lemma cm {f:cc}:f∈cl↔cj f=ck f:=Iff.rfl
lemma cn {B:Type*} [CommSemiring B] [aV ℂ B] (a b c:B) :
 aeval ![a,b,c] v0=a:=by simp [v0]
lemma co {B:Type*} [CommSemiring B] [aV ℂ B] (a b c:B) :
 aeval ![a,b,c] v1=b:=by simp [v1]
lemma cp {B:Type*} [CommSemiring B] [aV ℂ B] (a b c:B) :
 aeval ![a,b,c] v2=c:=by simp [v2]
def cq:cc:= -(aM (2⁻¹ : ℂ))*v2*(v0-v1)-(v2-v0^2)
lemma cr:cj cq=1:=by
 simp only [cq,cj,bt,br,bu,bv,aeval_C,cn,co,cp]
 have h2:(H ℂ (aO ℂ) (2⁻¹ : ℂ))*2=1:=by
  rw [←map_ofNat (H ℂ (aO ℂ)) 2,←br];norm_num
 linear_combination -Polynomial.X*(1+Polynomial.X)*h2
lemma cs:ck cq=0:=by
 simp only [cq,ck,bt,br,bu,bv,aeval_C,cn,co,cp]
 ring
def ct:cc:=1+(v2-1)*cq
def cu:cc:=1+(v2^2-1)*cq
def cv:cc:=v2*ct
def cw:cc:=v2^2*cu
lemma cx:cj cv=Polynomial.X^2:=by
 simp only [cv,ct,br,bs,bt,bw,cr]
 simp only [cj,cp];ring
lemma cy:ck cv=Polynomial.X^2:=by
 simp only [cv,ct,br,bs,bt,bw,cs]
 simp only [ck,cp];ring
lemma cz:cj cw=Polynomial.X^4:=by
 simp only [cw,cu,br,bs,bt,bw,bv,cr]
 simp only [cj,cp];ring
lemma cA:ck cw=Polynomial.X^4:=by
 simp only [cw,cu,br,bs,bt,bw,bv,cs]
 simp only [ck,cp];ring
def cB:A0:=⟨cv,cx.trans cy.symm⟩
def cC:A0:=⟨cw,cz.trans cA.symm⟩
lemma cD:(v2+1)*v2*cv-cw=v2^3:=by
 simp only [cv,cw,ct,cu];ring
lemma cE:cB≠0:=fun h=>by
 have :cj cv=0:=by rw [show cv=0 from congrArg Subtype.val h,bx]
 rw [cx] at this
 exact bo 2 bb this
def cF:cc:=v2*cq+v0*(1-cq)
lemma cG:cj cF=Polynomial.X:=by
 simp only [cF,bs,br,bt,bw,cr]
 simp only [cj,cn,cp];ring
lemma cH:ck cF=Polynomial.X:=by
 simp only [cF,bs,br,bt,bw,cs]
 simp only [ck,cn,cp];ring
def cI:A0:=⟨cF,cG.trans cH.symm⟩
def cJ:cc:=((v0-1)^2-cv)*(v0^2-cv)
def cK:cc:=((v1+1)^2-cv)*(v1^2-cv)
def cL:cc:=(v2^2-cv)*(v2-cv)
lemma cM:cJ∈cl:=by
 rw [cm]
 have h1:cj cJ=0:=by
  simp only [cJ,br,bt,bv,bw,cx]
  simp only [cj,cn];ring
 have h2:ck cJ=0:=by
  simp only [cJ,br,bt,bv,bw,cy]
  simp only [ck,cn];ring
 exact h1.trans h2.symm
lemma cN:cK∈cl:=by
 rw [cm]
 have h1:cj cK=0:=by
  simp only [cK,br,bt,bs,bv,bw,cx]
  simp only [cj,co];ring
 have h2:ck cK=0:=by
  simp only [cK,br,bt,bs,bv,bw,cy]
  simp only [ck,co];ring
 exact h1.trans h2.symm
lemma cO:cL∈cl:=by
 rw [cm]
 have h1:cj cL=0:=by
  simp only [cL,br,bt,bv,cx]
  simp only [cj,cp];ring
 have h2:ck cL=0:=by
  simp only [cL,br,bt,bv,cy]
  simp only [ck,cp];ring
 exact h1.trans h2.symm
lemma cP {R:Type*} [aU R] (c3 c2 c1 c0:R) :
   (Polynomial.X^4+Polynomial.C c3*Polynomial.X^3 +
    Polynomial.C c2*Polynomial.X^2+Polynomial.C c1*Polynomial.X +
    Polynomial.C c0).Monic:=by
 refine Polynomial.monic_of_degree_le 4 ?_ ?_
 · refine (degree_add_le _ _).trans (max_le ?_
    (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (zero_le 4))))
   refine (degree_add_le _ _).trans (max_le ?_ ((degree_C_mul_X_le c1).trans (WithBot.coe_le_coe.mpr (by omega))))
   refine (degree_add_le _ _).trans (max_le ?_ ((degree_C_mul_X_pow_le 2 c2).trans (WithBot.coe_le_coe.mpr (by omega))))
   exact (degree_add_le _ _).trans (max_le (degree_X_pow_le 4)
    ((degree_C_mul_X_pow_le 3 c3).trans (WithBot.coe_le_coe.mpr (by omega))))
 · simp only [Polynomial.coeff_add,coeff_X_pow,bc,coeff_X,coeff_C];norm_num
lemma cQ {R:Type*} [aU R] (c2 c1 c0:R) :
   (Polynomial.X^3+Polynomial.C c2*Polynomial.X^2 + Polynomial.C c1*Polynomial.X+Polynomial.C c0).Monic:=by
 refine Polynomial.monic_of_degree_le 3 ?_ ?_
 · refine (degree_add_le _ _).trans (max_le ?_ (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (zero_le 3))))
   refine (degree_add_le _ _).trans (max_le ?_ ((degree_C_mul_X_le c1).trans (WithBot.coe_le_coe.mpr (by omega))))
   exact (degree_add_le _ _).trans (max_le (degree_X_pow_le 3)
    ((degree_C_mul_X_pow_le 2 c2).trans (WithBot.coe_le_coe.mpr (by omega))))
 · simp only [Polynomial.coeff_add,coeff_X_pow,bc,coeff_X,coeff_C];norm_num
lemma cR (B:aX ℂ cc)
  (hf1:cv∈B) (hg0:cJ∈B):IsIntegral B v0:=by
 let a:B:=⟨cv,hf1⟩
 let b:B:=⟨cJ,hg0⟩
 refine⟨_,cP (-2:B) (1-2*a) (2*a) (a^2-a-b),?_⟩
 simp only [eval₂_add,eval₂_mul,eval₂_X_pow,eval₂_X,eval₂_C]
 change v0^4+(-2)*v0^3+(1-2*cv)*v0^2+2*cv*v0 + (cv^2-cv-cJ)=0
 simp only [cJ];ring
lemma cS (B:aX ℂ cc)
  (hf1:cv∈B) (hg1:cK∈B):IsIntegral B v1:=by
 let a:B:=⟨cv,hf1⟩
 let b:B:=⟨cK,hg1⟩
 refine⟨_,cP (2:B) (1-2*a) (-(2*a)) (a^2-a-b),?_⟩
 simp only [eval₂_add,eval₂_mul,eval₂_X_pow,eval₂_X,eval₂_C]
 change v1^4+2*v1^3+(1-2*cv)*v1^2 + -(2*cv)*v1 + (cv^2-cv-cK)=0
 simp only [cK];ring
lemma cT (B:aX ℂ cc)
  (hf1:cv∈B) (hg2:cL∈B):IsIntegral B v2:=by
 let a:B:=⟨cv,hf1⟩
 let b:B:=⟨cL,hg2⟩
 refine⟨_,cQ (-a) (-a) (a^2-b),?_⟩
 simp only [eval₂_add,eval₂_mul,eval₂_X_pow,eval₂_X,eval₂_C]
 change v2^3+(-cv)*v2^2+(-cv)*v2+(cv^2-cL)=0
 simp only [cL];ring
lemma cU:Algebra.IsIntegral A0 cc:=by
 rw [Algebra.isIntegral_def]
 intro p
 induction p using MvPolynomial.induction_on with
 | C c=>
  exact⟨Polynomial.X-Polynomial.C (H ℂ A0 c),Polynomial.monic_X_sub_C _,by
    simp [←algebraMap_apply ℂ A0 cc c]⟩
 | add p q hp hq=>exact hp.add hq
 | mul_X p i hp=>
  refine hp.mul ?_
  fin_cases i
  · exact cR cl cB.2 cM
  · exact cS cl cB.2 cN
  · exact cT cl cB.2 cO
lemma cV (B:aX ℂ cc)
  [hB_ft:FiniteType ℂ B] (q8:B≤cl)
  (q1:cv∈B) (q2:cJ∈B) (q3:cK∈B) (q4:cL∈B) :
  FiniteType ℂ A0:=by
 have :IsNoetherianRing B:=Algebra.FiniteType.isNoetherianRing ℂ B
 have :FiniteType B cc:=by
  let G:aJ cc:={v0,v1,v2}
  refine⟨G,le_antisymm bU ?_⟩
  have q5:∀ p:cc,p∈Algebra.adjoin B (G:Set cc):=fun p=>by
    induction p using MvPolynomial.induction_on with
    | C c=>
        change H ℂ cc c∈_
        rw [algebraMap_apply ℂ B cc c]
        exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq=>exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp=>
        refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
        fin_cases i <;> simp [G,v0,v1,v2]
  exact fun p _=>q5 p
 have :Algebra.IsIntegral B cc:=⟨fun p=>by
  induction p using MvPolynomial.induction_on with
  | C c=>
      change IsIntegral B (H ℂ cc c)
      rw [algebraMap_apply ℂ B cc c]
      exact isIntegral_algebraMap
  | add p q hp hq=>exact hp.add hq
  | mul_X p i hp=>
      refine hp.mul ?_
      fin_cases i
      · exact cR B q1 q2
      · exact cS B q1 q3
      · exact cT B q1 q4⟩
 have :Module.Finite B cc:=Algebra.IsIntegral.finite
 have :IsNoetherian B cc:=isNoetherian_of_isNoetherianRing_of_finite B cc
 let q0:Submodule B cc:=
  {
    carrier:=cl
    add_mem':=cl.add_mem'
    zero_mem':=cl.zero_mem'
    smul_mem':=fun b x hx=>cl.mul_mem (q8 b.2) hx}
 have :Module.Finite B q0:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian q0)
 let :aV B A0:=a8 (Subalgebra.inclusion q8).toRingHom
 have :aK ℂ B A0:=of_algebraMap_eq fun _=>rfl
 let q6:q0 ≃ₗ[B] A0:=
  {
    toFun:=fun x=>⟨x.1,x.2⟩
    invFun:=fun x=>⟨x.1,x.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
 have q7:Module.Finite B A0:=Module.Finite.equiv q6
 have hft:FiniteType B A0:=by
  obtain⟨S,hS⟩:=q7.fg_top
  refine⟨S,eq_top_iff.mpr fun a _=> ?_⟩
  have hm:a∈Submodule.span B (S:Set A0):=hS.symm▸mem_top
  exact (Submodule.span_le (p:=(Algebra.adjoin B (S:Set A0)).toSubmodule)).mpr
    (fun x hx=>Algebra.subset_adjoin hx) hm
 exact @Algebra.FiniteType.trans ℂ B A0 _ _ _ _ _ _ _ hB_ft hft
instance cW:FiniteType ℂ A0:=by
 let S:Set cc:={cv,cJ,cK,cL}
 have hS:S.Finite:=(((Set.finite_singleton cL).insert cK).insert cJ).insert cv
 have :FiniteType ℂ (Algebra.adjoin ℂ S):=Algebra.FiniteType.adjoin_of_finite hS
 refine cV (Algebra.adjoin ℂ S)
  (Algebra.adjoin_le (by rintro x (rfl | rfl | rfl | rfl);exacts [cB.2,cM,cN,cO]))
  (Algebra.subset_adjoin (Or.inl rfl))
  (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
  (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl))))
  (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
def cX {A B:Type*} [aU A] [aU B] [aV ℂ A] [aV ℂ B]
  (a:A) (g:A→ₐ[ℂ] B) (hg:IsUnit (g a)):Away a→ₐ[ℂ] B:=
 {IsLocalization.Away.lift (g:=g.toRingHom) a hg with
  commutes':=fun c=>by
   change (IsLocalization.Away.lift (g:=g.toRingHom) a hg)
    (H A (Away a) (H ℂ A c))=H ℂ B c
   rw [lift_eq (g:=g.toRingHom) a hg];exact g.commutes c}
lemma cY {A B:Type*} [aU A] [aU B] [aV ℂ A] [aV ℂ B]
  (a:A) (g:A→ₐ[ℂ] B) (hg:IsUnit (g a)) (p:A) :
  cX a g hg (H A (Away a) p)=g p:=
 lift_eq (g:=g.toRingHom) a hg p
def cZ (g:cc) (h1:cj g=0) (h2:ck g=0) :
  Away (⟨g,h1.trans h2.symm⟩: A0) ≃ₐ[ℂ] Away g:=
 let gA:A0:=⟨g,h1.trans h2.symm⟩
 have q0:∀ r:cc,g*r∈cl:=fun r=>by
  simp only [cm,br,h1,h2,bG]
 have q6:IsUnit (H A0 (Away gA) gA):=O gA
 let q1:Away gA:=q6.unit⁻¹.val
 have q2:H A0 (Away gA) gA*q1=1:=q6.mul_val_inv
 let q5:Away gA→ₐ[ℂ] Away g:=
  cX gA ((aF ℂ cc (Away g)).comp cl.val)
   (O g)
 let q3:cc→ₐ[ℂ] Away gA:=
  {
   toFun:=fun r=>H A0 (Away gA) ⟨g*r,q0 r⟩*q1
   map_one':=by
    rw [show (⟨g*1,q0 1⟩: A0)=gA from Subtype.ext (bD g)];exact q2
   map_zero':=by
    rw [show (⟨g*0,q0 0⟩: A0)=0 from Subtype.ext (bF g),bx,bG]
   map_add':=fun x y=>by
    rw [show (⟨g*(x+y),q0 (x+y)⟩: A0) =⟨g*x,q0 x⟩+⟨g*y,q0 y⟩ from
      Subtype.ext (mul_add g x y),bs,bI]
   map_mul':=fun x y=>by
    have hxy:(⟨g*x,q0 x⟩: A0)*⟨g*y,q0 y⟩= gA*⟨g*(x*y),q0 (x*y)⟩:=Subtype.ext (by dsimp [gA];ring)
    calc
     H A0 _ ⟨g*(x*y),q0 (x*y)⟩*q1
       = (H A0 _ gA*q1)*(H A0 _ ⟨g*(x*y),q0 (x*y)⟩*q1):=by
        rw [q2,bE]
      _ = H A0 _ (gA*⟨g*(x*y),q0 (x*y)⟩)*q1*q1:=by
        rw [br];ring
      _ = (H A0 _ ⟨g*x,q0 x⟩*q1) * (H A0 _ ⟨g*y,q0 y⟩*q1):=by rw [←hxy,br];ring
   commutes':=fun c=>by
    have hc:(⟨g*H ℂ cc c,q0 _⟩: A0)=gA*H ℂ A0 c:=Subtype.ext rfl
    rw [hc,br,mul_right_comm,q2,bE,algebraMap_apply ℂ A0 (Away gA) c]}
 have q7:q3 g=H A0 (Away gA) gA:=by
  change H A0 _ ⟨g*g,q0 g⟩*q1 = _
  rw [show (⟨g*g,q0 g⟩: A0)=gA*gA from rfl,br,bB,q2,bD]
 let q4:Away g→ₐ[ℂ] Away gA:=cX g q3 (q7.symm▸q6)
 ofAlgHom q5 q4
  (by
   apply AlgHom.coe_ringHom_injective;apply a9 (powers g)
   refine a7 fun p=> ?_
   change q5 (q4 (H cc _ p))=H cc _ p
   have h1:q4 (H cc _ p)=q3 p:=cY g q3 _ p
   have q8:∀ a:A0,q5 (H A0 (Away gA) a) =
      H cc (Away g) a.1:=fun a=>
    cY gA ((aF ℂ cc (Away g)).comp cl.val)
      (O g) a
   have h2:q5 (H A0 _ ⟨g*p,q0 p⟩) =
      H cc _ g*H cc _ p:=by
    rw [q8];exact br (H cc (Away g)) g p
   have h3:H cc (Away g) g*q5 q1=1:=by
    rw [show H cc (Away g) g=q5 (H A0 _ gA) from
      (q8 gA).symm,←br,q2,bw]
   rw [h1];change q5 (H A0 _ ⟨g*p,q0 p⟩*q1) = _
   rw [br,h2,mul_right_comm,h3,bE])
  (by
   apply AlgHom.coe_ringHom_injective;apply a9 (powers gA)
   refine a7 fun a=> ?_
   change q4 (q5 (H A0 _ a))=H A0 _ a
   rw [show q5 (H A0 _ a)=H cc _ a.1 from cY gA _ _ a,
    show q4 (H cc _ a.1)=q3 a.1 from cY g q3 _ a.1]
   change H A0 _ ⟨g*a.1,q0 a.1⟩*q1 = _
   rw [show (⟨g*a.1,q0 a.1⟩: A0)=gA*a from rfl,br,mul_right_comm,q2,bE])
lemma c4 (g:cc) (h1:cj g=0) (h2:ck g=0) (a:A0) :
  cZ g h1 h2 (H A0 (Away (⟨g,h1.trans h2.symm⟩: A0)) a) =H cc (Away g) a.1:=
 cY (⟨g,h1.trans h2.symm⟩: A0)
  ((aF ℂ cc (Away g)).comp cl.val)
  (O g) a
def c5:cc:=v0*(1+v2-v0)*(v0^2-v2)
def c6:cc:=v1*(1+v2+v1)*(v1^2-v2)
lemma c7:cj c5=0:=by
 simp only [c5,cj,br,bs,bt,bv,bw,cn,cp];ring
lemma c8:ck c5=0:=by
 simp only [c5,ck,br,bs,bt,bv,bw,cn,cp];ring
lemma c9:cj c6=0:=by
 simp only [c6,cj,br,bs,bt,bv,bw,co,cp];ring
lemma da:ck c6=0:=by
 simp only [c6,ck,br,bs,bt,bv,bw,co,cp];ring
def db:A0:=⟨c5,c7.trans c8.symm⟩
def dc:A0:=⟨c6,c9.trans da.symm⟩
lemma dd:c5≠0:=by
 intro h
 have :aeval ![(2:ℂ),0,0] c5=0:=by rw [h,bx]
 simp only [c5,br,bs,bt,bv,bw,cn,cp] at this
 norm_num at this
lemma de:c6≠0:=by
 intro h
 have :aeval ![(0:ℂ),2,0] c6=0:=by rw [h,bx]
 simp only [c6,br,bs,bt,bv,bw,co,cp] at this
 norm_num at this
abbrev df:Type:=Away v2
abbrev dg:Type:=Away (Polynomial.X:aO ℂ)
def dh:df→ₐ[ℂ] dg:=
 cX v2 ((aF ℂ (aO ℂ) dg).comp cj) (by
  change IsUnit (H (aO ℂ) dg (cj v2))
  rw [show cj v2=Polynomial.X by simp [cj,v2]]
  exact O (Polynomial.X:aO ℂ))
def di:df→ₐ[ℂ] dg:=
 cX v2 ((aF ℂ (aO ℂ) dg).comp ck) (by
  change IsUnit (H (aO ℂ) dg (ck v2))
  rw [show ck v2=Polynomial.X^2 by simp [ck,v2],bv]
  exact (O (Polynomial.X:aO ℂ)).pow 2)
lemma dj (p:cc) :
  dh (H cc df p)=H (aO ℂ) dg (cj p):=
 cY v2 _ _ p
lemma dk (p:cc) :
  di (H cc df p)=H (aO ℂ) dg (ck p):=
 cY v2 _ _ p
def dl:aX ℂ df:=AlgHom.equalizer dh di
abbrev dm:Type:=dl
def dn:A0→ₐ[ℂ] dm where
 toFun a:=⟨H cc df a.1,by
  change dh _ = di _;rw [dj,dk,a.2]⟩
 map_one':=Subtype.ext (bw _)
 map_mul' x y:=Subtype.ext (br _ x.1 y.1)
 map_zero':=Subtype.ext (bx _)
 map_add' x y:=Subtype.ext (bs _ x.1 y.1)
 commutes' c:=Subtype.ext (algebraMap_apply ℂ cc df c).symm
lemma dq:Algebra.IsIntegral dm df:=by
 let y3:df:=H cc df v2
 let q0:df:=invSelf v2
 have q4:y3*q0=1:=mul_invSelf v2
 let u1:df:=H cc df cq
 let tL:dg:=H (aO ℂ) dg Polynomial.X
 let q1:dg:=invSelf (S:=dg) (Polynomial.X:aO ℂ)
 have q6:tL*q1=1:=mul_invSelf (S:=dg) (Polynomial.X:aO ℂ)
 have q2:dh q0=q1:=by
  have :dh y3*dh q0=1:=by rw [←br,q4,bw]
  have hy:dh y3=tL:=by simp [y3,tL,dj,cj]
  rw [hy] at this
  calc
   dh q0=(q1*tL)*dh q0:=by rw [bC q1,q6,bE]
    _ = q1*(tL*dh q0):=bB _ _ _
    _ = q1:=by rw [this,bD]
 have q3:di q0=q1^2:=by
  have :di y3*di q0=1:=by rw [←br,q4,bw]
  have hy:di y3=tL^2:=by simp [y3,tL,dk,ck]
  rw [hy] at this
  have ht2:q1^2*tL^2=1:=by
    calc
     q1^2*tL^2=(tL*q1)^2:=by ring
      _ = 1:=by rw [q6,bM]
  calc
   di q0=(q1^2*tL^2)*di q0:=by rw [ht2,bE]
    _ = q1^2*(tL^2*di q0):=bB _ _ _
    _ = q1^2:=by rw [this,bD]
 let q5:df:=q0*(1+(q0-1)*u1)
 have u2:q5∈dl:=by
  change dh q5=di q5
  simp only [q5,u1,br,bs,bt,bw,q2,q3,dj,dk,cr,cs,bx];ring
 let q9:df:=(q0^2-q5)*(q0-q5)
 have u3:q9∈dl:=by
  change dh q9=di q9
  have h1:dh q5=q1^2:=by
    simp only [q5,u1,br,bs,bt,bw,q2,dj,cr];ring
  have h2:di q5=q1^2:=by
    simp only [q5,u1,br,bs,bt,bw,q3,dk,cs,bx];ring
  simp only [q9,br,bt,bv,h1,h2,q2,q3];ring
 have q7:IsIntegral dm q0:=by
  let a:dm:=⟨q5,u2⟩
  let b:dm:=⟨q9,u3⟩
  refine⟨_,cQ (-a) (-a) (a^2-b),?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_X_pow,eval₂_X,eval₂_C]
  change q0^3+(-q5)*q0^2+(-q5)*q0+(q5^2-q9)=0
  simp only [q9];ring
 have q8:∀ p:cc,IsIntegral dm (H cc df p):=fun p=>by
  obtain⟨Q,hQm,hQ⟩:=cU.isIntegral p
  refine⟨Q.map dn.toRingHom,hQm.map _,?_⟩
  rw [Polynomial.eval₂_map]
  have u0:(H dm df).comp dn.toRingHom =(H cc df).comp (H A0 cc):=rfl
  rw [u0,←Polynomial.hom_eval₂,hQ,bx]
 refine⟨fun x=> ?_⟩
 obtain⟨⟨p,s⟩,hpx⟩:=surj (powers v2) x
 rcases s with ⟨_,n,rfl⟩
 have hmk:x=H cc df p*q0^n:=by
  calc
   x=x*(y3^n*q0^n):=by rw [←bL,q4,bM,bD]
    _ = (x*H cc df (v2^n))*q0^n:=by rw [bv];ring
    _ = H cc df p*q0^n:=by rw [hpx]
 rw [hmk];exact (q8 p).mul (q7.pow n)
lemma dr:span {dn cB,dn cC}=(⊤ : aY dm):=by
 by_contra hne
 obtain⟨m,q2,q8⟩:=Ideal.exists_le_maximal _ hne
 have :m.IsPrime:=q2.isPrime
 have :Algebra.IsIntegral dm df:=dq
 have q4:Ideal.comap (H dm df) (⊥ : aY df)≤ m:=fun x hx=>by
  rw [mem_comap,mem_bot] at hx
  rw [show x=0 from Subtype.ext hx];exact m.zero_mem
 obtain⟨P,_,q1,q0⟩:=Ideal.exists_ideal_over_prime_of_isIntegral m (⊥ : aY df) q4
 have q5:H cc df cv∈P:=by
  have :dn cB∈m:=q8 (aq (by simp))
  rwa [←q0,mem_comap] at this
 have q6:H cc df cw∈P:=by
  have :dn cC∈m:=q8 (aq (by simp))
  rwa [←q0,mem_comap] at this
 have q7:H cc df (v2^3)∈P:=by
  rw [←cD,bt,br]
  exact P.sub_mem (P.mul_mem_left _ q5) q6
 have q3:IsUnit (H cc df (v2^3)):=by
  rw [bv];exact (O v2).pow 3
 exact q1.ne_top (P.eq_top_of_isUnit_mem q7 q3)
lemma ds (u:dm) :
  ∃(m:ℕ) (a:A0),u*(dn cB)^m=dn a:=by
 obtain⟨⟨p,s⟩,hps⟩:=surj (powers v2) u.1
 rcases s with ⟨_,m,rfl⟩
 have q0:u.1*H cc df (cv^m) =
    H cc df (p*ct^m):=by
  calc
   u.1*H cc df (cv^m)
     = (u.1*H cc df (v2^m))*H cc df (ct^m):=by
      simp only [cv,bL,br,bB]
    _ = H cc df (p*ct^m):=by rw [hps,br]
 have hpq:p*ct^m∈cl:=by
  rw [cm]
  exact ba dg
    (Submonoid.powers_le.mpr (bd bb)) (by
     have he:cj (cv^m)=ck (cv^m):=by rw [bv,bv,cx,cy]
     rw [←dj,←dk,←q0,br,br,
      show dh u.1=di u.1 from u.2,dj,dk,he])
 refine⟨m,⟨p*ct^m,hpq⟩,Subtype.ext ?_⟩
 change u.1*(H cc df cv)^m=H cc df (p*ct^m)
 rwa [←bv]
lemma dt (u:dm) :
  ∃(m:ℕ) (a:A0),u*(dn cC)^m=dn a:=by
 obtain⟨⟨p,s⟩,hps⟩:=surj (powers v2) u.1
 rcases s with ⟨_,m,rfl⟩
 have q0:u.1*H cc df (cw^m) =
    H cc df (p*v2^m*cu^m):=by
  calc
   u.1*H cc df (cw^m)
     = (u.1*H cc df (v2^m)) *
       H cc df (v2^m*cu^m):=by
      rw [bB,←br];congr 1
      apply congrArg (H cc df);simp only [cw];ring
    _ = H cc df (p*v2^m*cu^m):=by rw [hps,←br];apply congrArg (H cc df);ring
 have hpq:p*v2^m*cu^m∈cl:=by
  rw [cm]
  exact ba dg
    (Submonoid.powers_le.mpr (bd bb)) (by
     have he:cj (cw^m)=ck (cw^m):=by rw [bv,bv,cz,cA]
     rw [←dj,←dk,←q0,br,br,
      show dh u.1=di u.1 from u.2,dj,dk,he])
 refine⟨m,⟨p*v2^m*cu^m,hpq⟩,Subtype.ext ?_⟩
 change u.1*(H cc df cw)^m =H cc df (p*v2^m*cu^m)
 rwa [←bv]
lemma du (f au av:A0) (mu mv:ℕ) (wi:Away f)
   (q0:H A0 (Away f) f*wi=1) :
   H A0 (Away f) (au*f^mv+av*f^mu)*wi^(mu+mv) =
    H A0 (Away f) au*wi^mu + H A0 (Away f) av*wi^mv:=by
 have hl:H A0 _ f^mv*wi^mv=1:=by rw [←bL,q0,bM]
 have hk:H A0 _ f^mu*wi^mu=1:=by rw [←bL,q0,bM]
 rw [bs,br,br,bv,bv,bJ]
 calc
  (H A0 _ au*H A0 _ f^mv +
      H A0 _ av*H A0 _ f^mu)*(wi^mu*wi^mv)
    = H A0 _ au*wi^mu*(H A0 _ f^mv*wi^mv) + H A0 _ av*wi^mv*(H A0 _ f^mu*wi^mu):=by ring
   _ = _ :=by rw [hl,hk,bD,bD]
lemma dv (f au av:A0) (mu mv:ℕ) (wi:Away f) :
  H A0 (Away f) (au*av)*wi^(mu+mv) =
   (H A0 (Away f) au*wi^mu) * (H A0 (Away f) av*wi^mv):=by
 rw [br,bJ];ring
def dw (f:A0)
  (q0:∀ u:dm,∃(m:ℕ) (a:A0),u*(dn f)^m=dn a) :
  dm→ₐ[ℂ] Away f:=by
 have q1:IsUnit (H A0 (Away f) f):=O f
 have q2:∀(u:dm) (m1 m2:ℕ) (a1 a2:A0),
    u*(dn f)^m1=dn a1->u*(dn f)^m2=dn a2 →
    H A0 (Away f) a1*(q1.unit⁻¹.val)^m1 =H A0 (Away f) a2*(q1.unit⁻¹.val)^m2:=by
  intro u m1 m2 a1 a2 h1 h2
  have q5:Injective dn:=fun x y hxy=>
    Subtype.ext <| ba df
     (Submonoid.powers_le.mpr (bd ci))
     (congrArg Subtype.val hxy)
  have ha:a1*f^m2=a2*f^m1:=q5 (by
    rw [br,br,bv,bv,←h1,←h2];ring)
  have q3:H A0 _ f^m1*(q1.unit⁻¹.val)^m1=1:=by
    rw [←bL,q1.mul_val_inv,bM]
  have q4:H A0 _ f^m2*(q1.unit⁻¹.val)^m2=1:=by
    rw [←bL,q1.mul_val_inv,bM]
  apply (q1.pow m1).mul_right_inj.mp
  apply (q1.pow m2).mul_right_inj.mp
  have q7:=congrArg (H A0 (Away f)) ha
  simp only [br,bv] at q7 ⊢
  have hL:H A0 _ a1*(q1.unit⁻¹.val)^m1*H A0 _ f^m1 =
     H A0 _ a1:=by
    rw [bB,bC ((q1.unit⁻¹.val)^m1),q3,bD]
  have hR:H A0 _ a2*(q1.unit⁻¹.val)^m2*H A0 _ f^m2 =
     H A0 _ a2:=by
    rw [bB,bC ((q1.unit⁻¹.val)^m2),q4,bD]
  calc
   H A0 (Away f) f^m2 *
       (H A0 _ f^m1*(H A0 _ a1*(q1.unit⁻¹.val)^m1))
     = (H A0 _ a1*(q1.unit⁻¹.val)^m1*H A0 _ f^m1) * H A0 _ f^m2:=by ring
    _ = (H A0 _ a2*(q1.unit⁻¹.val)^m2*H A0 _ f^m2) * H A0 _ f^m1:=by rw [hL,hR,q7]
    _ = H A0 _ f^m2 * (H A0 _ f^m1*(H A0 _ a2*(q1.unit⁻¹.val)^m2)):=by ring
 exact
  {
    toFun:=fun u=>
     H A0 (Away f) (q0 u).choose_spec.choose * (q1.unit⁻¹.val)^(q0 u).choose
    map_one':=by
     have h:=q2 1 _ 0 _ 1 (q0 1).choose_spec.choose_spec (by rw [bK,bD,bw])
     rwa [bK,bD,bw] at h
    map_zero':=by
     have h:=q2 0 _ 0 _ 0 (q0 0).choose_spec.choose_spec (by rw [bG,bx])
     rwa [bK,bD,bx] at h
    map_add':=fun u v=>by
     let mu:=(q0 u).choose;let au:=(q0 u).choose_spec.choose
     have hu:u*(dn f)^mu=dn au:=(q0 u).choose_spec.choose_spec
     let mv:=(q0 v).choose;let av:=(q0 v).choose_spec.choose
     have hv:v*(dn f)^mv=dn av:=(q0 v).choose_spec.choose_spec
     have q6:(u+v)*(dn f)^(mu+mv)=dn (au*f^mv+av*f^mu):=by
      simp only [bs,br,bv,←hu,←hv,bJ];ring
     exact (q2 (u+v) _ (mu+mv) _ _ (q0 (u+v)).choose_spec.choose_spec q6).trans
      (du f au av mu mv q1.unit⁻¹.val q1.mul_val_inv)
    map_mul':=fun u v=>by
     let mu:=(q0 u).choose;let au:=(q0 u).choose_spec.choose
     have hu:u*(dn f)^mu=dn au:=(q0 u).choose_spec.choose_spec
     let mv:=(q0 v).choose;let av:=(q0 v).choose_spec.choose
     have hv:v*(dn f)^mv=dn av:=(q0 v).choose_spec.choose_spec
     have q6:(u*v)*(dn f)^(mu+mv)=dn (au*av):=by
      simp only [br,←hu,←hv,bJ];ring
     exact (q2 (u*v) _ (mu+mv) _ _ (q0 (u*v)).choose_spec.choose_spec q6).trans
      (dv f au av mu mv q1.unit⁻¹.val)
    commutes':=fun c=>by
     have hc:H ℂ dm c*(dn f)^0=dn (H ℂ A0 c):=by
      rw [bK,bD,dn.commutes]
     have h:=q2 (H ℂ dm c) _ 0 _ (H ℂ A0 c)
      (q0 _).choose_spec.choose_spec hc
     rwa [bK,bD,←algebraMap_apply ℂ A0 (Away f) c] at h}
lemma dx (f:A0)
   (q0:∀ u:dm,∃(m:ℕ) (a:A0),u*(dn f)^m=dn a)
   (u:dm) (m:ℕ) (a:A0) (hu:u*(dn f)^m=dn a) :
   dw f q0 u*H A0 (Away f) f^m =H A0 (Away f) a:=by
 let q1:IsUnit (H A0 (Away f) f):=O f
 let m0:=(q0 u).choose;let a0:=(q0 u).choose_spec.choose
 have h0:u*(dn f)^m0=dn a0:=(q0 u).choose_spec.choose_spec
 have q2:Injective dn:=fun x y hxy=>
   Subtype.ext <| ba df
    (Submonoid.powers_le.mpr (bd ci))
    (congrArg Subtype.val hxy)
 have ha:a0*f^m=a*f^m0:=q2 (by
   rw [br,br,bv,bv,←h0,←hu];ring)
 apply (q1.pow m0).mul_left_inj.mp
 have h1:(q1.unit⁻¹.val)^m0*H A0 (Away f) f^m0=1:=by
   rw [←bL,q1.val_inv_mul,bM]
 have q3:dw f q0 u =H A0 (Away f) a0*(q1.unit⁻¹.val)^m0:=rfl
 rw [q3]
 calc
  (H A0 (Away f) a0*(q1.unit⁻¹.val)^m0) *
      H A0 _ f^m*H A0 _ f^m0
    = H A0 _ (a0*f^m) *
      ((q1.unit⁻¹.val)^m0*H A0 _ f^m0):=by
     simp only [br,bv];ring
   _ = H A0 _ a*H A0 _ f^m0:=by
     rw [h1,bD,ha,br,bv]
def dy (f:A0)
   (q1:∀ u:dm,∃(m:ℕ) (a:A0),u*(dn f)^m=dn a) :
   Away f ≃ₐ[ℂ] Away (dn f):=by
 have huf:IsUnit (H A0 (Away f) f):=O f
 have q4:IsUnit (H dm (Away (dn f)) (dn f)):=O (dn f)
 let q3:Away f→ₐ[ℂ] Away (dn f):=cX f ((aF ℂ dm _).comp dn) q4
 have q0:∀ a:A0,dw f q1 (dn a)=H A0 _ a:=fun a=>by
   simpa only [bK,bD] using dx f q1 (dn a) 0 a (by rw [bK,bD])
 let q2:Away (dn f)→ₐ[ℂ] Away f:=cX (dn f) (dw f q1) (by rw [q0];exact huf)
 refine ofAlgHom q3 q2 ?_ ?_
 · apply AlgHom.coe_ringHom_injective
   apply a9 (powers (dn f))
   refine a7 fun u=> ?_
   change q3 (q2 (H dm (Away (dn f)) u)) =H dm (Away (dn f)) u
   rw [show q2 (H dm _ u)=dw f q1 u from cY (dn f) _ _ u]
   obtain⟨m,a,hu⟩:=q1 u
   apply (q4.pow m).mul_left_inj.mp
   have q5:=congrArg q3 (dx f q1 u m a hu)
   rw [br,bv,show q3 (H A0 _ f)=H dm _ (dn f) from
    cY f _ _ f,show q3 (H A0 _ a)=H dm _ (dn a) from
    cY f _ _ a,←hu,br,bv] at q5
   exact q5
 · apply AlgHom.coe_ringHom_injective
   apply a9 (powers f)
   refine a7 fun a=> ?_
   change q2 (q3 (H A0 _ a))=H A0 _ a
   rw [show q3 (H A0 _ a)=H dm _ (dn a) from cY f _ _ a,
    show q2 (H dm _ (dn a))=dw f q1 (dn a) from
     cY (dn f) _ _ (dn a),q0]
def dz :
  Away cB ≃+* Away (dn cB):=
 (dy cB ds).toRingEquiv
lemma dB (a:A0) :
  dz (H A0 (Away cB) a) =H dm (Away (dn cB)) (dn a):=by
 exact cY cB ((aF ℂ dm _).comp dn) (O (dn cB)) a
def dC :
  Away cC ≃+* Away (dn cC):=
 (dy cC dt).toRingEquiv
lemma dD (a:A0) :
  dC (H A0 (Away cC) a) =H dm (Away (dn cC)) (dn a):=by
 exact cY cC ((aF ℂ dm _).comp dn) (O (dn cC)) a
instance dE :
  aG (Spec.map (ofHom dn.toRingHom)):=by
 let φ : Spec (.of dm)⟶Spec (.of A0):=Spec.map (ofHom dn.toRingHom)
 let g1:Spec (.of (Away (dn cB)))⟶Spec (.of dm):=Spec.map (ofHom (H dm (Away (dn cB))))
 let g4:Spec (.of (Away (dn cC)))⟶Spec (.of dm):=Spec.map (ofHom (H dm (Away (dn cC))))
 have :aG g1:=IsOpenImmersion.of_isLocalization (S:=Away (dn cB)) (dn cB)
 have :aG g4:=IsOpenImmersion.of_isLocalization (S:=Away (dn cC)) (dn cC)
 have hg1φ : aG (g1≫φ):=by
  have q7:g1≫φ = Spec.map (ofHom dz.toRingHom)≫
      Spec.map (ofHom (H A0 (Away cB))):=by
    rw [←Spec.map_comp,←Spec.map_comp];congr 1;ext a
    exact (dB a).symm
  have :IsIso (Spec.map (ofHom dz.toRingHom)):=
    ⟨Spec.map (ofHom dz.symm.toRingHom),
      by rw [←Spec.map_comp,←CommRingCat.ofHom_comp];simp,
      by rw [←Spec.map_comp,←CommRingCat.ofHom_comp];simp⟩
  have :aG
      (Spec.map (ofHom (H A0 (Away cB)))):=
    IsOpenImmersion.of_isLocalization (S:=Away cB) cB
  rw [q7];infer_instance
 have hg4φ : aG (g4≫φ):=by
  have q7:g4≫φ = Spec.map (ofHom dC.toRingHom)≫
      Spec.map (ofHom (H A0 (Away cC))):=by
    rw [←Spec.map_comp,←Spec.map_comp];congr 1;ext a
    exact (dD a).symm
  have :IsIso (Spec.map (ofHom dC.toRingHom)):=
    ⟨Spec.map (ofHom dC.symm.toRingHom),
      by rw [←Spec.map_comp,←CommRingCat.ofHom_comp];simp,
      by rw [←Spec.map_comp,←CommRingCat.ofHom_comp];simp⟩
  have :aG
      (Spec.map (ofHom (H A0 (Away cC)))):=
    IsOpenImmersion.of_isLocalization (S:=Away cC) cC
  rw [q7];infer_instance
 have q8:range g1.base =
    (basicOpen (dn cB):Set (aP dm)):=
  localization_away_comap_range (Away (dn cB)) (dn cB)
 have q9:range g4.base =
    (basicOpen (dn cC):Set (aP dm)):=
  localization_away_comap_range (Away (dn cC)) (dn cC)
 have q5:∀ x:Spec (.of dm),x∈range g1.base∨x∈range g4.base:=fun x=>by
  rw [q8,q9]
  by_contra h
  rcases not_or.mp h with ⟨h1,h4⟩
  have h1m:dn cB∈x.asIdeal:=Classical.not_not.mp h1
  have h4m:dn cC∈x.asIdeal:=Classical.not_not.mp h4
  have u0:(⊤ : aY dm)≤x.asIdeal:=by
    rw [←dr,span_le]
    rintro y (rfl | rfl);exacts [h1m,h4m]
  exact x.isPrime.ne_top (top_le_iff.mp u0)
 have u1:Injective φ.base:=fun x y u2=>by
  have q3:Ideal.comap dn.toRingHom x.asIdeal=Ideal.comap dn.toRingHom y.asIdeal:=congrArg PrimeSpectrum.asIdeal u2
  rcases q5 x with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · have hy:y∈range g1.base:=by
      rw [q8];change dn cB∉y.asIdeal
      have hx:dn cB∉(g1.base u).asIdeal:=by
        have :g1.base u∈range g1.base:=⟨u,rfl⟩
        rwa [q8] at this
      intro hm
      have q6:cB∈Ideal.comap dn.toRingHom y.asIdeal:=hm
      rw [←q3] at q6;exact hx q6
    obtain⟨v,rfl⟩:=hy
    congr 1;exact (Scheme.Hom.isOpenEmbedding (g1≫φ)).injective u2
  · have hy:y∈range g4.base:=by
      rw [q9];change dn cC∉y.asIdeal
      have hx:dn cC∉(g4.base u).asIdeal:=by
        have :g4.base u∈range g4.base:=⟨u,rfl⟩
        rwa [q9] at this
      intro hm
      have q6:cC∈Ideal.comap dn.toRingHom y.asIdeal:=hm
      rw [←q3] at q6;exact hx q6
    obtain⟨v,rfl⟩:=hy
    congr 1;exact (Scheme.Hom.isOpenEmbedding (g4≫φ)).injective u2
 have q1:IsOpenMap φ.base:=fun W hW=>by
  have q4 : φ.base '' W =
      (g1≫φ).base '' (g1.base ⁻¹' W) ∪ (g4≫φ).base '' (g4.base ⁻¹' W):=by
    ext z;constructor
    · rintro⟨x,u4,rfl⟩
      rcases q5 x with ⟨u,rfl⟩ | ⟨u,rfl⟩
      · exact Or.inl ⟨u,u4,rfl⟩
      · exact Or.inr ⟨u,u4,rfl⟩
    · rintro (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
      · exact⟨g1.base u,hu,rfl⟩
      · exact⟨g4.base u,hu,rfl⟩
  rw [q4]
  exact ((Scheme.Hom.isOpenEmbedding (g1≫φ)).isOpenMap _ (hW.preimage g1.continuous)).union
    ((Scheme.Hom.isOpenEmbedding (g4≫φ)).isOpenMap _ (hW.preimage g4.continuous))
 have q2:Topology.IsOpenEmbedding φ.base:=Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap φ.continuous u1 q1
 have u3:∀ x:Spec (.of dm),IsIso (φ.stalkMap x):=fun x=>by
  rcases q5 x with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · have q0:IsIso ((g1≫φ).stalkMap u):=inferInstance
    have :IsIso (g1.stalkMap u):=inferInstance
    rw [Scheme.Hom.stalkMap_comp g1 φ u] at q0
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (φ.stalkMap (g1.base u)) (g1.stalkMap u) _ q0
  · have q0:IsIso ((g4≫φ).stalkMap u):=inferInstance
    have :IsIso (g4.stalkMap u):=inferInstance
    rw [Scheme.Hom.stalkMap_comp g4 φ u] at q0
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (φ.stalkMap (g4.base u)) (g4.stalkMap u) _ q0
 exact IsOpenImmersion.of_isIso_stalkMap φ q2
lemma dF :
   range (Spec.map (ofHom dn.toRingHom)).base =
     {p:Spec (.of A0) | cB∉p.asIdeal∨cC∉p.asIdeal}:=by
 ext p;constructor
 · rintro⟨x,rfl⟩
   by_contra h
   rcases not_or.mp h with ⟨h1,h4⟩
   have q1:(⊤ : aY dm)≤x.asIdeal:=by
     rw [←dr,span_le]
     rintro y (rfl | rfl);exacts [Classical.not_not.mp h1,Classical.not_not.mp h4]
   exact x.isPrime.ne_top (top_le_iff.mp q1)
 · rintro (h1 | h4)
   · have hr:range (Spec.map (ofHom
       (H A0 (Away cB)))).base =
       (basicOpen cB:Set (aP A0)):=
      localization_away_comap_range (Away cB) cB
     have hp:p∈range (Spec.map (ofHom
       (H A0 (Away cB)))).base:=hr.symm▸h1
     obtain⟨w,rfl⟩:=hp
     refine⟨(Spec.map (ofHom
       (H dm (Away (dn cB))))).base
      ((Spec.map (ofHom dz.symm.toRingHom)).base w),?_⟩
     change ((Spec.map (ofHom dz.symm.toRingHom)≫
      Spec.map (ofHom (H dm (Away (dn cB))))≫
      Spec.map (ofHom dn.toRingHom)).base w) = _
     have q0:Spec.map (ofHom dz.symm.toRingHom)≫
       Spec.map (ofHom (H dm (Away (dn cB))))≫
       Spec.map (ofHom dn.toRingHom) =
       Spec.map (ofHom (H A0 (Away cB))):=by
      rw [←Spec.map_comp,←Spec.map_comp]
      apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
      change dz.symm (H dm _ (dn a)) = _
      rw [←dB,ae];rfl
     rw [q0]
   · have hr:range (Spec.map (ofHom
       (H A0 (Away cC)))).base =
       (basicOpen cC:Set (aP A0)):=
      localization_away_comap_range (Away cC) cC
     have hp:p∈range (Spec.map (ofHom
       (H A0 (Away cC)))).base:=hr.symm▸h4
     obtain⟨w,rfl⟩:=hp
     refine⟨(Spec.map (ofHom
       (H dm (Away (dn cC))))).base
      ((Spec.map (ofHom dC.symm.toRingHom)).base w),?_⟩
     change ((Spec.map (ofHom dC.symm.toRingHom)≫
      Spec.map (ofHom (H dm (Away (dn cC))))≫
      Spec.map (ofHom dn.toRingHom)).base w) = _
     have q0:Spec.map (ofHom dC.symm.toRingHom)≫
       Spec.map (ofHom (H dm (Away (dn cC))))≫
       Spec.map (ofHom dn.toRingHom) =
       Spec.map (ofHom (H A0 (Away cC))):=by
      rw [←Spec.map_comp,←Spec.map_comp]
      apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
      change dC.symm (H dm _ (dn a)) = _
      rw [←dD,ae];rfl
     rw [q0]
def dG:df→ₐ[ℂ] df:=
 let q0:df:=invSelf v2
 cX v2
  (aeval ![H cc df v0*q0,H cc df v1*q0,q0])
  (by
   rw [cp]
   exact isUnit_iff_exists_inv.mpr
    ⟨H cc df v2,by rw [bC];exact mul_invSelf v2⟩)
lemma dH:dG.comp dG=AlgHom.id ℂ df:=by
 have q2:H cc df v2*invSelf v2=1:=mul_invSelf v2
 have q0:dG (invSelf v2)=H cc df v2:=by
   have q1:dG (H cc df v2) *
      dG (invSelf v2)=1:=by
     rw [←br,q2,bw]
   have hv:dG (H cc df v2)=invSelf v2:=by
     simp [dG,cY]
   rw [hv] at q1
   calc
    dG (invSelf v2)
      = (H cc df v2*invSelf v2) * dG (invSelf v2):=by rw [q2,bE]
     _ = H cc df v2 *
        (invSelf v2*dG (invSelf v2)):=
       bB _ _ _
     _ = H cc df v2:=by rw [q1,bD]
 apply AlgHom.coe_ringHom_injective
 apply a9 (powers v2)
 refine MvPolynomial.ringHom_ext' (by ext c;exact (dG.comp dG).commutes c) fun i=> ?_
 fin_cases i
 · change dG (dG (H cc df v0))=H cc df v0
   have h1:dG (H cc df v0) =
      H cc df v0*invSelf v2:=by
     simp [dG,cY]
   rw [h1,br,h1,q0,bB,bC (invSelf v2),q2,bD]
 · change dG (dG (H cc df v1))=H cc df v1
   have h1:dG (H cc df v1) =
      H cc df v1*invSelf v2:=by
     simp [dG,cY]
   rw [h1,br,h1,q0,bB,bC (invSelf v2),q2,bD]
 · change dG (dG (H cc df v2))=H cc df v2
   have h1:dG (H cc df v2)=invSelf v2:=by
     simp [dG,cY]
   rw [h1,q0]
def dI:dg→ₐ[ℂ] dg:=
 let q0:dg:=invSelf (S:=dg) (Polynomial.X:aO ℂ)
 cX (Polynomial.X:aO ℂ) (Polynomial.aeval q0) (by
  rw [Polynomial.aeval_X]
  exact isUnit_iff_exists_inv.mpr
   ⟨H (aO ℂ) dg Polynomial.X,by
    rw [bC];exact mul_invSelf (S:=dg) Polynomial.X⟩)
lemma dJ (x:df):dh (dG x)=dI (dh x):=by
 suffices h:dh.comp dG=dI.comp dh from aZ h x
 apply AlgHom.coe_ringHom_injective
 apply a9 (powers v2)
 refine MvPolynomial.ringHom_ext' (by ext c;exact ((dh.comp dG).commutes c).trans ((dI.comp dh).commutes c).symm) fun i=> ?_
 have ht:H (aO ℂ) dg Polynomial.X *
     invSelf (S:=dg) (Polynomial.X:aO ℂ)=1:=
   mul_invSelf (S:=dg) (Polynomial.X:aO ℂ)
 have q0:dh (invSelf v2) =
     invSelf (S:=dg) (Polynomial.X:aO ℂ):=by
   have hm:dh (H cc df v2)*dh (invSelf v2)=1:=by
     rw [←br,mul_invSelf v2,bw]
   have hv:dh (H cc df v2)=H (aO ℂ) dg Polynomial.X:=by
     simp [dj,cj,v2]
   rw [hv] at hm
   calc
    dh (invSelf v2)
      = (invSelf (S:=dg) (Polynomial.X:aO ℂ) *
        H (aO ℂ) dg Polynomial.X) * _ :=by
       rw [bC (invSelf (S:=dg) (Polynomial.X:aO ℂ)),ht,bE]
     _ = invSelf (S:=dg) (Polynomial.X:aO ℂ):=by
       rw [bB,hm,bD]
 fin_cases i
 · change dh (dG (H cc df v0)) =
     dI (dh (H cc df v0))
   simp only [dG,dI,cY,dj,cj,cn,br,bs,bw,q0,Polynomial.aeval_X,bI,bE,ht];ring
 · change dh (dG (H cc df v1)) =
     dI (dh (H cc df v1))
   simp only [dG,dI,cY,dj,cj,co,br,bu,bs,bw,q0,Polynomial.aeval_X]
   rw [neg_mul,bI,bE,ht];ring
 · change dh (dG (H cc df v2)) =
     dI (dh (H cc df v2))
   simp only [dG,dI,cY,dj,cj,cp,q0,Polynomial.aeval_X]
lemma dK (x:df):di (dG x)=dI (di x):=by
 suffices h:di.comp dG=dI.comp di from aZ h x
 apply AlgHom.coe_ringHom_injective
 apply a9 (powers v2)
 refine MvPolynomial.ringHom_ext' (by ext c;exact ((di.comp dG).commutes c).trans ((dI.comp di).commutes c).symm) fun i=> ?_
 have ht:H (aO ℂ) dg Polynomial.X *
     invSelf (S:=dg) (Polynomial.X:aO ℂ)=1:=
   mul_invSelf (S:=dg) (Polynomial.X:aO ℂ)
 have q0:di (invSelf v2) =
     (invSelf (S:=dg) (Polynomial.X:aO ℂ))^2:=by
   have hm:di (H cc df v2)*di (invSelf v2)=1:=by
     rw [←br,mul_invSelf v2,bw]
   have hv:di (H cc df v2) =(H (aO ℂ) dg Polynomial.X)^2:=by simp [dk,ck,v2]
   rw [hv] at hm
   have ht2:(invSelf (S:=dg) (Polynomial.X:aO ℂ))^2 *
      (H (aO ℂ) dg Polynomial.X)^2=1:=by
     rw [←bL,bC,ht,bM]
   calc
    di (invSelf v2)
      = ((invSelf (S:=dg) (Polynomial.X:aO ℂ))^2 * (H (aO ℂ) dg Polynomial.X)^2) * _ :=by rw [ht2,bE]
     _ = (invSelf (S:=dg) (Polynomial.X:aO ℂ))^2:=by
       rw [bB,hm,bD]
 fin_cases i
 · change di (dG (H cc df v0)) =
     dI (di (H cc df v0))
   simp only [dG,dI,cY,dk,ck,cn,br,q0,Polynomial.aeval_X]
   rw [sq,←bB,ht,bE]
 · change di (dG (H cc df v1)) =
     dI (di (H cc df v1))
   simp only [dG,dI,cY,dk,ck,co,br,q0,Polynomial.aeval_X]
   rw [sq,←bB,ht,bE]
 · change di (dG (H cc df v2)) =
     dI (di (H cc df v2))
   simp only [dG,dI,cY,dk,ck,cp,bv,q0,Polynomial.aeval_X]
def dL:dm→ₐ[ℂ] dm where
 toFun x:=⟨dG x.1,by
  change dh _ = di _;rw [dJ,dK,show dh x.1=di x.1 from x.2]⟩
 map_one':=Subtype.ext (bw _)
 map_mul' x y:=Subtype.ext (br _ x.1 y.1)
 map_zero':=Subtype.ext (bx _)
 map_add' x y:=Subtype.ext (bs _ x.1 y.1)
 commutes' c:=Subtype.ext (dG.commutes c)
lemma dM (x:dm):dL (dL x)=x:=Subtype.ext (aZ dH x.1)
def dN:cc:=(v0+v2-1)*(1-v0*v2)
def dO:cc:=(v0+v2+1)*(1-v0*v2)
lemma dP:dN≠0:=fun h=>by
 have :aeval ![(0:ℂ),0,0] dN=0:=by rw [h,bx]
 simp [dN] at this
lemma dQ:dO≠0:=fun h=>by
 have :aeval ![(0:ℂ),0,0] dO=0:=by rw [h,bx]
 simp [dO] at this
abbrev A1:Type:=Away dN
abbrev A2:Type:=Away dO
lemma dR (d:cc):FiniteType ℂ (Away d):=by
 let G:aJ (Away d):={invSelf d}
 have :FiniteType cc (Away d):=
  ⟨G,le_antisymm bU fun x _=>by
   obtain⟨⟨p,_,n,rfl⟩,hx⟩:=surj (powers d) x
   have heq:x=H cc _ p*(invSelf d)^n:=by
    calc
     x=x*(H cc _ d*invSelf d)^n:=by
       rw [mul_invSelf d,bM,bD]
      _ = (x*H cc _ (d^n))*(invSelf d)^n:=by
       rw [bL,bv,bB]
      _ = _ :=by rw [hx]
   rw [heq]
   exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ p)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin
      (Finset.mem_coe.mpr (Finset.mem_singleton_self _))) n)⟩
 exact @Algebra.FiniteType.trans ℂ cc (Away d) _ _ _ _ _ _ _ inferInstance this
instance dS:FiniteType ℂ A1:=dR dN
instance dT:FiniteType ℂ A2:=dR dO
instance dU:IsDomain A1:=
 IsLocalization.isDomain_localization (M:=powers dN)
  (Submonoid.powers_le.mpr (bd dP))
instance dV:IsDomain A2:=
 IsLocalization.isDomain_localization (M:=powers dO)
  (Submonoid.powers_le.mpr (bd dQ))
def dW:cc:=v1*(v0+v2+v1)*(v1^2-v0*v2)
def dX:cc:=v1*(v0+v2-v1)*(v1^2-v0*v2)
def dY:Fin 4->Type
 | 0=>A0
 | 1=>A1
 | 2=>A2
 | 3=>A0
instance dZ (i:Fin 4):aU (dY i):=
 match i with
 | 0=>inferInstanceAs (aU A0)
 | 1=>inferInstanceAs (aU A1)
 | 2=>inferInstanceAs (aU A2)
 | 3=>inferInstanceAs (aU A0)
instance d4 (i:Fin 4):aV ℂ (dY i):=
 match i with
 | 0=>inferInstanceAs (aV ℂ A0)
 | 1=>inferInstanceAs (aV ℂ A1)
 | 2=>inferInstanceAs (aV ℂ A2)
 | 3=>inferInstanceAs (aV ℂ A0)
instance d5 (i:Fin 4):IsDomain (dY i):=
 match i with
 | 0=>inferInstanceAs (IsDomain A0)
 | 1=>inferInstanceAs (IsDomain A1)
 | 2=>inferInstanceAs (IsDomain A2)
 | 3=>inferInstanceAs (IsDomain A0)
instance d6 (i:Fin 4):FiniteType ℂ (dY i):=
 match i with
 | 0=>cW
 | 1=>dS
 | 2=>dT
 | 3=>cW
def d7:Fin 4->(cc→ₐ[ℂ] cd)
 | 0=>ce
 | 1=>aeval ![(ce v0)⁻¹,ce v1*(ce v0)⁻¹,ce v2*(ce v0)⁻¹]
 | 2=>aeval ![(ce v1)⁻¹,ce v0*(ce v1)⁻¹,ce v2*(ce v1)⁻¹]
 | 3=>aeval ![ce v0*(ce v2)⁻¹,ce v1*(ce v2)⁻¹,(ce v2)⁻¹]
lemma d8:d7 1 dN=ce c5*(ce v0)⁻¹ ^ 4:=by
 have hv0:ce v0≠0:=cf cg
 simp only [d7,dN,c5,br,bs,bt,bv,bw,cn,cp]
 field_simp
lemma d9:d7 2 dO=ce c6*(ce v1)⁻¹ ^ 4:=by
 have hv1:ce v1≠0:=cf ch
 simp only [d7,dO,c6,br,bs,bt,bv,bw,cn,cp]
 field_simp
def ec:∀ i:Fin 4,dY i→ₐ[ℂ] cd
 | 0=>ce.comp cl.val
 | 1=>cX dN (d7 1) (mk0 _ (by
  rw [d8]
  exact bn (cf dd)
   (bo 4 (bp (cf cg)))))
 | 2=>cX dO (d7 2) (mk0 _ (by
  rw [d9]
  exact bn (cf de)
   (bo 4 (bp (cf ch)))))
 | 3=>(d7 3).comp cl.val
lemma ed:Injective (d7 1):=by
 intro p q hpq
 by_contra q8
 let x:cc:=p-q
 have hx:x≠0:=sub_ne_zero.mpr q8
 have h0:d7 1 x=0:=by simp only [x,bt,hpq,bN]
 let q0:(Fin 3 →₀ ℕ)->(Fin 3 →₀ ℕ):=fun m=>Finsupp.equivFunOnFinite.symm ![x.totalDegree-(m 0+m 1+m 2),m 1,m 2]
 let q7:cc:=∑ m∈x.support,monomial (q0 m) (x.coeff m)
 have hv0:ce v0≠0:=cf cg
 have q9:∀ m,q0 m 0=x.totalDegree-(m 0+m 1+m 2):=fun _=>rfl
 have u0:∀ m,q0 m 1=m 1:=fun _=>rfl
 have u1:∀ m,q0 m 2=m 2:=fun _=>rfl
 have q1:ce q7=d7 1 x*(ce v0)^x.totalDegree:=by
   conv_rhs=>arg 1;arg 2;rw [as_sum x]
   simp only [q7,bz,aE]
   refine aC rfl fun m hm=> ?_
   have u5:m 0+m 1+m 2≤x.totalDegree:=by
     refine bT ?_ (le_totalDegree hm)
     rw [sum_fintype _ _ (fun _=>rfl),sum_univ_three]
   rw [monomial_eq,monomial_eq,br,br,
     prod_pow,prod_pow,prod_univ_three,prod_univ_three,
     q9,u0,u1]
   simp only [br,bv,d7,cn,co,cp,v0,v1,v2,aeval_C]
   have q4:(H ℂ cd) (x.coeff m)=ce (aM (x.coeff m)):=(algebraMap_apply ℂ cc cd (x.coeff m)).symm
   rw [q4]
   have q2:ce v0^x.totalDegree =
      ce v0^(m 0+m 1+m 2)*ce v0^(x.totalDegree-(m 0+m 1+m 2)):=by
     rw [←bJ,ay u5]
   have q5:(ce v0)⁻¹ ^ m 0*(ce v0)⁻¹ ^ m 1*(ce v0)⁻¹ ^ m 2 *
      ce v0^(m 0+m 1+m 2)=1:=by
     rw [inv_pow,inv_pow,inv_pow,←mul_inv,←mul_inv,←bJ,←bJ,bm (bo _ hv0)]
   dsimp only [v0] at q2 q5
   rw [bL,bL]
   calc
    ce (aM (x.coeff m)) *
        (ce (MvPolynomial.X 0)^(x.totalDegree-(m 0+m 1+m 2)) * ce (MvPolynomial.X 1)^m 1*ce (MvPolynomial.X 2)^m 2)
      = ce (aM (x.coeff m))*ce (MvPolynomial.X 1)^m 1 *
        ce (MvPolynomial.X 2)^m 2 *
        ((ce (MvPolynomial.X 0))⁻¹ ^ m 0*(ce (MvPolynomial.X 0))⁻¹ ^ m 1 *
         (ce (MvPolynomial.X 0))⁻¹ ^ m 2 *
         (ce (MvPolynomial.X 0)^(m 0+m 1+m 2) * ce (MvPolynomial.X 0)^(x.totalDegree-(m 0+m 1+m 2)))):=by
       rw [←bB _ _ (ce (MvPolynomial.X 0)^(x.totalDegree - _)),q5,bE];ring
     _ = ce (aM (x.coeff m))*ce (MvPolynomial.X 1)^m 1 *
        ce (MvPolynomial.X 2)^m 2 *
        ((ce (MvPolynomial.X 0))⁻¹ ^ m 0*(ce (MvPolynomial.X 0))⁻¹ ^ m 1 * (ce (MvPolynomial.X 0))⁻¹ ^ m 2*ce (MvPolynomial.X 0)^x.totalDegree):=by
       rw [←q2]
     _ = ce (aM (x.coeff m)) *
        ((ce (MvPolynomial.X 0))⁻¹ ^ m 0 *
         ((ce (MvPolynomial.X 1))^m 1*(ce (MvPolynomial.X 0))⁻¹ ^ m 1) *
         ((ce (MvPolynomial.X 2))^m 2*(ce (MvPolynomial.X 0))⁻¹ ^ m 2)) *
        ce (MvPolynomial.X 0)^x.totalDegree:=by ring
 rw [h0,bG] at q1
 have q6:q7=0:=(aQ cc cd) (q1.trans (bx ce).symm)
 obtain⟨m0,q3⟩:=MvPolynomial.support_nonempty.mpr hx
 have hc:=congrArg (MvPolynomial.coeff (q0 m0)) q6
 simp only [q7,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,MvPolynomial.coeff_zero] at hc
 rw [Finset.sum_eq_single m0] at hc
 · rw [if_pos rfl] at hc;exact (MvPolynomial.mem_support_iff.mp q3) hc
 · intro m hm q8;refine if_neg fun heq=>q8 ?_
   have u2:m0 0+m0 1+m0 2≤x.totalDegree:=by
     refine bT ?_ (le_totalDegree q3)
     rw [sum_fintype _ _ (fun _=>rfl),sum_univ_three]
   have u5:m 0+m 1+m 2≤x.totalDegree:=by
     refine bT ?_ (le_totalDegree hm)
     rw [sum_fintype _ _ (fun _=>rfl),sum_univ_three]
   have h0e:x.totalDegree-(m0 0+m0 1+m0 2)=x.totalDegree-(m 0+m 1+m 2):=(Finsupp.ext_iff.mp heq (0:Fin 3)).symm
   have h1e:m0 1=m 1:=(Finsupp.ext_iff.mp heq (1:Fin 3)).symm
   have h2e:m0 2=m 2:=(Finsupp.ext_iff.mp heq (2:Fin 3)).symm
   have u3:m0 0=m 0:=by omega
   refine Finsupp.ext fun j=> ?_
   fin_cases j
   · exact u3.symm
   · exact h1e.symm
   · exact h2e.symm
 · intro u4;exact absurd q3 u4
lemma ee (i:Fin 4):Injective (d7 i):=by
 let q0:Equiv.Perm (Fin 3)->(cd ≃+* cd):=fun σ=>
   IsLocalization.ringEquivOfRingEquiv cd cd
    (MvPolynomial.renameEquiv ℂ σ).toRingEquiv
    (Submonoid.ext fun z=>by
      simp only [Submonoid.mem_map]
      exact⟨fun ⟨w,hw,hwz⟩=>mem_nonZeroDivisors_iff_ne_zero.mpr fun h0=>
         be hw ((MvPolynomial.renameEquiv ℂ σ).injective
          (by rw [bx,←h0];exact hwz)),
        fun hz=>⟨(MvPolynomial.renameEquiv ℂ σ).symm z,
         mem_nonZeroDivisors_iff_ne_zero.mpr fun h0=>
          be hz
           (by rw [← (MvPolynomial.renameEquiv ℂ σ).apply_symm_apply z,h0,bx]),
         (MvPolynomial.renameEquiv ℂ σ).apply_symm_apply z⟩⟩)
 have q1:∀(σ : Equiv.Perm (Fin 3)) (r:cc),
    q0 σ (H cc cd r) =H cc cd (rename σ r):=fun σ r=>
   IsLocalization.ringEquivOfRingEquiv_eq _ r
 have q3:∀(σ : Equiv.Perm (Fin 3)) (r:cc),q0 σ (ce r)=ce (rename σ r):=q1
 fin_cases i
 · exact aQ cc cd
 · exact ed
 · let σ : Equiv.Perm (Fin 3):=swap 0 1
   have q2:(d7 2).toRingHom =
      (q0 σ).toRingHom.comp (d7 1).toRingHom:=by
    refine MvPolynomial.ringHom_ext' ?_ fun j=> ?_
    · ext c
      change d7 2 (aM c)=q0 σ (d7 1 (aM c))
      rw [show aM c=H ℂ cc c from rfl,
        (d7 1).commutes c,(d7 2).commutes c,
        algebraMap_apply ℂ cc cd c,q1]
      simp [MvPolynomial.algebraMap_eq]
    · fin_cases j
      · refine (aA _ 0).trans (Eq.trans ?_
         (congrArg (q0 σ) (aA _ 0)).symm)
        dsimp [v0,v1];rw [bA,q1,az];rfl
      · refine (aA _ 1).trans (Eq.trans ?_
         (congrArg (q0 σ) (aA _ 1)).symm)
        dsimp [v0,v1];rw [br,bA,q1,q1,az,az];rfl
      · refine (aA _ 2).trans (Eq.trans ?_
         (congrArg (q0 σ) (aA _ 2)).symm)
        dsimp [v0,v1,v2];rw [br,bA,q1,q1,az,az];rfl
   intro p q q4
   exact ed ((q0 σ).injective
    (by have h1:=a6 q2 p;have h2:=a6 q2 q;exact (h1.symm.trans q4).trans h2))
 · let σ : Equiv.Perm (Fin 3):=swap 0 2
   let sw:cc ≃ₐ[ℂ] cc:=MvPolynomial.renameEquiv ℂ σ
   have q2:(d7 3).toRingHom =
      (q0 σ).toRingHom.comp ((d7 1).toRingHom.comp sw.toRingEquiv.toRingHom):=by
    refine MvPolynomial.ringHom_ext' ?_ fun j=> ?_
    · ext c
      change d7 3 (aM c)=q0 σ (d7 1 (sw (aM c)))
      rw [show aM c=H ℂ cc c from rfl,
        sw.commutes c,(d7 1).commutes c,(d7 3).commutes c,
        algebraMap_apply ℂ cc cd c,q1]
      simp [MvPolynomial.algebraMap_eq]
    · fin_cases j
      · have hs:sw (MvPolynomial.X 0)=MvPolynomial.X 2:=az _ 0
        refine (aA _ 0).trans (Eq.trans ?_
         (congrArg (q0 σ) ((congrArg (d7 1) hs).trans (aA _ 2))).symm)
        dsimp [v0,v2];rw [br,bA,q1,q1,az,az];rfl
      · have hs:sw (MvPolynomial.X 1)=MvPolynomial.X 1:=az _ 1
        refine (aA _ 1).trans (Eq.trans ?_
         (congrArg (q0 σ) ((congrArg (d7 1) hs).trans (aA _ 1))).symm)
        dsimp [v0,v1,v2];rw [br,bA,q1,q1,az,az];rfl
      · have hs:sw (MvPolynomial.X 2)=MvPolynomial.X 0:=az _ 2
        refine (aA _ 2).trans (Eq.trans ?_
         (congrArg (q0 σ) ((congrArg (d7 1) hs).trans (aA _ 0))).symm)
        dsimp [v0,v2];rw [bA,q1,az];rfl
   intro p q q4
   exact sw.injective (ed ((q0 σ).injective
    (by have h1:=a6 q2 p;have h2:=a6 q2 q;exact (h1.symm.trans q4).trans h2)))
lemma ef (i:Fin 4):Injective (ec i):=by
 have q0:∀{a:cc} (g:cc→ₐ[ℂ] cd) (hg:IsUnit (g a)),
     Injective g->Injective (cX a g hg):=by
   intro a g hg q1 x y hxy
   obtain⟨⟨px,sx⟩,q4⟩:=surj (powers a) x
   obtain⟨⟨py,sy⟩,q5⟩:=surj (powers a) y
   have hgx:cX a g hg x*g sx.1=g px:=by
     rw [←cY a g hg sx.1,←br,q4,cY a g hg px]
   have hgy:cX a g hg y*g sy.1=g py:=by
     rw [←cY a g hg sy.1,←br,q5,cY a g hg py]
   have heq:px*sy.1=py*sx.1:=q1 (by
     rw [br,br,←hgx,←hgy,hxy];ring)
   have q2:IsUnit (H cc (Away a) sx.1):=map_units _ sx
   have q3:IsUnit (H cc (Away a) sy.1):=map_units _ sy
   apply q2.mul_right_inj.mp;apply q3.mul_right_inj.mp
   calc
    H cc (Away a) sy.1*(H cc _ sx.1*x)
      = (x*H cc _ sx.1)*H cc _ sy.1:=by ring
     _ = H cc _ (px*sy.1):=by rw [q4,br]
     _ = H cc _ (py*sx.1):=by rw [heq]
     _ = (y*H cc _ sy.1)*H cc _ sx.1:=by rw [q5,br]
     _ = H cc _ sy.1*(H cc _ sx.1*y):=by ring
 fin_cases i
 · exact (ee 0).comp Subtype.val_injective
 · exact q0 (d7 1) _ (ee 1)
 · exact q0 (d7 2) _ (ee 2)
 · exact (ee 3).comp Subtype.val_injective
lemma eg (a b:cc) :
  IsUnit (H cc (Away (a*b)) a):=
 bh (by
  rw [←br];exact O (a*b))
lemma ej (a b:cc) :
  IsUnit (H cc (Away (a*b)) b):=
 bi (by
  rw [←br];exact O (a*b))
def ek (a b:cc) :
   Away (H cc (Away a) b) ≃ₐ[ℂ]
    Away (a*b):=by
 let b':=H cc (Away a) b
 let q0:Away a→ₐ[ℂ] Away (a*b):=
   cX a (aF ℂ cc (Away (a*b)))
    (eg a b)
 let q2:Away b'→ₐ[ℂ] Away (a*b):=
   cX b' q0 (by
    rw [show q0 b'=H cc (Away (a*b)) b from
     cY a _ _ b]
    exact ej a b)
 let q1:Away (a*b)→ₐ[ℂ] Away b':=
   cX (a*b)
    ((aF ℂ (Away a) (Away b')).comp
     (aF ℂ cc (Away a)))
    (by
     change IsUnit (H (Away a) (Away b')
      (H cc (Away a) (a*b)))
     rw [br,br]
     exact ((O a).map _).mul
      (O b'))
 refine ofAlgHom q2 q1 ?_ ?_
 · apply AlgHom.coe_ringHom_injective
   apply a9 (powers (a*b))
   refine a7 fun p=> ?_
   change q2 (q1 (H cc _ p))=H cc _ p
   let ap:Away a:=H cc (Away a) p
   have h1:q1 (H cc (Away (a*b)) p) =
     H (Away a) (Away b') ap:=
    cY (a*b) _ _ p
   have h2:q2 (H (Away a) (Away b') ap)=q0 ap:=cY b' _ _ ap
   have h3:q0 ap=H cc (Away (a*b)) p:=cY a _ _ p
   exact (congrArg q2 h1).trans (h2.trans h3)
 · apply AlgHom.coe_ringHom_injective
   apply a9 (powers b')
   apply a9 (powers a)
   refine a7 fun p=> ?_
   let ap:Away a:=H cc (Away a) p
   change q1 (q2 (H (Away a) (Away b') ap)) =H (Away a) (Away b') ap
   have h1:q2 (H (Away a) (Away b') ap)=q0 ap:=cY b' _ _ ap
   have h2:q0 ap=H cc (Away (a*b)) p:=cY a _ _ p
   have h3:q1 (H cc (Away (a*b)) p) =
     H (Away a) (Away b') ap:=
    cY (a*b) _ _ p
   exact (congrArg q1 (h1.trans h2)).trans h3
def el (d e:cc)
  (q0:IsUnit (H cc (Away e) v0))
  (hd:let u:=q0.unit⁻¹.val
   let f:cc→ₐ[ℂ] Away e:=aeval
    ![u,H cc _ v1*u,H cc _ v2*u]
   IsUnit (f d)) :
  Away d→ₐ[ℂ] Away e:=
 let u:=q0.unit⁻¹.val
 cX d
  (aeval ![u,H cc _ v1*u,H cc _ v2*u]) hd
lemma em {d e:cc}
   (q0:IsUnit (H cc (Away e) v0))
   (q1:IsUnit (H cc (Away d) v0))
   (hd : _) (he : _) :
   (el e d q1 he).comp (el d e q0 hd)=AlgHom.id ℂ (Away d):=by
 let g1:=el d e q0 hd
 let g2:=el e d q1 he
 have hue:H cc (Away e) v0*q0.unit⁻¹.val=1:=q0.mul_val_inv
 have q3:H cc (Away d) v0*q1.unit⁻¹.val=1:=q1.mul_val_inv
 have q2:g2 (q0.unit⁻¹.val)=H cc (Away d) v0:=by
   have hm:g2 (H cc _ v0)*g2 (q0.unit⁻¹.val)=1:=by
     rw [←br,hue,bw]
   have hv:g2 (H cc _ v0)=q1.unit⁻¹.val:=by
     simp [g2,el,cY]
   rw [hv] at hm
   calc
    g2 (q0.unit⁻¹.val)
      = (H cc _ v0*q1.unit⁻¹.val)*g2 (q0.unit⁻¹.val):=by
       rw [q3,bE]
     _ = H cc _ v0:=by rw [bB,hm,bD]
 apply AlgHom.coe_ringHom_injective
 apply a9 (powers d)
 refine MvPolynomial.ringHom_ext' (by ext c;exact (g2.comp g1).commutes c) fun i=> ?_
 fin_cases i
 · change g2 (g1 (H cc _ v0))=H cc _ v0
   have :g1 (H cc _ v0)=q0.unit⁻¹.val:=by
     simp [g1,el,cY]
   rw [this,q2]
 · change g2 (g1 (H cc _ v1))=H cc _ v1
   have h1:g1 (H cc _ v1)=H cc _ v1*q0.unit⁻¹.val:=by
     simp [g1,el,cY]
   have h2:g2 (H cc _ v1)=H cc _ v1*q1.unit⁻¹.val:=by
     simp [g2,el,cY]
   rw [h1,br,h2,q2,bB,bC (q1.unit⁻¹.val),q3,bD]
 · change g2 (g1 (H cc _ v2))=H cc _ v2
   have h1:g1 (H cc _ v2)=H cc _ v2*q0.unit⁻¹.val:=by
     simp [g1,el,cY]
   have h2:g2 (H cc _ v2)=H cc _ v2*q1.unit⁻¹.val:=by
     simp [g2,el,cY]
   rw [h1,br,h2,q2,bB,bC (q1.unit⁻¹.val),q3,bD]
def en:Away c5 ≃ₐ[ℂ] Away (v0*dN):=by
 have q0:=eg v0 dN
 have q1:IsUnit (H cc (Away c5) v0):=
  bh (bh (by
   rw [←br,←br];exact O c5))
 have hd:IsUnit ((aeval ![q0.unit⁻¹.val,
   H cc _ v1*q0.unit⁻¹.val,
   H cc _ v2*q0.unit⁻¹.val]:cc→ₐ[ℂ] _) c5):=by
  set u:=q0.unit⁻¹.val
  have hu:H cc _ v0*u=1:=q0.mul_val_inv
  have q3:(aeval ![u,H cc _ v1*u,
    H cc _ v2*u]:cc→ₐ[ℂ] _) c5 =
    H cc _ dN*u^4:=by
   have q2:∀{R:Type} [aU R] (a0 a2 w:R),a0*w=1 →
      w*(1+a2*w-w)*(w^2-a2*w)=(a0+a2-1)*(1-a0*a2)*w^4:=
    fun a0 a2 w hw=>by
      calc
       w*(1+a2*w-w)*(w^2-a2*w)
         = w*((a0*w+a2*w-w)*(w^2-(a0*w)*(a2*w))):=by rw [hw];ring
        _ = (a0+a2-1)*(1-a0*a2)*w^4:=by ring
   let φe:cc→ₐ[ℂ] Away (v0*dN):=aeval ![u,H cc _ v1*u,H cc _ v2*u]
   change φe (v0*(1+v2-v0)*(v0^2-v2)) =H cc _ ((v0+v2-1)*(1-v0*v2))*u^4
   simp only [φe,br,bs,bt,bv,bw,cn,cp]
   exact q2 (H cc _ v0) (H cc _ v2) u hu
  rw [q3]
  exact (ej v0 dN).mul ((Units.isUnit q0.unit⁻¹).pow 4)
 have he:IsUnit ((aeval ![q1.unit⁻¹.val,
   H cc _ v1*q1.unit⁻¹.val,
   H cc _ v2*q1.unit⁻¹.val]:cc→ₐ[ℂ] _) (v0*dN)):=by
  set u:=q1.unit⁻¹.val
  have hu:H cc _ v0*u=1:=q1.mul_val_inv
  have q3:(aeval ![u,H cc _ v1*u,
    H cc _ v2*u]:cc→ₐ[ℂ] _) (v0*dN) =
    H cc _ c5*u^5:=by
   have q2:∀{R:Type} [aU R] (a0 a2 w:R),a0*w=1 →
      w*((w+a2*w-1)*(1-w*(a2*w))) =a0*(1+a2-a0)*(a0^2-a2)*w^5:=fun a0 a2 w hw=>by
    calc
     w*((w+a2*w-1)*(1-w*(a2*w)))
        = (a0*w)*w*((w+a2*w-a0*w)*((a0*w)^2-w*(a2*w))):=by
         rw [hw];ring
      _ = a0*(1+a2-a0)*(a0^2-a2)*w^5:=by ring
   let φd:cc→ₐ[ℂ] Away c5:=aeval ![u,H cc _ v1*u,H cc _ v2*u]
   change φd (v0*((v0+v2-1)*(1-v0*v2))) =H cc _ (v0*(1+v2-v0)*(v0^2-v2))*u^5
   simp only [φd,br,bs,bt,bv,bw,cn,cp]
   exact q2 (H cc _ v0) (H cc _ v2) u hu
  rw [q3]
  exact (O c5).mul ((Units.isUnit q1.unit⁻¹).pow 5)
 exact ofAlgHom (el _ _ q0 hd) (el _ _ q1 he)
  (em q1 q0 he hd) (em q0 q1 hd he)
def eo (σ : Equiv.Perm (Fin 3)) (d:cc) :
  Away d ≃ₐ[ℂ] Away (rename σ d):=
 let e:cc ≃ₐ[ℂ] cc:=MvPolynomial.renameEquiv ℂ σ
 let q1:Away d→ₐ[ℂ] Away (rename σ d):=
  cX d ((aF ℂ cc _).comp e.toAlgHom)
   (O (rename σ d))
 let q0:Away (rename σ d)→ₐ[ℂ] Away d:=
  cX (rename σ d)
   ((aF ℂ cc _).comp e.symm.toAlgHom) (by
    change IsUnit (H cc (Away d) (e.symm (e d)))
    rw [e.symm_apply_apply];exact O d)
 ofAlgHom q1 q0
  (by
   apply AlgHom.coe_ringHom_injective
   apply a9 (powers (rename σ d))
   refine a7 fun p=> ?_
   change q1 (q0 (H cc _ p))=H cc _ p
   rw [show q0 (H cc _ p)=H cc _ (e.symm p) from
    cY _ _ _ p,
    show q1 (H cc _ (e.symm p))=H cc _ (e (e.symm p)) from
     cY _ _ _ _,e.apply_symm_apply])
  (by
   apply AlgHom.coe_ringHom_injective
   apply a9 (powers d)
   refine a7 fun p=> ?_
   change q0 (q1 (H cc _ p))=H cc _ p
   rw [show q1 (H cc _ p)=H cc _ (e p) from
    cY _ _ _ p,
    show q0 (H cc _ (e p))=H cc _ (e.symm (e p)) from
     cY _ _ _ _,e.symm_apply_apply])
def ep {d1 d2:cc} (h:d1=d2) :
  Away d1 ≃ₐ[ℂ] Away d2:=by
 subst h;exact AlgEquiv.refl
def er:Away c6 ≃ₐ[ℂ] Away (v0*dO):=by
 have q5:=eg v0 dO
 have q6:IsUnit (H cc (Away c6) v1):=
   bh (bh (by
     rw [←br,←br];exact O c6))
 let ue:=q5.unit⁻¹.val
 let ud:=q6.unit⁻¹.val
 have q8:H cc _ v0*ue=1:=q5.mul_val_inv
 have q9:H cc _ v1*ud=1:=q6.mul_val_inv
 let q1:Away c6→ₐ[ℂ] Away (v0*dO):=
   cX c6
     (aeval ![H cc _ v1*ue,ue,H cc _ v2*ue]) (by
      have q7:(aeval ![H cc _ v1*ue,ue,
        H cc _ v2*ue]:cc→ₐ[ℂ] _) c6 =
        H cc _ dO*ue^4:=by
       have q4:∀{R:Type} [aU R] (a0 a2 w:R),a0*w=1 →
          w*(1+a2*w+w)*(w^2-a2*w)=(a0+a2+1)*(1-a0*a2)*w^4:=
        fun a0 a2 w hw=>by
          calc
           w*(1+a2*w+w)*(w^2-a2*w)
             = w*((a0*w+a2*w+w)*(w^2-(a0*w)*(a2*w))):=by rw [hw];ring
            _ = (a0+a2+1)*(1-a0*a2)*w^4:=by ring
       let φe:cc→ₐ[ℂ] Away (v0*dO):=aeval ![H cc _ v1*ue,ue,H cc _ v2*ue]
       change φe (v1*(1+v2+v1)*(v1^2-v2)) =H cc _ ((v0+v2+1)*(1-v0*v2))*ue^4
       simp only [φe,br,bs,bt,bv,bw,co,cp]
       exact q4 (H cc _ v0) (H cc _ v2) ue q8
      rw [q7]
      exact (ej v0 dO).mul ((Units.isUnit q5.unit⁻¹).pow 4))
 let q0:Away (v0*dO)→ₐ[ℂ] Away c6:=
   cX (v0*dO)
     (aeval ![ud,H cc _ v0*ud,H cc _ v2*ud]) (by
      have q7:(aeval ![ud,H cc _ v0*ud,
        H cc _ v2*ud]:cc→ₐ[ℂ] _) (v0*dO) =
        H cc _ c6*ud^5:=by
       have q4:∀{R:Type} [aU R] (a1 a2 w:R),a1*w=1 →
          w*((w+a2*w+1)*(1-w*(a2*w))) =a1*(1+a2+a1)*(a1^2-a2)*w^5:=fun a1 a2 w hw=>by
        calc
         w*((w+a2*w+1)*(1-w*(a2*w)))
            = (a1*w)*w*((w+a2*w+a1*w)*((a1*w)^2-w*(a2*w))):=by
             rw [hw];ring
          _ = a1*(1+a2+a1)*(a1^2-a2)*w^5:=by ring
       let φd:cc→ₐ[ℂ] Away c6:=aeval ![ud,H cc _ v0*ud,H cc _ v2*ud]
       change φd (v0*((v0+v2+1)*(1-v0*v2))) =H cc _ (v1*(1+v2+v1)*(v1^2-v2))*ud^5
       simp only [φd,br,bs,bt,bv,bw,cn,cp]
       exact q4 (H cc _ v1) (H cc _ v2) ud q9
      rw [q7]
      exact (O c6).mul
       ((Units.isUnit q6.unit⁻¹).pow 5))
 have q2:q0 ue=H cc _ v1:=by
   have hm:q0 (H cc _ v0)*q0 ue=1:=by rw [←br,q8,bw]
   have hv:q0 (H cc _ v0)=ud:=by
     simp [q0,cY]
   rw [hv] at hm
   calc
    q0 ue=(H cc _ v1*ud)*q0 ue:=by rw [q9,bE]
     _ = H cc _ v1:=by rw [bB,hm,bD]
 have q3:q1 ud=H cc _ v0:=by
   have hm:q1 (H cc _ v1)*q1 ud=1:=by rw [←br,q9,bw]
   have hv:q1 (H cc _ v1)=ue:=by
     simp [q1,cY]
   rw [hv] at hm
   calc
    q1 ud=(H cc _ v0*ue)*q1 ud:=by rw [q8,bE]
     _ = H cc _ v0:=by rw [bB,hm,bD]
 refine ofAlgHom q1 q0 ?_ ?_
 · apply AlgHom.coe_ringHom_injective
   apply a9 (powers (v0*dO))
   refine MvPolynomial.ringHom_ext' (by ext c;exact (q1.comp q0).commutes c) fun i=> ?_
   fin_cases i
   · change q1 (q0 (H cc _ v0))=H cc _ v0
     rw [show q0 (H cc _ v0)=ud from (cY _ _ _ v0).trans (cn _ _ _),q3]
   · change q1 (q0 (H cc _ v1))=H cc _ v1
     rw [show q0 (H cc _ v1)=H cc _ v0*ud from
      (cY _ _ _ v1).trans (co _ _ _),br,q3,
      show q1 (H cc _ v0)=H cc _ v1*ue from
       (cY _ _ _ v0).trans (cn _ _ _),
      bB,bC ue,q8,bD]
   · change q1 (q0 (H cc _ v2))=H cc _ v2
     rw [show q0 (H cc _ v2)=H cc _ v2*ud from
      (cY _ _ _ v2).trans (cp _ _ _),br,q3,
      show q1 (H cc _ v2)=H cc _ v2*ue from
       (cY _ _ _ v2).trans (cp _ _ _),
      bB,bC ue,q8,bD]
 · apply AlgHom.coe_ringHom_injective
   apply a9 (powers c6)
   refine MvPolynomial.ringHom_ext' (by ext c;exact (q0.comp q1).commutes c) fun i=> ?_
   fin_cases i
   · change q0 (q1 (H cc _ v0))=H cc _ v0
     rw [show q1 (H cc _ v0)=H cc _ v1*ue from
      (cY _ _ _ v0).trans (cn _ _ _),br,q2,
      show q0 (H cc _ v1)=H cc _ v0*ud from
       (cY _ _ _ v1).trans (co _ _ _),
      bB,bC ud,q9,bD]
   · change q0 (q1 (H cc _ v1))=H cc _ v1
     rw [show q1 (H cc _ v1)=ue from (cY _ _ _ v1).trans (co _ _ _),q2]
   · change q0 (q1 (H cc _ v2))=H cc _ v2
     rw [show q1 (H cc _ v2)=H cc _ v2*ue from
      (cY _ _ _ v2).trans (cp _ _ _),br,q2,
      show q0 (H cc _ v2)=H cc _ v2*ud from
       (cY _ _ _ v2).trans (cp _ _ _),
      bB,bC ud,q9,bD]
lemma es:rename (swap (0:Fin 3) 2) dN=dN:=by
 simp only [dN,br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring
lemma et:rename (swap (0:Fin 3) 2) dO=dO:=by
 simp only [dO,br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring
def eu:Away c5 ≃ₐ[ℂ] Away (v2*dN):=
 en.trans <| (eo (swap 0 2) (v0*dN)).trans <|
  ep (by simp only [br,es,v0,v2,az,swap_apply_left])
def ev:Away c6 ≃ₐ[ℂ] Away (v2*dO):=
 er.trans <| (eo (swap 0 2) (v0*dO)).trans <|
  ep (by simp only [br,et,v0,v2,az,swap_apply_left])
lemma ew {R:Type} [aU R] (a0 a1 a2 w s:R) (hw:a1*w=1) :
   ((a0*w+a2*w-s)*(1-a0*w*(a2*w))) *
     (w*(a0*w+a2*w+s*w)*(w^2-a0*w*(a2*w))) =
     ((a0+a2+s)*(1-a0*a2)) * (a1*(a0+a2-s*a1)*(a1^2-a0*a2))*w^8:=by
 have h1:(a0*w+a2*w-s)*(1-a0*w*(a2*w)) =
     (a0+a2-s*a1)*(a1^2-a0*a2)*w^3:=by
   calc
    (a0*w+a2*w-s)*(1-a0*w*(a2*w))
      = (a0*w+a2*w-s*(a1*w))*((a1*w)^2-a0*w*(a2*w)):=by rw [hw];ring
     _ = _ :=by ring
 have h2:w*(a0*w+a2*w+s*w)*(w^2-a0*w*(a2*w)) =(a0+a2+s)*(1-a0*a2)*w^4:=by ring
 rw [h1,h2]
 calc
  (a0+a2-s*a1)*(a1^2-a0*a2)*w^3*((a0+a2+s)*(1-a0*a2)*w^4)
     = ((a0+a2+s)*(1-a0*a2)) * ((a1*w)*(a0+a2-s*a1)*(a1^2-a0*a2))*w^7:=by rw [hw];ring
   _ = _ :=by ring
def ex (d e:cc) (q0:IsUnit (H cc (Away e) v1))
  (hd:IsUnit ((aeval
   ![H cc _ v0*q0.unit⁻¹.val,q0.unit⁻¹.val,H cc _ v2*q0.unit⁻¹.val]:cc→ₐ[ℂ] _) d)) :
  Away d→ₐ[ℂ] Away e:=
 cX d (aeval
  ![H cc _ v0*q0.unit⁻¹.val,q0.unit⁻¹.val,H cc _ v2*q0.unit⁻¹.val]) hd
lemma ey {d e:cc}
   (q0:IsUnit (H cc (Away e) v1))
   (q1:IsUnit (H cc (Away d) v1)) (hd : _) (he : _) :
   (ex e d q1 he).comp (ex d e q0 hd)=AlgHom.id ℂ (Away d):=by
 let g1:=ex d e q0 hd;let g2:=ex e d q1 he
 have hue:H cc _ v1*q0.unit⁻¹.val=1:=q0.mul_val_inv
 have q3:H cc _ v1*q1.unit⁻¹.val=1:=q1.mul_val_inv
 have q2:g2 (q0.unit⁻¹.val)=H cc (Away d) v1:=by
   have hm:g2 (H cc _ v1)*g2 (q0.unit⁻¹.val)=1:=by
     rw [←br,hue,bw]
   rw [show g2 (H cc _ v1)=q1.unit⁻¹.val by simp [g2,ex,cY]] at hm
   calc
    g2 (q0.unit⁻¹.val)
      = (H cc _ v1*q1.unit⁻¹.val)*g2 (q0.unit⁻¹.val):=by rw [q3,bE]
     _ = H cc _ v1:=by rw [bB,hm,bD]
 apply AlgHom.coe_ringHom_injective;apply a9 (powers d)
 refine MvPolynomial.ringHom_ext' (by ext c;exact (g2.comp g1).commutes c) fun i=> ?_
 fin_cases i
 · change g2 (g1 (H cc _ v0))=H cc _ v0
   have h1:g1 (H cc _ v0)=H cc _ v0*q0.unit⁻¹.val:=by
     simp [g1,ex,cY]
   have h2:g2 (H cc _ v0)=H cc _ v0*q1.unit⁻¹.val:=by
     simp [g2,ex,cY]
   rw [h1,br,h2,q2,bB,bC q1.unit⁻¹.val,q3,bD]
 · change g2 (g1 (H cc _ v1))=H cc _ v1
   simp only [g1,ex,cY,co];exact q2
 · change g2 (g1 (H cc _ v2))=H cc _ v2
   have h1:g1 (H cc _ v2)=H cc _ v2*q0.unit⁻¹.val:=by
     simp [g1,ex,cY]
   have h2:g2 (H cc _ v2)=H cc _ v2*q1.unit⁻¹.val:=by
     simp [g2,ex,cY]
   rw [h1,br,h2,q2,bB,bC q1.unit⁻¹.val,q3,bD]
def ez :
  Away (dN*dW) ≃ₐ[ℂ] Away (dO*dX):=by
 have q0:IsUnit (H cc (Away (dO*dX)) v1):=by
  have hu:=ej dO dX
  rw [dX,br,br] at hu
  exact bh (bh hu)
 have q1:IsUnit (H cc (Away (dN*dW)) v1):=by
  have hu:=ej dN dW
  rw [dW,br,br] at hu
  exact bh (bh hu)
 have hd:IsUnit ((aeval
   ![H cc _ v0*q0.unit⁻¹.val,q0.unit⁻¹.val,H cc _ v2*q0.unit⁻¹.val]:cc→ₐ[ℂ] _) (dN*dW)):=by
  have q2:(aeval ![H cc _ v0*q0.unit⁻¹.val,q0.unit⁻¹.val,
    H cc _ v2*q0.unit⁻¹.val]:cc→ₐ[ℂ] _) (dN*dW) =
    H cc _ (dO*dX)*q0.unit⁻¹.val^8:=by
   have hp:=ew (H cc _ v0) (H cc _ v1)
    (H cc _ v2) q0.unit⁻¹.val 1 q0.mul_val_inv
   let φe:cc→ₐ[ℂ] Away (dO*dX):=aeval
    ![H cc _ v0*q0.unit⁻¹.val,q0.unit⁻¹.val,H cc _ v2*q0.unit⁻¹.val]
   change φe (((v0+v2-1)*(1-v0*v2))*(v1*(v0+v2+v1)*(v1^2-v0*v2))) =
    H cc _
     (((v0+v2+1)*(1-v0*v2))*(v1*(v0+v2-v1)*(v1^2-v0*v2))) *
     q0.unit⁻¹.val^8
   simp only [φe,br,bs,bt,bv,bw,cn,co,cp]
   linear_combination hp
  rw [q2]
  exact (O _).mul ((Units.isUnit q0.unit⁻¹).pow 8)
 have he:IsUnit ((aeval
   ![H cc _ v0*q1.unit⁻¹.val,q1.unit⁻¹.val,H cc _ v2*q1.unit⁻¹.val]:cc→ₐ[ℂ] _) (dO*dX)):=by
  have q2:(aeval ![H cc _ v0*q1.unit⁻¹.val,q1.unit⁻¹.val,
    H cc _ v2*q1.unit⁻¹.val]:cc→ₐ[ℂ] _) (dO*dX) =
    H cc _ (dN*dW)*q1.unit⁻¹.val^8:=by
   have hp:=ew (H cc _ v0) (H cc _ v1)
    (H cc _ v2) q1.unit⁻¹.val (-1) q1.mul_val_inv
   let φd:cc→ₐ[ℂ] Away (dN*dW):=aeval
    ![H cc _ v0*q1.unit⁻¹.val,q1.unit⁻¹.val,H cc _ v2*q1.unit⁻¹.val]
   change φd (((v0+v2+1)*(1-v0*v2))*(v1*(v0+v2-v1)*(v1^2-v0*v2))) =
    H cc _
     (((v0+v2-1)*(1-v0*v2))*(v1*(v0+v2+v1)*(v1^2-v0*v2))) *
     q1.unit⁻¹.val^8
   simp only [φd,br,bs,bt,bv,bw,cn,co,cp]
   linear_combination hp
  rw [q2]
  exact (O _).mul ((Units.isUnit q1.unit⁻¹).pow 8)
 exact ofAlgHom (ex _ _ q0 hd) (ex _ _ q1 he)
  (ey q1 q0 he hd) (ey q0 q1 hd he)
def eA:Fin 4->Fin 4->Type
 | 0,0=>A0
 | 0,1=>Away db
 | 0,2=>Away dc
 | 0,3=>dm
 | 1,0=>Away (H cc A1 v0)
 | 1,1=>A1
 | 1,2=>Away (H cc A1 dW)
 | 1,3=>Away (H cc A1 v2)
 | 2,0=>Away (H cc A2 v0)
 | 2,1=>Away (H cc A2 dX)
 | 2,2=>A2
 | 2,3=>Away (H cc A2 v2)
 | 3,0=>dm
 | 3,1=>Away db
 | 3,2=>Away dc
 | 3,3=>A0
instance eC:∀(i j:Fin 4),aU (eA i j)
 | 0,0=>inferInstanceAs (aU A0)
 | 0,1=>inferInstanceAs (aU (Away db))
 | 0,2=>inferInstanceAs (aU (Away dc))
 | 0,3=>inferInstanceAs (aU dm)
 | 1,0=>inferInstanceAs (aU (Away (H cc A1 v0)))
 | 1,1=>inferInstanceAs (aU A1)
 | 1,2=>inferInstanceAs (aU (Away (H cc A1 dW)))
 | 1,3=>inferInstanceAs (aU (Away (H cc A1 v2)))
 | 2,0=>inferInstanceAs (aU (Away (H cc A2 v0)))
 | 2,1=>inferInstanceAs (aU (Away (H cc A2 dX)))
 | 2,2=>inferInstanceAs (aU A2)
 | 2,3=>inferInstanceAs (aU (Away (H cc A2 v2)))
 | 3,0=>inferInstanceAs (aU dm)
 | 3,1=>inferInstanceAs (aU (Away db))
 | 3,2=>inferInstanceAs (aU (Away dc))
 | 3,3=>inferInstanceAs (aU A0)
instance eD:∀(i j:Fin 4),aV ℂ (eA i j)
 | 0,0=>inferInstanceAs (aV ℂ A0)
 | 0,1=>inferInstanceAs (aV ℂ (Away db))
 | 0,2=>inferInstanceAs (aV ℂ (Away dc))
 | 0,3=>inferInstanceAs (aV ℂ dm)
 | 1,0=>inferInstanceAs (aV ℂ (Away (H cc A1 v0)))
 | 1,1=>inferInstanceAs (aV ℂ A1)
 | 1,2=>inferInstanceAs (aV ℂ (Away (H cc A1 dW)))
 | 1,3=>inferInstanceAs (aV ℂ (Away (H cc A1 v2)))
 | 2,0=>inferInstanceAs (aV ℂ (Away (H cc A2 v0)))
 | 2,1=>inferInstanceAs (aV ℂ (Away (H cc A2 dX)))
 | 2,2=>inferInstanceAs (aV ℂ A2)
 | 2,3=>inferInstanceAs (aV ℂ (Away (H cc A2 v2)))
 | 3,0=>inferInstanceAs (aV ℂ dm)
 | 3,1=>inferInstanceAs (aV ℂ (Away db))
 | 3,2=>inferInstanceAs (aV ℂ (Away dc))
 | 3,3=>inferInstanceAs (aV ℂ A0)
def eE:∀(i j:Fin 4),dY i→ₐ[ℂ] eA i j
 | 0,0=>AlgHom.id ℂ A0
 | 0,1=>aF ℂ A0 (Away db)
 | 0,2=>aF ℂ A0 (Away dc)
 | 0,3=>dn
 | 1,0=>aF ℂ A1 (Away (H cc A1 v0))
 | 1,1=>AlgHom.id ℂ A1
 | 1,2=>aF ℂ A1 (Away (H cc A1 dW))
 | 1,3=>aF ℂ A1 (Away (H cc A1 v2))
 | 2,0=>aF ℂ A2 (Away (H cc A2 v0))
 | 2,1=>aF ℂ A2 (Away (H cc A2 dX))
 | 2,2=>AlgHom.id ℂ A2
 | 2,3=>aF ℂ A2 (Away (H cc A2 v2))
 | 3,0=>dn
 | 3,1=>aF ℂ A0 (Away db)
 | 3,2=>aF ℂ A0 (Away dc)
 | 3,3=>AlgHom.id ℂ A0
def eF:eA 0 1 ≃ₐ[ℂ] eA 1 0:=
 (cZ c5 c7 c8).trans <|
  en.trans (ek dN v0 |> fun e=>(ep (bC v0 dN)).trans e.symm)
def eG:eA 0 2 ≃ₐ[ℂ] eA 2 0:=
 (cZ c6 c9 da).trans <|
  er.trans ((ep (bC v0 dO)).trans (ek dO v0).symm)
def eH:eA 3 1 ≃ₐ[ℂ] eA 1 3:=
 (cZ c5 c7 c8).trans <|
  eu.trans ((ep (bC v2 dN)).trans (ek dN v2).symm)
def eI:eA 3 2 ≃ₐ[ℂ] eA 2 3:=
 (cZ c6 c9 da).trans <|
  ev.trans ((ep (bC v2 dO)).trans (ek dO v2).symm)
def eJ:eA 1 2 ≃ₐ[ℂ] eA 2 1:=(ek dN dW).trans <| ez.trans (ek dO dX).symm
def eK:∀(i j:Fin 4),eA j i→ₐ[ℂ] eA i j
 | 0,0=>AlgHom.id ℂ A0
 | 0,1=>eF.symm.toAlgHom
 | 0,2=>eG.symm.toAlgHom
 | 0,3=>dL
 | 1,0=>eF.toAlgHom
 | 1,1=>AlgHom.id ℂ A1
 | 1,2=>eJ.symm.toAlgHom
 | 1,3=>eH.toAlgHom
 | 2,0=>eG.toAlgHom
 | 2,1=>eJ.toAlgHom
 | 2,2=>AlgHom.id ℂ A2
 | 2,3=>eI.toAlgHom
 | 3,0=>dL
 | 3,1=>eH.symm.toAlgHom
 | 3,2=>eI.symm.toAlgHom
 | 3,3=>AlgHom.id ℂ A0
lemma eM:∀(i j:Fin 4) (x:eA i j),
   eK i j (eK j i x)=x
 | 0,0,_=>rfl
 | 0,1,x=>eF.symm_apply_apply x
 | 0,2,x=>eG.symm_apply_apply x
 | 0,3,x=>dM x
 | 1,0,x=>eF.apply_symm_apply x
 | 1,1,_=>rfl
 | 1,2,x=>eJ.symm_apply_apply x
 | 1,3,x=>eH.apply_symm_apply x
 | 2,0,x=>eG.apply_symm_apply x
 | 2,1,x=>eJ.apply_symm_apply x
 | 2,2,_=>rfl
 | 2,3,x=>eI.apply_symm_apply x
 | 3,0,x=>dM x
 | 3,1,x=>eH.symm_apply_apply x
 | 3,2,x=>eI.symm_apply_apply x
 | 3,3,_=>rfl
abbrev eN (i:Fin 4):Scheme:=Spec (.of (dY i))
abbrev eO (p:Fin 4 × Fin 4):Scheme:=Spec (.of (eA p.1 p.2))
def eQ (i j:Fin 4):eO (i,j)⟶eN i:=Spec.map (ofHom (eE i j).toRingHom)
def eR (i j:Fin 4):eO (i,j)⟶eO (j,i):=Spec.map (ofHom (eK i j).toRingHom)
lemma eS (i j:Fin 4):aG (eQ i j):=by
 have q1:∀(R:Type) [aU R] [aV ℂ R],
   aG (Spec.map (ofHom (AlgHom.id ℂ R).toRingHom)):=fun R _ _=>by
  change aG (Spec.map (𝟙 (CommRingCat.of R)));rw [Spec.map_id];infer_instance
 have q0:∀(R:Type) [aU R] [aV ℂ R] (a:R),
   aG (Spec.map (ofHom
    (aF ℂ R (Away a)).toRingHom)):=fun R _ _ a=>
  IsOpenImmersion.of_isLocalization (S:=Away a) a
 fin_cases i <;> fin_cases j
 exacts [q1 A0,q0 A0 db,q0 A0 dc,dE,
  q0 A1 _,q1 A1,q0 A1 _,q0 A1 _,
  q0 A2 _,q0 A2 _,q1 A2,q0 A2 _,
  dE,q0 A0 db,q0 A0 dc,q1 A0]
lemma eT (i j:Fin 4):eR i j≫eR j i = 𝟙 (eO (i,j)):=by
 change Spec.map (ofHom (eK i j).toRingHom)≫Spec.map (ofHom (eK j i).toRingHom) = 𝟙 (Spec (.of (eA i j)))
 rw [←Spec.map_comp,←Spec.map_id];apply congrArg Spec.map
 ext x;exact eM i j x
instance eW (i j:Fin 4):IsIso (eR i j):= ⟨eR j i,eT i j,eT j i⟩
lemma eX:d7 1 dW≠0:=by
 have hv0:ce v0≠0:=cf cg
 have heq:d7 1 dW=ce c6*(ce v0)⁻¹ ^ 4:=by
  simp only [d7,dW,c6,br,bs,bt,bv,bw,cn,co,cp];field_simp
 rw [heq];exact bn (cf de) (bo 4 (bp hv0))
lemma eY:d7 2 dX≠0:=by
 have hv1:ce v1≠0:=cf ch
 have heq:d7 2 dX=ce c5*(ce v1)⁻¹ ^ 4:=by
  simp only [d7,dX,c5,br,bs,bt,bv,bw,cn,co,cp];field_simp
 rw [heq];exact bn (cf dd) (bo 4 (bp hv1))
lemma eZ:IsUnit (ec 0 db):=mk0 _ (cf dd)
lemma e3:IsUnit (ec 0 dc):=mk0 _ (cf de)
lemma e4:IsUnit (ec 3 db):=mk0 _ fun h=>dd ((ee 3) (h.trans (bx _).symm))
lemma e5:IsUnit (ec 3 dc):=mk0 _ fun h=>de ((ee 3) (h.trans (bx _).symm))
def e6 (i j:Fin 4):eA i j→ₐ[ℂ] cd:=
 match i,j with
 | 0,0=>ec 0
 | 0,1=>cX db (ec 0) eZ
 | 0,2=>cX dc (ec 0) e3
 | 0,3=>(cX v2 ce (mk0 _ (cf ci))).comp dl.val
 | 1,0=>cX (H cc A1 v0) (ec 1) (mk0 _ (by
  change cX dN (d7 1) _ (H cc A1 v0)≠0;rw [cY]
  rw [show d7 1 v0=(ce v0)⁻¹ from cn _ _ _];exact bp (cf cg)))
 | 1,1=>ec 1
 | 1,2=>cX (H cc A1 dW) (ec 1)
  (mk0 _ (by change cX dN (d7 1) _ (H cc A1 dW)≠0;rw [cY];exact eX))
 | 1,3=>cX (H cc A1 v2) (ec 1) (mk0 _ (by
  change cX dN (d7 1) _ (H cc A1 v2)≠0;rw [cY]
  rw [show d7 1 v2=ce v2*(ce v0)⁻¹ from cp _ _ _]
  exact bn (cf ci) (bp (cf cg))))
 | 2,0=>cX (H cc A2 v0) (ec 2) (mk0 _ (by
  change cX dO (d7 2) _ (H cc A2 v0)≠0;rw [cY]
  rw [show d7 2 v0=(ce v1)⁻¹ from cn _ _ _];exact bp (cf ch)))
 | 2,1=>cX (H cc A2 dX) (ec 2)
  (mk0 _ (by change cX dO (d7 2) _ (H cc A2 dX)≠0;rw [cY];exact eY))
 | 2,2=>ec 2
 | 2,3=>cX (H cc A2 v2) (ec 2) (mk0 _ (by
  change cX dO (d7 2) _ (H cc A2 v2)≠0;rw [cY]
  rw [show d7 2 v2=ce v2*(ce v1)⁻¹ from cp _ _ _]
  exact bn (cf ci) (bp (cf ch))))
 | 3,0=>(cX v2 (d7 3) (mk0 _ (by
  rw [show d7 3 v2=(ce v2)⁻¹ from cp _ _ _];exact bp (cf ci)))).comp dl.val
 | 3,1=>cX db (ec 3) e4
 | 3,2=>cX dc (ec 3) e5
 | 3,3=>ec 3
lemma e7 (i j:Fin 4) :
  (e6 i j).comp (eE i j)=ec i:=by
 have hL:∀{R:Type} [aU R] [aV ℂ R] (a:R) (g:R→ₐ[ℂ] cd)
   (hg:IsUnit (g a)),
   (cX a g hg).comp (aF ℂ R (Away a))=g:=
  fun a g hg=>AlgHom.ext fun x=>cY a g hg x
 fin_cases i <;> fin_cases j
 exacts [rfl,hL _ _ _,hL _ _ _,
  AlgHom.ext fun x=>cY v2 ce (mk0 _ (cf ci)) x.1,
  hL _ _ _,rfl,hL _ _ _,hL _ _ _,
  hL _ _ _,hL _ _ _,rfl,hL _ _ _,
  AlgHom.ext fun x=>cY v2 (d7 3)
   (mk0 _ (by rw [show d7 3 v2=(ce v2)⁻¹ from cp _ _ _];exact bp (cf ci))) x.1,
  hL _ _ _,hL _ _ _,rfl]
lemma e8 (σ : Equiv.Perm (Fin 3)) (f r:cc) :
  eo σ f (H cc (Away f) r) =H cc (Away (rename σ f)) (rename σ r):=
 cY f ((aF ℂ cc _).comp (rename σ))
  (O (rename σ f)) r
lemma e9 {f g:cc} (h:f=g) (r:cc) :
  ep h (H cc (Away f) r) =H cc (Away g) r:=by
 subst h;rfl
lemma fa (f g r:cc) :
  ek f g (H (Away f)
   (Away (H cc (Away f) g))
   (H cc (Away f) r)) =
   H cc (Away (f*g)) r:=by
 let lf:=cX f (aF ℂ cc (Away (f*g)))
  (eg f g)
 have hg:IsUnit (lf (H cc (Away f) g)):=by
  rw [show lf (H cc (Away f) g) =H cc (Away (f*g)) g from cY f _ _ g]
  exact ej f g
 exact (cY (H cc (Away f) g) lf hg
  (H cc (Away f) r)).trans (cY f _ _ r)
lemma fb (f g r:cc) :
  (ek f g).symm (H cc (Away (f*g)) r) =
   H (Away f) (Away (H cc (Away f) g))
    (H cc (Away f) r):=
 cY (f*g)
  ((aF ℂ (Away f)
   (Away (H cc (Away f) g))).comp
   (aF ℂ cc (Away f)))
  (by
    simp only [a4,coe_toAlgHom',br]
    exact ((O f).map _).mul
     (O _)) r
lemma fc (p:cc) :
  en (H cc (Away c5) p) =
   aeval ![(eg v0 dN).unit⁻¹.val,
    H cc (Away (v0*dN)) v1 * (eg v0 dN).unit⁻¹.val,
    H cc (Away (v0*dN)) v2 * (eg v0 dN).unit⁻¹.val] p:=
 cY c5
  (aeval ![(eg v0 dN).unit⁻¹.val,
   H cc (Away (v0*dN)) v1 * (eg v0 dN).unit⁻¹.val,
   H cc (Away (v0*dN)) v2 * (eg v0 dN).unit⁻¹.val])
  (by
    set u:Away (v0*dN):=(eg v0 dN).unit⁻¹.val
    have hu:H cc (Away (v0*dN)) v0*u=1:=(eg v0 dN).mul_val_inv
    have h:(aeval ![u,H cc _ v1*u,H cc _ v2*u] :
       cc→ₐ[ℂ] Away (v0*dN)) c5 =
       H cc (Away (v0*dN)) dN*u^4:=by
     change (aeval ![u,H cc _ v1*u,H cc _ v2*u] :
        cc→ₐ[ℂ] Away (v0*dN)) (v0*(1+v2-v0)*(v0^2-v2)) =
       H cc (Away (v0*dN)) ((v0+v2-1)*(1-v0*v2))*u^4
     simp only [br,bs,bt,bv,bw,cn,cp]
     set a0:=H cc (Away (v0*dN)) v0
     set a2:=H cc (Away (v0*dN)) v2
     calc
      u*(1+a2*u-u)*(u^2-a2*u)
        = u*(a0*u+a2*u-u)*(u^2-a0*u*(a2*u)):=by rw [hu];ring
       _ = (a0+a2-1)*(1-a0*a2)*u^4:=by ring
    rw [h];exact (ej v0 dN).mul
     ((Units.isUnit (eg v0 dN).unit⁻¹).pow 4)) p
lemma fd (p:cc) :
  er (H cc (Away c6) p) =
   aeval ![
    H cc (Away (v0*dO)) v1 * (eg v0 dO).unit⁻¹.val,
    (eg v0 dO).unit⁻¹.val,
    H cc (Away (v0*dO)) v2 * (eg v0 dO).unit⁻¹.val] p:=
 cY c6
  (aeval ![
   H cc (Away (v0*dO)) v1 * (eg v0 dO).unit⁻¹.val,
   (eg v0 dO).unit⁻¹.val,
   H cc (Away (v0*dO)) v2 * (eg v0 dO).unit⁻¹.val])
  (by
    set u:Away (v0*dO):=(eg v0 dO).unit⁻¹.val
    have hu:H cc (Away (v0*dO)) v0*u=1:=(eg v0 dO).mul_val_inv
    have h:(aeval ![H cc _ v1*u,u,H cc _ v2*u] :
       cc→ₐ[ℂ] Away (v0*dO)) c6 =
       H cc (Away (v0*dO)) dO*u^4:=by
     change (aeval ![H cc _ v1*u,u,H cc _ v2*u] :
        cc→ₐ[ℂ] Away (v0*dO)) (v1*(1+v2+v1)*(v1^2-v2)) =
       H cc (Away (v0*dO)) ((v0+v2+1)*(1-v0*v2))*u^4
     simp only [br,bs,bt,bv,bw,co,cp]
     set a0:=H cc (Away (v0*dO)) v0
     set a2:=H cc (Away (v0*dO)) v2
     calc
      u*(1+a2*u+u)*(u^2-a2*u)
        = u*(a0*u+a2*u+u)*(u^2-a0*u*(a2*u)):=by rw [hu];ring
       _ = (a0+a2+1)*(1-a0*a2)*u^4:=by ring
    rw [h];exact (ej v0 dO).mul
     ((Units.isUnit (eg v0 dO).unit⁻¹).pow 4)) p
lemma fe (p:cc)
  (q0:IsUnit (H cc (Away (dO*dX)) v1)) :
  ez (H cc (Away (dN*dW)) p) =
   aeval ![
    H cc (Away (dO*dX)) v0*q0.unit⁻¹.val,
    q0.unit⁻¹.val,
    H cc (Away (dO*dX)) v2*q0.unit⁻¹.val] p:=by
 exact cY (dN*dW)
  (aeval ![
   H cc (Away (dO*dX)) v0*q0.unit⁻¹.val,
   q0.unit⁻¹.val,
   H cc (Away (dO*dX)) v2*q0.unit⁻¹.val])
  (by
    set a0:=H cc (Away (dO*dX)) v0
    set a1:=H cc (Away (dO*dX)) v1
    set a2:=H cc (Away (dO*dX)) v2
    set w:=q0.unit⁻¹.val
    have hw:a1*w=1:=q0.mul_val_inv
    have q1:(aeval ![a0*w,w,a2*w] :
       cc→ₐ[ℂ] Away (dO*dX)) (dN*dW) =
       H cc (Away (dO*dX)) (dO*dX)*w^8:=by
     change (aeval ![a0*w,w,a2*w] :
        cc→ₐ[ℂ] Away (dO*dX))
        (((v0+v2-1)*(1-v0*v2))*(v1*(v0+v2+v1)*(v1^2-v0*v2))) =
       H cc (Away (dO*dX))
        (((v0+v2+1)*(1-v0*v2))*(v1*(v0+v2-v1)*(v1^2-v0*v2)))*w^8
     simp only [br,bs,bt,bv,bw,cn,co,cp]
     calc
      ((a0*w+a2*w-1)*(1-a0*w*(a2*w))) *
         (w*(a0*w+a2*w+w)*(w^2-a0*w*(a2*w)))
        = ((a0*w+a2*w-a1*w)*((a1*w)^2-a0*w*(a2*w))) * ((a1*w)*w*(a0*w+a2*w+w)*(w^2-a0*w*(a2*w))):=by rw [hw];ring
       _ = ((a0+a2+1)*(1-a0*a2))*(a1*(a0+a2-a1)*(a1^2-a0*a2))*w^8:=by ring
    rw [q1];exact (O _).mul ((Units.isUnit q0.unit⁻¹).pow 8)) p
lemma ff:(e6 0 3).comp dL=e6 3 0:=by
 have q4:ce v2≠0:=cf ci
 have q0:∀(f₁ f₂:cc→ₐ[ℂ] cd),
    (∀ k:Fin 3,f₁ (MvPolynomial.X k)=f₂ (MvPolynomial.X k))->f₁=f₂:=
   fun _ _ h=>aB h
 have q1:∀{A:Type} [aU A] [aV ℂ A] (a:A)
    (g1 g2:Away a→ₐ[ℂ] cd),
    (∀ x:A,g1 (H A _ x)=g2 (H A _ x))->g1=g2:=
   fun a _ _ h=>AlgHom.coe_ringHom_injective
    (a9 (powers a) (a7 h))
 let q2:df→ₐ[ℂ] cd:=cX v2 (aF ℂ cc cd) (mk0 _ q4)
 have q5:IsUnit (d7 3 v2):=mk0 _ (by
   rw [show d7 3 v2=(ce v2)⁻¹ from cp _ _ _];exact bp q4)
 let q3:df→ₐ[ℂ] cd:=cX v2 (d7 3) q5
 suffices hR:q2.comp dG=q3 from AlgHom.ext fun x:dm=>aZ hR x.1
 have hu:q2 (invSelf v2)=(ce v2)⁻¹:=by
   apply bk q4;rw [bl q4]
   have hm:=congrArg q2 (mul_invSelf v2)
   rw [br,bw,show q2 (H cc df v2)=ce v2 from
    cY v2 _ _ v2] at hm
   exact hm
 refine q1 v2 (q2.comp dG) q3 fun p=> ?_
 refine aZ (q0
   ((q2.comp dG).comp (aF ℂ cc df))
   (q3.comp (aF ℂ cc df)) fun k=> ?_) p
 change q2 (dG (H cc df (MvPolynomial.X k))) =q3 (H cc df (MvPolynomial.X k))
 rw [show q3 (H cc df (MvPolynomial.X k))=d7 3 (MvPolynomial.X k) from
   cY v2 (d7 3) q5 _,
   show dG (H cc df (MvPolynomial.X k)) =
    (aeval ![H cc df v0*invSelf v2,
     H cc df v1*invSelf v2,
     invSelf v2]:cc→ₐ[ℂ] df) (MvPolynomial.X k) from
    cY v2 _ _ _]
 fin_cases k
 · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,br,hu,
    show q2 (H cc df v0)=ce v0 from cY v2 _ _ v0,
    show d7 3 v0=ce v0*(ce v2)⁻¹ from cn _ _ _]
 · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,br,hu,
    show q2 (H cc df v1)=ce v1 from cY v2 _ _ v1,
    show d7 3 v1=ce v1*(ce v2)⁻¹ from co _ _ _]
 · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,hu,
    show d7 3 v2=(ce v2)⁻¹ from cp _ _ _]
lemma fg (i j:Fin 4) :
   (e6 i j).comp (eK i j)=e6 j i:=by
 have q0:∀{A:Type} [aU A] [aV ℂ A] (a:A)
     (g1 g2:Away a→ₐ[ℂ] cd),
     (∀ x:A,g1 (H A _ x)=g2 (H A _ x))->g1=g2:=by
   intro A _ _ a g1 g2 h
   apply AlgHom.coe_ringHom_injective;apply a9 (powers a)
   exact a7 h
 have q1:∀(f₁ f₂:cc→ₐ[ℂ] cd),
     (∀ k:Fin 3,f₁ (MvPolynomial.X k)=f₂ (MvPolynomial.X k))->f₁=f₂:=by
   intro f₁ f₂ hk;ext k;exact hk k
 have u6:ce v0≠0:=cf cg
 have u7:ce v1≠0:=cf ch
 have w6:ce v2≠0:=cf ci
 have w7:(e6 1 0).comp eF.toAlgHom=e6 0 1:=by
   refine q0 db _ _ fun ⟨a,ha⟩=> ?_
   let q8:cc→ₐ[ℂ] cd:=(e6 1 0).comp
     ((ek dN v0).symm.toAlgHom.comp
      ((ep (bC v0 dN)).toAlgHom.comp
       (en.toAlgHom.comp (aF ℂ cc _))))
   let u8:Away (v0*dN)→ₐ[ℂ] cd:=(e6 1 0).comp
     ((ek dN v0).symm.toAlgHom.comp
      (ep (bC v0 dN)).toAlgHom)
   have q2:∀ q:cc,u8 (H cc _ q)=d7 1 q:=fun q=>by
     change e6 1 0 ((ek dN v0).symm
      (ep (bC v0 dN) (H cc _ q)))=d7 1 q
     rw [e9,fb]
     exact (cY _ (ec 1) _ _).trans (cY dN (d7 1) _ q)
   suffices hR:∀ p:cc,q8 p=ce p by
     refine (congrArg (fun z=>u8 (en z))
      (c4 c5 c7 c8 (⟨a,ha⟩: A0))).trans ?_
     exact (hR a).trans (cY db ((aF ℂ cc cd).comp cl.val) eZ (⟨a,ha⟩: A0)).symm
   intro p;refine aZ (q1 q8 (aF ℂ cc cd) fun k=> ?_) p
   have hu:u8 ((eg v0 dN).unit⁻¹.val)=ce v0:=by
     apply bk (bp u6);rw [bm u6]
     have hm:=congrArg u8 (eg v0 dN).mul_val_inv
     rw [br,bw,q2,show d7 1 v0=(ce v0)⁻¹ from cn _ _ _] at hm
     exact hm
   have q9:∀ q:cc,q8 q=u8 (en (H cc _ q)):=fun _=>rfl
   fin_cases k <;> (rw [q9,fc];dsimp only [coe_toAlgHom',isValue])
   · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn];exact hu
   · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,br,q2,hu,
      show d7 1 v1=ce v1*(ce v0)⁻¹ from co _ _ _]
     exact inv_mul_cancel_right₀ u6 _
   · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,br,q2,hu,
      show d7 1 v2=ce v2*(ce v0)⁻¹ from cp _ _ _]
     exact inv_mul_cancel_right₀ u6 _
 have w8:(e6 2 0).comp eG.toAlgHom=e6 0 2:=by
   refine q0 dc _ _ fun ⟨a,ha⟩=> ?_
   let q8:cc→ₐ[ℂ] cd:=(e6 2 0).comp
     ((ek dO v0).symm.toAlgHom.comp
      ((ep (bC v0 dO)).toAlgHom.comp
       (er.toAlgHom.comp (aF ℂ cc _))))
   let u9:Away (v0*dO)→ₐ[ℂ] cd:=(e6 2 0).comp
     ((ek dO v0).symm.toAlgHom.comp
      (ep (bC v0 dO)).toAlgHom)
   have q3:∀ q:cc,u9 (H cc _ q)=d7 2 q:=fun q=>by
     change e6 2 0 ((ek dO v0).symm
      (ep (bC v0 dO) (H cc _ q)))=d7 2 q
     rw [e9,fb]
     exact (cY _ (ec 2) _ _).trans (cY dO (d7 2) _ q)
   suffices hR:∀ p:cc,q8 p=ce p by
     refine (congrArg (fun z=>u9 (er z))
      (c4 c6 c9 da (⟨a,ha⟩: A0))).trans ?_
     exact (hR a).trans (cY dc ((aF ℂ cc cd).comp cl.val) e3 (⟨a,ha⟩: A0)).symm
   intro p;refine aZ (q1 q8 (aF ℂ cc cd) fun k=> ?_) p
   have hu:u9 ((eg v0 dO).unit⁻¹.val)=ce v1:=by
     apply bk (bp u7);rw [bm u7]
     have hm:=congrArg u9 (eg v0 dO).mul_val_inv
     rw [br,bw,q3,show d7 2 v0=(ce v1)⁻¹ from cn _ _ _] at hm
     exact hm
   have q9:∀ q:cc,q8 q=u9 (er (H cc _ q)):=fun _=>rfl
   fin_cases k <;> (rw [q9,fd];dsimp only [coe_toAlgHom',isValue])
   · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,br,q3,hu,
      show d7 2 v1=ce v0*(ce v1)⁻¹ from co _ _ _]
     exact inv_mul_cancel_right₀ u7 _
   · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co];exact hu
   · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,br,q3,hu,
      show d7 2 v2=ce v2*(ce v1)⁻¹ from cp _ _ _]
     exact inv_mul_cancel_right₀ u7 _
 have w9:(e6 1 3).comp eH.toAlgHom=e6 3 1:=by
   refine q0 db _ _ fun ⟨a,ha⟩=> ?_
   have q6:rename (swap (0:Fin 3) 2) (v0*dN)=v2*dN:=by
     simp only [br,es,v0,v2,az,swap_apply_left]
   let u0:Away (v0*dN)→ₐ[ℂ] cd:=(e6 1 3).comp
     ((ek dN v2).symm.toAlgHom.comp
      ((ep (bC v2 dN)).toAlgHom.comp
       ((ep q6).toAlgHom.comp
        (eo (swap 0 2) (v0*dN)).toAlgHom)))
   have u1:∀ q:cc,u0 (H cc _ q) =
      d7 1 (rename (swap 0 2) q):=fun q=>by
     change e6 1 3 ((ek dN v2).symm (ep (bC v2 dN)
      (ep q6 (eo (swap 0 2) (v0*dN)
       (H cc _ q))))) = _
     rw [e8,e9,e9,fb]
     exact (cY _ (ec 1) _ _).trans (cY dN (d7 1) _ _)
   have hu:u0 (eg v0 dN).unit⁻¹.val=ce v0*(ce v2)⁻¹:=by
     apply bk (bn w6 (bp u6))
     have hm:=congrArg u0 (eg v0 dN).mul_val_inv
     rw [br,bw,u1 v0,show rename (swap (0:Fin 3) 2) v0=v2 by
      simp [v0,v2],show d7 1 v2=ce v2*(ce v0)⁻¹ from cp _ _ _] at hm
     exact hm.trans (by field_simp:ce v2*(ce v0)⁻¹*(ce v0*(ce v2)⁻¹)=1).symm
   suffices hR:∀ p:cc,u0 (en (H cc _ p))=d7 3 p from
     (congrArg (fun z=>u0 (en z))
      (c4 c5 c7 c8 (⟨a,ha⟩: A0))).trans
      ((hR a).trans (cY db ((d7 3).comp cl.val) e4 (⟨a,ha⟩: A0)).symm)
   intro p;refine aZ (q1
     (u0.comp (en.toAlgHom.comp (aF ℂ cc _))) (d7 3) fun k=> ?_) p
   change u0 (en (H cc _ (MvPolynomial.X k)))=d7 3 (MvPolynomial.X k)
   rw [fc];fin_cases k
   · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,hu,
      show d7 3 v0=ce v0*(ce v2)⁻¹ from cn _ _ _]
   · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,br,u1 v1,hu,
      show rename (swap (0:Fin 3) 2) v1=v1 from (az _ _).trans (congrArg MvPolynomial.X (Equiv.swap_apply_of_ne_of_ne (fun h:(1:Fin 3)=0=>nomatch h) (fun h:(1:Fin 3)=2=>nomatch h))),
      show d7 1 v1=ce v1*(ce v0)⁻¹ from co _ _ _,
      show d7 3 v1=ce v1*(ce v2)⁻¹ from co _ _ _];field_simp
   · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,br,u1 v2,hu,
      show rename (swap (0:Fin 3) 2) v2=v0 by simp [v0,v2],
      show d7 1 v0=(ce v0)⁻¹ from cn _ _ _,
      show d7 3 v2=(ce v2)⁻¹ from cp _ _ _];field_simp
 have z0:(e6 2 3).comp eI.toAlgHom=e6 3 2:=by
   refine q0 dc _ _ fun ⟨a,ha⟩=> ?_
   have q7:rename (swap (0:Fin 3) 2) (v0*dO)=v2*dO:=by
     simp only [br,et,v0,v2,az,swap_apply_left]
   let u2:Away (v0*dO)→ₐ[ℂ] cd:=(e6 2 3).comp
     ((ek dO v2).symm.toAlgHom.comp
      ((ep (bC v2 dO)).toAlgHom.comp
       ((ep q7).toAlgHom.comp
        (eo (swap 0 2) (v0*dO)).toAlgHom)))
   have u3:∀ q:cc,u2 (H cc _ q) =
      d7 2 (rename (swap 0 2) q):=fun q=>by
     change e6 2 3 ((ek dO v2).symm (ep (bC v2 dO)
      (ep q7 (eo (swap 0 2) (v0*dO)
       (H cc _ q))))) = _
     rw [e8,e9,e9,fb]
     exact (cY _ (ec 2) _ _).trans (cY dO (d7 2) _ _)
   have hu:u2 (eg v0 dO).unit⁻¹.val=ce v1*(ce v2)⁻¹:=by
     apply bk (bn w6 (bp u7))
     have hm:=congrArg u2 (eg v0 dO).mul_val_inv
     rw [br,bw,u3 v0,show rename (swap (0:Fin 3) 2) v0=v2 by
      simp [v0,v2],show d7 2 v2=ce v2*(ce v1)⁻¹ from cp _ _ _] at hm
     exact hm.trans (by field_simp:ce v2*(ce v1)⁻¹*(ce v1*(ce v2)⁻¹)=1).symm
   suffices hR:∀ p:cc,u2 (er (H cc _ p))=d7 3 p from
     (congrArg (fun z=>u2 (er z))
      (c4 c6 c9 da (⟨a,ha⟩: A0))).trans
      ((hR a).trans (cY dc ((d7 3).comp cl.val) e5 (⟨a,ha⟩: A0)).symm)
   intro p;refine aZ (q1
     (u2.comp (er.toAlgHom.comp (aF ℂ cc _))) (d7 3) fun k=> ?_) p
   change u2 (er (H cc _ (MvPolynomial.X k)))=d7 3 (MvPolynomial.X k)
   rw [fd];fin_cases k
   · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,br,u3 v1,hu,
      show rename (swap (0:Fin 3) 2) v1=v1 from (az _ _).trans (congrArg MvPolynomial.X (Equiv.swap_apply_of_ne_of_ne (fun h:(1:Fin 3)=0=>nomatch h) (fun h:(1:Fin 3)=2=>nomatch h))),
      show d7 2 v1=ce v0*(ce v1)⁻¹ from co _ _ _,
      show d7 3 v0=ce v0*(ce v2)⁻¹ from cn _ _ _];field_simp
   · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,hu,
      show d7 3 v1=ce v1*(ce v2)⁻¹ from co _ _ _]
   · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,br,u3 v2,hu,
      show rename (swap (0:Fin 3) 2) v2=v0 by simp [v0,v2],
      show d7 2 v0=(ce v1)⁻¹ from cn _ _ _,
      show d7 3 v2=(ce v2)⁻¹ from cp _ _ _];field_simp
 have z1:(e6 2 1).comp eJ.toAlgHom=e6 1 2:=by
   refine q0 (H cc A1 dW) _ _ ?_
   intro z
   let w0:A1→ₐ[ℂ] cd:=((e6 2 1).comp eJ.toAlgHom).comp
     (aF ℂ A1 (Away (H cc A1 dW)))
   let w2:A1→ₐ[ℂ] cd:=(e6 1 2).comp
     (aF ℂ A1 (Away (H cc A1 dW)))
   refine aZ (q0 dN w0 w2 fun p=> ?_) z
   refine aZ (q1 (w0.comp (aF ℂ cc A1))
     (w2.comp (aF ℂ cc A1)) fun k=> ?_) p
   have q5:IsUnit (H cc (Away (dO*dX)) v1):=
     by
      have w1:IsUnit (H cc (Away (dO*dX))
        (dO*(v1*(v0+v2-v1)*(v1^2-v0*v2)))):=
       O (dO*dX)
      rw [br,br,br] at w1
      exact bh (bh (bi w1))
   let u4:Away (dO*dX)→ₐ[ℂ] cd:=(e6 2 1).comp (ek dO dX).symm.toAlgHom
   have u5:∀ q:cc,u4 (H cc _ q)=d7 2 q:=fun q=>by
     change e6 2 1 ((ek dO dX).symm (H cc _ q)) = _
     rw [fb]
     exact (cY _ (ec 2) _ _).trans (cY dO (d7 2) _ q)
   have hu:u4 q5.unit⁻¹.val=ce v1*(ce v0)⁻¹:=by
     apply bk (bn u6 (bp u7))
     have hm:=congrArg u4 q5.mul_val_inv
     rw [br,bw,u5 v1,show d7 2 v1=ce v0*(ce v1)⁻¹ from co _ _ _] at hm
     exact hm.trans (by field_simp:ce v0*(ce v1)⁻¹*(ce v1*(ce v0)⁻¹)=1).symm
   have w3:∀ q:cc,w0 (H cc A1 q) =
      u4 (ez (H cc _ q)):=fun q=>by
     have hd:=fa dN dW q
     exact (show w0 (H cc A1 q) =
      u4 (ez (ek dN dW
       (H A1 (Away (H cc A1 dW)) (H cc A1 q)))) from rfl).trans
      (congrArg (fun t=>u4 (ez t)) hd)
   have w4:∀ q:cc,w2 (H cc A1 q)=d7 1 q:=fun q=>
     (show e6 1 2 (eE 1 2 (H cc A1 q))=ec 1 (H cc A1 q) from
      aZ (e7 1 2) _).trans (cY dN (d7 1) _ q)
   change w0 (H cc A1 (MvPolynomial.X k))=w2 (H cc A1 (MvPolynomial.X k))
   have w5:u4 q5.unit⁻¹.val=ce v1*(ce v0)⁻¹:=hu
   fin_cases k <;> (rw [w3,w4,fe _ q5])
   · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,
      br,u5,w5,
      show d7 2 v0=(ce v1)⁻¹ from cn _ _ _,
      show d7 1 v0=(ce v0)⁻¹ from cn _ _ _];field_simp
   · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,w5,
      show d7 1 v1=ce v1*(ce v0)⁻¹ from co _ _ _]
   · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,
      br,u5,w5,
      show d7 2 v2=ce v2*(ce v1)⁻¹ from cp _ _ _,
      show d7 1 v2=ce v2*(ce v0)⁻¹ from cp _ _ _];field_simp
 have z2:=ff
 have q4:∀{a b:Fin 4},(e6 a b).comp (eK a b)=e6 b a →
     (e6 b a).comp (eK b a)=e6 a b:=fun h=>
   AlgHom.ext fun x=>(aZ h (eK _ _ x)).symm.trans
     (congrArg (e6 _ _) (eM _ _ x))
 fin_cases i <;> fin_cases j
 · rfl
 · exact q4 w7
 · exact q4 w8
 · exact z2
 · exact w7
 · rfl
 · exact q4 z1
 · exact w9
 · exact w8
 · exact z1
 · rfl
 · exact z0
 · exact q4 z2
 · exact q4 w9
 · exact q4 z0
 · rfl
lemma fh (q:eO (0,1)) :
  dc∉((eQ 0 1).base q).asIdeal↔H cc A1 dW∉((eQ 1 0).base ((eR 0 1).base q)).asIdeal:=by
 have q1:=eg v0 dN
 let u:=q1.unit⁻¹.val
 let t1:Away (v0*dN)→ₐ[ℂ] Away (H cc A1 v0):=(ek dN v0).symm.toAlgHom.comp (ep (bC v0 dN)).toAlgHom
 have q2:∀ p:cc,t1 (H cc _ p) =
    H A1 (Away (H cc A1 v0)) (H cc A1 p):=fun p=>by
  change (ek dN v0).symm (ep (bC v0 dN) (H cc _ p)) = _
  rw [e9,fb]
 have q3:en (H cc (Away c5) c6) =
    H cc (Away (v0*dN)) dW*u^4:=by
  have hu:H cc _ v0*u=1:=q1.mul_val_inv
  rw [fc]
  change (aeval ![u,H cc _ v1*u,H cc _ v2*u] :
     cc→ₐ[ℂ] Away (v0*dN)) (v1*(1+v2+v1)*(v1^2-v2)) =
    H cc _ (v1*(v0+v2+v1)*(v1^2-v0*v2))*u^4
  simp only [br,bs,bt,bv,bw,co,cp]
  set a0:=H cc (Away (v0*dN)) v0
  set a1:=H cc (Away (v0*dN)) v1
  set a2:=H cc (Away (v0*dN)) v2
  calc
   a1*u*(1+a2*u+a1*u)*((a1*u)^2-a2*u)
     = a1*u*(a0*u+a2*u+a1*u)*((a1*u)^2-a0*u*(a2*u)):=by rw [hu];ring
    _ = a1*(a0+a2+a1)*(a1^2-a0*a2)*u^4:=by ring
 have q4:eF (H A0 (Away db) dc) =
    H A1 (Away (H cc A1 v0)) (H cc A1 dW)*t1 (u^4):=by
  have hc:cZ c5 c7 c8 (H A0 (Away db) dc) =
     H cc (Away c5) c6:=
    c4 c5 c7 c8 dc
  exact (congrArg (fun z=>t1 (en z)) hc).trans
    ((congrArg t1 q3).trans ((br t1 _ _).trans (congrArg (· * _)
     ((q2 _)))))
 have q0:IsUnit (eF.symm (t1 (u^4))):=
  IsUnit.map eF.symm.toRingEquiv.toRingHom.toMonoidHom
    (IsUnit.map t1.toRingHom.toMonoidHom ((Units.isUnit q1.unit⁻¹).pow 4))
 rw [not_iff_not]
 change H A0 (Away db) dc∈q.asIdeal↔eF.symm (H A1 (Away (H cc A1 v0)) (H cc A1 dW))∈q.asIdeal
 have q5:(H A0 (Away db) dc:Away db) =
    (eF.symm (H A1 (Away (H cc A1 v0)) (H cc A1 dW)):Away db) * (eF.symm (t1 (u^4)):Away db):=
  (eF.symm_apply_apply _).symm.trans ((congrArg eF.symm q4).trans (br eF.symm _ _))
 exact (iff_of_eq (congrArg (· ∈q.asIdeal) q5)).trans (q.isPrime.mul_mem_iff_mem_or_mem.trans
  (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm q0)))
lemma fi (q:eO (0,2)) :
  db∉((eQ 0 2).base q).asIdeal↔H cc A2 dX∉((eQ 2 0).base ((eR 0 2).base q)).asIdeal:=by
 have q1:=eg v0 dO
 let u:=q1.unit⁻¹.val
 let t2:Away (v0*dO)→ₐ[ℂ] Away (H cc A2 v0):=(ek dO v0).symm.toAlgHom.comp (ep (bC v0 dO)).toAlgHom
 have q2:∀ p:cc,t2 (H cc _ p) =
    H A2 (Away (H cc A2 v0)) (H cc A2 p):=fun p=>by
  change (ek dO v0).symm (ep (bC v0 dO) (H cc _ p)) = _
  rw [e9,fb]
 have q3:er (H cc (Away c6) c5) =
    H cc (Away (v0*dO)) dX*u^4:=by
  have hu:H cc _ v0*u=1:=q1.mul_val_inv
  rw [fd]
  change (aeval ![H cc _ v1*u,u,H cc _ v2*u] :
     cc→ₐ[ℂ] Away (v0*dO)) (v0*(1+v2-v0)*(v0^2-v2)) =
    H cc _ (v1*(v0+v2-v1)*(v1^2-v0*v2))*u^4
  simp only [br,bs,bt,bv,bw,cn,cp]
  set a0:=H cc (Away (v0*dO)) v0
  set a1:=H cc (Away (v0*dO)) v1
  set a2:=H cc (Away (v0*dO)) v2
  calc
   a1*u*(1+a2*u-a1*u)*((a1*u)^2-a2*u)
     = a1*u*(a0*u+a2*u-a1*u)*((a1*u)^2-a0*u*(a2*u)):=by rw [hu];ring
    _ = a1*(a0+a2-a1)*(a1^2-a0*a2)*u^4:=by ring
 have q4:eG (H A0 (Away dc) db) =
    H A2 (Away (H cc A2 v0)) (H cc A2 dX)*t2 (u^4):=by
  have hc:cZ c6 c9 da (H A0 (Away dc) db) =
     H cc (Away c6) c5:=
    c4 c6 c9 da db
  exact (congrArg (fun z=>t2 (er z)) hc).trans
    ((congrArg t2 q3).trans ((br t2 _ _).trans (congrArg (· * _)
     ((q2 _)))))
 have q0:IsUnit (eG.symm (t2 (u^4))):=
  IsUnit.map eG.symm.toRingEquiv.toRingHom.toMonoidHom
    (IsUnit.map t2.toRingHom.toMonoidHom ((Units.isUnit q1.unit⁻¹).pow 4))
 rw [not_iff_not]
 change H A0 (Away dc) db∈q.asIdeal↔eG.symm (H A2 (Away (H cc A2 v0)) (H cc A2 dX))∈q.asIdeal
 have q5:(H A0 (Away dc) db:Away dc) =
    (eG.symm (H A2 (Away (H cc A2 v0)) (H cc A2 dX)):Away dc) * (eG.symm (t2 (u^4)):Away dc):=
  (eG.symm_apply_apply _).symm.trans ((congrArg eG.symm q4).trans (br eG.symm _ _))
 exact (iff_of_eq (congrArg (· ∈q.asIdeal) q5)).trans (q.isPrime.mul_mem_iff_mem_or_mem.trans
  (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm q0)))
lemma fj (q:eO (3,1)) :
  dc∉((eQ 3 1).base q).asIdeal↔H cc A1 dW∉((eQ 1 3).base ((eR 3 1).base q)).asIdeal:=by
 have q3:=eg v0 dN
 let u:=q3.unit⁻¹.val
 have q8:rename (swap (0:Fin 3) 2) (v0*dN)=v2*dN:=by
  change rename (swap (0:Fin 3) 2)
    (v0*((v0+v2-1)*(1-v0*v2)))=v2*((v0+v2-1)*(1-v0*v2))
  simp only [br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring
 let q2:Away (v0*dN)→ₐ[ℂ] Away (H cc A1 v2):=
  (ek dN v2).symm.toAlgHom.comp ((ep (bC v2 dN)).toAlgHom.comp
    ((ep q8).toAlgHom.comp (eo (swap 0 2) (v0*dN)).toAlgHom))
 have q0:∀ p:cc,q2 (H cc _ p) =
    H A1 (Away (H cc A1 v2)) (H cc A1 (rename (swap 0 2) p)):=fun p=>by
  change (ek dN v2).symm (ep (bC v2 dN)
    (ep q8 (eo (swap 0 2) (v0*dN) (H cc _ p)))) = _
  rw [e8,e9,e9,fb]
 have q4:rename (swap (0:Fin 3) 2) dW=dW:=by
  have hv1:rename (swap (0:Fin 3) 2) v1=v1:=
    (az _ _).trans (congrArg MvPolynomial.X
     (Equiv.swap_apply_of_ne_of_ne (fun h:(1:Fin 3)=0=>nomatch h)
      (fun h:(1:Fin 3)=2=>nomatch h)))
  change rename (swap (0:Fin 3) 2)
    (v1*(v0+v2+v1)*(v1^2-v0*v2))=v1*(v0+v2+v1)*(v1^2-v0*v2)
  simp only [br,bs,bt,bv,hv1]
  simp only [v0,v2,az,swap_apply_left,swap_apply_right];ring
 have q5:en (H cc (Away c5) c6) =
    H cc (Away (v0*dN)) dW*u^4:=by
  have hu:H cc _ v0*u=1:=q3.mul_val_inv
  rw [fc]
  change (aeval ![u,H cc _ v1*u,H cc _ v2*u] :
     cc→ₐ[ℂ] Away (v0*dN)) (v1*(1+v2+v1)*(v1^2-v2)) =
    H cc _ (v1*(v0+v2+v1)*(v1^2-v0*v2))*u^4
  simp only [br,bs,bt,bv,bw,co,cp]
  set a0:=H cc (Away (v0*dN)) v0
  set a1:=H cc (Away (v0*dN)) v1
  set a2:=H cc (Away (v0*dN)) v2
  calc
   a1*u*(1+a2*u+a1*u)*((a1*u)^2-a2*u)
     = a1*u*(a0*u+a2*u+a1*u)*((a1*u)^2-a0*u*(a2*u)):=by rw [hu];ring
    _ = a1*(a0+a2+a1)*(a1^2-a0*a2)*u^4:=by ring
 have q6:eH (H A0 (Away db) dc) =
    H A1 (Away (H cc A1 v2)) (H cc A1 dW)*q2 (u^4):=by
  have hc:cZ c5 c7 c8 (H A0 (Away db) dc) =
     H cc (Away c5) c6:=
    c4 c5 c7 c8 dc
  exact (congrArg (fun z=>q2 (en z)) hc).trans
    ((congrArg q2 q5).trans ((br q2 _ _).trans (congrArg (· * _)
     ((q0 _).trans (by rw [q4])))))
 have q1:IsUnit (eH.symm (q2 (u^4))):=
  IsUnit.map eH.symm.toRingEquiv.toRingHom.toMonoidHom
    (IsUnit.map q2.toRingHom.toMonoidHom ((Units.isUnit q3.unit⁻¹).pow 4))
 rw [not_iff_not]
 change H A0 (Away db) dc∈q.asIdeal↔eH.symm (H A1 (Away (H cc A1 v2)) (H cc A1 dW))∈q.asIdeal
 have q7:(H A0 (Away db) dc:Away db) =
    (eH.symm (H A1 (Away (H cc A1 v2)) (H cc A1 dW)):Away db) * (eH.symm (q2 (u^4)):Away db):=
  (eH.symm_apply_apply _).symm.trans ((congrArg eH.symm q6).trans (br eH.symm _ _))
 exact (iff_of_eq (congrArg (· ∈q.asIdeal) q7)).trans (q.isPrime.mul_mem_iff_mem_or_mem.trans
  (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm q1)))
lemma fk (q:eO (3,2)) :
  db∉((eQ 3 2).base q).asIdeal↔H cc A2 dX∉((eQ 2 3).base ((eR 3 2).base q)).asIdeal:=by
 have q3:=eg v0 dO
 let u:=q3.unit⁻¹.val
 have q8:rename (swap (0:Fin 3) 2) (v0*dO)=v2*dO:=by
  change rename (swap (0:Fin 3) 2)
    (v0*((v0+v2+1)*(1-v0*v2)))=v2*((v0+v2+1)*(1-v0*v2))
  simp only [br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring
 let q2:Away (v0*dO)→ₐ[ℂ] Away (H cc A2 v2):=
  (ek dO v2).symm.toAlgHom.comp ((ep (bC v2 dO)).toAlgHom.comp
    ((ep q8).toAlgHom.comp (eo (swap 0 2) (v0*dO)).toAlgHom))
 have q0:∀ p:cc,q2 (H cc _ p) =
    H A2 (Away (H cc A2 v2)) (H cc A2 (rename (swap 0 2) p)):=fun p=>by
  change (ek dO v2).symm (ep (bC v2 dO)
    (ep q8 (eo (swap 0 2) (v0*dO) (H cc _ p)))) = _
  rw [e8,e9,e9,fb]
 have q4:rename (swap (0:Fin 3) 2) dX=dX:=by
  have hv1:rename (swap (0:Fin 3) 2) v1=v1:=
    (az _ _).trans (congrArg MvPolynomial.X
     (Equiv.swap_apply_of_ne_of_ne (fun h:(1:Fin 3)=0=>nomatch h)
      (fun h:(1:Fin 3)=2=>nomatch h)))
  change rename (swap (0:Fin 3) 2)
    (v1*(v0+v2-v1)*(v1^2-v0*v2))=v1*(v0+v2-v1)*(v1^2-v0*v2)
  simp only [br,bs,bt,bv,hv1]
  simp only [v0,v2,az,swap_apply_left,swap_apply_right];ring
 have q5:er (H cc (Away c6) c5) =
    H cc (Away (v0*dO)) dX*u^4:=by
  have hu:H cc _ v0*u=1:=q3.mul_val_inv
  rw [fd]
  change (aeval ![H cc _ v1*u,u,H cc _ v2*u] :
     cc→ₐ[ℂ] Away (v0*dO)) (v0*(1+v2-v0)*(v0^2-v2)) =
    H cc _ (v1*(v0+v2-v1)*(v1^2-v0*v2))*u^4
  simp only [br,bs,bt,bv,bw,cn,cp]
  set a0:=H cc (Away (v0*dO)) v0
  set a1:=H cc (Away (v0*dO)) v1
  set a2:=H cc (Away (v0*dO)) v2
  calc
   a1*u*(1+a2*u-a1*u)*((a1*u)^2-a2*u)
     = a1*u*(a0*u+a2*u-a1*u)*((a1*u)^2-a0*u*(a2*u)):=by rw [hu];ring
    _ = a1*(a0+a2-a1)*(a1^2-a0*a2)*u^4:=by ring
 have q6:eI (H A0 (Away dc) db) =
    H A2 (Away (H cc A2 v2)) (H cc A2 dX)*q2 (u^4):=by
  have hc:cZ c6 c9 da (H A0 (Away dc) db) =
     H cc (Away c6) c5:=
    c4 c6 c9 da db
  exact (congrArg (fun z=>q2 (er z)) hc).trans
    ((congrArg q2 q5).trans ((br q2 _ _).trans (congrArg (· * _)
     ((q0 _).trans (by rw [q4])))))
 have q1:IsUnit (eI.symm (q2 (u^4))):=
  IsUnit.map eI.symm.toRingEquiv.toRingHom.toMonoidHom
    (IsUnit.map q2.toRingHom.toMonoidHom ((Units.isUnit q3.unit⁻¹).pow 4))
 rw [not_iff_not]
 change H A0 (Away dc) db∈q.asIdeal↔eI.symm (H A2 (Away (H cc A2 v2)) (H cc A2 dX))∈q.asIdeal
 have q7:(H A0 (Away dc) db:Away dc) =
    (eI.symm (H A2 (Away (H cc A2 v2)) (H cc A2 dX)):Away dc) * (eI.symm (q2 (u^4)):Away dc):=
  (eI.symm_apply_apply _).symm.trans ((congrArg eI.symm q6).trans (br eI.symm _ _))
 exact (iff_of_eq (congrArg (· ∈q.asIdeal) q7)).trans (q.isPrime.mul_mem_iff_mem_or_mem.trans
  (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm q1)))
lemma fl:∀(q:eO (0,1)),
  cB∉((eQ 0 1).base q).asIdeal∨cC∉((eQ 0 1).base q).asIdeal↔H cc A1 v2∉((eQ 1 0).base ((eR 0 1).base q)).asIdeal:=by
 intro q
 let c:Away db ≃ₐ[ℂ] Away c5:=cZ c5 c7 c8
 have q1:cB∉((eQ 0 1).base q).asIdeal∨cC∉((eQ 0 1).base q).asIdeal↔
    H cc (Away c5) v2∉
     Ideal.comap c.symm.toRingHom q.asIdeal:=by
  have q2:∀ a:A0,a∈((eQ 0 1).base q).asIdeal↔
     H cc (Away c5) a.1∈
      Ideal.comap c.symm.toRingHom q.asIdeal:=fun a=>by
    change H A0 (Away db) a∈q.asIdeal↔c.symm (H cc _ a.1)∈q.asIdeal
    have :c (H A0 _ a)=H cc _ a.1:=c4 c5 c7 c8 a
    rw [←this,c.symm_apply_apply]
  rw [←not_iff_not,not_or,not_not,not_not,not_not,q2 cB,q2 cC]
  let qP:aY (eA 0 1):=q.asIdeal
  have hqP:qP.IsPrime:=q.isPrime
  let P:aY (Away c5):=Ideal.comap c.symm.toRingHom qP
  have hPp:P.IsPrime:=Ideal.IsPrime.comap c.symm.toRingHom (hK:=hqP)
  constructor
  · rintro⟨h1,h4⟩
    have h3:(H cc _ v2)^3∈P:=by
     rw [←bv,←cD,bt,br]
     exact P.sub_mem (P.mul_mem_left _ h1) h4
    exact hPp.mem_of_pow_mem 3 h3
  · intro hv
    exact⟨by
        change H cc _ (v2*ct)∈P
        rw [br];exact P.mul_mem_right _ hv,
       by
        change H cc _ (v2^2*cu)∈P
        rw [br,bv,sq,bB];exact P.mul_mem_right _ hv⟩
 rw [q1,←not_iff_not,not_not,not_not]
 change c.symm (H cc _ v2)∈q.asIdeal↔eF.symm (H A1 (Away (H cc A1 v0)) (H cc A1 v2))∈q.asIdeal
 have q0:=eg v0 dN
 have q4:(eF.symm (H A1 (Away (H cc A1 v0)) (H cc A1 v2)):Away db) =
    c.symm (H cc _ v2) *
     (show Away db from eF.symm ((ek dN v0).symm
      (ep (bC v0 dN) (q0.unit.val)))):=by
  apply eF.injective
  refine (eF.apply_symm_apply _).trans (Eq.trans ?_ ((br eF _ _).trans
    (congrArg (_ * ·) (eF.apply_symm_apply _))).symm)
  change _ = (ek dN v0).symm (ep (bC v0 dN)
    (en (c (c.symm (H cc _ v2))))) * _
  rw [c.apply_symm_apply]
  have h1:en (H cc (Away c5) v2) =
     H cc (Away (v0*dN)) v2*q0.unit⁻¹.val:=
    (fc v2).trans (cp _ _ _)
  have q3:q0.unit⁻¹.val*q0.unit.val=1:=q0.unit.inv_val
  rw [h1]
  refine Eq.trans ?_ (br ((ek dN v0).symm.toAlgHom.comp
    (ep (bC v0 dN)).toAlgHom) _ _)
  rw [bB,q3,bD]
  change _ = (ek dN v0).symm (ep (bC v0 dN) (H cc _ v2))
  rw [e9,fb]
 have hu:IsUnit (eF.symm ((ek dN v0).symm
    (ep (bC v0 dN) (q0.unit.val)))):=
  ((Units.isUnit q0.unit).map _).map _ |>.map _
 rw [q4];exact (q.isPrime.mul_mem_iff_mem_or_mem.trans
  (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm hu))).symm
lemma fm:∀(q:eO (0,2)),
  cB∉((eQ 0 2).base q).asIdeal∨cC∉((eQ 0 2).base q).asIdeal↔H cc A2 v2∉((eQ 2 0).base ((eR 0 2).base q)).asIdeal:=by
 intro q
 let c:Away dc ≃ₐ[ℂ] Away c6:=cZ c6 c9 da
 have q1:cB∉((eQ 0 2).base q).asIdeal∨cC∉((eQ 0 2).base q).asIdeal↔
   H cc (Away c6) v2∉
    Ideal.comap c.symm.toRingHom q.asIdeal:=by
  have q2:∀ a:A0,a∈((eQ 0 2).base q).asIdeal↔
    H cc (Away c6) a.1∈
     Ideal.comap c.symm.toRingHom q.asIdeal:=fun a=>by
   change H A0 (Away dc) a∈q.asIdeal↔c.symm (H cc _ a.1)∈q.asIdeal
   have :c (H A0 _ a)=H cc _ a.1:=c4 c6 c9 da a
   rw [←this,c.symm_apply_apply]
  rw [←not_iff_not,not_or,not_not,not_not,not_not,q2 cB,q2 cC]
  let qP:aY (eA 0 2):=q.asIdeal
  have hqP:qP.IsPrime:=q.isPrime
  let P:aY (Away c6):=Ideal.comap c.symm.toRingHom qP
  have hPp:P.IsPrime:=Ideal.IsPrime.comap c.symm.toRingHom (hK:=hqP)
  exact⟨fun ⟨h1,h4⟩=>hPp.mem_of_pow_mem 3 (by
       rw [←bv,←cD,bt,br]
       exact P.sub_mem (P.mul_mem_left _ h1) h4),
      fun hv=>⟨by
         change H cc _ (v2*ct)∈P
         rw [br];exact P.mul_mem_right _ hv,
        by
         change H cc _ (v2^2*cu)∈P
         rw [br,bv,sq,bB];exact P.mul_mem_right _ hv⟩⟩
 rw [q1,←not_iff_not,not_not,not_not]
 change c.symm (H cc _ v2)∈q.asIdeal↔eG.symm (H A2 (Away (H cc A2 v0)) (H cc A2 v2))∈q.asIdeal
 have q0:=eg v0 dO
 have q4:(eG.symm (H A2 (Away (H cc A2 v0)) (H cc A2 v2)):Away dc) =
   c.symm (H cc _ v2) *
    (show Away dc from eG.symm ((ek dO v0).symm
     (ep (bC v0 dO) q0.unit.val))):=by
  apply eG.injective
  refine (eG.apply_symm_apply _).trans (Eq.trans ?_ ((br eG _ _).trans
   (congrArg (_ * ·) (eG.apply_symm_apply _))).symm)
  change _ = (ek dO v0).symm (ep (bC v0 dO)
   (er (c (c.symm (H cc _ v2))))) * _
  rw [c.apply_symm_apply]
  have h1:er (H cc (Away c6) v2) =
    H cc (Away (v0*dO)) v2*q0.unit⁻¹.val:=
   (fd v2).trans (cp _ _ _)
  have q3:q0.unit⁻¹.val*q0.unit.val=1:=q0.unit.inv_val
  rw [h1]
  refine Eq.trans ?_ (br ((ek dO v0).symm.toAlgHom.comp
   (ep (bC v0 dO)).toAlgHom) _ _)
  rw [bB,q3,bD]
  change _ = (ek dO v0).symm (ep (bC v0 dO) (H cc _ v2))
  rw [e9,fb]
 have hu:IsUnit (eG.symm ((ek dO v0).symm
   (ep (bC v0 dO) q0.unit.val))):=
  (((Units.isUnit q0.unit).map _).map _).map _
 rw [q4];exact (q.isPrime.mul_mem_iff_mem_or_mem.trans
  (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm hu))).symm
lemma fo:∀(q:eO (3,1)),
  cB∉((eQ 3 1).base q).asIdeal∨cC∉((eQ 3 1).base q).asIdeal↔H cc A1 v0∉((eQ 1 3).base ((eR 3 1).base q)).asIdeal:=by
 intro q
 let c:Away db ≃ₐ[ℂ] Away c5:=cZ c5 c7 c8
 have q1:cB∉((eQ 3 1).base q).asIdeal∨cC∉((eQ 3 1).base q).asIdeal↔
   c.symm (H cc _ v2)∉q.asIdeal:=by
  have q2:∀ a:A0,a∈((eQ 3 1).base q).asIdeal↔
    H cc (Away c5) a.1∈
     Ideal.comap c.symm.toRingHom q.asIdeal:=fun a=>by
   change H A0 (Away db) a∈q.asIdeal↔c.symm (H cc _ a.1)∈q.asIdeal
   have :c (H A0 (Away db) a)=H cc _ a.1:=c4 c5 c7 c8 a
   rw [←this,c.symm_apply_apply]
  rw [←not_iff_not,not_or,not_not,not_not,not_not,q2 cB,q2 cC]
  let qP:aY (eA 3 1):=q.asIdeal
  have hqP:qP.IsPrime:=q.isPrime
  let P:aY (Away c5):=Ideal.comap c.symm.toRingHom qP
  have hPp:P.IsPrime:=Ideal.IsPrime.comap c.symm.toRingHom (hK:=hqP)
  exact⟨fun ⟨h1,h4⟩=>hPp.mem_of_pow_mem 3 (by
       rw [←bv,←cD,bt,br]
       exact P.sub_mem (P.mul_mem_left _ h1) h4),
      fun hv=>⟨by
         change H cc _ (v2*ct)∈P
         rw [br];exact P.mul_mem_right _ hv,
        by
         change H cc _ (v2^2*cu)∈P
         rw [br,bv,sq,bB];exact P.mul_mem_right _ hv⟩⟩
 rw [q1,←not_iff_not,not_not,not_not]
 change c.symm (H cc _ v2)∈q.asIdeal↔eH.symm (H A1 (Away (H cc A1 v2)) (H cc A1 v0))∈q.asIdeal
 have q0:=eg v0 dN
 have q4:rename (swap (0:Fin 3) 2) (v0*dN)=v2*dN:=by
  change rename (swap (0:Fin 3) 2)
   (v0*((v0+v2-1)*(1-v0*v2)))=v2*((v0+v2-1)*(1-v0*v2))
  simp only [br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring
 let t3:Away (v0*dN)→ₐ[ℂ] Away (H cc A1 v2):=
  (ek dN v2).symm.toAlgHom.comp ((ep (bC v2 dN)).toAlgHom.comp
   ((ep q4).toAlgHom.comp (eo (swap 0 2) (v0*dN)).toAlgHom))
 let u1:Away db:=eH.symm (t3 q0.unit.val)
 have q3:eH.symm (H A1 (Away (H cc A1 v2)) (H cc A1 v0)) =
   c.symm (H cc _ v2)*u1:=by
  apply eH.injective
  refine (eH.apply_symm_apply _).trans (Eq.trans ?_ ((br eH _ _).trans
   (congrArg (_ * ·) (eH.apply_symm_apply _))).symm)
  change _ = t3 (en (c (c.symm (H cc _ v2))))*t3 q0.unit.val
  rw [c.apply_symm_apply,←br,show en (H cc _ v2) =
   H cc _ v2*q0.unit⁻¹.val from (fc v2).trans (cp _ _ _),
   bB,show q0.unit⁻¹.val*q0.unit.val=1 from q0.unit.inv_val,bD]
  change _ = (ek dN v2).symm (ep (bC v2 dN)
   (ep q4 (eo (swap 0 2) (v0*dN)
    (H cc (Away (v0*dN)) v2))))
  rw [e8,show rename (swap (0:Fin 3) 2) v2=v0 from
   (az _ _).trans (congrArg MvPolynomial.X (swap_apply_right 0 2)),
   e9,e9,fb]
 have hu:IsUnit u1:=((Units.isUnit q0.unit).map t3).map eH.symm
 rw [q3];exact (q.isPrime.mul_mem_iff_mem_or_mem.trans
  (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm hu))).symm
lemma fp:∀(q:eO (3,2)),
  cB∉((eQ 3 2).base q).asIdeal∨cC∉((eQ 3 2).base q).asIdeal↔H cc A2 v0∉((eQ 2 3).base ((eR 3 2).base q)).asIdeal:=by
 intro q
 let c:Away dc ≃ₐ[ℂ] Away c6:=cZ c6 c9 da
 have q1:cB∉((eQ 3 2).base q).asIdeal∨cC∉((eQ 3 2).base q).asIdeal↔
   c.symm (H cc _ v2)∉q.asIdeal:=by
  have q2:∀ a:A0,a∈((eQ 3 2).base q).asIdeal↔
    H cc (Away c6) a.1∈
     Ideal.comap c.symm.toRingHom q.asIdeal:=fun a=>by
   change H A0 (Away dc) a∈q.asIdeal↔c.symm (H cc _ a.1)∈q.asIdeal
   have :c (H A0 (Away dc) a)=H cc _ a.1:=c4 c6 c9 da a
   rw [←this,c.symm_apply_apply]
  rw [←not_iff_not,not_or,not_not,not_not,not_not,q2 cB,q2 cC]
  let qP:aY (eA 3 2):=q.asIdeal
  have hqP:qP.IsPrime:=q.isPrime
  let P:aY (Away c6):=Ideal.comap c.symm.toRingHom qP
  have hPp:P.IsPrime:=Ideal.IsPrime.comap c.symm.toRingHom (hK:=hqP)
  exact⟨fun ⟨h1,h4⟩=>hPp.mem_of_pow_mem 3 (by
       rw [←bv,←cD,bt,br]
       exact P.sub_mem (P.mul_mem_left _ h1) h4),
      fun hv=>⟨by
         change H cc _ (v2*ct)∈P
         rw [br];exact P.mul_mem_right _ hv,
        by
         change H cc _ (v2^2*cu)∈P
         rw [br,bv,sq,bB];exact P.mul_mem_right _ hv⟩⟩
 rw [q1,←not_iff_not,not_not,not_not]
 change c.symm (H cc _ v2)∈q.asIdeal↔eI.symm (H A2 (Away (H cc A2 v2)) (H cc A2 v0))∈q.asIdeal
 have q0:=eg v0 dO
 have q4:rename (swap (0:Fin 3) 2) (v0*dO)=v2*dO:=by
  change rename (swap (0:Fin 3) 2)
   (v0*((v0+v2+1)*(1-v0*v2)))=v2*((v0+v2+1)*(1-v0*v2))
  simp only [br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring
 let t3:Away (v0*dO)→ₐ[ℂ] Away (H cc A2 v2):=
  (ek dO v2).symm.toAlgHom.comp ((ep (bC v2 dO)).toAlgHom.comp
   ((ep q4).toAlgHom.comp (eo (swap 0 2) (v0*dO)).toAlgHom))
 let u1:Away dc:=eI.symm (t3 q0.unit.val)
 have q3:eI.symm (H A2 (Away (H cc A2 v2)) (H cc A2 v0)) =
   c.symm (H cc _ v2)*u1:=by
  apply eI.injective
  refine (eI.apply_symm_apply _).trans (Eq.trans ?_ ((br eI _ _).trans
   (congrArg (_ * ·) (eI.apply_symm_apply _))).symm)
  change _ = t3 (er (c (c.symm (H cc _ v2))))*t3 q0.unit.val
  rw [c.apply_symm_apply,←br,show er (H cc _ v2) =
   H cc _ v2*q0.unit⁻¹.val from (fd v2).trans (cp _ _ _),
   bB,show q0.unit⁻¹.val*q0.unit.val=1 from q0.unit.inv_val,bD]
  change _ = (ek dO v2).symm (ep (bC v2 dO)
   (ep q4 (eo (swap 0 2) (v0*dO)
    (H cc (Away (v0*dO)) v2))))
  rw [e8,show rename (swap (0:Fin 3) 2) v2=v0 from
   (az _ _).trans (congrArg MvPolynomial.X (swap_apply_right 0 2)),
   e9,e9,fb]
 have hu:IsUnit u1:=((Units.isUnit q0.unit).map t3).map eI.symm
 rw [q3];exact (q.isPrime.mul_mem_iff_mem_or_mem.trans
  (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm hu))).symm
lemma fq (i j k:Fin 4) :
   range (pullback.fst (eQ i j) (eQ i k)≫eR i j≫eQ j i).base⊆
    range (eQ j k).base:=by
 rintro _ ⟨w,rfl⟩
 let x:eO (i,j):=(pullback.fst (eQ i j) (eQ i k)).base w
 let y:eO (i,k):=(pullback.snd (eQ i j) (eQ i k)).base w
 have w5:(eQ i j).base x=(eQ i k).base y:=by
   change ((pullback.fst (eQ i j) (eQ i k)≫eQ i j).base w) =((pullback.snd (eQ i j) (eQ i k)≫eQ i k).base w)
   rw [pullback.condition]
 change (eQ j i).base ((eR i j).base x)∈range (eQ j k).base
 have q0:∀{A:Type} [aU A] (d:A) (p:Spec (.of A)),
    p∈range (Spec.map (ofHom (H A (Away d)))).base↔d∉p.asIdeal:=fun {A} _ d p=>by
   change p∈range (comap (H A (Away d)))↔_
   rw [localization_away_comap_range (Away d) d];rfl
 by_cases hjk:j=k
 · subst hjk
   have hid:range (eQ j j).base=Set.univ:=by fin_cases j <;> exact Set.range_id
   rw [hid];trivial
 by_cases hij:i=j
 · subst hij
   have ht:(eR i i).base x=x:=by fin_cases i <;> rfl
   rw [ht,w5];exact⟨y,rfl⟩
 by_cases hik:i=k
 · subst hik;exact⟨(eR i j).base x,rfl⟩
 have u4:dG (H cc df c5) =
    H cc df c5*(invSelf v2)^4:=by
   set u:df:=invSelf v2
   have hu:H cc df v2*u=1:=mul_invSelf v2
   simp only [c5,dG,cY,br,bs,bt,bv,bw,cn,cp]
   set a0:=H cc df v0
   set a2:=H cc df v2
   have hp:∀{R:Type} [aU R] (b0 b2 w:R),b2*w=1 →
      b0*w*(1+w-b0*w)*((b0*w)^2-w) =b0*(1+b2-b0)*(b0^2-b2)*w^4:=fun b0 b2 w hw=>by
    calc
     b0*w*(1+w-b0*w)*((b0*w)^2-w)
       = b0*w*(b2*w+w-b0*w)*((b0*w)^2-(b2*w)*w):=by rw [hw];ring
      _ = b0*(1+b2-b0)*(b0^2-b2)*w^4:=by ring
   exact hp a0 a2 u hu
 have u5:dG (H cc df c6) =
    H cc df c6*(invSelf v2)^4:=by
   set u:df:=invSelf v2
   have hu:H cc df v2*u=1:=mul_invSelf v2
   simp only [c6,dG,cY,br,bs,bt,bv,bw,co,cp]
   set a1:=H cc df v1
   set a2:=H cc df v2
   have hp:∀{R:Type} [aU R] (b1 b2 w:R),b2*w=1 →
      b1*w*(1+w+b1*w)*((b1*w)^2-w) =b1*(1+b2+b1)*(b1^2-b2)*w^4:=fun b1 b2 w hw=>by
    calc
     b1*w*(1+w+b1*w)*((b1*w)^2-w)
       = b1*w*(b2*w+w+b1*w)*((b1*w)^2-(b2*w)*w):=by rw [hw];ring
      _ = b1*(1+b2+b1)*(b1^2-b2)*w^4:=by ring
   exact hp a1 a2 u hu
 have q4:=fl
 have q5:=fm
 have q6:=fo
 have q7:=fp
 have q8:=fh
 have q9:=fi
 have u0:=fj
 have u2:=fk
 have u3:∀(s:Fin 3),s=0∨s=2->∀(q:eO (1,2)),
    H cc A1 (MvPolynomial.X s)∉((eQ 1 2).base q).asIdeal↔H cc A2 (MvPolynomial.X s)∉((eQ 2 1).base ((eR 1 2).base q)).asIdeal:=by
   intro s hs q
   have u9:IsUnit (H cc (Away (dO*dX)) v1):=
    by
      have w1:IsUnit (H cc (Away (dO*dX))
        (dO*(v1*(v0+v2-v1)*(v1^2-v0*v2)))):=
       O (dO*dX)
      rw [br,br,br] at w1
      exact bh (bh (bi w1))
   let u1:=(ek dO dX).symm u9.unit⁻¹.val
   have w4:(eJ (H A1 (Away (H cc A1 dW))
       (H cc A1 (MvPolynomial.X s))) :
       Away (H cc A2 dX)) =
      H A2 (Away (H cc A2 dX))
       (H cc A2 (MvPolynomial.X s))*u1:=by
    apply (ek dO dX).injective
    have hL:ek dO dX (eJ
       (H A1 (Away (H cc A1 dW))
        (H cc A1 (MvPolynomial.X s)))) =
       ez (H cc _ (MvPolynomial.X s)):=
      ((ek dO dX).apply_symm_apply _).trans
       (congrArg ez (fa dN dW (MvPolynomial.X s)))
    have hR:ek dO dX
       (H A2 (Away (H cc A2 dX))
        (H cc A2 (MvPolynomial.X s))*u1) =
       H cc (Away (dO*dX)) (MvPolynomial.X s)*u9.unit⁻¹.val:=by
      rw [br,fa dO dX]
      exact congrArg (_ * ·) ((ek dO dX).apply_symm_apply _)
    rw [hL,hR,fe _ u9]
    rcases hs with rfl | rfl
    · exact cn _ _ _
    · exact cp _ _ _
   have hu:IsUnit (eJ.symm u1):=((Units.isUnit u9.unit⁻¹).map _).map _
   rw [not_iff_not]
   change H A1 (Away (H cc A1 dW))
      (H cc A1 (MvPolynomial.X s))∈q.asIdeal↔
    eJ.symm (H A2 (Away (H cc A2 dX))
      (H cc A2 (MvPolynomial.X s)))∈q.asIdeal
   have w2:=(eJ.symm_apply_apply _).symm.trans ((congrArg eJ.symm w4).trans (br eJ.symm _ _))
   rw [w2]
   exact q.isPrime.mul_mem_iff_mem_or_mem.trans
    (or_iff_left fun hm=>q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hm hu))
 have u6:∀(q:Spec (.of dm)),
    db∉((eQ 0 3).base q).asIdeal->db∉((eQ 3 0).base ((eR 0 3).base q)).asIdeal:=by
   intro q w0 hm
   apply w0
   change dn db∈q.asIdeal
   have q2:dL (dn db)∈q.asIdeal:=hm
   have :Algebra.IsIntegral dm df:=dq
   have :(q.asIdeal:aY dm).IsPrime:=q.isPrime
   obtain⟨P,-,w3,q3⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
    (R:=dm) (S:=df) (q.asIdeal:aY dm) (⊥ : aY df)
    (fun x hx=>by have :x=0:=Subtype.ext (Ideal.mem_bot.mp hx);exact this▸q.asIdeal.zero_mem)
   rw [←q3,mem_comap] at q2 ⊢
   change dG (H cc df c5)∈P at q2
   rw [u4] at q2
   have hu:IsUnit ((invSelf (S:=df) v2)^4):=(IsUnit.of_mul_eq_one_right _ (mul_invSelf (S:=df) v2)).pow 4
   exact (w3.mul_mem_iff_mem_or_mem.mp q2).resolve_right fun h=>w3.ne_top (P.eq_top_of_isUnit_mem h hu)
 have u7:∀(q:Spec (.of dm)),
    dc∉((eQ 0 3).base q).asIdeal->dc∉((eQ 3 0).base ((eR 0 3).base q)).asIdeal:=by
   intro q w0 hm
   apply w0;change dn dc∈q.asIdeal
   have q2:dL (dn dc)∈q.asIdeal:=hm
   have :Algebra.IsIntegral dm df:=dq
   have :(q.asIdeal:aY dm).IsPrime:=q.isPrime
   obtain⟨P,-,w3,q3⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
    (R:=dm) (S:=df) (q.asIdeal:aY dm) (⊥ : aY df)
    (fun x hx=>by have :x=0:=Subtype.ext (Ideal.mem_bot.mp hx);exact this▸q.asIdeal.zero_mem)
   rw [←q3,mem_comap] at q2 ⊢
   change dG (H cc df c6)∈P at q2
   rw [u5] at q2
   have hu:IsUnit ((invSelf (S:=df) v2)^4):=(IsUnit.of_mul_eq_one_right _ (mul_invSelf (S:=df) v2)).pow 4
   exact (w3.mul_mem_iff_mem_or_mem.mp q2).resolve_right fun h=>w3.ne_top (P.eq_top_of_isUnit_mem h hu)
 have q1:(eQ i j).base x∈range (eQ i k).base:=by rw [w5];exact⟨y,rfl⟩
 have u8:∀{a b:Fin 4} (q:eO (a,b)),(eR b a).base ((eR a b).base q)=q:=
   fun {a b} q=>by change ((eR a b≫eR b a).base q)=q;rw [eT];rfl
 fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
 ·
   exact (q0 _ _).mpr ((q8 x).mp ((q0 _ _).mp q1))
 ·
   exact (q0 _ _).mpr ((q4 x).mp ((Set.ext_iff.mp dF _).mp q1))
 ·
   exact (q0 _ _).mpr ((q9 x).mp ((q0 _ _).mp q1))
 ·
   exact (q0 _ _).mpr ((q5 x).mp ((Set.ext_iff.mp dF _).mp q1))
 ·
   exact (q0 _ _).mpr (u6 x ((q0 _ _).mp q1))
 ·
   exact (q0 _ _).mpr (u7 x ((q0 _ _).mp q1))
 ·
   refine (q0 _ _).mpr ((q8 ((eR 1 0).base x)).mpr ?_)
   rw [u8];exact (q0 _ _).mp q1
 ·
   change _∈range (Spec.map (ofHom dn.toRingHom)).base
   rw [dF];refine (q4 ((eR 1 0).base x)).mpr ?_
   rw [u8];exact (q0 _ _).mp q1
 ·
   exact (q0 _ _).mpr ((u3 0 (Or.inl rfl) x).mp ((q0 _ _).mp q1))
 ·
   exact (q0 _ _).mpr ((u3 2 (Or.inr rfl) x).mp ((q0 _ _).mp q1))
 ·
   change _∈range (Spec.map (ofHom dn.toRingHom)).base
   rw [dF];refine (q6 ((eR 1 3).base x)).mpr ?_
   rw [u8];exact (q0 _ _).mp q1
 ·
   refine (q0 _ _).mpr ((u0 ((eR 1 3).base x)).mpr ?_)
   rw [u8];exact (q0 _ _).mp q1
 ·
   refine (q0 _ _).mpr ((q9 ((eR 2 0).base x)).mpr ?_)
   rw [u8];exact (q0 _ _).mp q1
 ·
   change _∈range (Spec.map (ofHom dn.toRingHom)).base
   rw [dF];refine (q5 ((eR 2 0).base x)).mpr ?_
   rw [u8];exact (q0 _ _).mp q1
 ·
   refine (q0 _ _).mpr ((u3 0 (Or.inl rfl) ((eR 2 1).base x)).mpr ?_)
   rw [u8];exact (q0 _ _).mp q1
 ·
   refine (q0 _ _).mpr ((u3 2 (Or.inr rfl) ((eR 2 1).base x)).mpr ?_)
   rw [u8];exact (q0 _ _).mp q1
 ·
   change _∈range (Spec.map (ofHom dn.toRingHom)).base
   rw [dF];refine (q7 ((eR 2 3).base x)).mpr ?_
   rw [u8];exact (q0 _ _).mp q1
 ·
   refine (q0 _ _).mpr ((u2 ((eR 2 3).base x)).mpr ?_)
   rw [u8];exact (q0 _ _).mp q1
 ·
   exact (q0 _ _).mpr (u6 x ((q0 _ _).mp q1))
 ·
   exact (q0 _ _).mpr (u7 x ((q0 _ _).mp q1))
 ·
   exact (q0 _ _).mpr ((q6 x).mp ((Set.ext_iff.mp dF _).mp q1))
 ·
   exact (q0 _ _).mpr ((u0 x).mp ((q0 _ _).mp q1))
 ·
   exact (q0 _ _).mpr ((q7 x).mp ((Set.ext_iff.mp dF _).mp q1))
 ·
   exact (q0 _ _).mpr ((u2 x).mp ((q0 _ _).mp q1))
def ovT' (i j k:Fin 4) :
  pullback (eQ i j) (eQ i k)⟶pullback (eQ j k) (eQ j i):=by
 have :=eS j k
 refine pullback.lift
  (IsOpenImmersion.lift (eQ j k) (pullback.fst (eQ i j) (eQ i k)≫eR i j≫eQ j i)
   (fq i j k))
  (pullback.fst (eQ i j) (eQ i k)≫eR i j) ?_
 exact IsOpenImmersion.lift_fac (eQ j k) _ _
lemma fr (i j k:Fin 4) :
  ovT' i j k≫pullback.snd (eQ j k) (eQ j i) =pullback.fst (eQ i j) (eQ i k)≫eR i j:=
 pullback.lift_snd _ _ _
lemma fs {D:Type} [aU D] (q6:IsDomain D)
  {W Z:aL} (ιW:W⟶Spec (.of D)) [aG ιW]
  (ιZ:Z⟶Spec (.of D)) [aG ιZ]
  (g:W⟶Z) (α : D→+*cd)
  (hα_mem:∀(U:(Spec (.of D)).Opens),U.1.Nonempty →
    (Spec.map (ofHom α)).base
     (⟨⊥,isPrime_bot⟩: aP cd)∈U.1)
  (q7:∀(η : Spec (.of cd)⟶W),η≫ιW=Spec.map (ofHom α)->η≫g≫ιZ = η≫ιW) :
  g≫ιZ = ιW:=by
 let ηD:Spec (.of cd)⟶Spec (.of D):=Spec.map (ofHom α)
 have q0:∀{B:Type} [aU B] (jB:Spec (.of B)⟶W) [aG jB],
    jB≫g≫ιZ=jB≫ιW:=by
  intro B _ jB _
  by_cases hne:aH (Spec (.of B))
  · have q8:(range (jB≫ιW).base).Nonempty:=Set.range_nonempty _
    have hmem : ηD.base (⟨⊥,isPrime_bot⟩: aP cd)∈range (jB≫ιW).base:=hα_mem ⟨_,(jB≫ιW).isOpenEmbedding.isOpen_range⟩ q8
    have q9:range ηD.base⊆range (jB≫ιW).base:=by
     rintro _ ⟨pt,rfl⟩
     have :pt=(⟨⊥,isPrime_bot⟩: aP cd):=
      PrimeSpectrum.ext (Ideal.ext fun x=>⟨fun hx=>Classical.byContradiction fun hx0=>
       pt.isPrime.ne_top (pt.asIdeal.eq_top_of_isUnit_mem hx (mk0 x hx0)),
       fun hx=>(Ideal.mem_bot.mp hx)▸pt.asIdeal.zero_mem⟩)
     rwa [this]
    let ηB:Spec (.of cd)⟶Spec (.of B):=IsOpenImmersion.lift (jB≫ιW) ηD q9
    have hηB_fac : ηB≫jB≫ιW = ηD:=IsOpenImmersion.lift_fac _ _ _
    have hηB_inj:Injective (Spec.preimage ηB).hom:=by
     intro b1 b2 heq
     let b:=b1-b2
     have hb0:(Spec.preimage ηB).hom b=0:=by
      simp only [b,bt,heq,bN]
     suffices hb:b=0 from sub_eq_zero.mp hb
     have :IsDomain D:=q6
     have :IsReduced (Spec (.of D)):=inferInstance
     have :IsReduced (Spec (.of B)):=isReduced_of_isOpenImmersion (jB≫ιW)
     have :IsReduced B:=⟨fun x ⟨n,hxn⟩=>by
      let eB:=(ΓSpecIso (.of B)).commRingCatIsoToRingEquiv
      exact eB.symm.injective ((IsNilpotent.eq_zero ⟨n,by
       rw [←bv,hxn,bx]⟩).trans (bx eB.symm).symm)⟩
     have u0:∀ p:Spec (.of B),b∈p.asIdeal:=by
      intro p
      by_contra u1
      have q2:IsOpen (basicOpen b).1:=(basicOpen b).isOpen
      have u2:((jB≫ιW).base '' (basicOpen b).1).Nonempty:= ⟨(jB≫ιW).base p,⟨p,u1,rfl⟩⟩
      have q1 : ηD.base (⟨⊥,isPrime_bot⟩: aP cd)∈
        (jB≫ιW).base '' (basicOpen b).1:=
       hα_mem ⟨(jB≫ιW).base '' (basicOpen b).1,(jB≫ιW).isOpenEmbedding.isOpenMap _ q2⟩ u2
      obtain⟨q,u3,u4⟩:=q1
      have hq : ηB.base (⟨⊥,isPrime_bot⟩: aP cd)=q:=
       (jB≫ιW).isOpenEmbedding.injective
        ((congrArg (fun m=>m.base (⟨⊥,isPrime_bot⟩: aP cd)) hηB_fac).trans u4.symm)
      rw [←hq] at u3
      have q3:Spec.map (Spec.preimage ηB) = ηB:=Spec.map_preimage ηB
      rw [←q3] at u3
      have q4:b∈((Spec.map (Spec.preimage ηB)).base
        (⟨⊥,isPrime_bot⟩: aP cd)).asIdeal:=by
       change (Spec.preimage ηB).hom b∈(⊥ : aY cd)
       rw [mem_bot];exact hb0
      exact u3 q4
     have u5:b∈nilradical B:=by
      rw [nilradical_eq_sInf,Ideal.mem_sInf]
      rintro I hIp;exact u0 ⟨I,hIp⟩
     exact IsNilpotent.eq_zero u5
    have h1:Spec.map (Spec.preimage (jB≫g≫ιZ))=jB≫g≫ιZ:=Spec.map_preimage _
    have h2:Spec.map (Spec.preimage (jB≫ιW))=jB≫ιW:=Spec.map_preimage _
    rw [←h1,←h2];congr 1;ext r
    apply hηB_inj
    have q5:=congrArg (fun m=>(Spec.preimage m).hom r) (q7 (ηB≫jB) (by simpa only [assoc] using hηB_fac))
    have hL:(Spec.preimage ((ηB≫jB)≫g≫ιZ)).hom r =
      (Spec.preimage ηB).hom ((Spec.preimage (jB≫g≫ιZ)).hom r):=by
     rw [assoc ηB jB,Spec.preimage_comp];rfl
    have hR:(Spec.preimage ((ηB≫jB)≫ιW)).hom r =
      (Spec.preimage ηB).hom ((Spec.preimage (jB≫ιW)).hom r):=by
     rw [assoc ηB jB,Spec.preimage_comp];rfl
    exact hL.symm.trans (q5.trans hR)
  · have :IsEmpty (Spec (.of B)):=not_nonempty_iff.mp hne
    exact isInitialOfIsEmpty.hom_ext _ _
 let cov:=W.openCoverOfIsOpenCover (fun (U:W.affineOpens)=>U.1) (by
  apply le_antisymm bU;intro x _
  rw [mem_iSup]
  obtain⟨U,hUa,hxU,_⟩:=Opens.isBasis_iff_nbhd.mp
    W.isBasis_affineOpens (show x∈(⊤ : W.Opens) from trivial)
  exact⟨⟨U,hUa⟩,hxU⟩)
 refine Scheme.Cover.hom_ext cov _ _ fun U=> ?_
 have :IsAffine U.1.toScheme:=U.2
 let e:Spec Γ(W,U.1)≅U.1.toScheme:=U.2.isoSpec.symm
 have :aG (e.hom≫U.1.ι):=inferInstance
 change U.1.ι≫g≫ιZ=U.1.ι≫ιW
 rw [←cancel_epi e.hom]
 simpa only [assoc] using q0 (e.hom≫U.1.ι)
lemma ft (i:Fin 4) {U:Set (eN i)} (hU:IsOpen U)
  {p:eN i} (hp:p∈U) :
  ∃ d:dY i,p∈(basicOpen d).1∧(basicOpen d).1⊆U:=by
 fin_cases i <;>
  (obtain⟨_,⟨d,rfl⟩,hpd,hdU⟩:=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
   exact⟨d,hpd,hdU⟩)
lemma fu (i:Fin 4) (d:dY i) :
  IsOpen ((basicOpen d).1:Set (eN i)):=by
 fin_cases i <;> exact (basicOpen d).isOpen
lemma fv (i j:Fin 4) (e:eA i j) :
  IsCompact ((basicOpen e).1:Set (eO (i,j))):=by
 fin_cases i <;> fin_cases j <;> exact PrimeSpectrum.isCompact_basicOpen e
lemma fw (i j k:Fin 4) :
  ovT' i j k≫ovT' j k i≫ovT' k i j = 𝟙 (pullback (eQ i j) (eQ i k)):=by
 have :=eS i j
 have :=eS i k
 let P:=pullback (eQ i j) (eQ i k)
 let ιP:P⟶eN i:=pullback.fst (eQ i j) (eQ i k)≫eQ i j
 have :aG ιP:=inferInstance
 have :Mono ιP:=inferInstance
 rw [←cancel_mono ιP,id_comp]
 let α : dY i→+*cd:=(ec i).toRingHom
 have hα_inj:Injective α:=ef i
 have :IsDomain (dY i):=d5 i
 have hα_mem:∀(U:(eN i).Opens),U.1.Nonempty →
   (Spec.map (ofHom α)).base (⟨⊥,isPrime_bot⟩: aP cd)∈U.1:=by
  intro U ⟨p,hp⟩
  have q8:(Spec.map (ofHom α)).base (⟨⊥,isPrime_bot⟩: aP cd) =
    ⟨⊥,isPrime_bot⟩:=by
   apply PrimeSpectrum.ext;ext r;change α r=0↔r=0
   exact⟨fun h=>hα_inj (by rwa [bx]),fun h=>by rw [h,bx]⟩
  rw [q8]
  obtain⟨d,hpd,hdU⟩:=ft i U.2 hp
  exact hdU fun hd0:d∈(⊥ : aY (dY i))=>hpd (by rw [Ideal.mem_bot.mp hd0];exact p.asIdeal.zero_mem)
 have q9:IsDomain (dY i):=d5 i
 refine fs q9 ιP ιP
  (ovT' i j k≫ovT' j k i≫ovT' k i j) α hα_mem fun η hη=>by
  have u5:∀(a b c:Fin 4) (ξ : Spec (.of cd)⟶pullback (eQ a b) (eQ a c)),
    Spec.preimage (ξ≫ovT' a b c≫pullback.fst (eQ b c) (eQ b a)≫eQ b c) =ofHom (ec b).toRingHom →
    True:=fun _ _ _ _ _=>trivial
  have q1:∀(a b c:Fin 4) (ξ : Spec (.of cd)⟶pullback (eQ a b) (eQ a c))
    (ψ : cd→+*cd),
    (Spec.preimage (ξ≫pullback.fst (eQ a b) (eQ a c)≫eQ a b)).hom =ψ.comp (ec a).toRingHom →
    (Spec.preimage ((ξ≫ovT' a b c)≫pullback.fst (eQ b c) (eQ b a)≫eQ b c)).hom =ψ.comp (ec b).toRingHom:=by
   intro a b c ξ ψ hξ
   have q5:pullback.fst (eQ b c) (eQ b a)≫eQ b c =pullback.snd (eQ b c) (eQ b a)≫eQ b a:=pullback.condition
   have u0:(ξ≫ovT' a b c)≫pullback.fst (eQ b c) (eQ b a)≫eQ b c =
     ξ≫pullback.fst (eQ a b) (eQ a c)≫eR a b≫eQ b a:=by
    rw [q5,assoc,←assoc (ovT' a b c),fr,assoc]
   rw [u0]
   let φab:eA a b→+*cd:=(Spec.preimage (ξ≫pullback.fst (eQ a b) (eQ a c))).hom
   have hφ_inc : φab.comp (eE a b).toRingHom = ψ.comp (ec a).toRingHom:=by
    rw [←hξ];refine a7 fun r=> ?_
    have u1:Spec.preimage (ξ≫pullback.fst (eQ a b) (eQ a c)≫eQ a b) =
       Spec.preimage (eQ a b)≫Spec.preimage (ξ≫pullback.fst (eQ a b) (eQ a c)):=by
     rw [←assoc,Spec.preimage_comp]
    have q7:Spec.preimage (eQ a b)=ofHom (eE a b).toRingHom:=Spec.preimage_map _
    rw [a5,u1,q7];rfl
   have hφ_eq : φab = ψ.comp (e6 a b).toRingHom:=by
    have q2:∀{A:Type} [aU A] [aV ℂ A] (d:A)
       (g1 g2:Away d→+*cd),
       g1.comp (H A _)=g2.comp (H A _)->g1=g2:=
     fun d _ _ h=>a9 (powers d) h
    have q3:∀(g1 g2:dm→+*cd),
       g2 (dn cB)≠0 →
       g1.comp dn.toRingHom=g2.comp dn.toRingHom->g1=g2:=by
     intro g1 g2 hne hg;ext u
     obtain⟨p,⟨_,m,rfl⟩,q7⟩:=IsLocalization.exists_mk'_eq (powers v2) u.1
     have hpq:p*ct^m∈cl:=by
       rw [cm]
       have u2:H cc df (p*ct^m) =
           u.1*H cc df (cv^m):=by
         rw [←q7,bC (mk' _ _ _),IsLocalization.mul_mk'_eq_mk'_of_mul]
         symm;rw [IsLocalization.mk'_eq_iff_eq_mul];dsimp only;rw [←br]
         congr 1;simp only [cv];ring
       exact ba dg
         (Submonoid.powers_le.mpr (bd bb)) (by
           rw [←dj,←dk,u2,br,br,
            show dh u.1=di u.1 from u.2,
            dj,dk,bv cj,bv ck,cx,cy,bv])
     have q6:u*(dn cB)^m=dn ⟨p*ct^m,hpq⟩:=by
       apply Subtype.ext
       change u.1*(H cc df cv)^m =H cc df (p*ct^m)
       rw [←q7,←bv,bC (mk' _ _ _),IsLocalization.mul_mk'_eq_mk'_of_mul,IsLocalization.mk'_eq_iff_eq_mul];dsimp only;rw [←br]
       congr 1;simp only [cv];ring
     apply bj (bo m hne)
     have u3:g1 (dn cB)=g2 (dn cB):=a6 hg cB
     calc
      g1 u*g2 (dn cB)^m
         = g1 (u*(dn cB)^m):=by rw [br,bv,u3]
       _ = g2 (u*(dn cB)^m):=by rw [q6];exact a6 hg _
       _ = g2 u*g2 (dn cB)^m:=by rw [br,bv]
    have q0:(ψ.comp (e6 a b).toRingHom).comp (eE a b).toRingHom =
       ψ.comp (ec a).toRingHom:=by
     rw [RingHom.comp_assoc];congr 1
     exact congrArg AlgHom.toRingHom (e7 a b)
    have q4 : φab.comp (eE a b).toRingHom =
       (ψ.comp (e6 a b).toRingHom).comp (eE a b).toRingHom:=
     hφ_inc.trans q0.symm
    fin_cases a <;> fin_cases b
    all_goals
     first
     | exact q4
     | exact q2 _ _ _ q4
     | (refine q3 _ _ ?_ q4
        intro h0
        have hf1:=a6 q0 cB
        exact cE (ef _
          ((ψ.injective ((hf1.symm.trans h0).trans (bx ψ).symm)).trans (bx _).symm)))
   refine a7 fun r=> ?_
   have u1:(Spec.preimage (ξ≫pullback.fst (eQ a b) (eQ a c)≫
     eR a b≫eQ b a)).hom r = φab (eK a b (eE b a r)):=by
    have h1:Spec.preimage ((ξ≫pullback.fst (eQ a b) (eQ a c))≫eR a b≫eQ b a) =
       Spec.preimage (eR a b≫eQ b a)≫Spec.preimage (ξ≫pullback.fst (eQ a b) (eQ a c)):=Spec.preimage_comp _ _
    have h2:Spec.preimage (eR a b≫eQ b a) =
       ofHom (eE b a).toRingHom≫ofHom (eK a b).toRingHom:=by
     refine (Spec.preimage_comp _ _).trans ?_
     dsimp only [eQ,eR];rw [Spec.preimage_map,Spec.preimage_map]
    change (Spec.preimage ((ξ≫pullback.fst (eQ a b) (eQ a c))≫eR a b≫eQ b a)).hom r = _
    rw [h1,h2];rfl
   rw [u1,hφ_eq];change ψ (e6 a b (eK a b (eE b a r))) = ψ (ec b r)
   apply congrArg ψ
   exact (aZ (fg a b) (eE b a r)).trans
    (aZ (e7 b a) r)
  have h0:(Spec.preimage (η≫pullback.fst (eQ i j) (eQ i k)≫eQ i j)).hom =
    (RingHom.id cd).comp (ec i).toRingHom:=by
   change (Spec.preimage (η≫ιP)).hom = α
   rw [hη,Spec.preimage_map];rfl
  have h1:=q1 i j k η (RingHom.id cd) h0
  have h2:=q1 j k i (η≫ovT' i j k) (RingHom.id cd) h1
  have h3:=q1 k i j ((η≫ovT' i j k)≫ovT' j k i) (RingHom.id cd) h2
  have u4:Spec.preimage (η≫(ovT' i j k≫ovT' j k i≫ovT' k i j)≫ιP) =
    Spec.preimage (η≫ιP):=by
   ext r
   have h3r:=a6 h3 r
   have h0r:=a6 h0 r
   simpa only [assoc,ιP] using h3r.trans h0r.symm
  rw [←Spec.map_preimage (η≫(ovT' i j k≫ovT' j k i≫ovT' k i j)≫ιP),u4,Spec.map_preimage]
abbrev fx:GlueData where
 J:=Fin 4
 U:=eN
 V:=eO
 f:=eQ
 f_mono i j:=by have :=eS i j;infer_instance
 f_hasPullback _ _ _ :=inferInstance
 f_id i:=by
  fin_cases i <;>
   (dsimp only [eQ,eO,eN,eE,eA,dY]
    change IsIso (Spec.map (𝟙 _));rw [Spec.map_id];infer_instance)
 t:=eR
 t_id i:=by
  fin_cases i <;>
   (dsimp only [eR,eO,eK,eA]
    change Spec.map (𝟙 _) = 𝟙 _;exact Spec.map_id _)
 t':=ovT'
 t_fac:=fr
 cocycle:=fw
 f_open:=eS
abbrev fy:Scheme:=fx.glued
def fz (i:Fin 4):fx.U i⟶Spec (.of ℂ):=Spec.map (ofHom (H ℂ (dY i)))
instance xGlueData_ι_open (i:Fin 4):aG (fx.ι i):=Scheme.GlueData.ι_isOpenImmersion fx i
def fX:fy⟶Spec (.of ℂ):=
 fx.openCover.glueMorphisms fz fun i j=>by
  let q0:fx.V (i,j)≅pullback (fx.ι i) (fx.ι j):=
   Limits.IsLimit.conePointUniqueUpToIso (fx.vPullbackConeIsLimit i j)
    (Limits.limit.isLimit _)
  have hp1:q0.hom≫pullback.fst (fx.ι i) (fx.ι j)=eQ i j:=
   Limits.IsLimit.conePointUniqueUpToIso_hom_comp (fx.vPullbackConeIsLimit i j)
    (Limits.limit.isLimit _) Limits.WalkingCospan.left
  have hp2:q0.hom≫pullback.snd (fx.ι i) (fx.ι j)=eR i j≫eQ j i:=
   Limits.IsLimit.conePointUniqueUpToIso_hom_comp (fx.vPullbackConeIsLimit i j)
    (Limits.limit.isLimit _) Limits.WalkingCospan.right
  change pullback.fst (fx.ι i) (fx.ι j)≫fz i =pullback.snd (fx.ι i) (fx.ι j)≫fz j
  rw [←cancel_epi q0.hom]
  have hL:q0.hom≫pullback.fst (fx.ι i) (fx.ι j)≫fz i =eQ i j≫fz i:=by rw [←hp1,assoc]
  have hR:q0.hom≫pullback.snd (fx.ι i) (fx.ι j)≫fz j =(eR i j≫eQ j i)≫fz j:=by rw [←hp2,assoc]
  rw [hL,hR,assoc]
  change Fin 4 at i j
  refine (Spec.map_comp (ofHom (H ℂ (dY i)))
   (ofHom (eE i j).toRingHom)).symm.trans (Eq.trans ?_
   ((Spec.map_comp (ofHom (H ℂ (dY j))≫
    ofHom (eE j i).toRingHom)
    (ofHom (eK i j).toRingHom)).trans
    (congrArg (_≫ ·) (Spec.map_comp (ofHom (H ℂ (dY j)))
     (ofHom (eE j i).toRingHom)))))
  apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun c=> ?_
  change eE i j (H ℂ (dY i) c) =eK i j (eE j i (H ℂ (dY j) c))
  rw [(eE i j).commutes c,(eE j i).commutes c,(eK i j).commutes c]
lemma ι_fX (i:Fin 4):fx.ι i≫fX=fz i:=fx.openCover.ι_glueMorphisms fz _ i
instance fB:IsReduced fy:=by
 refine @isReduced_of_isReduced_stalk fy fun x=> ?_
 obtain⟨i,y,rfl⟩:=fx.ι_jointly_surjective x
 have :IsDomain (dY i):=d5 i
 have :IsReduced (fx.U i):=inferInstance
 have he:IsIso (Scheme.Hom.stalkMap (fx.ι i) y):=inferInstance
 let e:fy.presheaf.stalk ((fx.ι i).base y) ≃+* (fx.U i).presheaf.stalk y:=(asIso (Scheme.Hom.stalkMap (fx.ι i) y)).commRingCatIsoToRingEquiv
 exact⟨fun s ⟨n,hsn⟩=>e.injective (by
  rw [bx];exact IsNilpotent.eq_zero ⟨n,by rw [←bv,hsn,bx]⟩)⟩
instance fC:IrreducibleSpace fy:=by
 have u1:∀ i:Fin 4,IrreducibleSpace (Spec (.of (dY i))):=fun i=>by
  fin_cases i <;> exact PrimeSpectrum.irreducibleSpace
 have q0:∀ i:Fin 4,
   (fx.ι 0).base ⟨⊥,isPrime_bot⟩∈range (fx.ι i).base:=by
  intro i
  have hin:(⟨⊥,isPrime_bot⟩: eN 0)∈range (eQ 0 i).base:=by
   fin_cases i
   · exact⟨(⟨⊥,isPrime_bot⟩: Spec (.of A0)),rfl⟩
   · change _∈range (comap (H A0 (Away db)))
     rw [localization_away_comap_range (Away db) db]
     intro h;exact dd (congrArg Subtype.val (Ideal.mem_bot.mp h))
   · change _∈range (comap (H A0 (Away dc)))
     rw [localization_away_comap_range (Away dc) dc]
     intro h;exact de (congrArg Subtype.val (Ideal.mem_bot.mp h))
   · change _∈range (Spec.map (ofHom dn.toRingHom)).base
     rw [dF];refine Or.inl fun h=>cE (Ideal.mem_bot.mp h)
  obtain⟨z,hz⟩:=hin
  refine⟨(eQ i 0).base ((eR 0 i).base z),?_⟩
  rw [←hz]
  change ((eR 0 i≫eQ i 0≫fx.ι i).base z)=((eQ 0 i≫fx.ι 0).base z)
  rw [fx.glue_condition 0 i]
 refine {isPreirreducible_univ:= ?_,toNonempty:=⟨(fx.ι 0).base ⟨⊥,isPrime_bot⟩⟩}
 intro U1 U2 q6 u2 q8 q9
 obtain⟨x1,-,u3⟩:=q8
 obtain⟨x2,-,u4⟩:=q9
 obtain⟨i₁,y1,rfl⟩:=fx.ι_jointly_surjective x1
 obtain⟨i₂,y2,rfl⟩:=fx.ι_jointly_surjective x2
 have hη₁:(fx.ι 0).base ⟨⊥,isPrime_bot⟩∈U1:=by
  obtain⟨z,hz⟩:=q0 i₁
  have u0:z.asIdeal = ⊥:=by
   ext r;simp only [mem_bot]
   refine⟨fun hr=> ?_,fun hr=>hr▸z.asIdeal.zero_mem⟩
   by_contra hr0
   have u8:IsOpen (range (fx.ι i₁).base ∩
       (fx.ι i₁).base '' (basicOpen r).1):=
     (fx.ι i₁).isOpenEmbedding.isOpen_range.inter
       ((fx.ι i₁).isOpenEmbedding.isOpenMap _ (fu i₁ r))
   have q3:((fx.ι 0).base ⁻¹'
       ((fx.ι i₁).base '' (basicOpen r).1)).Nonempty:=by
     let u5:eO (0,i₁):=(Spec.map (ofHom (e6 0 i₁).toRingHom)).base (⟨⊥,isPrime_bot⟩: aP cd)
     refine⟨(eQ 0 i₁).base u5,(eQ i₁ 0).base ((eR 0 i₁).base u5),?_,?_⟩
     · change eK 0 i₁ (eE i₁ 0 r)∉(Ideal.comap (e6 0 i₁).toRingHom ⊥)
       rw [mem_comap,mem_bot]
       have heq:e6 0 i₁ (eK 0 i₁ (eE i₁ 0 r))=ec i₁ r:=by
        exact (aZ (fg 0 i₁) _).trans
         (aZ (e7 i₁ 0) r)
       exact fun h0=>hr0 (ef i₁ ((heq.symm.trans h0).trans (bx _).symm))
     · change ((eR 0 i₁≫eQ i₁ 0≫fx.ι i₁).base u5) =
        ((eQ 0 i₁≫fx.ι 0).base u5)
       rw [fx.glue_condition 0 i₁]
   have q1:IsOpen ((fx.ι 0).base ⁻¹'
       ((fx.ι i₁).base '' (basicOpen r).1)):=
     ((fx.ι i₁).isOpenEmbedding.isOpenMap _
       (fu i₁ r)).preimage (fx.ι 0).continuous
   obtain⟨q,hq⟩:=q3
   obtain⟨d,hqd,q2⟩:=ft 0 q1 hq
   have q4:(⟨⊥,isPrime_bot⟩: eN 0)∈
       (fx.ι 0).base ⁻¹' ((fx.ι i₁).base '' (basicOpen r).1):=
     q2 fun u6=>hqd (by rw [Ideal.mem_bot.mp u6];exact q.asIdeal.zero_mem)
   obtain⟨z',u7,q7⟩:=q4
   rw [←hz] at q7
   exact u7 ((fx.ι i₁).isOpenEmbedding.injective q7▸hr)
  obtain⟨d,hyd,q2⟩:=ft i₁ (q6.preimage (fx.ι i₁).continuous) u3
  rw [←hz]
  exact q2 fun u6:d∈z.asIdeal=>hyd (by
   rw [u0,mem_bot] at u6;rw [u6];exact y1.asIdeal.zero_mem)
 have q5:((fx.ι i₂).base ⁻¹' (U1 ∩ U2)).Nonempty:=
  (u1 i₂).isPreirreducible_univ
   ((fx.ι i₂).base ⁻¹' U1) ((fx.ι i₂).base ⁻¹' U2)
   (q6.preimage (fx.ι i₂).continuous) (u2.preimage (fx.ι i₂).continuous)
   (by obtain⟨z,hz⟩:=q0 i₂;refine⟨z,trivial,?_⟩;change (fx.ι i₂).base z∈U1;rwa [hz])
   ⟨y2,trivial,u4⟩ |>.mono fun _ h=>h.2
 obtain⟨w,hw⟩:=q5
 exact⟨(fx.ι i₂).base w,trivial,hw⟩
instance fD:AlgebraicGeometry.IsIntegral fy:=isIntegral_of_irreducibleSpace_of_isReduced fy
instance fE:LocallyOfFiniteType fX:=by
 have :IsAffine (Spec (.of ℂ)):=inferInstance
 have :∀ i:fx.openCover.I₀,IsAffine (fx.openCover.X i):=fun i=>by
  change IsAffine (eN i);infer_instance
 refine HasRingHomProperty.of_source_openCover (P:=@LocallyOfFiniteType)
  (f:=fX) fx.openCover fun i=> ?_
 change Fin 4 at i
 have hci:LocallyOfFiniteType (fz i):=
  (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)
   (φ:=ofHom (H ℂ (dY i)))).mpr
   (RingHom.finiteType_algebraMap.mpr (d6 i))
 have :IsAffine (fx.openCover.X i):=inferInstanceAs (IsAffine (eN i))
 have hf:LocallyOfFiniteType (fx.openCover.f i≫fX):=(ι_fX i).symm▸hci
 exact HasRingHomProperty.appTop (P:=@LocallyOfFiniteType) (fx.openCover.f i≫fX) hf
instance fG:CompactSpace fy:=by
 rw [←isCompact_univ_iff]
 have q0:(Set.univ:Set fy) = ⋃ i:Fin 4,range (fx.ι i).base:=by
  ext x;simp only [Set.mem_univ,mem_iUnion,Set.mem_range,true_iff]
  obtain⟨i,y,rfl⟩:=fx.ι_jointly_surjective x;exact⟨i,y,rfl⟩
 rw [q0]
 refine isCompact_iUnion fun i=> ?_
 have :CompactSpace (fx.U i):=by fin_cases i <;> infer_instance
 exact isCompact_range (fx.ι i).continuous
instance fH:QuasiCompact fX:=
 ⟨fun U hUo _=>by
  by_cases q1:U.Nonempty
  · obtain⟨s,hs⟩:=q1
    have q0:fX.base ⁻¹' U=Set.univ:=
     Set.eq_univ_of_forall fun x=>show fX.base x∈U by
      rwa [show fX.base x=s from elim _ _]
    rw [q0];exact isCompact_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp q1,Set.preimage_empty];exact isCompact_empty⟩
instance fI:QuasiSeparated fX:=by
 have hqs:QuasiSeparatedSpace fy:=by
  rw [quasiSeparatedSpace_iff]
  intro U V hUo hUc hVo hVc
  let q0:Set (Set fy):=
   {W | ∃(i:Fin 4) (d:dY i),W=(fx.ι i).base '' (basicOpen d).1}
  have q5:∀ W∈q0,IsOpen W:=by
   rintro _ ⟨i,d,rfl⟩
   exact (fx.ι i).isOpenEmbedding.isOpenMap _ (fu i d)
  have q3:∀ W1∈q0,∀ W2∈q0,IsCompact (W1 ∩ W2):=by
   rintro _ ⟨i,d1,rfl⟩ _ ⟨j,d2,rfl⟩
   let e:eA i j:=eE i j d1*eK i j (eE j i d2)
   have heq:((fx.ι i).base '' (basicOpen d1).1) ∩
       ((fx.ι j).base '' (basicOpen d2).1) =
       (eQ i j≫fx.ι i).base ''
         (basicOpen e).1:=by
     ext x;constructor
     · rintro⟨⟨y1,q7,rfl⟩,⟨y2,q8,h₂⟩⟩
       have hmem:(fx.ι i).base y1∈range (fx.ι i).base ∩
          range (fx.ι j).base:=⟨⟨y1,rfl⟩,⟨y2,h₂⟩⟩
       obtain⟨wp,u2,_⟩:=Scheme.Pullback.exists_preimage_pullback y1 y2 h₂.symm
       let q6:fx.V (i,j)≅pullback (fx.ι i) (fx.ι j):=
         Limits.IsLimit.conePointUniqueUpToIso (fx.vPullbackConeIsLimit i j)
          (Limits.limit.isLimit _)
       have hp1:q6.inv≫eQ i j=pullback.fst (fx.ι i) (fx.ι j):=
         Limits.IsLimit.conePointUniqueUpToIso_inv_comp (fx.vPullbackConeIsLimit i j)
          (Limits.limit.isLimit _) Limits.WalkingCospan.left
       have q2:y1∈range (eQ i j).base:=
         ⟨q6.inv.base wp,(show ((q6.inv≫eQ i j).base wp) = _ from
          congrArg (fun m=>m.base wp) hp1).trans u2⟩
       obtain⟨z,rfl⟩:=q2
       have q9:(fx.ι j).base ((eQ j i).base ((eR i j).base z)) =
          (fx.ι i).base ((eQ i j).base z):=by
         change ((eR i j≫eQ j i≫fx.ι j).base z) =((eQ i j≫fx.ι i).base z)
         rw [fx.glue_condition i j]
       have q4:y2=(eQ j i).base ((eR i j).base z):=(fx.ι j).isOpenEmbedding.injective (h₂.trans q9.symm)
       subst q4
       refine⟨z,?_,rfl⟩
       change e∉z.asIdeal
       intro he
       rcases z.isPrime.mul_mem_iff_mem_or_mem.mp he with h1 | h2
       · exact q7 h1
       · exact q8 h2
     · rintro⟨z,hz,rfl⟩
       have hz1:eE i j d1∉z.asIdeal:=fun h=>hz (z.asIdeal.mul_mem_right _ h)
       have hz2:eK i j (eE j i d2)∉z.asIdeal:=
         fun h=>hz (z.asIdeal.mul_mem_left _ h)
       refine⟨⟨(eQ i j).base z,hz1,rfl⟩, ⟨(eQ j i).base ((eR i j).base z),hz2,?_⟩⟩
       change ((eR i j≫eQ j i≫fx.ι j).base z) =((eQ i j≫fx.ι i).base z)
       rw [fx.glue_condition i j]
   rw [heq]
   exact (fv i j e).image (eQ i j≫fx.ι i).continuous
  have q1:∀ W,IsOpen W->IsCompact W →
     ∃ F:aJ (Set fy),(∀ B∈F,B∈q0)∧W = ⋃ B∈F,B:=by
   intro W hWo hWc
   have u3:∀ x∈W,∃ B∈q0,x∈B∧B⊆W:=fun x hx=>by
     obtain⟨i,y,rfl⟩:=fx.ι_jointly_surjective x
     obtain⟨d,hyd,u0⟩:=ft i (hWo.preimage (fx.ι i).continuous) hx
     exact⟨_,⟨i,d,rfl⟩,⟨y,hyd,rfl⟩,Set.image_subset_iff.mpr u0⟩
   choose B u6 hxB hBW using u3
   obtain⟨F0,u1⟩:=hWc.elim_finite_subcover (fun x:W=>B x.1 x.2)
     (fun x=>q5 _ (u6 x.1 x.2))
     (fun x hx=>Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hxB x hx⟩)
   classical
   refine⟨F0.image (fun x:W=>B x.1 x.2),?_,?_⟩
   · intro S hS;obtain⟨x,_,rfl⟩:=Finset.mem_image.mp hS;exact u6 x.1 x.2
   · apply Set.Subset.antisymm
     · intro x hx
       obtain⟨y,hyF,hy⟩:=Set.mem_iUnion₂.mp (u1 hx)
       exact Set.mem_iUnion₂.mpr ⟨B y.1 y.2,Finset.mem_image_of_mem _ hyF,hy⟩
     · exact Set.iUnion₂_subset fun S hS=>by
         obtain⟨y,_,rfl⟩:=Finset.mem_image.mp hS;exact hBW y.1 y.2
  obtain⟨FU,u4,rfl⟩:=q1 U hUo hUc
  obtain⟨FV,u5,rfl⟩:=q1 V hVo hVc
  simp only [Set.iUnion_inter,Set.inter_iUnion]
  exact FV.isCompact_biUnion fun B2 h₂=>FU.isCompact_biUnion fun B1 h₁=>q3 B1 (u4 B1 h₁) B2 (u5 B2 h₂)
 exact inferInstance
open Classical in
def fJ {R:Type} [aU R] [aV ℂ R] [aS R]
  (r:Fin 4->R) (q2:∃ i,IsUnit (r i)):Spec (.of R)⟶fy:=
 if h0:IsUnit (r 0) then
  let u0:=h0.unit⁻¹.val
  let ψ : cc→ₐ[ℂ] R:=aeval ![r 1*u0,r 2*u0,r 3*u0]
  Spec.map (ofHom (ψ.comp cl.val).toRingHom)≫fx.ι 0
 else if h3:IsUnit (r 3) then
  let u3:=h3.unit⁻¹.val
  let ψ : cc→ₐ[ℂ] R:=aeval ![r 1*u3,r 2*u3,r 0*u3]
  Spec.map (ofHom (ψ.comp cl.val).toRingHom)≫fx.ι 3
 else if h1:IsUnit (r 1) then
  let u1:=h1.unit⁻¹.val
  let ψ : cc→ₐ[ℂ] R:=aeval ![r 0*u1,r 2*u1,r 3*u1]
  have hpa:IsUnit (ψ dN):=by
   have q3:r 0*u1∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h0)
   have q4:r 3*u1∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h3)
   have q1 : ψ dN=(r 0*u1+r 3*u1-1)*(1-(r 0*u1)*(r 3*u1)):=by
     simp [ψ,dN]
   have q0 : ψ dN+1∈maximalIdeal R:=by
     rw [q1]
     have :(r 0*u1+r 3*u1-1)*(1-r 0*u1*(r 3*u1))+1 =(r 0*u1)*(1+r 3*u1*(1-r 0*u1-r 3*u1))+r 3*u1:=by ring
     rw [this]
     exact Ideal.add_mem _ (aw _ _ q3) q4
   rw [←ax]
   intro hm
   exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
     ((maximalIdeal R).eq_top_of_isUnit_mem
      (by rw [show (1:R) = ψ dN+1 - ψ dN by ring];exact Ideal.sub_mem _ q0 hm) af)
  Spec.map (ofHom (cX dN ψ hpa).toRingHom)≫fx.ι 1
 else
  have h2:IsUnit (r 2):=by
   obtain⟨i,hi⟩:=q2
   fin_cases i
   · exact absurd hi h0
   · exact absurd hi h1
   · exact hi
   · exact absurd hi h3
  let u2:=h2.unit⁻¹.val
  let ψ : cc→ₐ[ℂ] R:=aeval ![r 0*u2,r 1*u2,r 3*u2]
  have hpb:IsUnit (ψ dO):=by
   have q3:r 0*u2∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h0)
   have q4:r 3*u2∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h3)
   have q1 : ψ dO=(r 0*u2+r 3*u2+1)*(1-(r 0*u2)*(r 3*u2)):=by
     simp [ψ,dO]
   have q0 : ψ dO-1∈maximalIdeal R:=by
     rw [q1]
     have :(r 0*u2+r 3*u2+1)*(1-r 0*u2*(r 3*u2))-1 =(r 0*u2)*(1-r 3*u2*(1+r 0*u2+r 3*u2))+r 3*u2:=by ring
     rw [this];exact Ideal.add_mem _ (aw _ _ q3) q4
   rw [←ax];intro hm
   exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
     ((maximalIdeal R).eq_top_of_isUnit_mem
      (by rw [show (1:R) = ψ dO-(ψ dO-1) by ring];exact Ideal.sub_mem _ hm q0) af)
  Spec.map (ofHom (cX dO ψ hpb).toRingHom)≫fx.ι 2
lemma fK {R:Type} [aU R] [aV ℂ R] [aS R]
  (r:Fin 4->R) (h0:IsUnit (r 0)) :
  fJ r ⟨0,h0⟩=
   Spec.map (ofHom
    ((aeval ![r 1*h0.unit⁻¹.val,r 2*h0.unit⁻¹.val,r 3*h0.unit⁻¹.val] :
     cc→ₐ[ℂ] R).comp cl.val).toRingHom)≫fx.ι 0:=by
 classical
 unfold fJ;rw [dif_pos h0]
lemma fM {R:Type} [aU R] [aV ℂ R] [aS R]
   (r:Fin 4->R) (h3:IsUnit (r 3)) :
   fJ r ⟨3,h3⟩=
    Spec.map (ofHom
      ((aeval ![r 1*h3.unit⁻¹.val,r 2*h3.unit⁻¹.val,r 0*h3.unit⁻¹.val] :
        cc→ₐ[ℂ] R).comp cl.val).toRingHom)≫fx.ι 3:=by
 classical
 unfold fJ
 by_cases h0:IsUnit (r 0)
 · rw [dif_pos h0]
   let u0:=h0.unit⁻¹.val
   let u3:=h3.unit⁻¹.val
   have q2:r 0*u0=1:=h0.mul_val_inv
   have hu3:r 3*u3=1:=h3.mul_val_inv
   let ψ0:cc→ₐ[ℂ] R:=aeval ![r 1*u0,r 2*u0,r 3*u0]
   let ψ3:cc→ₐ[ℂ] R:=aeval ![r 1*u3,r 2*u3,r 0*u3]
   have hψ0_v2:IsUnit (ψ0 v2):=by
    rw [show ψ0 v2=r 3*u0 from cp _ _ _];exact h3.mul (Units.isUnit h0.unit⁻¹)
   let ψ03:dm→ₐ[ℂ] R:=(cX v2 ψ0 hψ0_v2).comp dl.val
   have q0:Spec.map (ofHom (ψ0.comp cl.val).toRingHom) =
      Spec.map (ofHom ψ03.toRingHom)≫eQ 0 3:=by
    refine Eq.trans ?_ (Spec.map_comp (ofHom (eE 0 3).toRingHom)
      (ofHom ψ03.toRingHom))
    apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
    change ψ0 a.1=cX v2 ψ0 hψ0_v2 (H cc df a.1)
    exact (cY v2 ψ0 hψ0_v2 a.1).symm
   have q1:Spec.map (ofHom (ψ3.comp cl.val).toRingHom) =
      Spec.map (ofHom ψ03.toRingHom)≫eR 0 3≫eQ 3 0:=by
    refine Eq.trans ?_ ((Spec.map_comp (ofHom (eE 3 0).toRingHom≫
      ofHom (eK 0 3).toRingHom) (ofHom ψ03.toRingHom)).trans
      (congrArg (_≫ ·) (Spec.map_comp (ofHom (eE 3 0).toRingHom)
        (ofHom (eK 0 3).toRingHom))))
    apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
    change ψ3 a.1=cX v2 ψ0 hψ0_v2 (dG (H cc df a.1))
    suffices hhom : ψ3=(cX v2 ψ0 hψ0_v2).comp
        (dG.comp (aF ℂ cc df)) from aZ hhom a.1
    have q3:cX v2 ψ0 hψ0_v2 (invSelf v2)=r 0*u3:=by
      apply hψ0_v2.mul_right_inj.mp
      have hm:=congrArg (cX v2 ψ0 hψ0_v2) (mul_invSelf v2)
      rw [br,bw,cY] at hm
      rw [hm,show ψ0 v2=r 3*u0 from cp _ _ _]
      calc
       (1:R)=(r 0*u0)*(r 3*u3):=by rw [q2,hu3,bD]
        _ = r 3*u0*(r 0*u3):=by ring
    ext k;fin_cases k <;>
      simp [ψ3,ψ0,dG,cY,br,q3,v0,v1,v2]
    · calc
       r 1*u3=r 1*(u0*r 0)*u3:=by rw [bC u0,q2,bD]
        _ = r 1*u0*(r 0*u3):=by ring
    · calc
       r 2*u3=r 2*(u0*r 0)*u3:=by rw [bC u0,q2,bD]
        _ = r 2*u0*(r 0*u3):=by ring
   have hgc:eQ 0 3≫fx.ι 0=eR 0 3≫eQ 3 0≫fx.ι 3:=(fx.glue_condition 0 3).symm
   have hL:Spec.map (ofHom (ψ0.comp cl.val).toRingHom)≫fx.ι 0 =
      Spec.map (ofHom ψ03.toRingHom)≫eQ 0 3≫fx.ι 0:=
    (congrArg (· ≫fx.ι 0) q0).trans (assoc _ _ _)
   have hR:Spec.map (ofHom (ψ3.comp cl.val).toRingHom)≫fx.ι 3 =
      Spec.map (ofHom ψ03.toRingHom)≫eR 0 3≫eQ 3 0≫fx.ι 3:=
    (congrArg (· ≫fx.ι 3) q1).trans
      ((assoc _ _ _).trans (congrArg (_≫ ·) (assoc _ _ _)))
   exact hL.trans ((congrArg (_≫ ·) hgc).trans hR.symm)
 · rw [dif_neg h0,dif_pos h3]
lemma fN {R:Type} [aU R] [aV ℂ R] [aS R]
   (r:Fin 4->R) (h1:IsUnit (r 1))
   (q5:IsUnit ((aeval
     ![r 0*h1.unit⁻¹.val,r 2*h1.unit⁻¹.val,r 3*h1.unit⁻¹.val] :
     cc→ₐ[ℂ] R) dN)) :
   fJ r ⟨1,h1⟩=
     Spec.map (ofHom (cX dN
       (aeval ![r 0*h1.unit⁻¹.val,r 2*h1.unit⁻¹.val,r 3*h1.unit⁻¹.val])
       q5).toRingHom)≫fx.ι 1:=by
 let u1:=h1.unit⁻¹.val
 have u2:r 1*u1=1:=h1.mul_val_inv
 let ψ1:cc→ₐ[ℂ] R:=aeval ![r 0*u1,r 2*u1,r 3*u1]
 let φ1:A1→ₐ[ℂ] R:=cX dN ψ1 q5
 classical
 unfold fJ
 by_cases h0:IsUnit (r 0)
 · rw [dif_pos h0]
   let u0:=h0.unit⁻¹.val
   have hu0:r 0*u0=1:=h0.mul_val_inv
   let ψ0:cc→ₐ[ℂ] R:=aeval ![r 1*u0,r 2*u0,r 3*u0]
   have q6:IsUnit (φ1 (H cc A1 v0)):=by
     rw [show φ1 (H cc A1 v0)=r 0*u1 from
       (cY dN ψ1 q5 v0).trans (cn _ _ _)]
     exact h0.mul (Units.isUnit h1.unit⁻¹)
   let φ10:eA 1 0→ₐ[ℂ] R:=cX (H cc A1 v0) φ1 q6
   have q3:Spec.map (ofHom φ1.toRingHom) =
       Spec.map (ofHom φ10.toRingHom)≫eQ 1 0:=by
     refine Eq.trans ?_ (Spec.map_comp (ofHom (eE 1 0).toRingHom)
       (ofHom φ10.toRingHom))
     apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun z=> ?_
     exact (cY (H cc A1 v0) φ1 q6 z).symm
   have u4:Spec.map (ofHom (ψ0.comp cl.val).toRingHom) =
       Spec.map (ofHom φ10.toRingHom)≫eR 1 0≫eQ 0 1:=by
     refine Eq.trans ?_ ((Spec.map_comp (ofHom (eE 0 1).toRingHom≫
       ofHom (eK 1 0).toRingHom) (ofHom φ10.toRingHom)).trans
       (congrArg (_≫ ·) (Spec.map_comp (ofHom (eE 0 1).toRingHom)
         (ofHom (eK 1 0).toRingHom))))
     apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
     change ψ0 a.1 = φ10 (eF (H A0 (Away db) a))
     suffices hR:∀ p:cc,ψ0 p = φ10 ((ek dN v0).symm
         (ep (bC v0 dN) (en (H cc _ p)))) by
       exact (hR a.1).trans (congrArg (fun z=>φ10 ((ek dN v0).symm
         (ep (bC v0 dN) (en z))))
         (c4 c5 c7 c8 a)).symm
     intro p
     let u8:cc→ₐ[ℂ] R:=φ10.comp ((ek dN v0).symm.toAlgHom.comp
       ((ep (bC v0 dN)).toAlgHom.comp
         (en.toAlgHom.comp (aF ℂ cc _))))
     suffices hhom : ψ0=u8 from aZ hhom p
     let g0:Away (v0*dN)→ₐ[ℂ] R:=φ10.comp ((ek dN v0).symm.toAlgHom.comp (ep (bC v0 dN)).toAlgHom)
     have q1:∀ q:cc,g0 (H cc _ q) = ψ1 q:=fun q=>by
       change φ10 ((ek dN v0).symm (ep (bC v0 dN) (H cc _ q))) = _
       rw [e9,fb]
       exact (cY _ φ1 q6 _).trans (cY dN ψ1 q5 q)
     have q2:g0 ((eg v0 dN).unit⁻¹.val)=r 1*u0:=by
       apply q6.mul_right_inj.mp
       have hm:=congrArg g0 (eg v0 dN).mul_val_inv
       have q8:g0 (H cc _ v0) = φ1 (H cc A1 v0):=(q1 v0).trans (cY dN ψ1 q5 v0).symm
       rw [br,bw,q8] at hm
       have u6 : φ1 (H cc A1 v0)*(r 1*u0)=1:=by
         rw [show φ1 (H cc A1 v0)=r 0*u1 from
           (cY dN ψ1 q5 v0).trans (cn _ _ _)]
         calc
          r 0*u1*(r 1*u0)=(r 0*u0)*(r 1*u1):=by ring
           _ = 1:=by rw [hu0,u2,bD]
       exact hm.trans u6.symm
     have u7:∀ q:cc,u8 q=g0 (en (H cc _ q)):=fun _=>rfl
     ext k;fin_cases k <;> (rw [u7,fc];dsimp only [isValue])
     · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,cn];exact q2.symm
     · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,co,
         br,q1,q2,show ψ1 v1=r 2*u1 from co _ _ _]
       calc
        r 2*u0=r 2*(u1*r 1)*u0:=by rw [bC u1,u2,bD]
         _ = r 2*u1*(r 1*u0):=by ring
     · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,cp,
         br,q1,q2,show ψ1 v2=r 3*u1 from cp _ _ _]
       calc
        r 3*u0=r 3*(u1*r 1)*u0:=by rw [bC u1,u2,bD]
         _ = r 3*u1*(r 1*u0):=by ring
   exact (congrArg (· ≫fx.ι 0) u4).trans (Eq.trans (by simp only [assoc]) ((congrArg (Spec.map (ofHom φ10.toRingHom)≫ ·) (fx.glue_condition 1 0)).trans ((assoc _ _ _).symm.trans (congrArg (· ≫fx.ι 1) q3).symm)))
 · rw [dif_neg h0]
   by_cases h3:IsUnit (r 3)
   · rw [dif_pos h3]
     let u3:=h3.unit⁻¹.val
     have hu3:r 3*u3=1:=h3.mul_val_inv
     let ψ3:cc→ₐ[ℂ] R:=aeval ![r 1*u3,r 2*u3,r 0*u3]
     have q7:IsUnit (φ1 (H cc A1 v2)):=by
       rw [show φ1 (H cc A1 v2)=r 3*u1 from
         (cY dN ψ1 q5 v2).trans (cp _ _ _)]
       exact h3.mul (Units.isUnit h1.unit⁻¹)
     let φ13:eA 1 3→ₐ[ℂ] R:=cX (H cc A1 v2) φ1 q7
     have q3:Spec.map (ofHom φ1.toRingHom) =
         Spec.map (ofHom φ13.toRingHom)≫eQ 1 3:=by
       refine Eq.trans ?_ (Spec.map_comp (ofHom (eE 1 3).toRingHom)
         (ofHom φ13.toRingHom))
       apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun z=> ?_
       exact (cY (H cc A1 v2) φ1 q7 z).symm
     have u5:Spec.map (ofHom (ψ3.comp cl.val).toRingHom) =
         Spec.map (ofHom φ13.toRingHom)≫eR 1 3≫eQ 3 1:=by
       dsimp only [eQ,eR,eE,eK];rw [←Spec.map_comp,←Spec.map_comp];congr 1
       ext a
       change ψ3 a.1 = φ13 (eH (H A0 (Away db) a))
       suffices hR:∀ p:cc,ψ3 p = φ13 ((ek dN v2).symm
           (ep (bC v2 dN) (eu (H cc _ p)))) by
         exact (hR a.1).trans (congrArg (fun z=>φ13 ((ek dN v2).symm
         (ep (bC v2 dN) (eu z))))
         (c4 c5 c7 c8 a)).symm
       intro p
       let g:Away (v0*dN)→ₐ[ℂ] R:=
         φ13.comp ((ek dN v2).symm.toAlgHom.comp
           ((ep (bC v2 dN)).toAlgHom.comp
            ((ep (show rename (swap (0:Fin 3) 2) (v0*dN) =
              v2*dN by
             change rename (swap (0:Fin 3) 2)
              (v0*((v0+v2-1)*(1-v0*v2)))=v2*((v0+v2-1)*(1-v0*v2))
             simp only [br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring)).toAlgHom.comp
             (eo (swap 0 2) (v0*dN)).toAlgHom)))
       have q0:rename (swap (0:Fin 3) 2) (v0*dN)=v2*dN:=by
         change rename (swap (0:Fin 3) 2)
           (v0*((v0+v2-1)*(1-v0*v2)))=v2*((v0+v2-1)*(1-v0*v2))
         simp only [br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring
       have q4:∀ q:cc,g (H cc (Away (v0*dN)) q) =
           ψ1 (rename (swap (0:Fin 3) 2) q):=fun q=>by
         have h1q:=e8 (swap (0:Fin 3) 2) (v0*dN) q
         have h2q:=e9 q0 (rename (swap (0:Fin 3) 2) q)
         have h3q:=e9 (bC v2 dN) (rename (swap (0:Fin 3) 2) q)
         have h4q:=fb dN v2 (rename (swap (0:Fin 3) 2) q)
         change φ13 ((ek dN v2).symm (ep (bC v2 dN)
           (ep q0 (eo (swap 0 2) (v0*dN)
            (H cc (Away (v0*dN)) q))))) = _
         rw [h1q,h2q,h3q,h4q]
         exact (cY (H cc A1 v2) φ1 q7 _).trans
           (cY dN ψ1 q5 _)
       have q2:g ((eg v0 dN).unit⁻¹.val)=r 1*u3:=by
         apply q7.mul_right_inj.mp
         have hm:=congrArg g (eg v0 dN).mul_val_inv
         rw [br,bw,q4 v0,show rename (swap (0:Fin 3) 2) v0=v2
           by simp [v0,v2]] at hm
         have q9 : φ1 (H cc A1 v2) = ψ1 v2:=cY dN ψ1 q5 v2
         rw [q9]
         refine hm.trans (Eq.symm ?_)
         rw [show ψ1 v2=r 3*u1 from cp _ _ _]
         calc
          r 3*u1*(r 1*u3)=(r 3*u3)*(r 1*u1):=by ring
           _ = 1:=by rw [hu3,u2,bD]
       suffices hhom : ψ3=g.comp (en.toAlgHom.comp (aF ℂ cc _))
         from aZ hhom p
       refine aB fun k=> ?_
       change ψ3 (MvPolynomial.X k)=g (en (H cc _ (MvPolynomial.X k)))
       rw [fc]
       fin_cases k
       · exact (cn _ _ _).trans ((congrArg g (cn _ _ _)).trans q2).symm
       · change ψ3 v1=g (aeval _ v1)
         rw [show ψ3 v1=r 2*u3 from co _ _ _,co,
           br,q4 v1,show rename (swap (0:Fin 3) 2) v1=v1 by
            simp [v1,Equiv.swap_apply_of_ne_of_ne],q2,show ψ1 v1=r 2*u1 from co _ _ _]
         calc
          r 2*u3=r 2*(u1*r 1)*u3:=by rw [bC u1,u2,bD]
           _ = r 2*u1*(r 1*u3):=by ring
       · change ψ3 v2=g (aeval _ v2)
         rw [show ψ3 v2=r 0*u3 from cp _ _ _,cp,
           br,q4 v2,show rename (swap (0:Fin 3) 2) v2=v0 by
            simp [v0,v2],q2,show ψ1 v0=r 0*u1 from cn _ _ _]
         calc
          r 0*u3=r 0*(u1*r 1)*u3:=by rw [bC u1,u2,bD]
           _ = r 0*u1*(r 1*u3):=by ring
     dsimp only
     exact (congrArg (· ≫fx.ι 3) u5).trans
       ((assoc _ _ _).trans ((congrArg (_≫ ·) ((assoc _ _ _).trans
         (fx.glue_condition 1 3))).trans
         ((assoc _ _ _).symm.trans (congrArg (· ≫fx.ι 1) q3).symm)))
   · rw [dif_neg h3,dif_pos h1]
lemma fQ {R:Type} [aU R] [aV ℂ R] [aS R]
   (r:Fin 4->R) (h2:IsUnit (r 2))
   (q4:IsUnit ((aeval
     ![r 0*h2.unit⁻¹.val,r 1*h2.unit⁻¹.val,r 3*h2.unit⁻¹.val] :
     cc→ₐ[ℂ] R) dO)) :
   fJ r ⟨2,h2⟩=
     Spec.map (ofHom (cX dO
       (aeval ![r 0*h2.unit⁻¹.val,r 1*h2.unit⁻¹.val,r 3*h2.unit⁻¹.val])
       q4).toRingHom)≫fx.ι 2:=by
 let u2:=h2.unit⁻¹.val
 have q8:r 2*u2=1:=h2.mul_val_inv
 let ψ2:cc→ₐ[ℂ] R:=aeval ![r 0*u2,r 1*u2,r 3*u2]
 let φ2:A2→ₐ[ℂ] R:=cX dO ψ2 q4
 classical
 unfold fJ
 by_cases h0:IsUnit (r 0)
 · rw [dif_pos h0]
   let u0:=h0.unit⁻¹.val
   have hu0:r 0*u0=1:=h0.mul_val_inv
   let ψ0:cc→ₐ[ℂ] R:=aeval ![r 1*u0,r 2*u0,r 3*u0]
   have q5:IsUnit (φ2 (H cc A2 v0)):=by
     rw [show φ2 (H cc A2 v0)=r 0*u2 from
       (cY dO ψ2 q4 v0).trans (cn _ _ _)]
     exact h0.mul (Units.isUnit h2.unit⁻¹)
   let φ20:eA 2 0→ₐ[ℂ] R:=cX (H cc A2 v0) φ2 q5
   have q2:Spec.map (ofHom φ2.toRingHom) =
       Spec.map (ofHom φ20.toRingHom)≫eQ 2 0:=by
     refine Eq.trans ?_ (Spec.map_comp (ofHom (eE 2 0).toRingHom)
       (ofHom φ20.toRingHom))
     apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun z=> ?_
     exact (cY (H cc A2 v0) φ2 q5 z).symm
   have u9:Spec.map (ofHom (ψ0.comp cl.val).toRingHom) =
       Spec.map (ofHom φ20.toRingHom)≫eR 2 0≫eQ 0 2:=by
     refine Eq.trans ?_ ((Spec.map_comp (ofHom (eE 0 2).toRingHom≫
       ofHom (eK 2 0).toRingHom) (ofHom φ20.toRingHom)).trans
       (congrArg (_≫ ·) (Spec.map_comp (ofHom (eE 0 2).toRingHom)
         (ofHom (eK 2 0).toRingHom))))
     apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
     change ψ0 a.1 = φ20 (eG (H A0 (Away dc) a))
     suffices hR:∀ p:cc,ψ0 p = φ20 ((ek dO v0).symm
         (ep (bC v0 dO) (er (H cc _ p)))) by
       exact (hR a.1).trans (congrArg (fun z=>φ20 ((ek dO v0).symm
         (ep (bC v0 dO) (er z))))
         (c4 c6 c9 da a)).symm
     intro p
     let g:Away (v0*dO)→ₐ[ℂ] R:=
       φ20.comp ((ek dO v0).symm.toAlgHom.comp
         (ep (bC v0 dO)).toAlgHom)
     have q3:g ((eg v0 dO).unit⁻¹.val)=r 2*u0:=by
       apply q5.mul_right_inj.mp
       have hm:=congrArg g (eg v0 dO).mul_val_inv
       simp only [br,bw] at hm
       have q6 : φ2 (H cc A2 v0)*(r 2*u0)=1:=by
         rw [show φ2 (H cc A2 v0)=r 0*u2 from
           (cY dO ψ2 q4 v0).trans (cn _ _ _)]
         calc
          r 0*u2*(r 2*u0)=(r 0*u0)*(r 2*u2):=by ring
           _ = 1:=by rw [hu0,q8,bD]
       have u5:g (H cc _ v0) = φ2 (H cc A2 v0):=by
         change φ20 ((ek dO v0).symm
           (ep (bC v0 dO) (H cc _ v0))) = _
         rw [e9,fb];exact cY _ φ2 q5 _
       rw [u5] at hm;exact hm.trans q6.symm
     have q0:∀ q:cc,g (H cc _ q) = ψ2 q:=fun q=>by
       change φ20 ((ek dO v0).symm
         (ep (bC v0 dO) (H cc _ q))) = ψ2 q
       rw [e9,fb]
       exact (cY _ φ2 q5 _).trans (cY dO ψ2 q4 q)
     suffices hhom : ψ0=g.comp (er.toAlgHom.comp (aF ℂ cc _))
       from aZ hhom p
     ext k;fin_cases k <;> (change ψ0 _ = g (er (H cc _ _));rw [fd];dsimp only [isValue])
     · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,cn,br,q0,q3,
         show ψ2 v1=r 1*u2 from co _ _ _]
       calc
        r 1*u0=r 1*(u2*r 2)*u0:=by rw [bC u2,q8,bD]
         _ = r 1*u2*(r 2*u0):=by ring
     · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,co];exact q3.symm
     · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,cp,br,q0,q3,
         show ψ2 v2=r 3*u2 from cp _ _ _]
       calc
        r 3*u0=r 3*(u2*r 2)*u0:=by rw [bC u2,q8,bD]
         _ = r 3*u2*(r 2*u0):=by ring
   exact (congrArg (· ≫fx.ι 0) u9).trans (Eq.trans (by simp only [assoc]) ((congrArg (Spec.map (ofHom φ20.toRingHom)≫ ·) (fx.glue_condition 2 0)).trans ((assoc _ _ _).symm.trans (congrArg (· ≫fx.ι 2) q2).symm)))
 · rw [dif_neg h0]
   by_cases h3:IsUnit (r 3)
   · rw [dif_pos h3]
     let u3:=h3.unit⁻¹.val
     have hu3:r 3*u3=1:=h3.mul_val_inv
     let ψ3:cc→ₐ[ℂ] R:=aeval ![r 1*u3,r 2*u3,r 0*u3]
     have q9:IsUnit (φ2 (H cc A2 v2)):=by
       rw [show φ2 (H cc A2 v2)=r 3*u2 from
         (cY dO ψ2 q4 v2).trans (cp _ _ _)]
       exact h3.mul (Units.isUnit h2.unit⁻¹)
     let φ23:eA 2 3→ₐ[ℂ] R:=cX (H cc A2 v2) φ2 q9
     have q2:Spec.map (ofHom φ2.toRingHom) =
         Spec.map (ofHom φ23.toRingHom)≫eQ 2 3:=by
       refine Eq.trans ?_ (Spec.map_comp (ofHom (eE 2 3).toRingHom)
         (ofHom φ23.toRingHom))
       apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun z=> ?_
       exact (cY (H cc A2 v2) φ2 q9 z).symm
     have w0:Spec.map (ofHom (ψ3.comp cl.val).toRingHom) =
         Spec.map (ofHom φ23.toRingHom)≫eR 2 3≫eQ 3 2:=by
       refine Eq.trans ?_ ((Spec.map_comp (ofHom (eE 3 2).toRingHom≫
         ofHom (eK 2 3).toRingHom) (ofHom φ23.toRingHom)).trans
         (congrArg (_≫ ·) (Spec.map_comp (ofHom (eE 3 2).toRingHom)
           (ofHom (eK 2 3).toRingHom))))
       apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
       change ψ3 a.1 = φ23 (eI (H A0 (Away dc) a))
       suffices hR:∀ p:cc,ψ3 p = φ23 ((ek dO v2).symm
           (ep (bC v2 dO) (ev (H cc _ p)))) by
         exact (hR a.1).trans (congrArg (fun z=>φ23 ((ek dO v2).symm
         (ep (bC v2 dO) (ev z))))
         (c4 c6 c9 da a)).symm
       intro p
       let g:Away (v0*dO)→ₐ[ℂ] R:=
         φ23.comp ((ek dO v2).symm.toAlgHom.comp
           ((ep (bC v2 dO)).toAlgHom.comp
             ((ep (show rename (swap (0:Fin 3) 2) (v0*dO) =
                v2*dO by
               change rename (swap (0:Fin 3) 2)
                (v0*((v0+v2+1)*(1-v0*v2)))=v2*((v0+v2+1)*(1-v0*v2))
               simp only [br,bs,bt,bw,v0,v2,az,swap_apply_left,swap_apply_right];ring)).toAlgHom.comp
               (eo (swap 0 2) (v0*dO)).toAlgHom)))
       have q0:∀ q:cc,g (H cc _ q) =
           ψ2 (rename (swap 0 2) q):=fun q=>by
         change φ23 ((ek dO v2).symm (ep (bC v2 dO)
           (ep _ (eo (swap 0 2) (v0*dO) (H cc _ q))))) = _
         rw [e8,e9,e9,fb]
         exact (cY _ φ2 q9 _).trans (cY dO ψ2 q4 _)
       have q3:g ((eg v0 dO).unit⁻¹.val)=r 2*u3:=by
         apply q9.mul_right_inj.mp
         have hm:=congrArg g (eg v0 dO).mul_val_inv
         have w5:g (H cc _ v0) = φ2 (H cc A2 v2):=by
           rw [q0 v0,show rename (swap (0:Fin 3) 2) v0=v2 from
             (az _ _).trans (congrArg MvPolynomial.X (swap_apply_left 0 2))]
           exact (cY dO ψ2 q4 v2).symm
         rw [br,bw,w5] at hm
         have q6 : φ2 (H cc A2 v2)*(r 2*u3)=1:=by
           rw [show φ2 (H cc A2 v2)=r 3*u2 from
             (cY dO ψ2 q4 v2).trans (cp _ _ _)]
           calc
            r 3*u2*(r 2*u3)=(r 3*u3)*(r 2*u2):=by ring
             _ = 1:=by rw [hu3,q8,bD]
         exact hm.trans q6.symm
       suffices hhom : ψ3=g.comp (er.toAlgHom.comp (aF ℂ cc _))
         from aZ hhom p
       refine aB fun k=> ?_
       change ψ3 (MvPolynomial.X k)=g (er (H cc _ (MvPolynomial.X k)))
       rw [fd];fin_cases k
       · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,cn,
           br,q0,show rename (swap (0:Fin 3) 2) v1=v1 from
             (az _ _).trans (congrArg MvPolynomial.X
               (Equiv.swap_apply_of_ne_of_ne (fun h:(1:Fin 3)=0=>nomatch h)
                (fun h:(1:Fin 3)=2=>nomatch h))),
           show ψ2 v1=r 1*u2 from co _ _ _,q3]
         calc
          r 1*u3=r 1*(u2*r 2)*u3:=by rw [bC u2,q8,bD]
           _ = r 1*u2*(r 2*u3):=by ring
       · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,co,q3]
       · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,cp,
           br,q0,show rename (swap (0:Fin 3) 2) v2=v0 from
             (az _ _).trans (congrArg MvPolynomial.X (swap_apply_right 0 2)),
           show ψ2 v0=r 0*u2 from cn _ _ _,q3]
         calc
          r 0*u3=r 0*(u2*r 2)*u3:=by rw [bC u2,q8,bD]
           _ = r 0*u2*(r 2*u3):=by ring
     dsimp only
     exact (congrArg (· ≫fx.ι 3) w0).trans
       ((assoc _ _ _).trans ((congrArg (_≫ ·) ((assoc _ _ _).trans
         (fx.glue_condition 2 3))).trans
         ((assoc _ _ _).symm.trans (congrArg (· ≫fx.ι 2) q2).symm)))
   · rw [dif_neg h3]
     by_cases h1:IsUnit (r 1)
     · rw [dif_pos h1]
       let u1:=h1.unit⁻¹.val
       have w6:r 1*u1=1:=h1.mul_val_inv
       let ψ1:cc→ₐ[ℂ] R:=aeval ![r 0*u1,r 2*u1,r 3*u1]
       have w7:IsUnit (ψ1 dN):=by
         have hm0:r 0*u1∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h0)
         have hm3:r 3*u1∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h3)
         have w1 : ψ1 dN+1∈maximalIdeal R:=by
           simp only [ψ1,dN,br,bs,bt,bw,cn,cp]
           have :(r 0*u1+r 3*u1-1)*(1-r 0*u1*(r 3*u1))+1 =(r 0*u1)*(1+r 3*u1*(1-r 0*u1-r 3*u1))+r 3*u1:=by ring
           rw [this];exact Ideal.add_mem _ (aw _ _ hm0) hm3
         rw [←ax];intro hm
         exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
           ((maximalIdeal R).eq_top_of_isUnit_mem
             (by rw [show (1:R) = ψ1 dN+1 - ψ1 dN by ring];exact Ideal.sub_mem _ w1 hm) af)
       let φ1:A1→ₐ[ℂ] R:=cX dN ψ1 w7
       have u6:IsUnit (φ2 (H cc A2 dX)):=by
         rw [show φ2 (H cc A2 dX) = ψ2 dX from cY dO ψ2 q4 dX]
         have w8 : ψ2 dX=(r 1*u2)^4 * ψ1 dN:=by
           simp only [ψ2,ψ1,dX,dN,br,bs,bt,bv,bw,cn,co,cp]
           have h01:r 0*u2=(r 1*u2)*(r 0*u1):=by
             calc
              r 0*u2=r 0*(u1*r 1)*u2:=by rw [bC u1,w6,bD]
               _ = _ :=by ring
           have h31:r 3*u2=(r 1*u2)*(r 3*u1):=by
             calc
              r 3*u2=r 3*(u1*r 1)*u2:=by rw [bC u1,w6,bD]
               _ = _ :=by ring
           rw [h01,h31];ring
         rw [w8];exact ((h1.mul (Units.isUnit h2.unit⁻¹)).pow 4).mul w7
       let φ21:eA 2 1→ₐ[ℂ] R:=cX (H cc A2 dX) φ2 u6
       have q2:Spec.map (ofHom φ2.toRingHom) =
           Spec.map (ofHom φ21.toRingHom)≫eQ 2 1:=by
         refine Eq.trans ?_ (Spec.map_comp (ofHom (eE 2 1).toRingHom)
           (ofHom φ21.toRingHom))
         apply congrArg Spec.map;apply CommRingCat.hom_ext
         exact a7 fun z=>(cY _ φ2 u6 z).symm
       have w2:Spec.map (ofHom φ1.toRingHom) =
           Spec.map (ofHom φ21.toRingHom)≫eR 2 1≫eQ 1 2:=by
         refine Eq.trans ?_ ((Spec.map_comp (ofHom (eE 1 2).toRingHom≫
           ofHom (eK 2 1).toRingHom) (ofHom φ21.toRingHom)).trans
           (congrArg (_≫ ·) (Spec.map_comp (ofHom (eE 1 2).toRingHom)
             (ofHom (eK 2 1).toRingHom))))
         apply congrArg Spec.map;apply CommRingCat.hom_ext
         apply a9 (powers dN)
         suffices hhom : ψ1 = φ21.comp (eJ.toAlgHom.comp
             ((aF ℂ A1 (Away (H cc A1 dW))).comp
               (aF ℂ cc A1))) by
           exact a7 fun p=>(cY dN ψ1 w7 p).trans (aZ hhom p)
         have u7:IsUnit (H cc (Away (dO*dX)) v1):=by
           have w3:IsUnit (H cc (Away (dO*dX))
               (dO*(v1*(v0+v2-v1)*(v1^2-v0*v2)))):=
             O (dO*dX)
           rw [br,br,br] at w3
           exact bh (bh (bi w3))
         let u8:Away (dO*dX)→ₐ[ℂ] R:=φ21.comp (ek dO dX).symm.toAlgHom
         have q1:∀ q:cc,u8 (H cc _ q) = ψ2 q:=fun q=>by
           change φ21 ((ek dO dX).symm (H cc _ q)) = ψ2 q
           rw [fb]
           exact (cY _ φ2 u6 _).trans (cY dO ψ2 q4 q)
         have q7:u8 u7.unit⁻¹.val=r 2*u1:=by
           apply (h1.mul (Units.isUnit h2.unit⁻¹)).mul_right_inj.mp
           have hm:=congrArg u8 u7.mul_val_inv
           rw [br,bw,q1 v1,show ψ2 v1=r 1*u2 from co _ _ _] at hm
           have q6:r 1*u2*(r 2*u1)=1:=by
             calc
              r 1*u2*(r 2*u1)=(r 1*u1)*(r 2*u2):=by ring
               _ = 1:=by rw [w6,q8,bD]
           exact hm.trans q6.symm
         have u4:∀ q:cc,
             φ21 (eJ (H A1 (Away (H cc A1 dW))
               (H cc A1 q))) =
             u8 (ez (H cc _ q)):=fun q=>by
           have hd:=fa dN dW q
           exact (show φ21 (eJ (H A1 (Away (H cc A1 dW))
               (H cc A1 q))) =
             u8 (ez (ek dN dW
               (H A1 (Away (H cc A1 dW))
                (H cc A1 q)))) from rfl).trans
             (congrArg (fun t=>u8 (ez t)) hd)
         refine aB fun k=> ?_
         have w4:=(u4 (MvPolynomial.X k)).trans (congrArg u8 (fe (MvPolynomial.X k) u7))
         refine Eq.trans ?_ w4.symm
         fin_cases k
         · rw [zero_eta,show MvPolynomial.X (0:Fin 3)=v0 from rfl,cn,cn,
             br,q1,q7,show ψ2 v0=r 0*u2 from cn _ _ _]
           calc
            r 0*u1=r 0*(u2*r 2)*u1:=by rw [bC u2,q8,bD]
             _ = r 0*u2*(r 2*u1):=by ring
         · rw [mk_one,show MvPolynomial.X (1:Fin 3)=v1 from rfl,co,co,q7]
         · rw [show MvPolynomial.X (⟨2,by omega⟩: Fin 3)=v2 from rfl,cp,cp,
             br,q1,q7,show ψ2 v2=r 3*u2 from cp _ _ _]
           calc
            r 3*u1=r 3*(u2*r 2)*u1:=by rw [bC u2,q8,bD]
             _ = r 3*u2*(r 2*u1):=by ring
       dsimp only
       exact (congrArg (· ≫fx.ι 1) w2).trans
         ((assoc _ _ _).trans ((congrArg (_≫ ·) ((assoc _ _ _).trans
           (fx.glue_condition 2 1))).trans
           ((assoc _ _ _).symm.trans (congrArg (· ≫fx.ι 2) q2).symm)))
     · rw [dif_neg h1]
lemma fS {R:Type} [aU R] [aV ℂ R] [aS R]
   (r:Fin 4->R) (q1:∃ i,IsUnit (r i)) (c:R) (hc:IsUnit c) :
   fJ (fun i=>c*r i) (let ⟨i,hi⟩:=q1;⟨i,hc.mul hi⟩)=fJ r q1:=by
 have q0:∀(a b:R) (hb:IsUnit b),
     (c*a)*(hc.mul hb).unit⁻¹.val=a*hb.unit⁻¹.val:=fun a b hb=>by
   apply (hc.mul hb).mul_left_inj.mp
   rw [bB (c*a),(hc.mul hb).val_inv_mul,bD];symm
   calc
    a*hb.unit⁻¹.val*(c*b)=c*a*(hb.unit⁻¹.val*b):=by ring
     _ = c*a:=by rw [hb.val_inv_mul,bD]
 by_cases h0:IsUnit (r 0)
 · rw [fK r h0,fK _ (hc.mul h0)]
   simp only [q0 _ (r 0) h0]
 · by_cases h3:IsUnit (r 3)
   · rw [fM r h3,fM _ (hc.mul h3)]
     simp only [q0 _ (r 3) h3]
   · by_cases h1:IsUnit (r 1)
     · classical
 unfold fJ
       have q2:¬ IsUnit (c*r 0):=fun h=>h0 (bi h)
       have q3:¬ IsUnit (c*r 3):=fun h=>h3 (bi h)
       rw [dif_neg h0,dif_neg h3,dif_pos h1,dif_neg q2,dif_neg q3,dif_pos (hc.mul h1)]
       simp only [q0 _ (r 1) h1]
     · obtain⟨i,hi⟩:=q1
       have h2:IsUnit (r 2):=by
        fin_cases i <;> try contradiction
        exact hi
       classical
 unfold fJ
       have q2:¬ IsUnit (c*r 0):=fun h=>h0 (bi h)
       have q3:¬ IsUnit (c*r 3):=fun h=>h3 (bi h)
       have h1':¬ IsUnit (c*r 1):=fun h=>h1 (bi h)
       rw [dif_neg h0,dif_neg h3,dif_neg h1,dif_neg q2,dif_neg q3,dif_neg h1']
       simp only [q0 _ (r 2) h2]
lemma fT {R:Type} [aU R] [aV ℂ R] [aS R]
   (r:Fin 4->R) (q1:∃ i,IsUnit (r i)) :
   fJ r q1≫fX=Spec.map (ofHom (H ℂ R)):=by
 classical
 unfold fJ
 have q0:∀(i:Fin 4) (φ : dY i→ₐ[ℂ] R),
    (Spec.map (ofHom φ.toRingHom)≫fx.ι i)≫fX =Spec.map (ofHom (H ℂ R)):=fun i φ=>
   (assoc _ _ _).trans ((congrArg _ (ι_fX i)).trans
    ((Spec.map_comp (ofHom (H ℂ (dY i)))
     (ofHom φ.toRingHom)).symm.trans
     (congrArg Spec.map (CommRingCat.hom_ext (a7 fun c=>φ.commutes c)))))
 split_ifs with h0 h3 h1
 · exact q0 0 _
 · exact q0 3 _
 · exact q0 1 _
 · exact q0 2 _
lemma fU {R S:Type} [aU R] [aU S] [aV ℂ R] [aV ℂ S]
   [aS R] [aS S] (α : R→ₐ[ℂ] S)
   (r:Fin 4->R) (q5:∃ i,IsUnit (r i)) :
   Spec.map (ofHom α.toRingHom)≫fJ r q5 =fJ (fun i=>α (r i)) (let ⟨i,hi⟩:=q5;⟨i,hi.map α⟩):=by
 have q0:∀(b:R) (hb:IsUnit b),α hb.unit⁻¹.val=(hb.map α).unit⁻¹.val:=fun b hb=>by
   apply (hb.map α).mul_right_inj.mp
   rw [←br,hb.mul_val_inv,bw,(hb.map α).mul_val_inv]
 classical
 conv_lhs=>unfold fJ
 by_cases h0:IsUnit (r 0)
 · rw [dif_pos h0];dsimp only
   refine (assoc _ _ _).symm.trans ?_
   rw [←Spec.map_comp,
     show fJ _ _ = _ from fK (fun i=>α (r i)) (h0.map α)]
   congr 2;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
   refine aZ (show α.comp (aeval
       ![r 1*h0.unit⁻¹.val,r 2*h0.unit⁻¹.val,r 3*h0.unit⁻¹.val]) =
     aeval
       ![α (r 1)*(h0.map α).unit⁻¹.val,α (r 2)*(h0.map α).unit⁻¹.val,α (r 3)*(h0.map α).unit⁻¹.val]
     from ?_) a.1
   ext k;fin_cases k <;> simp [br,q0 (r 0) h0]
 · rw [dif_neg h0]
   by_cases h3:IsUnit (r 3)
   · rw [dif_pos h3];dsimp only
     refine (assoc _ _ _).symm.trans ?_
     rw [←Spec.map_comp,
       show fJ _ _ = _ from fM (fun i=>α (r i)) (h3.map α)]
     congr 2;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
     refine aZ (show α.comp (aeval
        ![r 1*h3.unit⁻¹.val,r 2*h3.unit⁻¹.val,r 0*h3.unit⁻¹.val]) =
       aeval
        ![α (r 1)*(h3.map α).unit⁻¹.val,α (r 2)*(h3.map α).unit⁻¹.val,α (r 0)*(h3.map α).unit⁻¹.val]
       from ?_) a.1
     ext k;fin_cases k <;> simp [br,q0 (r 3) h3]
   · rw [dif_neg h3]
     by_cases h1:IsUnit (r 1)
     · rw [dif_pos h1];dsimp only
       refine (assoc _ _ _).symm.trans ?_
       rw [←Spec.map_comp]
       have q2:IsUnit ((aeval ![α (r 0)*(h1.map α).unit⁻¹.val,
         α (r 2)*(h1.map α).unit⁻¹.val,α (r 3)*(h1.map α).unit⁻¹.val] :
         cc→ₐ[ℂ] S) dN):=by
        have q7:(aeval ![α (r 0)*(h1.map α).unit⁻¹.val,
          α (r 2)*(h1.map α).unit⁻¹.val,α (r 3)*(h1.map α).unit⁻¹.val] :
          cc→ₐ[ℂ] S) = α.comp (aeval
          ![r 0*h1.unit⁻¹.val,r 2*h1.unit⁻¹.val,r 3*h1.unit⁻¹.val]):=by
         ext k;fin_cases k <;> simp [br,q0 (r 1) h1]
        rw [q7];refine IsUnit.map α ?_
        have q8:r 0*h1.unit⁻¹.val∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h0)
        have q9:r 3*h1.unit⁻¹.val∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h3)
        rw [←ax];intro hm
        have q1:(r 0*h1.unit⁻¹.val+r 3*h1.unit⁻¹.val-1) *
          (1-r 0*h1.unit⁻¹.val*(r 3*h1.unit⁻¹.val))+1∈
          maximalIdeal R:=by
         have :(r 0*h1.unit⁻¹.val+r 3*h1.unit⁻¹.val-1) *
           (1-r 0*h1.unit⁻¹.val*(r 3*h1.unit⁻¹.val))+1 =
           (r 0*h1.unit⁻¹.val)*(1+r 3*h1.unit⁻¹.val * (1-r 0*h1.unit⁻¹.val-r 3*h1.unit⁻¹.val)) +
           r 3*h1.unit⁻¹.val:=by ring
         rw [this];exact Ideal.add_mem _ (aw _ _ q8) q9
        have u0:(r 0*h1.unit⁻¹.val+r 3*h1.unit⁻¹.val-1) *
          (1-r 0*h1.unit⁻¹.val*(r 3*h1.unit⁻¹.val))∈
          maximalIdeal R:=by
         have u1:(aeval ![r 0*h1.unit⁻¹.val,r 2*h1.unit⁻¹.val,r 3*h1.unit⁻¹.val] :
           cc→ₐ[ℂ] R) ((v0+v2-1)*(1-v0*v2))∈maximalIdeal R:=hm
         simpa only [br,bs,bt,bw,cn,cp] using u1
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
         ((maximalIdeal R).eq_top_of_isUnit_mem
          (by convert Ideal.sub_mem _ q1 u0 using 1;ring) af)
       change _ = fJ (fun i=>α (r i)) _
       rw [fN (fun i=>α (r i)) (h1.map α) q2]
       let ψR:cc→ₐ[ℂ] R:=aeval ![r 0*h1.unit⁻¹.val,r 2*h1.unit⁻¹.val,r 3*h1.unit⁻¹.val]
       let ψS:cc→ₐ[ℂ] S:=aeval ![α (r 0)*(h1.map α).unit⁻¹.val,α (r 2)*(h1.map α).unit⁻¹.val,α (r 3)*(h1.map α).unit⁻¹.val]
       have q6:∀(q3:IsUnit (ψR dN)),
         (ofHom (cX dN ψR q3).toRingHom≫ofHom α.toRingHom) =ofHom (cX dN ψS q2).toRingHom:=
        fun q3=>CommRingCat.hom_ext (a9 (powers dN)
         (a7 fun p=>by
          let fL:cc→ₐ[ℂ] S:=α.comp ((cX dN ψR q3).comp (aF ℂ cc A1))
          let fR:cc→ₐ[ℂ] S:=(cX dN ψS q2).comp (aF ℂ cc A1)
          have u2:fL=fR:=aB fun k=>by
           change α (cX dN ψR q3 (H cc A1 (MvPolynomial.X k))) =cX dN ψS q2 (H cc A1 (MvPolynomial.X k))
           rw [cY,cY]
           fin_cases k <;> simp [ψR,ψS,br,q0 (r 1) h1]
          exact aZ u2 p))
       congr 2;exact q6 _
     · rw [dif_neg h1];dsimp only
       refine (assoc _ _ _).symm.trans ?_
       rw [←Spec.map_comp]
       obtain⟨i,hi⟩:=q5
       have h2:IsUnit (r 2):=by
             fin_cases i <;> try contradiction
             exact hi
       have q4:IsUnit ((aeval ![α (r 0)*(h2.map α).unit⁻¹.val,
         α (r 1)*(h2.map α).unit⁻¹.val,α (r 3)*(h2.map α).unit⁻¹.val] :
         cc→ₐ[ℂ] S) dO):=by
        have q7:(aeval ![α (r 0)*(h2.map α).unit⁻¹.val,
          α (r 1)*(h2.map α).unit⁻¹.val,α (r 3)*(h2.map α).unit⁻¹.val] :
          cc→ₐ[ℂ] S) = α.comp (aeval
          ![r 0*h2.unit⁻¹.val,r 1*h2.unit⁻¹.val,r 3*h2.unit⁻¹.val]):=by
         ext k;fin_cases k <;> simp [br,q0 (r 2) h2]
        rw [q7];refine IsUnit.map α ?_
        have q8:r 0*h2.unit⁻¹.val∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h0)
        have q9:r 3*h2.unit⁻¹.val∈maximalIdeal R:=aw _ _ (mem_nonunits_iff.mpr h3)
        rw [←ax];intro hm
        have q1:(r 0*h2.unit⁻¹.val+r 3*h2.unit⁻¹.val+1) *
          (1-r 0*h2.unit⁻¹.val*(r 3*h2.unit⁻¹.val))-1∈
          maximalIdeal R:=by
         have :(r 0*h2.unit⁻¹.val+r 3*h2.unit⁻¹.val+1) *
           (1-r 0*h2.unit⁻¹.val*(r 3*h2.unit⁻¹.val))-1 =
           (r 0*h2.unit⁻¹.val)*(1-r 3*h2.unit⁻¹.val * (1+r 0*h2.unit⁻¹.val+r 3*h2.unit⁻¹.val)) +
           r 3*h2.unit⁻¹.val:=by ring
         rw [this];exact Ideal.add_mem _ (aw _ _ q8) q9
        have u0:(r 0*h2.unit⁻¹.val+r 3*h2.unit⁻¹.val+1) *
          (1-r 0*h2.unit⁻¹.val*(r 3*h2.unit⁻¹.val))∈
          maximalIdeal R:=by
         have u1:(aeval ![r 0*h2.unit⁻¹.val,r 1*h2.unit⁻¹.val,r 3*h2.unit⁻¹.val] :
           cc→ₐ[ℂ] R) ((v0+v2+1)*(1-v0*v2))∈maximalIdeal R:=hm
         simpa only [br,bs,bt,bw,cn,cp] using u1
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
         ((maximalIdeal R).eq_top_of_isUnit_mem
          (by convert Ideal.sub_mem _ u0 q1 using 1;ring) af)
       change _ = fJ (fun i=>α (r i)) _
       rw [fQ (fun i=>α (r i)) (h2.map α) q4]
       let ψR:cc→ₐ[ℂ] R:=aeval ![r 0*h2.unit⁻¹.val,r 1*h2.unit⁻¹.val,r 3*h2.unit⁻¹.val]
       let ψS:cc→ₐ[ℂ] S:=aeval ![α (r 0)*(h2.map α).unit⁻¹.val,α (r 1)*(h2.map α).unit⁻¹.val,α (r 3)*(h2.map α).unit⁻¹.val]
       have q6:∀(q3:IsUnit (ψR dO)),
         (ofHom (cX dO ψR q3).toRingHom≫ofHom α.toRingHom) =ofHom (cX dO ψS q4).toRingHom:=
        fun q3=>CommRingCat.hom_ext (a9 (powers dO)
         (a7 fun p=>by
          let fL:cc→ₐ[ℂ] S:=α.comp ((cX dO ψR q3).comp (aF ℂ cc A2))
          let fR:cc→ₐ[ℂ] S:=(cX dO ψS q4).comp (aF ℂ cc A2)
          have u2:fL=fR:=aB fun k=>by
           change α (cX dO ψR q3 (H cc A2 (MvPolynomial.X k))) =cX dO ψS q4 (H cc A2 (MvPolynomial.X k))
           rw [cY,cY]
           fin_cases k <;> simp [ψR,ψS,br,q0 (r 2) h2]
          exact aZ u2 p))
       congr 2;exact q6 _
lemma fV {R K:Type} [aU R] [IsDomain R] [aV ℂ R]
   [Field K] [aV R K] [IsFractionRing R K] [IsIntegrallyClosed R]
   (φ : A0→ₐ[ℂ] R):∃ ψ : cc→ₐ[ℂ] R,ψ.comp cl.val = φ:=by
 let :aV ℂ K:=a8 ((H R K).comp (H ℂ R))
 have :aK ℂ R K:=of_algebraMap_eq fun _=>rfl
 by_cases q2:∃(g:cc) (q6:cj g=0) (q7:ck g=0),φ ⟨g,q6.trans q7.symm⟩≠0
 · obtain⟨g,q6,q7,hφg⟩:=q2
   let gA:A0:=⟨g,q6.trans q7.symm⟩
   have q0:∀ p:cc,g*p∈cl:=fun p=>by
    simp only [cm,br,q6,q7,bG]
   have q3:H R K (φ gA)≠0:=fun h0=>hφg ((aQ R K) (by rwa [bx]))
   let ψK:cc→ₐ[ℂ] K:=
    {
     toFun:=fun p=>H R K (φ ⟨g*p,q0 p⟩)*(H R K (φ gA))⁻¹
     map_one':=by
      have :(⟨g*1,q0 1⟩: A0)=gA:=Subtype.ext (bD g)
      rw [this,bl q3]
     map_mul':=fun p q=>by
      have heq:(⟨g*(p*q),q0 (p*q)⟩: A0)*gA = ⟨g*p,q0 p⟩*⟨g*q,q0 q⟩:=Subtype.ext (by dsimp [gA];ring)
      have q4:=congrArg (fun z=>H R K (φ z)) heq
      simp only [br] at q4
      field_simp;linear_combination q4
     map_zero':=by
      have :(⟨g*0,q0 0⟩: A0)=0:=Subtype.ext (bF g)
      rw [this,bx,bx,bG]
     map_add':=fun p q=>by
      have :(⟨g*(p+q),q0 (p+q)⟩: A0) =⟨g*p,q0 p⟩+⟨g*q,q0 q⟩:=Subtype.ext (mul_add g p q)
      rw [this,bs,bs,bI]
     commutes':=fun c=>by
      have :(⟨g*H ℂ cc c,q0 _⟩: A0)=H ℂ A0 c*gA:=Subtype.ext (bC _ _)
      rw [this,br,br,φ.commutes c,bB,bl q3,bD];rfl}
   have hψK_A0:∀ a:A0,ψK a.1=H R K (φ a):=fun a=>by
    dsimp only [ψK,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
    have :(⟨g*a.1,q0 a.1⟩: A0)=gA*a:=rfl
    rw [this,br,br,bC (H R K (φ gA)),bB,bl q3,bD]
   have q5:∀ p:cc,∃ r:R,H R K r = ψK p:=fun p=>by
    obtain⟨Q,hQm,hQ⟩:=cU.isIntegral p
    have q8:IsIntegral R (ψK p):=⟨Q.map φ.toRingHom,hQm.map _,by
     rw [Polynomial.eval₂_map]
     have :=congrArg ψK.toRingHom hQ
     rw [Polynomial.hom_eval₂,bx] at this
     rw [←this];congr 1;exact a7 fun a=>(hψK_A0 a).symm⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp q8
   choose f hf using q5
   have q1:=aQ R K
   refine⟨{
        toFun:=f
        map_one':=q1 (by rw [hf,bw,bw])
        map_mul':=fun x y=>q1 (by rw [hf,br,br,hf,hf])
        map_zero':=q1 (by rw [hf,bx,bx])
        map_add':=fun x y=>q1 (by rw [hf,bs,bs,hf,hf])
        commutes':=fun c=>q1 (by rw [hf,ψK.commutes c];rfl)},?_⟩
   ext a;exact q1 ((hf a.1).trans (hψK_A0 a))
 · push Not at q2
   let t:R:=φ cI
   refine⟨(Polynomial.aeval t).comp cj,?_⟩
   ext a
   change Polynomial.aeval t (cj a.1) = φ a
   let d:cc:=a.1-Polynomial.aeval cF (cj a.1)
   have q9:cj d=0:=by
    dsimp only [d];rw [bt,←Polynomial.aeval_algHom_apply cj cF (cj a.1),cG,Polynomial.aeval_X_left_apply,bN]
   have u0:ck d=0:=by
    dsimp only [d];rw [bt]
    rw [←Polynomial.aeval_algHom_apply ck cF (cj a.1),cH,Polynomial.aeval_X_left_apply]
    exact sub_eq_zero.mpr a.2.symm
   have hφd : φ ⟨d,q9.trans u0.symm⟩= 0:=q2 d q9 u0
   have hda:a =⟨d,q9.trans u0.symm⟩+Polynomial.aeval cI (cj a.1):=by
    apply Subtype.ext;change a.1=d+(Polynomial.aeval cI (cj a.1)).1
    have u1:(Polynomial.aeval cI (cj a.1)).1=Polynomial.aeval cF (cj a.1):=(Polynomial.aeval_algHom_apply cl.val cI (cj a.1)).symm
    rw [u1];simp [d]
   conv_rhs=>rw [hda]
   rw [bs,hφd,zero_add,←Polynomial.aeval_algHom_apply]
lemma fW {R K:Type} [aU R] [IsDomain R] [aV ℂ R]
   [aS R] [Field K] [aV R K] [IsFractionRing R K] [IsIntegrallyClosed R]
   (β : Spec (.of R)⟶fy)
   (hβ : β≫fX=Spec.map (ofHom (H ℂ R))) :
   ∃(r:Fin 4->R) (q7:∃ i,IsUnit (r i)),β = fJ r q7:=by
 let u0:Spec (.of R):=⟨maximalIdeal R,(IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
 obtain⟨i,y,hy⟩:=fx.ι_jointly_surjective (β.base u0)
 have q8:range β.base⊆range (fx.ι i).base:=by
   rintro _ ⟨p,rfl⟩
   by_contra q9
   have q2:IsOpen (β.base ⁻¹' range (fx.ι i).base):=(fx.ι i).isOpenEmbedding.isOpen_range.preimage β.continuous
   have q3:u0∈β.base ⁻¹' range (fx.ι i).base:=⟨y,hy⟩
   obtain⟨_,⟨d,rfl⟩,hmd,q4⟩:=PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open q3 q2
   have hdu:IsUnit d:=IsLocalRing.notMem_maximalIdeal.mp hmd
   exact q9 (q4 fun hdp=>p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hdp hdu))
 let γ : Spec (.of R)⟶fx.U i:=IsOpenImmersion.lift (fx.ι i) β q8
 have hγ : γ≫fx.ι i = β:=IsOpenImmersion.lift_fac _ _ _
 let φr:dY i→+*R:=(Spec.preimage γ).hom
 have hφ_alg:∀ c:ℂ,φr (H ℂ (dY i) c)=H ℂ R c:=fun c=>by
   have hc : γ≫fz i=Spec.map (ofHom (H ℂ R)):=by
    rw [← ι_fX i,←assoc,hγ,hβ]
   have :=congrArg (fun m=>(Spec.preimage m).hom c) hc
   simpa [φr,fz,Spec.preimage_comp,Spec.preimage_map] using this
 let φ : dY i→ₐ[ℂ] R:={φr with commutes':=hφ_alg}
 have hγ_eq : γ = Spec.map (ofHom φ.toRingHom):=(Spec.map_preimage γ).symm
 fin_cases i
 · change A0→ₐ[ℂ] R at φ
   obtain⟨ψ,hψ⟩:=fV (K:=K) φ
   let pt:Fin 4->R:=![1,ψ v0,ψ v1,ψ v2]
   have q0:IsUnit (pt 0):=af
   refine⟨pt,⟨0,q0⟩,?_⟩
   refine hγ.symm.trans ((congrArg (· ≫fx.ι 0) (hγ_eq.trans ?_)).trans
    (fK pt q0).symm)
   apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
   change φ a = _;rw [←aZ hψ a]
   refine aZ (show ψ = aeval
    ![pt 1*q0.unit⁻¹.val,pt 2*q0.unit⁻¹.val,pt 3*q0.unit⁻¹.val] from ?_) a.1
   ext k;fin_cases k <;> simp [pt,v0,v1,v2]
 · change A1→ₐ[ℂ] R at φ
   let ψ : cc→ₐ[ℂ] R:=φ.comp (aF ℂ cc A1)
   have hpa:IsUnit (ψ dN):=(O (S:=A1) dN).map φ
   let pt:Fin 4->R:=![ψ v0,1,ψ v1,ψ v2]
   have q0:IsUnit (pt 1):=af
   have q1:(aeval ![pt 0*q0.unit⁻¹.val,pt 2*q0.unit⁻¹.val,
     pt 3*q0.unit⁻¹.val]:cc→ₐ[ℂ] R) = ψ:=by
    ext k;fin_cases k <;> simp [pt,v0,v1,v2]
   have q5:IsUnit ((aeval ![pt 0*q0.unit⁻¹.val,pt 2*q0.unit⁻¹.val,pt 3*q0.unit⁻¹.val]:cc→ₐ[ℂ] R) dN):=q1.symm▸hpa
   refine⟨pt,⟨1,q0⟩,?_⟩
   refine hγ.symm.trans ((congrArg (· ≫fx.ι 1) (hγ_eq.trans ?_)).trans
    (fN pt q0 q5).symm)
   apply congrArg Spec.map;apply CommRingCat.hom_ext
   exact a9 (R:=cc) (S:=A1) (powers dN)
    (a7 fun q=>(aZ q1 q).symm.trans (cY dN _ q5 q).symm)
 · change A2→ₐ[ℂ] R at φ
   let ψ : cc→ₐ[ℂ] R:=φ.comp (aF ℂ cc A2)
   have hpb:IsUnit (ψ dO):=(O (S:=A2) dO).map φ
   let pt:Fin 4->R:=![ψ v0,ψ v1,1,ψ v2]
   have q0:IsUnit (pt 2):=af
   have q1:(aeval ![pt 0*q0.unit⁻¹.val,pt 1*q0.unit⁻¹.val,
     pt 3*q0.unit⁻¹.val]:cc→ₐ[ℂ] R) = ψ:=by
    ext k;fin_cases k <;> simp [pt,v0,v1,v2]
   have q6:IsUnit ((aeval ![pt 0*q0.unit⁻¹.val,pt 1*q0.unit⁻¹.val,pt 3*q0.unit⁻¹.val]:cc→ₐ[ℂ] R) dO):=q1.symm▸hpb
   refine⟨pt,⟨2,q0⟩,?_⟩
   refine hγ.symm.trans ((congrArg (· ≫fx.ι 2) (hγ_eq.trans ?_)).trans
    (fQ pt q0 q6).symm)
   apply congrArg Spec.map;apply CommRingCat.hom_ext
   exact a9 (R:=cc) (S:=A2) (powers dO)
    (a7 fun q=>(aZ q1 q).symm.trans (cY dO _ q6 q).symm)
 · change A0→ₐ[ℂ] R at φ
   obtain⟨ψ,hψ⟩:=fV (K:=K) φ
   let pt:Fin 4->R:=![ψ v2,ψ v0,ψ v1,1]
   have q0:IsUnit (pt 3):=af
   refine⟨pt,⟨3,q0⟩,?_⟩
   refine hγ.symm.trans ((congrArg (· ≫fx.ι 3) (hγ_eq.trans ?_)).trans
    (fM pt q0).symm)
   apply congrArg Spec.map;apply CommRingCat.hom_ext;refine a7 fun a=> ?_
   change φ a = _;rw [←aZ hψ a]
   refine aZ (show ψ = aeval
    ![pt 1*q0.unit⁻¹.val,pt 2*q0.unit⁻¹.val,pt 0*q0.unit⁻¹.val] from ?_) a.1
   ext k;fin_cases k <;> simp [pt,v0,v1,v2]
lemma fY {K:Type} [Field K] [aV ℂ K]
   (a b:Fin 3->K)
   (heq:(aeval a:cc→ₐ[ℂ] K).comp cl.val =(aeval b:cc→ₐ[ℂ] K).comp cl.val) :
   a=b∨
   (∃ t:K,a=![1+t,-(1+t),t]∧b=![t,t,t^2])∨
   (∃ t:K,a=![t,t,t^2]∧b=![1+t,-(1+t),t]):=by
 let ψa:cc→ₐ[ℂ] K:=aeval a
 let ψb:cc→ₐ[ℂ] K:=aeval b
 have hA:∀ p:cc,cj p=ck p->ψa p = ψb p:=fun p hp=>aZ heq ⟨p,hp⟩
 have q3:∀(c:Fin 3->K),
     (∀ g:cc,cj g=0->ck g=0->aeval c g=0) →
     (∃ t:K,c=![1+t,-(1+t),t])∨(∃ t:K,c=![t,t,t^2]):=by
   intro c hc
   let p1:Fin 2->cc:=![v0+v1,1+v2-v0]
   let p2:Fin 2->cc:=![v0-v1,v2-v0^2]
   have hp1:∀ i,cj (p1 i)=0:=fun i=>by
     fin_cases i <;> simp only [p1,cj,ah,ai,zero_eta,mk_one,bs,bt,bw,cn,co,cp] <;> ring
   have hp2:∀ j,ck (p2 j)=0:=fun j=>by
     fin_cases j <;> simp only [p2,ck,ah,ai,zero_eta,mk_one,bt,bv,cn,co,cp] <;> ring
   have q4:∀ i j,aeval c (p1 i)*aeval c (p2 j)=0:=
     fun i j=>by
       rw [←br]
       exact hc _ (by rw [br,hp1 i,bG]) (by rw [br,hp2 j,bF])
   by_cases h1:∀ i,aeval c (p1 i)=0
   · left;refine⟨c 2,?_⟩
     have e0:c 0+c 1=0:=by simpa [p1,cn,co] using h1 0
     have e1:1+c 2-c 0=0:=by simpa [p1,cn,cp] using h1 1
     ext k;fin_cases k <;> dsimp
     · linear_combination -e1
     · linear_combination e0+e1
   · push Not at h1;obtain⟨i,hi⟩:=h1
     have h2:∀ j,aeval c (p2 j)=0:=fun j=>(mul_eq_zero.mp (q4 i j)).resolve_left hi
     right;refine⟨c 0,?_⟩
     have e0:c 0-c 1=0:=by simpa [p2,cn,co] using h2 0
     have e1:c 2-c 0^2=0:=by simpa [p2,cn,cp] using h2 1
     ext k;fin_cases k <;> dsimp
     · linear_combination -e0
     · linear_combination e1
 by_cases q0:∃ g:cc,cj g=0∧ck g=0∧ψa g≠0
 · obtain⟨g,q6,q7,hga⟩:=q0
   have hgb : ψb g = ψa g:=(hA g (q6.trans q7.symm)).symm
   left;ext k
   apply bk hga
   have hk : ψa (g*MvPolynomial.X k) = ψb (g*MvPolynomial.X k):=hA _ (by simp [br,q6,q7])
   simpa only [ψa,ψb,br,aA,hgb] using hk
 · push Not at q0
   have q2:∀ g:cc,cj g=0->ck g=0->ψb g=0:=fun g h1 h2=>by
     rw [←hA g (h1.trans h2.symm)];exact q0 g h1 h2
   have q5 : ψa cF = ψb cF:=hA cF (cG.trans cH.symm)
   rcases q3 a q0 with ⟨ta,rfl⟩ | ⟨ta,rfl⟩ <;>
     rcases q3 b q2 with ⟨tb,rfl⟩ | ⟨tb,rfl⟩
   · have q1:ta=tb:=by
       have h1 : ψa cF=ta:=by
        change aeval _ cF=ta
        rw [show (aeval ![1+ta,-(1+ta),ta]:cc→ₐ[ℂ] K) =(Polynomial.aeval ta).comp cj by ext k;fin_cases k <;> simp [cj]]
        simp [cG]
       have h2 : ψb cF=tb:=by
        change aeval _ cF=tb
        rw [show (aeval ![1+tb,-(1+tb),tb]:cc→ₐ[ℂ] K) =(Polynomial.aeval tb).comp cj by ext k;fin_cases k <;> simp [cj]]
        simp [cG]
       rwa [h1,h2] at q5
     subst q1;exact Or.inl rfl
   · have q1:ta=tb:=by
       have h1 : ψa cF=ta:=by
        change aeval _ cF=ta
        rw [show (aeval ![1+ta,-(1+ta),ta]:cc→ₐ[ℂ] K) =(Polynomial.aeval ta).comp cj by ext k;fin_cases k <;> simp [cj]]
        simp [cG]
       have h2 : ψb cF=tb:=by
        change aeval _ cF=tb
        rw [show (aeval ![tb,tb,tb^2]:cc→ₐ[ℂ] K) =(Polynomial.aeval tb).comp ck by ext k;fin_cases k <;> simp [ck]]
        simp [cH]
       rwa [h1,h2] at q5
     subst q1;exact Or.inr (Or.inl ⟨ta,rfl,rfl⟩)
   · have q1:ta=tb:=by
       have h1 : ψa cF=ta:=by
        change aeval _ cF=ta
        rw [show (aeval ![ta,ta,ta^2]:cc→ₐ[ℂ] K) =(Polynomial.aeval ta).comp ck by ext k;fin_cases k <;> simp [ck]]
        simp [cH]
       have h2 : ψb cF=tb:=by
        change aeval _ cF=tb
        rw [show (aeval ![1+tb,-(1+tb),tb]:cc→ₐ[ℂ] K) =(Polynomial.aeval tb).comp cj by ext k;fin_cases k <;> simp [cj]]
        simp [cG]
       rwa [h1,h2] at q5
     subst q1;exact Or.inr (Or.inr ⟨ta,rfl,rfl⟩)
   · have q1:ta=tb:=by
       have h1 : ψa cF=ta:=by
        change aeval _ cF=ta
        rw [show (aeval ![ta,ta,ta^2]:cc→ₐ[ℂ] K) =(Polynomial.aeval ta).comp ck by ext k;fin_cases k <;> simp [ck]]
        simp [cH]
       have h2 : ψb cF=tb:=by
        change aeval _ cF=tb
        rw [show (aeval ![tb,tb,tb^2]:cc→ₐ[ℂ] K) =(Polynomial.aeval tb).comp ck by ext k;fin_cases k <;> simp [ck]]
        simp [cH]
       rwa [h1,h2] at q5
     subst q1;exact Or.inl rfl
lemma fZ {R K:Type} [aU R] [IsDomain R] [ValuationRing R]
   [Field K] [aV R K] [IsFractionRing R K] (z:K) :
   (∃ r:R,H R K r=z)∨(∃ r:R,H R K r=z⁻¹):=by
 obtain⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (A:=R) z
 have hb0:H R K b≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
 rcases ValuationRing.cond b a with ⟨c,hbc | q0⟩
 · left;exact⟨c,by rw [eq_div_iff hb0,bC,←br,hbc]⟩
 · by_cases q1:a=0
   · exfalso;exact mem_nonZeroDivisors_iff_ne_zero.mp hb (by simpa [q1] using q0.symm)
   · right;refine⟨c,?_⟩
     have haK:H R K a≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr q1)
     rw [inv_div,eq_div_iff haK,bC,←br,q0]
lemma f1:Existence fX:=fun S=>by
 let _ :=S.commRing;let _ :=S.domain;let _ :=S.valuationRing
 let _ :=S.field;let _ :=S.algebra;let _ :=S.isFractionRing
 let _ : aV ℂ S.R:=a8 (Spec.preimage S.i₂).hom
 let _ : aV ℂ S.K:=a8 ((H S.R S.K).comp (H ℂ S.R))
 have :aK ℂ S.R S.K:=of_algebraMap_eq fun _=>rfl
 have q0:S.i₁≫fX=Spec.map (ofHom (H ℂ S.K)):=by
   rw [S.commSq.w]
   have :S.i₂=Spec.map (ofHom (H ℂ S.R)):=(Spec.map_preimage S.i₂).symm
   rw [this,←Spec.map_comp];rfl
 obtain⟨x,⟨i0,q1⟩,hx⟩:=(@fW S.K S.K _ _ _ _ _ _ (IsLocalization.of_le_isUnit (R:=S.K) (S:=aT S.K) fun _ hy=>mk0 _ (mem_nonZeroDivisors_iff_ne_zero.mp hy)) _) S.i₁ q0
 have q6:∃ m:Fin 4,x m≠0∧∀ j:Fin 4,∃ r:S.R,H S.R S.K r=x j*(x m)⁻¹:=by
   have q5:∀(s:aJ (Fin 4)),(∃ i∈s,x i≠0) →
      ∃ m∈s,x m≠0∧∀ j∈s,∃ r:S.R,H S.R S.K r=x j*(x m)⁻¹:=by
    intro s;induction s using Finset.induction_on with
    | empty=>rintro⟨_,h,_⟩;exact absurd h (Finset.notMem_empty _)
    | @insert a s _ ih=>
       intro hne
       by_cases hs:∃ i∈s,x i≠0
       · obtain⟨m,q9,q2,hm⟩:=ih hs
         by_cases q7:x a=0
         · refine⟨m,Finset.mem_insert_of_mem q9,q2,fun j hj=> ?_⟩
           rcases Finset.mem_insert.mp hj with rfl | q3
           · exact⟨0,by simp [q7]⟩
           · exact hm j q3
         · rcases fZ (R:=S.R) (x a*(x m)⁻¹) with ⟨r,hr⟩ | ⟨r,hr⟩
           · refine⟨m,Finset.mem_insert_of_mem q9,q2,fun j hj=> ?_⟩
             rcases Finset.mem_insert.mp hj with rfl | q3
             · exact⟨r,hr⟩
             · exact hm j q3
           · refine⟨a,Finset.mem_insert_self a s,q7,fun j hj=> ?_⟩
             rcases Finset.mem_insert.mp hj with rfl | q3
             · exact⟨1,by rw [bw,bl q7]⟩
             · obtain⟨rj,hrj⟩:=hm j q3
               refine⟨rj*r,?_⟩
               rw [br,hrj,hr,bO,bP,
                show x j*(x m)⁻¹*(x m*(x a)⁻¹)=x j*((x m)⁻¹*x m)*(x a)⁻¹ by ring,
                bm q2,bD]
       · push Not at hs
         obtain⟨i,hi,q8⟩:=hne
         have hia:i=a:=(Finset.mem_insert.mp hi).resolve_right fun h=>q8 (hs i h)
         subst hia
         refine⟨i,Finset.mem_insert_self i s,q8,fun j hj=> ?_⟩
         rcases Finset.mem_insert.mp hj with rfl | q3
         · exact⟨1,by rw [bw,bl q8]⟩
         · exact⟨0,by simp [hs j q3]⟩
   obtain⟨m,-,q2,hm⟩:=q5 univ ⟨i0,mem_univ _,q1.ne_zero⟩
   exact⟨m,q2,fun j=>hm j (mem_univ j)⟩
 obtain⟨m,q2,hm⟩:=q6
 choose r hr using hm
 have hrm:r m=1:=(aQ S.R S.K) (by
   rw [hr m,bw,bl q2])
 have q4:∃ j,IsUnit (r j):=⟨m,hrm▸af⟩
 refine⟨⟨fJ r q4,?_,?_⟩⟩
 · let α : S.R→ₐ[ℂ] S.K:=aF ℂ S.R S.K
   change Spec.map (ofHom α.toRingHom)≫fJ r q4=S.i₁
   rw [fU α r q4,hx]
   have hsc:(fun j=>α (r j))=(fun j=>(x m)⁻¹*x j):=by
    funext j;change H S.R S.K (r j) = _;rw [hr j,bC]
   simp_rw [hsc]
   exact fS x ⟨i0,q1⟩ (x m)⁻¹ (mk0 _ (bp q2))
 · rw [fT];exact Spec.map_preimage S.i₂
lemma f2 {K:Type} [Field K] [aV ℂ K]
   {y z:Fin 4->K} (huy:∃ i,IsUnit (y i)) (q7:∃ i,IsUnit (z i))
   (q5:fJ y huy=fJ z q7) :
   (y 0≠0->z 0≠0)∧(z 0=0->y 3≠0->z 3≠0):=by
 have :∀ i:Fin 4,aG (fx.ι i):=
   fun i=>inferInstanceAs (aG (Scheme.GlueData.ι fx i))
 have q0:∀{i j:Fin 4} {g1:dY i→ₐ[ℂ] K} {g2:dY j→ₐ[ℂ] K},
     Spec.map (ofHom g1.toRingHom)≫fx.ι i =
     Spec.map (ofHom g2.toRingHom)≫fx.ι j →
     (Spec.map (ofHom g1.toRingHom)).base (⟨⊥,isPrime_bot⟩: aP K)∈range (eQ i j).base:=by
   intro i j g1 g2 h
   let b0:aP K:=⟨⊥,isPrime_bot⟩
   obtain⟨wp,q8,_⟩:=Scheme.Pullback.exists_preimage_pullback
     ((Spec.map (ofHom g1.toRingHom)).base b0)
     ((Spec.map (ofHom g2.toRingHom)).base b0)
     (congrArg (fun m=>m.base b0) h)
   let q6:fx.V (i,j)≅pullback (fx.ι i) (fx.ι j):=
     Limits.IsLimit.conePointUniqueUpToIso (fx.vPullbackConeIsLimit i j)
       (Limits.limit.isLimit _)
   have hp1:q6.inv≫eQ i j=pullback.fst (fx.ι i) (fx.ι j):=by
     rw [Iso.inv_comp_eq]
     exact (Limits.IsLimit.conePointUniqueUpToIso_hom_comp (fx.vPullbackConeIsLimit i j)
       (Limits.limit.isLimit _) Limits.WalkingCospan.left).symm
   exact⟨q6.inv.base wp,(congrArg (fun m=>m.base wp) hp1).trans q8⟩
 refine⟨fun hy0 q2=> ?_,fun q2 hy3 q3=> ?_⟩
 · have q1:=fK y (mk0 _ hy0)
   by_cases q3:z 3≠0
   · have hm:=q0 (i:=3) (j:=0)
       ((fM z (mk0 _ q3)).symm.trans (q5.symm.trans q1))
     change _∈range (Spec.map (ofHom dn.toRingHom)).base at hm
     rw [dF] at hm
     exact hm.elim
       (fun h=>h (by change (aeval ![_,_,_]:cc→ₐ[ℂ] K) cv=0;simp [cv,q2]))
       (fun h=>h (by change (aeval ![_,_,_]:cc→ₐ[ℂ] K) cw=0;simp [cw,q2]))
   · push Not at q3
     by_cases q4:z 1≠0
     · let u1:=mk0 _ q4
       have hp:IsUnit ((aeval ![z 0*u1.unit⁻¹.val,z 2*u1.unit⁻¹.val,z 3*u1.unit⁻¹.val]:cc→ₐ[ℂ] K) dN):=by
         change IsUnit ((aeval _ : cc→ₐ[ℂ] K) ((v0+v2-1)*(1-v0*v2)));simp [q2,q3]
       have hm:=q0 (i:=1) (j:=0) ((fN z u1 hp).symm.trans (q5.symm.trans q1))
       change _∈range (comap (H A1 (Away (H cc A1 v0)))) at hm
       rw [localization_away_comap_range (Away (H cc A1 v0)) (H cc A1 v0)] at hm
       exact hm (Ideal.mem_bot.mpr ((cY dN _ hp v0).trans (by rw [cn,q2,bG])))
     · push Not at q4
       have q9:z 2≠0:=by
         obtain⟨j,hj⟩:=q7;fin_cases j
         · exact absurd q2 hj.ne_zero
         · exact absurd q4 hj.ne_zero
         · exact hj.ne_zero
         · exact absurd q3 hj.ne_zero
       let u2:=mk0 _ q9
       have hp:IsUnit ((aeval ![z 0*u2.unit⁻¹.val,z 1*u2.unit⁻¹.val,z 3*u2.unit⁻¹.val]:cc→ₐ[ℂ] K) dO):=by
         change IsUnit ((aeval _ : cc→ₐ[ℂ] K) ((v0+v2+1)*(1-v0*v2)));simp [q2,q3]
       have hm:=q0 (i:=2) (j:=0) ((fQ z u2 hp).symm.trans (q5.symm.trans q1))
       change _∈range (comap (H A2 (Away (H cc A2 v0)))) at hm
       rw [localization_away_comap_range (Away (H cc A2 v0)) (H cc A2 v0)] at hm
       exact hm (Ideal.mem_bot.mpr ((cY dO _ hp v0).trans (by rw [cn,q2,bG])))
 · have q1:=fM y (mk0 _ hy3)
   by_cases q4:z 1≠0
   · let u1:=mk0 _ q4
     have hp:IsUnit ((aeval ![z 0*u1.unit⁻¹.val,z 2*u1.unit⁻¹.val,z 3*u1.unit⁻¹.val]:cc→ₐ[ℂ] K) dN):=by
       change IsUnit ((aeval _ : cc→ₐ[ℂ] K) ((v0+v2-1)*(1-v0*v2)));simp [q2,q3]
     have hm:=q0 (i:=1) (j:=3) ((fN z u1 hp).symm.trans (q5.symm.trans q1))
     change _∈range (comap (H A1 (Away (H cc A1 v2)))) at hm
     rw [localization_away_comap_range (Away (H cc A1 v2)) (H cc A1 v2)] at hm
     exact hm (Ideal.mem_bot.mpr ((cY dN _ hp v2).trans (by rw [cp,q3,bG])))
   · push Not at q4
     have q9:z 2≠0:=by
       obtain⟨j,hj⟩:=q7;fin_cases j
       · exact absurd q2 hj.ne_zero
       · exact absurd q4 hj.ne_zero
       · exact hj.ne_zero
       · exact absurd q3 hj.ne_zero
     let u2:=mk0 _ q9
     have hp:IsUnit ((aeval ![z 0*u2.unit⁻¹.val,z 1*u2.unit⁻¹.val,z 3*u2.unit⁻¹.val]:cc→ₐ[ℂ] K) dO):=by
       change IsUnit ((aeval _ : cc→ₐ[ℂ] K) ((v0+v2+1)*(1-v0*v2)));simp [q2,q3]
     have hm:=q0 (i:=2) (j:=3) ((fQ z u2 hp).symm.trans (q5.symm.trans q1))
     change _∈range (comap (H A2 (Away (H cc A2 v2)))) at hm
     rw [localization_away_comap_range (Away (H cc A2 v2)) (H cc A2 v2)] at hm
     exact hm (Ideal.mem_bot.mpr ((cY dO _ hp v2).trans (by rw [cp,q3,bG])))
lemma f3 (S:ValuativeCommSq fX)
  [aU S.R] [IsDomain S.R] [ValuationRing S.R] [Field S.K]
  [aV S.R S.K] [IsFractionRing S.R S.K]
  [aV ℂ S.R] [aV ℂ S.K] [aK ℂ S.R S.K] :
  ∀(a b:Fin 4->S.R) (u1:∃ i,IsUnit (a i)) (u2:∃ i,IsUnit (b i)) (t:S.K),
    (∃ c1:S.K,c1≠0∧(fun i=>(aF ℂ S.R S.K) (a i))=fun i=>c1*(![1,1+t,-(1+t),t] i)) →
    (∃ c2:S.K,c2≠0∧(fun i=>(aF ℂ S.R S.K) (b i))=fun i=>c2*(![1,t,t,t^2] i)) →
    fJ a u1=fJ b u2:=by
 let α : S.R→ₐ[ℂ] S.K:=aF ℂ S.R S.K
 have q0:Injective α:=aQ S.R S.K
 have u4:∀(a b:Fin 4->S.R) (u1:∃ i,IsUnit (a i)) (u2:∃ i,IsUnit (b i))
    (t:S.K),
    (∃ c1:S.K,c1≠0∧(fun i=>α (a i))=fun i=>c1*(![1,1+t,-(1+t),t] i)) →
    (∃ c2:S.K,c2≠0∧(fun i=>α (b i))=fun i=>c2*(![1,t,t,t^2] i)) →
    fJ a u1=fJ b u2:=by
  intro a b u1 u2 t ⟨c1,q6,ha⟩ ⟨c2,q7,hb⟩
  rcases fZ (R:=S.R) t with ⟨tr,htr⟩ | ⟨sr,hsr⟩
  · let p1:Fin 4->S.R:=![1,1+tr,-(1+tr),tr]
    let p2:Fin 4->S.R:=![1,tr,tr,tr^2]
    have h1:fJ a u1=fJ p1 ⟨0,af⟩:=by
      have w3:∀ i,α (a i)=c1 * α (p1 i):=fun i=>by
        rw [congrFun ha i];congr 1
        fin_cases i <;> simp [p1,bs,bu,bw,show α tr=t from htr]
      rcases fZ (R:=S.R) c1 with ⟨u,hu⟩ | ⟨v,hv⟩
      · have u5:IsUnit u:=by
          by_contra q5;obtain⟨j,hj⟩:=u1
          exact q5 (IsLocalRing.notMem_maximalIdeal.mp fun hmu=>
            ((fun hm hu=>IsLocalRing.notMem_maximalIdeal.mpr hu hm) (show a j∈maximalIdeal S.R by
             rw [show a j=u*p1 j from q0 (by rw [br,show α u = _ from hu,w3 j])]
             exact aw _ _ hmu)) hj)
        have :a=fun i=>u*p1 i:=funext fun i=>q0 (by rw [br,show α u = _ from hu,w3 i])
        subst this;exact fS p1 ⟨0,af⟩ u u5
      · have q9:IsUnit v:=by
          by_contra q5
          have :p1 0=v*a 0:=q0 (by
           rw [br,show α v = _ from hv,w3 0,←bB,bm q6,bE])
          have u7:v*a 0∈maximalIdeal S.R:=aw _ _ (mem_nonunits_iff.mpr q5);rw [←this] at u7;exact IsLocalRing.notMem_maximalIdeal.mpr af u7
        have :p1=fun i=>v*a i:=funext fun i=>q0 (by rw [br,show α v = _ from hv,w3 i,←bB,bm q6,bE])
        rw [show fJ p1 ⟨0,af⟩=
          fJ (fun i=>v*a i) (let ⟨j,hj⟩:=u1;⟨j,q9.mul hj⟩) by
           congr 1]
        exact (fS a u1 v q9).symm
    have h2:fJ b u2=fJ p2 ⟨0,af⟩:=by
      have w4:∀ i,α (b i)=c2 * α (p2 i):=fun i=>by
        rw [congrFun hb i];congr 1
        fin_cases i <;> simp [p2,bv,bw,show α tr=t from htr]
      rcases fZ (R:=S.R) c2 with ⟨u,hu⟩ | ⟨v,hv⟩
      · have u5:IsUnit u:=by
          by_contra q5;obtain⟨j,hj⟩:=u2
          exact ((fun hm hu=>IsLocalRing.notMem_maximalIdeal.mpr hu hm) (show b j∈maximalIdeal S.R by
           rw [show b j=u*p2 j from q0 (by rw [br,show α u = _ from hu,w4 j])]
           exact aw _ _ (mem_nonunits_iff.mpr q5))) hj
        have :b=fun i=>u*p2 i:=funext fun i=>q0 (by rw [br,show α u = _ from hu,w4 i])
        subst this;exact fS p2 ⟨0,af⟩ u u5
      · have q9:IsUnit v:=by
          by_contra q5
          have :p2 0=v*b 0:=q0 (by
           rw [br,show α v = _ from hv,w4 0,←bB,bm q7,bE])
          have u7:v*b 0∈maximalIdeal S.R:=aw _ _ (mem_nonunits_iff.mpr q5);rw [←this] at u7;exact IsLocalRing.notMem_maximalIdeal.mpr af u7
        have u8:p2=fun i=>v*b i:=funext fun i=>q0 (by rw [br,show α v = _ from hv,w4 i,←bB,bm q7,bE])
        have :fJ p2 ⟨0,af⟩=
           fJ (fun i=>v*b i) (let ⟨j,hj⟩:=u2;⟨j,q9.mul hj⟩):=by
          simp_rw [←u8]
        rw [this];exact (fS b u2 v q9).symm
    have u9:fJ p1 ⟨0,af⟩= fJ p2 ⟨0,af⟩:=by
      rw [fK p1 af,fK p2 af]
      congr 2;apply CommRingCat.hom_ext;refine a7 fun z=> ?_
      have e1:(aeval ![p1 1*isUnit_one.unit⁻¹.val,
          p1 2*isUnit_one.unit⁻¹.val,p1 3*isUnit_one.unit⁻¹.val]:cc→ₐ[ℂ] S.R) =
          (Polynomial.aeval tr).comp cj:=by
        ext k;fin_cases k <;> simp [p1,cj]
      have e2:(aeval ![p2 1*isUnit_one.unit⁻¹.val,
          p2 2*isUnit_one.unit⁻¹.val,p2 3*isUnit_one.unit⁻¹.val]:cc→ₐ[ℂ] S.R) =
          (Polynomial.aeval tr).comp ck:=by
        ext k;fin_cases k <;> simp [p2,ck]
      exact (aZ e1 z.1).trans ((congrArg (Polynomial.aeval _) (show cj z.1=ck z.1 from z.2)).trans (aZ e2 z.1).symm)
    exact h1.trans (u9.trans h2.symm)
  ·
    by_cases q4:t=0
    ·
      subst q4
      let p1:Fin 4->S.R:=![1,1,-1,0]
      let p2:Fin 4->S.R:=![1,0,0,0]
      have u9:fJ p1 ⟨0,af⟩= fJ p2 ⟨0,af⟩:=by
        rw [fK p1 af,fK p2 af]
        congr 2;apply CommRingCat.hom_ext;refine a7 fun z=> ?_
        have e1:(aeval ![p1 1*isUnit_one.unit⁻¹.val,
           p1 2*isUnit_one.unit⁻¹.val,p1 3*isUnit_one.unit⁻¹.val]:cc→ₐ[ℂ] S.R) =
           (Polynomial.aeval (0:S.R)).comp cj:=by
          ext k;fin_cases k <;> simp [p1,cj]
        have e2:(aeval ![p2 1*isUnit_one.unit⁻¹.val,
           p2 2*isUnit_one.unit⁻¹.val,p2 3*isUnit_one.unit⁻¹.val]:cc→ₐ[ℂ] S.R) =
           (Polynomial.aeval (0:S.R)).comp ck:=by
          ext k;fin_cases k <;> simp [p2,ck]
        exact (aZ e1 z.1).trans ((congrArg (Polynomial.aeval _) (show cj z.1=ck z.1 from z.2)).trans (aZ e2 z.1).symm)
      have q3:∀(w p:Fin 4->S.R) (u0:∃ i,IsUnit (w i))
          (w0:IsUnit (p 0)) (c:S.K),c≠0 →
          (∀ i,α (w i)=c * α (p i))->fJ w u0=fJ p ⟨0,w0⟩:=by
        intro w p u0 w0 c hc u3
        rcases fZ (R:=S.R) c with ⟨u,hu⟩ | ⟨v,hv⟩
        · have u5:IsUnit u:=by
           by_contra q5;obtain⟨j,hj⟩:=u0
           exact ((fun hm hu=>IsLocalRing.notMem_maximalIdeal.mpr hu hm) (show w j∈maximalIdeal S.R by
            rw [show w j=u*p j from q0 (by rw [br,show α u = _ from hu,u3 j])]
            exact aw _ _ (mem_nonunits_iff.mpr q5))) hj
          have hw:w=fun i=>u*p i:=funext fun i=>q0 (by rw [br,show α u = _ from hu,u3 i])
          subst hw;exact fS p ⟨0,w0⟩ u u5
        · have q9:IsUnit v:=by
           by_contra q5
           have :p 0=v*w 0:=q0 (by
            rw [br,show α v = _ from hv,u3 0,←bB,bm hc,bE])
           exact ((fun hm hu=>IsLocalRing.notMem_maximalIdeal.mpr hu hm)
            (this▸aw _ (maximalIdeal S.R) (mem_nonunits_iff.mpr q5))) w0
          have u6:p=fun i=>v*w i:=funext fun i=>q0 (by rw [br,show α v = _ from hv,u3 i,←bB,bm hc,bE])
          have :fJ p ⟨0,w0⟩=
            fJ (fun i=>v*w i) (let ⟨j,hj⟩:=u0;⟨j,q9.mul hj⟩):=by
           simp_rw [←u6]
          rw [this];exact (fS w u0 v q9).symm
      rw [q3 a p1 u1 af c1 q6 (fun i=>by
           rw [congrFun ha i];fin_cases i <;> simp [p1]),
          u9,
          q3 b p2 u2 af c2 q7 (fun i=>by
           rw [congrFun hb i];fin_cases i <;> simp [p2])]
    · let q1:Fin 4->S.R:=![sr,1+sr,-(1+sr),1]
      let q2:Fin 4->S.R:=![sr^2,sr,sr,1]
      have q8:∀(w p:Fin 4->S.R) (u0:∃ i,IsUnit (w i))
          (w1:IsUnit (p 3)) (c:S.K),c≠0 →
          (∀ i,α (w i)=c * α (p i))->fJ w u0=fJ p ⟨3,w1⟩:=by
        intro w p u0 w1 c hc u3
        rcases fZ (R:=S.R) c with ⟨u,hu⟩ | ⟨v,hv⟩
        · have u5:IsUnit u:=by
           by_contra q5;obtain⟨j,hj⟩:=u0
           exact ((fun hm hu=>IsLocalRing.notMem_maximalIdeal.mpr hu hm) (show w j∈maximalIdeal S.R by
            rw [show w j=u*p j from q0 (by rw [br,show α u = _ from hu,u3 j])]
            exact aw _ _ (mem_nonunits_iff.mpr q5))) hj
          have hw:w=fun i=>u*p i:=funext fun i=>q0 (by rw [br,show α u = _ from hu,u3 i])
          subst hw;exact fS p ⟨3,w1⟩ u u5
        · have q9:IsUnit v:=by
           by_contra q5
           have :p 3=v*w 3:=q0 (by
            rw [br,show α v = _ from hv,u3 3,←bB,bm hc,bE])
           exact ((fun hm hu=>IsLocalRing.notMem_maximalIdeal.mpr hu hm)
            (this▸aw _ (maximalIdeal S.R) (mem_nonunits_iff.mpr q5))) w1
          have u6:p=fun i=>v*w i:=funext fun i=>q0 (by rw [br,show α v = _ from hv,u3 i,←bB,bm hc,bE])
          have :fJ p ⟨3,w1⟩=
            fJ (fun i=>v*w i) (let ⟨j,hj⟩:=u0;⟨j,q9.mul hj⟩):=by
           simp_rw [←u6]
          rw [this];exact (fS w u0 v q9).symm
      have u9:fJ q1 ⟨3,af⟩= fJ q2 ⟨3,af⟩:=by
        rw [fM q1 af,fM q2 af]
        congr 2;apply CommRingCat.hom_ext;refine a7 fun z=> ?_
        have e1:(aeval ![q1 1*isUnit_one.unit⁻¹.val,
           q1 2*isUnit_one.unit⁻¹.val,q1 3*isUnit_one.unit⁻¹.val |> fun _=>q1 0*isUnit_one.unit⁻¹.val]:cc→ₐ[ℂ] S.R) =
           (Polynomial.aeval sr).comp cj:=by
          ext k;fin_cases k <;> simp [q1,cj]
        have e2:(aeval ![q2 1*isUnit_one.unit⁻¹.val,
           q2 2*isUnit_one.unit⁻¹.val,q2 0*isUnit_one.unit⁻¹.val]:cc→ₐ[ℂ] S.R) =
           (Polynomial.aeval sr).comp ck:=by
          ext k;fin_cases k <;> simp [q2,ck]
        exact (aZ e1 z.1).trans ((congrArg (Polynomial.aeval _) (show cj z.1=ck z.1 from z.2)).trans (aZ e2 z.1).symm)
      have w2 : α sr=t⁻¹:=hsr
      rw [q8 a q1 u1 af (c1*t) (bn q6 q4) (fun i=>by
           rw [congrFun ha i];fin_cases i <;>
            simp [q1,bs,bu,bw,w2] <;> field_simp <;> ring),
          u9,
          (q8 b q2 u2 af (c2*t^2) (bn q7 (bo 2 q4))
           (fun i=>by
            rw [congrFun hb i];fin_cases i <;>
             simp [q2,bv,bw,w2] <;> field_simp))]
 exact u4
lemma f4 {R K:Type} [aU R] [aS R] [Field K] [aV R K]
  [aV ℂ R] [aV ℂ K] [aK ℂ R K] (q5:Injective (H R K))
  (a b:Fin 4->R) (q9:∃ i,IsUnit (a i)) (u0:∃ i,IsUnit (b i))
  (ha0:H R K (a 0)=0) (hb0:H R K (b 0)=0)
  (q3:H R K (a 3)≠0) (q6:H R K (b 3)≠0)
  (hA : ![H R K (a 1)*(mk0 _ q3).unit⁻¹.val,
      H R K (a 2)*(mk0 _ q3).unit⁻¹.val,
      H R K (a 0)*(mk0 _ q3).unit⁻¹.val]=![1,-1,0])
  (hB : ![H R K (b 1)*(mk0 _ q6).unit⁻¹.val,
      H R K (b 2)*(mk0 _ q6).unit⁻¹.val,
      H R K (b 0)*(mk0 _ q6).unit⁻¹.val]=![0,0,0]) :
  fJ a q9=fJ b u0:=by
 let α : R→+*K:=H R K
 have q0:∀(y:K) (hy:y≠0),(mk0 y hy).unit⁻¹.val=y⁻¹:=
  fun y hy=>Units.inv_eq_of_mul_eq_one_right (bl hy)
 let q1:Fin 4->R:=![0,1,-1,1]
 let q2:Fin 4->R:=![0,0,0,1]
 have u1:∀(w q:Fin 4->R) (q8:IsUnit (q 3)) (q7:∃ i,IsUnit (w i)),
    (∀ j,w j=w 3*q j)->fJ w q7=fJ q ⟨3,q8⟩:=by
  intro w q q8 q7 hw
  have hu3:IsUnit (w 3):=by
    obtain⟨j,hj⟩:=q7;exact bh (hw j▸hj)
  have hfn:w=fun j=>w 3*q j:=funext hw
  have q4:∀(w':Fin 4->R) (he:w=w') (hu':∃ i,IsUnit (w' i)),fJ w q7=fJ w' hu':=by rintro _ rfl _;rfl
  exact (q4 _ hfn _).trans (fS q ⟨3,q8⟩ (w 3) hu3)
 have haq:∀ j:Fin 4,a j=a 3*q1 j:=fun j=>q5 (by
  change α (a j) = α (a 3*q1 j);rw [br];fin_cases j
  · change α (a 0) = α (a 3) * α 0;rw [ha0,bx,bF]
  · change α (a 1) = α (a 3) * α 1;rw [bw,bD]
    have h0 : α (a 1)*(α (a 3))⁻¹=1:=by simpa [α,q0] using congrFun hA 0
    exact bj (bp q3) (h0.trans (bl q3).symm)
  · change α (a 2) = α (a 3) * α (-1);rw [bu,bw,mul_neg_one]
    have h1 : α (a 2)*(α (a 3))⁻¹ = -1:=by simpa [α,q0] using congrFun hA 1
    exact bj (bp q3) (h1.trans (by rw [neg_mul,bl q3]))
  · change α (a 3) = α (a 3) * α 1;rw [bw,bD])
 have hbq:∀ j:Fin 4,b j=b 3*q2 j:=fun j=>q5 (by
  change α (b j) = α (b 3*q2 j);rw [br];fin_cases j
  · change α (b 0) = α (b 3) * α 0;rw [hb0,bx,bF]
  · change α (b 1) = α (b 3) * α 0;rw [bx,bF]
    have h0 : α (b 1)*(α (b 3))⁻¹=0:=by simpa [α,q0] using congrFun hB 0
    exact (mul_eq_zero.mp h0).resolve_right (bp q6)
  · change α (b 2) = α (b 3) * α 0;rw [bx,bF]
    have h1 : α (b 2)*(α (b 3))⁻¹=0:=by simpa [α,q0] using congrFun hB 1
    exact (mul_eq_zero.mp h1).resolve_right (bp q6)
  · change α (b 3) = α (b 3) * α 1;rw [bw,bD])
 rw [u1 a q1 af q9 haq,u1 b q2 af u0 hbq,fM q1 af,fM q2 af]
 congr 2;apply CommRingCat.hom_ext;refine a7 fun z=> ?_
 have e1:(aeval ![q1 1*isUnit_one.unit⁻¹.val,
    q1 2*isUnit_one.unit⁻¹.val,q1 0*isUnit_one.unit⁻¹.val]:cc→ₐ[ℂ] R) =
    (Polynomial.aeval (0:R)).comp cj:=
  aB fun k=>by fin_cases k <;> simp [q1,cj]
 have e2:(aeval ![q2 1*isUnit_one.unit⁻¹.val,
    q2 2*isUnit_one.unit⁻¹.val,q2 0*isUnit_one.unit⁻¹.val]:cc→ₐ[ℂ] R) =
    (Polynomial.aeval (0:R)).comp ck:=
  aB fun k=>by fin_cases k <;> simp [q2,ck]
 exact (aZ e1 z.1).trans
  ((congrArg (Polynomial.aeval (0:R)) (show cj z.1=ck z.1 from z.2)).trans
    (aZ e2 z.1).symm)
lemma f5 {K:Type} [Field K] [aV ℂ K]
   {x1 x2:Fin 4->K} (q3:∃ i,IsUnit (x1 i)) (q4:∃ i,IsUnit (x2 i))
   (u3:fJ x1 q3=fJ x2 q4)
   (q5:x1 0=0) (q6:x2 0=0) (q7:x1 3=0) (q8:x2 3=0) :
   ∃ c:K,c≠0∧∀ j:Fin 4,x2 j=c*x1 j:=by
 have :∀ i:Fin 4,aG (fx.ι i):=
   fun i=>inferInstanceAs (aG (Scheme.GlueData.ι fx i))
 have q1:∀{g1 g2:A1→ₐ[ℂ] K},
     Spec.map (ofHom g1.toRingHom)≫fx.ι 1 =
     Spec.map (ofHom g2.toRingHom)≫fx.ι 1->g1=g2:=fun {g1 g2} heq=>by
   have hm:Spec.map (ofHom g1.toRingHom)=Spec.map (ofHom g2.toRingHom):=(cancel_mono (fx.ι 1)).mp heq
   exact AlgHom.coe_ringHom_injective (by
     have hp:=congrArg (fun m=>(Spec.preimage m).hom) hm
     rwa [Spec.preimage_map,Spec.preimage_map] at hp)
 have q9:∀{g1:A2→ₐ[ℂ] K} {g2:A1→ₐ[ℂ] K},
     Spec.map (ofHom g1.toRingHom)≫fx.ι 2 =
     Spec.map (ofHom g2.toRingHom)≫fx.ι 1 →
     (Spec.map (ofHom g1.toRingHom)).base (⟨⊥,isPrime_bot⟩: aP K)∈
       range (eQ 2 1).base:=fun {g1 g2} h=>by
   let b0:aP K:=⟨⊥,isPrime_bot⟩
   obtain⟨wp,u7,-⟩:=Scheme.Pullback.exists_preimage_pullback
     ((Spec.map (ofHom g1.toRingHom)).base b0)
     ((Spec.map (ofHom g2.toRingHom)).base b0) (congrArg (fun m=>m.base b0) h)
   let u4:fx.V (2,1)≅pullback (fx.ι 2) (fx.ι 1):=Limits.IsLimit.conePointUniqueUpToIso (fx.vPullbackConeIsLimit 2 1) (Limits.limit.isLimit _)
   have u6:u4.inv≫eQ 2 1=pullback.fst (fx.ι 2) (fx.ι 1):=by
     rw [Iso.inv_comp_eq]
     exact (Limits.IsLimit.conePointUniqueUpToIso_hom_comp (fx.vPullbackConeIsLimit 2 1)
       (Limits.limit.isLimit _) Limits.WalkingCospan.left).symm
   exact⟨u4.inv.base wp,(congrArg (fun m=>m.base wp) u6).trans u7⟩
 have u0:∀(z:Fin 4->K) (u:IsUnit (z 1)),z 0=0->z 3=0 →
     IsUnit ((aeval ![z 0*u.unit⁻¹.val,z 2*u.unit⁻¹.val,z 3*u.unit⁻¹.val]:cc→ₐ[ℂ] K) dN):=
   fun z u h0 h3=>by change IsUnit ((aeval _ : cc→ₐ[ℂ] K) ((v0+v2-1)*(1-v0*v2)));simp [h0,h3]
 have u5:∀(z:Fin 4->K) (u:IsUnit (z 2)),z 0=0->z 3=0 →
     IsUnit ((aeval ![z 0*u.unit⁻¹.val,z 1*u.unit⁻¹.val,z 3*u.unit⁻¹.val]:cc→ₐ[ℂ] K) dO):=
   fun z u h0 h3=>by change IsUnit ((aeval _ : cc→ₐ[ℂ] K) ((v0+v2+1)*(1-v0*v2)));simp [h0,h3]
 have u1:∀{y z:Fin 4->K} (w2:∃ i,IsUnit (y i)) (u8:∃ i,IsUnit (z i)),
     fJ y w2=fJ z u8->y 0=0->y 3=0->z 0=0->z 3=0 →
     y 1≠0->z 1≠0:=by
   intro y z w2 u8 hyz hy0 hy3 w3 w4 w5 w6
   have w7:z 2≠0:=by
     obtain⟨j,hj⟩:=u8;fin_cases j
     · exact absurd w3 hj.ne_zero
     · exact absurd w6 hj.ne_zero
     · exact hj.ne_zero
     · exact absurd w4 hj.ne_zero
   have w8:=u5 z (mk0 _ w7) w3 w4
   have hm:=q9 ((fQ z (mk0 _ w7) w8).symm.trans
     (hyz.symm.trans (fN y (mk0 _ w5) (u0 y (mk0 _ w5) hy0 hy3))))
   change _∈range (comap (H A2 (Away (H cc A2 dX)))) at hm
   rw [localization_away_comap_range (Away (H cc A2 dX)) (H cc A2 dX)] at hm
   exact hm (Ideal.mem_bot.mpr ((cY dO _ w8 dX).trans
     (by change (aeval _ : cc→ₐ[ℂ] K) (v1*(v0+v2-v1)*(v1^2-v0*v2))=0;simp [w6])))
 have u2:∀(y:K) (hy:y≠0),(mk0 y hy).unit⁻¹.val=y⁻¹:=
   fun y hy=>Units.inv_eq_of_mul_eq_one_right (bl hy)
 by_cases q0:x1 1≠0
 · have q2:x2 1≠0:=u1 q3 q4 u3 q5 q7 q6 q8 q0
   have u6:=u0 x1 (mk0 _ q0) q5 q7
   have w9:=u0 x2 (mk0 _ q2) q6 q8
   have u9:=q1 ((fN x1 (mk0 _ q0) u6).symm.trans
     (u3.trans (fN x2 (mk0 _ q2) w9)))
   have h21:x1 2*(x1 1)⁻¹=x2 2*(x2 1)⁻¹:=by
     have hc:=aZ u9 (H cc A1 v1)
     rw [cY dN _ u6 v1,cY dN _ w9 v1,co,co,u2 _ q0,u2 _ q2] at hc
     exact hc
   refine⟨x2 1*(x1 1)⁻¹,bn q2 (bp q0),fun j=> ?_⟩
   fin_cases j
   · simp [q5,q6]
   · change x2 1=x2 1*(x1 1)⁻¹*x1 1;field_simp
   · change x2 2=x2 1*(x1 1)⁻¹*x1 2
     calc
      x2 2=x2 1*(x2 2*(x2 1)⁻¹):=by field_simp
       _ = x2 1*(x1 2*(x1 1)⁻¹):=by rw [h21]
       _ = _ :=by ring
   · simp [q7,q8]
 · push Not at q0
   have q2:x2 1=0:=Classical.byContradiction fun h=>u1 q4 q3 u3.symm q6 q8 q5 q7 h q0
   have w0:x1 2≠0:=by
     obtain⟨j,hj⟩:=q3;fin_cases j
     · exact absurd q5 hj.ne_zero
     · exact absurd q0 hj.ne_zero
     · exact hj.ne_zero
     · exact absurd q7 hj.ne_zero
   have w1:x2 2≠0:=by
     obtain⟨j,hj⟩:=q4;fin_cases j
     · exact absurd q6 hj.ne_zero
     · exact absurd q2 hj.ne_zero
     · exact hj.ne_zero
     · exact absurd q8 hj.ne_zero
   refine⟨x2 2*(x1 2)⁻¹,bn w1 (bp w0),fun j=> ?_⟩
   fin_cases j
   · simp [q5,q6]
   · simp [q0,q2]
   · change x2 2=x2 2*(x1 2)⁻¹*x1 2;field_simp
   · simp [q7,q8]
lemma f6:Uniqueness fX:=fun S=>by
 let _ :=S.commRing;let _ :=S.domain;let _ :=S.valuationRing
 let _ :=S.field;let _ :=S.algebra;let _ :=S.isFractionRing
 let _ : aV ℂ S.R:=a8 (Spec.preimage S.i₂).hom
 let _ : aV ℂ S.K:=a8 ((H S.R S.K).comp (H ℂ S.R))
 have :aK ℂ S.R S.K:=of_algebraMap_eq fun _=>rfl
 have :IsIntegrallyClosed S.R:=.of_equiv (ValuationRing.equivInteger S.R S.K).symm
 refine⟨fun l1 l2=> ?_⟩
 ext1
 have u4:S.i₂=Spec.map (ofHom (H ℂ S.R)):=(Spec.map_preimage S.i₂).symm
 obtain⟨r1,q0,u5⟩:=fW (R:=S.R) (K:=S.K) l1.l (u4▸l1.fac_right)
 obtain⟨r2,q1,u6⟩:=fW (R:=S.R) (K:=S.K) l2.l (u4▸l2.fac_right)
 let α : S.R→ₐ[ℂ] S.K:=aF ℂ S.R S.K
 have q7:Injective α:=aQ S.R S.K
 have q6:fJ (fun i=>α (r1 i)) (let ⟨i,h⟩:=q0;⟨i,h.map α⟩) =
     fJ (fun i=>α (r2 i)) (let ⟨i,h⟩:=q1;⟨i,h.map α⟩):=by
   rw [←fU α r1 q0,←fU α r2 q1,←u5,←u6]
   exact l1.fac_left.trans l2.fac_left.symm
 have q9:(∃ c:S.K,c≠0∧∀ i,α (r2 i)=c * α (r1 i)) →
     fJ r1 q0=fJ r2 q1:=by
   rintro⟨c,w8,hc⟩
   rcases fZ (R:=S.R) c with ⟨u,hu⟩ | ⟨v,hv⟩
   · have u2:IsUnit u:=by
       by_contra w4
       obtain⟨j,hj⟩:=q1
       have u9:r2 j∈maximalIdeal S.R:=by
         have :r2 j=u*r1 j:=q7 (by rw [br,show α u = _ from hu,hc j])
         rw [this];exact aw _ _ (mem_nonunits_iff.mpr w4)
       exact ((fun hm hu=>IsLocalRing.notMem_maximalIdeal.mpr hu hm) u9) hj
     have w0:r2=fun i=>u*r1 i:=funext fun i=>q7 (by rw [br,show α u = _ from hu,hc i])
     subst w0;exact (fS r1 q0 u u2).symm
   · have u3:IsUnit v:=by
       by_contra w4
       obtain⟨j,hj⟩:=q0
       have u9:r1 j∈maximalIdeal S.R:=by
         have :r1 j=v*r2 j:=q7 (by
           rw [br,show α v = _ from hv,hc j,←bB,bm w8,bE])
         rw [this];exact aw _ _ (mem_nonunits_iff.mpr w4)
       exact ((fun hm hu=>IsLocalRing.notMem_maximalIdeal.mpr hu hm) u9) hj
     have w0:r1=fun i=>v*r2 i:=funext fun i=>q7 (by
       rw [br,show α v = _ from hv,hc i,←bB,bm w8,bE])
     subst w0;exact fS r2 q1 v u3
 have u0:=f3 S
 rw [u5,u6]
 let x1:Fin 4->S.K:=fun i=>α (r1 i)
 let x2:Fin 4->S.K:=fun i=>α (r2 i)
 have :∀ i:Fin 4,aG (fx.ι i):=fun i=>inferInstanceAs (aG (Scheme.GlueData.ι fx i))
 have q4:∀{i:Fin 4} {g1 g2:dY i→ₐ[ℂ] S.K},
     Spec.map (ofHom g1.toRingHom)≫fx.ι i =
     Spec.map (ofHom g2.toRingHom)≫fx.ι i->g1=g2:=by
   intro i g1 g2 h
   have hm:Spec.map (ofHom g1.toRingHom) =Spec.map (ofHom g2.toRingHom):=(cancel_mono (fx.ι i)).mp h
   ext z
   have hz:=congrArg (fun m=>(Spec.preimage m).hom z) hm
   rw [Spec.preimage_map,Spec.preimage_map] at hz;exact hz
 have u7:∀{y z:Fin 4->S.K} (w1:∃ i,IsUnit (y i)) (w2:∃ i,IsUnit (z i)),
     fJ y w1=fJ z w2->y 0≠0->z 0≠0:=
   fun w1 w2 h=>(f2 w1 w2 h).1
 have u8:∀{y z:Fin 4->S.K} (w1:∃ i,IsUnit (y i)) (w2:∃ i,IsUnit (z i)),
     fJ y w1=fJ z w2->z 0=0->y 3≠0->z 3≠0:=
   fun w1 w2 h=>(f2 w1 w2 h).2
 by_cases q2:x1 0≠0
 · have q3:x2 0≠0:=u7 _ _ q6 q2
   have w5:=fK x1 (mk0 _ q2)
   have w6:=fK x2 (mk0 _ q3)
   have w3:=q4 (w5.symm.trans (q6.trans w6))
   rcases fY _ _ w3 with u1 | ⟨t,ha,hb⟩ | ⟨t,ha,hb⟩
   · refine q9 ⟨x2 0*(x1 0)⁻¹,bn q3 (bp q2),fun j=> ?_⟩
     have h1:=congrFun u1
     fin_cases j
     · change x2 0=x2 0*(x1 0)⁻¹*x1 0;field_simp
     · have :x1 1*(x1 0)⁻¹=x2 1*(x2 0)⁻¹:=by simpa using h1 0
       change x2 1=x2 0*(x1 0)⁻¹*x1 1
       calc
        x2 1=x2 0*(x2 1*(x2 0)⁻¹):=by field_simp
         _ = x2 0*(x1 1*(x1 0)⁻¹):=by rw [this]
         _ = _ :=by ring
     · have :x1 2*(x1 0)⁻¹=x2 2*(x2 0)⁻¹:=by simpa using h1 1
       change x2 2=x2 0*(x1 0)⁻¹*x1 2
       calc
        x2 2=x2 0*(x2 2*(x2 0)⁻¹):=by field_simp
         _ = x2 0*(x1 2*(x1 0)⁻¹):=by rw [this]
         _ = _ :=by ring
     · have :x1 3*(x1 0)⁻¹=x2 3*(x2 0)⁻¹:=by simpa using h1 2
       change x2 3=x2 0*(x1 0)⁻¹*x1 3
       calc
        x2 3=x2 0*(x2 3*(x2 0)⁻¹):=by field_simp
         _ = x2 0*(x1 3*(x1 0)⁻¹):=by rw [this]
         _ = _ :=by ring
   · refine u0 r1 r2 q0 q1 t ⟨x1 0,q2,funext fun j=> ?_⟩
       ⟨x2 0,q3,funext fun j=> ?_⟩
     · have h:=congrFun ha
       fin_cases j
       · exact (bD (α (r1 0))).symm
       · have :x1 1*(x1 0)⁻¹=1+t:=by simpa using h 0
         calc
          x1 1=x1 0*(x1 1*(x1 0)⁻¹):=by field_simp
           _ = x1 0*(1+t):=by rw [this]
       · have :x1 2*(x1 0)⁻¹ = -(1+t):=by simpa using h 1
         calc
          x1 2=x1 0*(x1 2*(x1 0)⁻¹):=by field_simp
           _ = x1 0 * -(1+t):=by rw [this]
       · have :x1 3*(x1 0)⁻¹=t:=by simpa using h 2
         calc
          x1 3=x1 0*(x1 3*(x1 0)⁻¹):=by field_simp
           _ = x1 0*t:=by rw [this]
     · have h:=congrFun hb
       fin_cases j
       · exact (bD (α (r2 0))).symm
       · have :x2 1*(x2 0)⁻¹=t:=by simpa using h 0
         calc
          x2 1=x2 0*(x2 1*(x2 0)⁻¹):=by field_simp
           _ = x2 0*t:=by rw [this]
       · have :x2 2*(x2 0)⁻¹=t:=by simpa using h 1
         calc
          x2 2=x2 0*(x2 2*(x2 0)⁻¹):=by field_simp
           _ = x2 0*t:=by rw [this]
       · have :x2 3*(x2 0)⁻¹=t^2:=by simpa using h 2
         calc
          x2 3=x2 0*(x2 3*(x2 0)⁻¹):=by field_simp
           _ = x2 0*t^2:=by rw [this]
   · exact (u0 r2 r1 q1 q0 t
       ⟨x2 0,q3,funext fun j=>by
         have h:=congrFun hb;fin_cases j
         · exact (bD (α (r2 0))).symm
         · have :x2 1*(x2 0)⁻¹=1+t:=by simpa using h 0
           calc
            x2 1=x2 0*(x2 1*(x2 0)⁻¹):=by field_simp
             _ = _ :=by dsimp;rw [this]
         · have :x2 2*(x2 0)⁻¹ = -(1+t):=by simpa using h 1
           calc
            x2 2=x2 0*(x2 2*(x2 0)⁻¹):=by field_simp
             _ = _ :=by dsimp;rw [this]
         · have :x2 3*(x2 0)⁻¹=t:=by simpa using h 2
           calc
            x2 3=x2 0*(x2 3*(x2 0)⁻¹):=by field_simp
             _ = _ :=by dsimp;rw [this]⟩
       ⟨x1 0,q2,funext fun j=>by
         have h:=congrFun ha;fin_cases j
         · exact (bD (α (r1 0))).symm
         · have :x1 1*(x1 0)⁻¹=t:=by simpa using h 0
           calc
            x1 1=x1 0*(x1 1*(x1 0)⁻¹):=by field_simp
             _ = _ :=by dsimp;rw [this]
         · have :x1 2*(x1 0)⁻¹=t:=by simpa using h 1
           calc
            x1 2=x1 0*(x1 2*(x1 0)⁻¹):=by field_simp
             _ = _ :=by dsimp;rw [this]
         · have :x1 3*(x1 0)⁻¹=t^2:=by simpa using h 2
           calc
            x1 3=x1 0*(x1 3*(x1 0)⁻¹):=by field_simp
             _ = _ :=by dsimp;rw [this]⟩).symm
 · push Not at q2
   have q3:x2 0=0:=Classical.byContradiction fun h=>u7 _ _ q6.symm h q2
   by_cases q5:x1 3≠0
   · have q8:x2 3≠0:=u8 _ _ q6 q3 q5
     have w3:=q4
       ((fM x1 (mk0 _ q5)).symm.trans
         (q6.trans (fM x2 (mk0 _ q8))))
     rcases fY _ _ w3 with u1 | ⟨s,ha,hb⟩ | ⟨s,ha,hb⟩
     · refine q9 ⟨x2 3*(x1 3)⁻¹,bn q8 (bp q5),fun j=> ?_⟩
       have h:=congrFun u1
       fin_cases j
       · change x2 0 = _ * x1 0;simp [q2,q3]
       · have :x1 1*(x1 3)⁻¹=x2 1*(x2 3)⁻¹:=by simpa using h 0
         change x2 1=x2 3*(x1 3)⁻¹*x1 1
         calc
          x2 1=x2 3*(x2 1*(x2 3)⁻¹):=by field_simp
           _ = x2 3*(x1 1*(x1 3)⁻¹):=by rw [this]
           _ = _ :=by ring
       · have :x1 2*(x1 3)⁻¹=x2 2*(x2 3)⁻¹:=by simpa using h 1
         change x2 2=x2 3*(x1 3)⁻¹*x1 2
         calc
          x2 2=x2 3*(x2 2*(x2 3)⁻¹):=by field_simp
           _ = x2 3*(x1 2*(x1 3)⁻¹):=by rw [this]
           _ = _ :=by ring
       · change x2 3=x2 3*(x1 3)⁻¹*x1 3;field_simp
     · have w7:s=0:=by simpa [q2] using (congrFun ha 2).symm
       subst w7;simp only [bH,zero_pow (by omega:2≠0)] at ha hb
       exact f4 q7 r1 r2 q0 q1 q2 q3 q5 q8 ha hb
     · have w7:s=0:=by simpa [q3] using (congrFun hb 2).symm
       subst w7;simp only [bH,zero_pow (by omega:2≠0)] at ha hb
       exact (f4 q7 r2 r1 q1 q0 q3 q2 q8 q5 hb ha).symm
   ·
     push Not at q5
     have q8:x2 3=0:=Classical.byContradiction fun h=>u8 _ _ q6.symm q2 h q5
     exact q9 (f5 _ _ q6 q2 q3 q5 q8)
lemma f7:IsProper fX:=by
 have hvc:ValuativeCriterion fX:=(ValuativeCriterion.iff (f:=fX)).mpr ⟨f1,f6⟩
 have q0:=congrFun (congrFun (congrFun IsProper.eq_valuativeCriterion fy)
  (Spec (.of ℂ))) fX
 exact q0.mpr ⟨⟨⟨hvc,inferInstance⟩,inferInstance⟩,inferInstance⟩
def f8 {X:aL} (U:X.Opens) (r:X.presheaf.obj (op U)) :
 (SheafOfModules.unit X.ringCatSheaf).val.obj (op U):=r
def f9 {X:aL} (U:X.Opens)
 (r:(SheafOfModules.unit X.ringCatSheaf).val.obj (op U)):X.presheaf.obj (op U):=r
def ga {X:aL} (U:X.Opens) (r:X.presheaf.obj (op U)) :
 X.ringCatSheaf.obj.obj (op U):=r
def gb {X:aL} (N:X.Modules) (r:ℕ)
   (b:Fin r->(SheafOfModules.unit X.ringCatSheaf⟶N))
   (c:Fin r->(N⟶SheafOfModules.unit X.ringCatSheaf))
   (q9:∀ i j:Fin r,b i≫c j=if i=j then 𝟙 _ else 0)
   (hbc : ∑ i:Fin r,c i≫b i = 𝟙 N) :
   N≅free (Fin r):=by
 let F:X.Modules:=free (Fin r)
 let e0:Fin r->(SheafOfModules.unit X.ringCatSheaf⟶F):=
   fun i=>(SheafOfModules.unitHomEquiv F).symm (F.freeHomEquiv (𝟙 F) i)
 let q1:F⟶N:=N.freeHomEquiv.symm (fun i=>SheafOfModules.unitHomEquiv N (b i))
 have q0:∀{A B:X.Modules} (u:SheafOfModules.unit X.ringCatSheaf⟶A) (g:A⟶B),
     SheafOfModules.unitHomEquiv B (u≫g)=SheafOfModules.sectionsMap g (SheafOfModules.unitHomEquiv A u):=
   fun _ _=>rfl
 have q4:∀ i:Fin r,e0 i≫q1=b i:=fun i=>
   (SheafOfModules.unitHomEquiv N).injective (by
     rw [q0,Equiv.apply_symm_apply]
     exact (congrFun (N.freeHomEquiv.apply_symm_apply _) i))
 let q5:N⟶F:=∑ i:Fin r,c i≫e0 i
 let q6:aJ (Fin r)->(N⟶F):=fun S=>∑ j∈S,c j≫e0 j
 have q2:∀(i:Fin r) (S:aJ (Fin r)),
     b i≫q6 S = ∑ j∈S,(b i≫c j)≫e0 j:=fun i S=>by
   induction S using Finset.induction_on with
   | empty=>exact Limits.comp_zero
   | insert j S hjS ih=>
       have q7:q6 (insert j S)=c j≫e0 j+q6 S:=Finset.sum_insert hjS
       rw [q7,Finset.sum_insert hjS]
       exact (Preadditive.comp_add _ _ _ _ _ _).trans
        (congrArg₂ (· + ·) (assoc (b i) (c j) (e0 j)).symm ih)
 refine {hom:=q5,inv:=q1,hom_inv_id:= ?_,inv_hom_id:= ?_}
 · have q3:∀(S:aJ (Fin r)),
       (∑ i∈S,c i≫e0 i)≫q1 = ∑ i∈S,c i≫b i:=fun S=>by
     induction S using Finset.induction_on with
     | empty=>simp
     | insert i S hiS ih=>
        rw [Finset.sum_insert hiS,Finset.sum_insert hiS,Preadditive.add_comp]
        exact congrArg₂ (· + ·)
         ((assoc (c i) (e0 i) q1).trans (congrArg (c i≫ ·) (q4 i))) ih
   exact (q3 univ).trans hbc
 · apply F.freeHomEquiv.injective;funext i
   have h1:F.freeHomEquiv (q1≫q5) i=SheafOfModules.unitHomEquiv F ((e0 i≫q1)≫q5):=by
     rw [q0,q0,Equiv.apply_symm_apply];rfl
   have h2:F.freeHomEquiv (𝟙 F) i=SheafOfModules.unitHomEquiv F (e0 i):=((SheafOfModules.unitHomEquiv F).apply_symm_apply _).symm
   have q8:(e0 i≫q1)≫q5=e0 i:=by
     refine (congrArg (· ≫q5) (q4 i)).trans ((q2 i univ).trans ?_)
     rw [Finset.sum_eq_single i]
     · rw [q9 i i,if_pos rfl,id_comp]
     · intro j _ hji;rw [q9 i j,if_neg (Ne.symm hji),Limits.zero_comp]
     · intro hi;exact absurd (mem_univ i) hi
   exact h1.trans ((congrArg (SheafOfModules.unitHomEquiv F) q8).trans h2.symm)
def gc (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
  (W:G.glued.Opens):Type _ :=
 {s:∀ i:G.J,Fin r->((G.U i).presheaf.obj (op ((G.ι i)⁻¹ᵁW)):Type _) //
  ∀(i j:G.J) (a:Fin r),
   let q1:(G.V (i,j)).Opens:=(G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁW)
   have q0:(G.t i j)⁻¹ᵁ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW))=q1:=
    Opens.ext (Set.ext fun z=>by
     show (G.t i j≫G.f j i≫G.ι j).base z∈W↔(G.f i j≫G.ι i).base z∈W
     rw [G.glue_condition i j])
   (G.f i j).app ((G.ι i)⁻¹ᵁW) (s i a) =
    ∑ b:Fin r,
     (G.V (i,j)).presheaf.map (homOfLE (bU:q1≤⊤)).op (M i j a b) *
      (G.V (i,j)).presheaf.map (eqToHom q0.symm).op
       ((G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW))
        ((G.f j i).app ((G.ι j)⁻¹ᵁW) (s j b)))}
def gd (G:GlueData) (r:ℕ)
   (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
   {W1 W2:G.glued.Opens} (h:W2≤W1) (s:gc G r M W1) :
   gc G r M W2:=
 ⟨fun i a=>
   (G.U i).presheaf.map (homOfLE (fun _ hy=>h hy:(G.ι i)⁻¹ᵁW2≤(G.ι i)⁻¹ᵁW1)).op
     (s.1 i a),
  fun i j a=>by
   have q4:(G.ι i)⁻¹ᵁW2≤(G.ι i)⁻¹ᵁW1:=fun _ hy=>h hy
   have q3:(G.ι j)⁻¹ᵁW2≤(G.ι j)⁻¹ᵁW1:=fun _ hy=>h hy
   have q0:(G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁW2)≤(G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁW1):=
     fun _ hy=>q4 hy
   have q1:(G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW2)≤(G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW1):=
     fun _ hy=>q3 hy
   have h1:=aa ((G.f i j).naturality (homOfLE q4).op) (s.1 i a)
   refine h1.trans ?_
   change (G.V (i,j)).presheaf.map (homOfLE q0).op ((G.f i j).app ((G.ι i)⁻¹ᵁW1) (s.1 i a)) = _
   rw [s.2 i j a,bz]
   refine aC rfl fun b _=> ?_
   rw [br];congr 1
   · change ((G.V (i,j)).presheaf.map _≫(G.V (i,j)).presheaf.map _) (M i j a b) = _
     rw [←Functor.map_comp];rfl
   · have hfj:=aa ((G.f j i).naturality (homOfLE q3).op) (s.1 j b)
     have htj:=aa ((G.t i j).naturality (homOfLE q1).op)
      ((G.f j i).app ((G.ι j)⁻¹ᵁW1) (s.1 j b))
     have q2:(G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW2))
       ((G.f j i).app ((G.ι j)⁻¹ᵁW2)
        ((G.U j).presheaf.map (homOfLE q3).op (s.1 j b))) =
       (G.V (i,j)).presheaf.map
        (homOfLE (fun _ hy=>q1 hy)).op
        ((G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW1))
         ((G.f j i).app ((G.ι j)⁻¹ᵁW1) (s.1 j b))):=
      (congrArg ((G.t i j).app _) hfj).trans htj
     rw [q2]
     let x0:=(G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW1))
      ((G.f j i).app ((G.ι j)⁻¹ᵁW1) (s.1 j b))
     exact (aa
       ((G.V (i,j)).presheaf.map_comp _ (homOfLE q0).op).symm x0).trans
      ((congrArg (fun g=>(G.V (i,j)).presheaf.map g x0) (elim _ _)).trans
       (aa ((G.V (i,j)).presheaf.map_comp _ _) x0))⟩
def gf (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
  (W:G.glued.Opens) (s t:gc G r M W):gc G r M W:=
 ⟨fun i a=>s.1 i a+t.1 i a,fun i j a=>by
  dsimp only
  rw [bs,s.2 i j a,t.2 i j a,←Finset.sum_add_distrib]
  refine aC rfl fun b _=> ?_
  rw [bs,bs,bs,mul_add]⟩
def gg (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
  (W:G.glued.Opens):gc G r M W:=
 ⟨fun _ _=>0,fun i j a=>by
  dsimp only;rw [bx];symm
  refine Finset.sum_eq_zero fun b _=> ?_
  rw [bx,bx,bx,bF]⟩
def gh (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
  (W:G.glued.Opens) (s:gc G r M W):gc G r M W:=
 ⟨fun i a=>-s.1 i a,fun i j a=>by
  dsimp only;rw [bu,s.2 i j a,←Finset.sum_neg_distrib]
  refine aC rfl fun b _=> ?_
  rw [bu,bu,bu,mul_neg]⟩
def gi (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
  (W:G.glued.Opens) (c:G.glued.ringCatSheaf.obj.obj (op W))
  (s:gc G r M W):gc G r M W:=
 let c0:G.glued.presheaf.obj (op W):=c
 ⟨fun i a=>(G.ι i).app W c0*s.1 i a,fun i j a=>by
  dsimp only
  rw [br,s.2 i j a,aD]
  refine aC rfl fun b _=> ?_
  have q0:(G.t i j)⁻¹ᵁ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW)) =
    (G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁW):=
   Opens.ext (Set.ext fun z=>by
    show (G.t i j≫G.f j i≫G.ι j).base z∈W↔(G.f i j≫G.ι i).base z∈W
    rw [G.glue_condition i j])
  have q1:(G.V (i,j)).presheaf.map (eqToHom q0.symm).op
    ((G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW))
     ((G.f j i).app ((G.ι j)⁻¹ᵁW) ((G.ι j).app W c0))) =
    (G.f i j).app ((G.ι i)⁻¹ᵁW) ((G.ι i).app W c0):=by
   have hL:(G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW))
     ((G.f j i).app ((G.ι j)⁻¹ᵁW) ((G.ι j).app W c0)) =
     (G.t i j≫G.f j i≫G.ι j).app W c0:=by
    rw [comp_app,comp_app];rfl
   have hR:(G.f i j).app ((G.ι i)⁻¹ᵁW) ((G.ι i).app W c0) =
     (G.f i j≫G.ι i).app W c0:=by
    rw [comp_app];rfl
   rw [hL,hR]
   have hgc:G.f i j≫G.ι i=G.t i j≫G.f j i≫G.ι j:=(G.glue_condition i j).symm
   exact (aa (congr_app hgc W) c0).symm
  rw [br,br,br,q1];ring⟩
instance gk (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
  (W:G.glued.Opens):AddCommGroup (gc G r M W):=
 let _ : Add (gc G r M W):=⟨gf G r M W⟩
 let _ : Zero (gc G r M W):=⟨gg G r M W⟩
 let _ : Neg (gc G r M W):=⟨gh G r M W⟩
 {
  add:=(· + ·),zero:=0,neg:=Neg.neg
  add_assoc:=fun _ _ _=>Subtype.ext (funext fun _=>funext fun _=>add_assoc _ _ _)
  zero_add:=fun _=>Subtype.ext (funext fun _=>funext fun _=>zero_add _)
  add_zero:=fun _=>Subtype.ext (funext fun _=>funext fun _=>bH _)
  add_comm:=fun _ _=>Subtype.ext (funext fun _=>funext fun _=>add_comm _ _)
  neg_add_cancel:=fun _=>Subtype.ext (funext fun _=>funext fun _=>neg_add_cancel _)
  nsmul:=nsmulRec
  zsmul:=zsmulRec}
instance gn (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
  (W:(Opens G.glued)ᵒᵖ) :
  Module (G.glued.ringCatSheaf.obj.obj W) (gc G r M (unop W)) where
 smul:=gi G r M (unop W)
 one_smul s:=Subtype.ext (funext fun i=>funext fun a=>by
  change ((G.ι i).app (unop W)).hom 1*s.1 i a=s.1 i a;rw [bw,bE])
 mul_smul c1 c2 s:=Subtype.ext (funext fun i=>funext fun a=>by
  let r1:G.glued.presheaf.obj W:=c1
  let r2:G.glued.presheaf.obj W:=c2
  change ((G.ι i).app (unop W)).hom (r1*r2)*s.1 i a = _
  rw [br,bB];rfl)
 smul_zero _ :=Subtype.ext (funext fun i=>funext fun _=>bF _)
 smul_add _ _ _ :=Subtype.ext (funext fun i=>funext fun _=>mul_add _ _ _)
 add_smul c1 c2 s:=Subtype.ext (funext fun i=>funext fun a=>by
  let r1:G.glued.presheaf.obj W:=c1
  let r2:G.glued.presheaf.obj W:=c2
  change ((G.ι i).app (unop W)).hom (r1+r2)*s.1 i a = _
  rw [bs,bI];rfl)
 zero_smul _ :=Subtype.ext (funext fun i=>funext fun _=>by
  change ((G.ι i).app (unop W)).hom 0 * _ = 0;rw [bx,bG])
def go (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤)) :
  G.glued.Modules where
 val:=
  {
   obj:=fun W=>ModuleCat.of (G.glued.ringCatSheaf.obj.obj W) (gc G r M (unop W))
   map:=fun {W1 W2} f=>
     ModuleCat.ofHom
      (X:=ModuleCat.of (G.glued.ringCatSheaf.obj.obj W1) (gc G r M (unop W1)))
      (Y:=(ModuleCat.restrictScalars (G.glued.ringCatSheaf.obj.map f).hom).obj
       (ModuleCat.of (G.glued.ringCatSheaf.obj.obj W2) (gc G r M (unop W2))))
     {
      toFun:=gd G r M (leOfHom f.unop)
      map_add':=fun _ _=>Subtype.ext (funext fun _=>funext fun _=>bs _ _ _)
      map_smul':=fun c s=>Subtype.ext (funext fun i=>funext fun a=>by
       let c0:G.glued.presheaf.obj W1:=c
       change (G.U i).presheaf.map _ ((G.ι i).app (unop W1) c0*s.1 i a) =(G.ι i).app (unop W2) (G.glued.presheaf.map f c0)*(G.U i).presheaf.map _ (s.1 i a)
       rw [br]
       exact congrArg (· * _)
        (aa ((G.ι i).naturality f) c0).symm)}
   map_id:=fun W=>ModuleCat.hom_ext (LinearMap.ext fun s=>Subtype.ext
     (funext fun i=>funext fun a=>aa ((G.U i).presheaf.map_id _) (s.1 i a)))
   map_comp:=fun f g=>ModuleCat.hom_ext (LinearMap.ext fun s=>Subtype.ext
     (funext fun i=>funext fun a=>aa ((G.U i).presheaf.map_comp _ _) (s.1 i a)))}
 isSheaf:=by
  change TopCat.Presheaf.IsSheaf _
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have q4:∀ i:G.J,(G.ι i)⁻¹ᵁ(⨆ l,U l) = ⨆ l,(G.ι i)⁻¹ᵁ(U l):=fun i=>Opens.ext (by ext x;simp [mem_iUnion])
  have q5:∀(i:G.J) (a:Fin r),
     ∃! g:((G.U i).presheaf.obj (op ((G.ι i)⁻¹ᵁ(⨆ l,U l))):Type _),
      ∀ l : ι,(G.U i).presheaf.map
       (homOfLE (fun _ hy=>Opens.mem_iSup.mpr ⟨l,hy⟩:
        (G.ι i)⁻¹ᵁU l≤(G.ι i)⁻¹ᵁ(⨆ l,U l))).op g=(sf l).1 i a:=by
   intro i a
   have u2:=(TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (G.U i).presheaf).mp (G.U i).sheaf.2
   have u0:TopCat.Presheaf.IsCompatible (G.U i).presheaf
      (fun l=>(G.ι i)⁻¹ᵁU l) (fun l=>(sf l).1 i a):=fun l1 l2=>
     congrFun (congrFun (congrArg Subtype.val (hsf l1 l2)) i) a
   obtain⟨g0,hg0,u3⟩:=u2 (fun l=>(G.ι i)⁻¹ᵁU l) (fun l=>(sf l).1 i a) u0
   refine⟨(G.U i).presheaf.map (eqToHom (q4 i)).op g0,fun l=> ?_,fun y hy=> ?_⟩
   · exact (aa ((G.U i).presheaf.map_comp _ _).symm g0).trans (hg0 l)
   · have hy0:(G.U i).presheaf.map (eqToHom (q4 i).symm).op y=g0:=u3 _ fun l=>
      (aa ((G.U i).presheaf.map_comp _ _).symm y).trans (hy l)
     rw [←hy0]
     refine (aa ((G.U i).presheaf.map_id _) y).symm.trans ?_
     exact (congrArg (fun m=>(G.U i).presheaf.map m y) (elim _ _)).trans
      (aa ((G.U i).presheaf.map_comp _ _) y)
  let q2:∀(i:G.J),Fin r->((G.U i).presheaf.obj (op ((G.ι i)⁻¹ᵁ(⨆ l,U l))):Type _):=
   fun i a=>(q5 i a).exists.choose
  have q1:∀(i:G.J) (a:Fin r) (l : ι),
     (G.U i).presheaf.map
      (homOfLE (fun _ hy=>Opens.mem_iSup.mpr ⟨l,hy⟩:
       (G.ι i)⁻¹ᵁU l≤(G.ι i)⁻¹ᵁ(⨆ l,U l))).op (q2 i a)=(sf l).1 i a:=
   fun i a l=>(q5 i a).exists.choose_spec l
  have q7:∀(i j:G.J) (a:Fin r),
     let W:=⨆ l,U l
     let q6:(G.V (i,j)).Opens:=(G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁW)
     have q8:(G.t i j)⁻¹ᵁ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW))=q6:=
      Opens.ext (Set.ext fun z=>by
       show (G.t i j≫G.f j i≫G.ι j).base z∈W↔(G.f i j≫G.ι i).base z∈W
       rw [G.glue_condition i j])
     (G.f i j).app ((G.ι i)⁻¹ᵁW) (q2 i a) =
      ∑ b:Fin r,
       (G.V (i,j)).presheaf.map (homOfLE (bU:q6≤⊤)).op (M i j a b) *
        (G.V (i,j)).presheaf.map (eqToHom q8.symm).op
         ((G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW))
          ((G.f j i).app ((G.ι j)⁻¹ᵁW) (q2 j b))):=by
   intro i j a
   let W:=⨆ l,U l
   let q6:(G.V (i,j)).Opens:=(G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁW)
   let q3 : ι->(G.V (i,j)).Opens:=fun l=>(G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁU l)
   have q0:q6 = ⨆ l,q3 l:=Opens.ext (by ext z;simp [q6,W,q3,mem_iUnion])
   have u4:=(TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (G.V (i,j)).presheaf).mp
     (G.V (i,j)).sheaf.property
   have u1:∀ x1 x2:(G.V (i,j)).presheaf.obj (op q6),
      (∀ l : ι,(G.V (i,j)).presheaf.map (homOfLE (q0.symm▸le_iSup q3 l)).op x1 =(G.V (i,j)).presheaf.map (homOfLE (q0.symm▸le_iSup q3 l)).op x2)->x1=x2:=by
     intro x1 x2 u5
     have q9:TopCat.Presheaf.IsCompatible (G.V (i,j)).presheaf q3
       (fun l=>(G.V (i,j)).presheaf.map (homOfLE (q0.symm▸le_iSup q3 l)).op x1):=
      fun l1 l2=>by
       rw [←ConcreteCategory.comp_apply,←ConcreteCategory.comp_apply, ←Functor.map_comp,←Functor.map_comp];rfl
     have h1:(G.V (i,j)).presheaf.map (eqToHom q0.symm).op x1 =
       (G.V (i,j)).presheaf.map (eqToHom q0.symm).op x2:=
      (u4 q3 _ q9).unique
       (fun l=>by rw [←ConcreteCategory.comp_apply,←Functor.map_comp];rfl)
       (fun l=>(aa ((G.V (i,j)).presheaf.map_comp _ _).symm x2).trans
        ((congrArg (fun g=>(G.V (i,j)).presheaf.map g x2) (elim _ _)).trans (u5 l).symm))
     have h2:=congrArg ((G.V (i,j)).presheaf.map (eqToHom q0).op) h1
     have hL2:(G.V (i,j)).presheaf.map (eqToHom q0).op
       ((G.V (i,j)).presheaf.map (eqToHom q0.symm).op x1)=x1:=
      (aa ((G.V (i,j)).presheaf.map_comp _ _).symm x1).trans
       ((congrArg (fun g=>(G.V (i,j)).presheaf.map g x1) (elim _ (𝟙 (op q6)))).trans
        (aa ((G.V (i,j)).presheaf.map_id (op q6)) x1))
     have hR2:(G.V (i,j)).presheaf.map (eqToHom q0).op
       ((G.V (i,j)).presheaf.map (eqToHom q0.symm).op x2)=x2:=
      (aa ((G.V (i,j)).presheaf.map_comp _ _).symm x2).trans
       ((congrArg (fun g=>(G.V (i,j)).presheaf.map g x2) (elim _ (𝟙 (op q6)))).trans
        (aa ((G.V (i,j)).presheaf.map_id (op q6)) x2))
     exact hL2.symm.trans (h2.trans hR2)
   refine u1 _ _ fun l=> ?_
   have u2:(G.ι i)⁻¹ᵁU l≤(G.ι i)⁻¹ᵁW:=
     fun _ hy=>Opens.mem_iSup.mpr ⟨l,hy⟩
   have u7:(G.ι j)⁻¹ᵁU l≤(G.ι j)⁻¹ᵁW:=
     fun _ hy=>Opens.mem_iSup.mpr ⟨l,hy⟩
   have u6:(G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁU l)≤(G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW):=
     fun _ hy=>u7 hy
   have hL:=(aa ((G.f i j).naturality (homOfLE u2).op)
     (q2 i a)).symm.trans (congrArg ((G.f i j).app _) (q1 i a l))
   refine hL.trans (((sf l).2 i j a).trans ?_)
   rw [bz];refine aC rfl fun b _=> ?_
   rw [br];congr 1
   · exact (aa ((G.V (i,j)).presheaf.map_comp _ _).symm (M i j a b)).symm
   · have hfj:=(aa ((G.f j i).naturality (homOfLE u7).op)
      (q2 j b)).symm.trans (congrArg ((G.f j i).app _) (q1 j b l))
     have htj:=(aa ((G.t i j).naturality (homOfLE u6).op)
      ((G.f j i).app _ (q2 j b))).symm.trans (congrArg ((G.t i j).app _) hfj)
     rw [←htj]
     let x0:=(G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁW))
      ((G.f j i).app ((G.ι j)⁻¹ᵁW) (q2 j b))
     exact ((aa ((G.V (i,j)).presheaf.map_comp _ _).symm x0).trans
      ((congrArg (fun g=>(G.V (i,j)).presheaf.map g x0) (elim _ _)).trans
       (aa ((G.V (i,j)).presheaf.map_comp _ _) x0))).symm
  refine⟨⟨q2,q7⟩,fun l=>Subtype.ext (funext fun i=>funext fun a=>q1 i a l),
   fun y hy=>Subtype.ext (funext fun i=>funext fun a=>
     (q5 i a).unique (fun l=>congrFun (congrFun (congrArg Subtype.val (hy l)) i) a)
      (q1 i a))⟩
lemma gp {X Y:aL} (f:X⟶Y) [aG f]
  (U:Y.Opens) (hU:U≤ f.opensRange):IsIso (f.app U):=by
 have q0:f ''ᵁ (f⁻¹ᵁU)=U:=Opens.ext (Set.ext fun y=>
  ⟨fun ⟨x,hx,hxy⟩=>hxy▸hx,fun hy=>by
   obtain⟨x,rfl⟩:=hU hy;exact⟨x,hy,rfl⟩⟩)
 have :IsIso (f.app (f ''ᵁ (f⁻¹ᵁU))):=inferInstanceAs (IsIso (f.c.app (op (f ''ᵁ (f⁻¹ᵁU)))))
 have q1:f.app U=Y.presheaf.map (eqToHom q0).op≫f.app (f ''ᵁ (f⁻¹ᵁU))≫
   X.presheaf.map (eqToHom (congrArg (f⁻¹ᵁ ·) q0).symm).op:=by
  rw [←assoc,f.naturality (eqToHom q0).op,assoc,←Functor.map_comp,
   show ((Opens.map f.base).map (eqToHom q0).op.unop).op≫
    (eqToHom (congrArg (f⁻¹ᵁ ·) q0).symm).op = 𝟙 (op (f⁻¹ᵁU)) from
    elim _ _,X.presheaf.map_id,comp_id]
 rw [q1];infer_instance
lemma gq (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
  (u4:∀ i:G.J,M i i=1)
  (q9:∀(i j k:G.J),
    (M i k).map ((pullback.snd (G.f i j) (G.f i k)).appTop).hom =
     (M i j).map ((pullback.fst (G.f i j) (G.f i k)).appTop).hom * (M j k).map ((G.t' i j k≫pullback.fst (G.f j k) (G.f j i)).appTop).hom)
  (k:G.J) :
  ∃ eSec:Fin r->gc G r M (G.ι k).opensRange,∀ c a:Fin r,(eSec c).1 k a=if a=c then 1 else 0:=by
 let Uk:G.glued.Opens:=(G.ι k).opensRange
 have q2:∀(i:G.J) (W:G.glued.Opens),W≤Uk →
    (G.ι i)⁻¹ᵁW≤(G.f i k).opensRange:=by
  intro i W hW y hy
  obtain⟨yk,hyk⟩:=hW hy
  obtain⟨wp,w0,_⟩:=Scheme.Pullback.exists_preimage_pullback y yk hyk.symm
  let u5:G.V (i,k)≅pullback (G.ι i) (G.ι k):=Limits.IsLimit.conePointUniqueUpToIso (G.vPullbackConeIsLimit i k) (Limits.limit.isLimit _)
  have hp1:u5.inv≫G.f i k=pullback.fst (G.ι i) (G.ι k):=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp (G.vPullbackConeIsLimit i k)
     (Limits.limit.isLimit _) Limits.WalkingCospan.left
  exact⟨u5.inv.base wp,(congrArg (fun m=>m.base wp) hp1).trans w0⟩
 let q0:∀(c:Fin r) (i:G.J) (a:Fin r),
    ((G.U i).presheaf.obj (op ((G.ι i)⁻¹ᵁUk)):Type _):=fun c i a=>
  have :IsIso ((G.f i k).app ((G.ι i)⁻¹ᵁUk)):=gp (G.f i k) _ (q2 i Uk le_rfl)
  inv ((G.f i k).app ((G.ι i)⁻¹ᵁUk))
    ((G.V (i,k)).presheaf.map (homOfLE bU).op (M i k a c))
 have q1:∀(c:Fin r) (i:G.J) (a:Fin r),
    (G.f i k).app ((G.ι i)⁻¹ᵁUk) (q0 c i a) =(G.V (i,k)).presheaf.map (homOfLE bU).op (M i k a c):=fun c i a=>by
  have :IsIso ((G.f i k).app ((G.ι i)⁻¹ᵁUk)):=gp (G.f i k) _ (q2 i Uk le_rfl)
  exact aa (IsIso.inv_hom_id ((G.f i k).app ((G.ι i)⁻¹ᵁUk))) _
 have q7:∀(c a:Fin r),
    q0 c k a=if a=c then 1 else 0:=fun c a=>by
  have :IsIso ((G.f k k).app ((G.ι k)⁻¹ᵁUk)):=gp (G.f k k) _ (q2 k Uk le_rfl)
  apply (ConcreteCategory.bijective_of_isIso ((G.f k k).app ((G.ι k)⁻¹ᵁUk))).1
  rw [q1,u4 k]
  by_cases w1:a=c
  · subst w1;simp only [Matrix.one_apply_eq,↓reduceIte,bw]
  · simp only [Matrix.one_apply_ne w1,if_neg w1,bx]
 have q5:∀(c:Fin r) (i j:G.J) (a:Fin r),
    let q6:(G.V (i,j)).Opens:=(G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁUk)
    have u0:(G.t i j)⁻¹ᵁ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁUk))=q6:=
     Opens.ext (Set.ext fun z=>by
      show (G.t i j≫G.f j i≫G.ι j).base z∈Uk↔(G.f i j≫G.ι i).base z∈Uk
      rw [G.glue_condition i j])
    (G.f i j).app ((G.ι i)⁻¹ᵁUk) (q0 c i a) =
     ∑ b:Fin r,
      (G.V (i,j)).presheaf.map (homOfLE (bU:q6≤⊤)).op (M i j a b) *
       (G.V (i,j)).presheaf.map (eqToHom u0.symm).op
        ((G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁUk))
         ((G.f j i).app ((G.ι j)⁻¹ᵁUk) (q0 c j b))):=by
  intro c i j a
  let q6:(G.V (i,j)).Opens:=(G.f i j)⁻¹ᵁ((G.ι i)⁻¹ᵁUk)
  let p1:pullback (G.f i j) (G.f i k)⟶G.V (i,j):=pullback.fst (G.f i j) (G.f i k)
  let p2:pullback (G.f i j) (G.f i k)⟶G.V (i,k):=pullback.snd (G.f i j) (G.f i k)
  have q8:q6≤p1.opensRange:=fun z hz=>by
    obtain⟨w,hw⟩:=q2 i Uk le_rfl hz
    obtain⟨u,hu1,_⟩:=Scheme.Pullback.exists_preimage_pullback z w hw.symm
    exact⟨u,hu1⟩
  have :IsIso (p1.app q6):=gp p1 q6 q8
  apply (ConcreteCategory.bijective_of_isIso (p1.app q6)).1
  have hL:p1.app q6 ((G.f i j).app ((G.ι i)⁻¹ᵁUk) (q0 c i a)) =
     (pullback (G.f i j) (G.f i k)).presheaf.map (homOfLE bU).op (p2.appTop (M i k a c)):=by
    have hc1:p1.app q6 ((G.f i j).app ((G.ι i)⁻¹ᵁUk) (q0 c i a)) =
      (p1≫G.f i j).app ((G.ι i)⁻¹ᵁUk) (q0 c i a):=by
     rw [comp_app];rfl
    have hc2:(p1≫G.f i j).app ((G.ι i)⁻¹ᵁUk) (q0 c i a) =
      (pullback (G.f i j) (G.f i k)).presheaf.map
       (eqToHom (by rw [pullback.condition])).op
       ((p2≫G.f i k).app ((G.ι i)⁻¹ᵁUk) (q0 c i a)):=
     aa
      (congr_app (pullback.condition (f:=G.f i j) (g:=G.f i k)) _) _
    have w2:(p2≫G.f i k).app ((G.ι i)⁻¹ᵁUk) (q0 c i a) =
      p2.app ((G.f i k)⁻¹ᵁ((G.ι i)⁻¹ᵁUk))
       ((G.V (i,k)).presheaf.map (homOfLE bU).op (M i k a c)):=by
     rw [comp_app];exact congrArg _ (q1 c i a)
    rw [hc1,hc2,w2]
    have u1:=aa
     (p2.naturality (homOfLE (bU:(G.f i k)⁻¹ᵁ((G.ι i)⁻¹ᵁUk)≤⊤)).op) (M i k a c)
    refine (congrArg ((pullback (G.f i j) (G.f i k)).presheaf.map (eqToHom _).op) u1).trans ?_
    let z0:=p2.appTop (M i k a c)
    exact (aa
     ((pullback (G.f i j) (G.f i k)).presheaf.map_comp _ _).symm z0).trans
     (congrArg (fun g=>(pullback (G.f i j) (G.f i k)).presheaf.map g z0)
      (elim _ _))
  have q3:=congrFun (congrFun (q9 i j k) a) c
  simp only [al,ak] at q3
  rw [hL,q3,bz,bz]
  refine aC rfl fun b _=> ?_
  rw [br,br];congr 1
  · have u1:=aa (p1.naturality (homOfLE (bU:q6≤⊤)).op) (M i j a b)
    exact u1.symm
  ·
    let q₁:pullback (G.f j k) (G.f j i)⟶G.V (j,k):=pullback.fst (G.f j k) (G.f j i)
    let q₂:pullback (G.f j k) (G.f j i)⟶G.V (j,i):=pullback.snd (G.f j k) (G.f j i)
    have u6:G.t' i j k≫q₁≫G.f j k=p1≫G.t i j≫G.f j i:=by
     rw [pullback.condition (f:=G.f j k) (g:=G.f j i),←assoc,G.t_fac i j k,assoc]
    have h1:=aa
     (congr_app u6 ((G.ι j)⁻¹ᵁUk)) (q0 c j b)
    have h1L:(G.t' i j k≫q₁≫G.f j k).app ((G.ι j)⁻¹ᵁUk) (q0 c j b) =
      (G.t' i j k≫q₁).app ((G.f j k)⁻¹ᵁ((G.ι j)⁻¹ᵁUk))
       ((G.V (j,k)).presheaf.map (homOfLE bU).op (M j k b c)):=by
     have hc4:((G.t' i j k≫q₁)≫G.f j k).app ((G.ι j)⁻¹ᵁUk) (q0 c j b) =
       (G.t' i j k≫q₁).app ((G.f j k)⁻¹ᵁ((G.ι j)⁻¹ᵁUk))
        ((G.f j k).app ((G.ι j)⁻¹ᵁUk) (q0 c j b)):=by
      rw [comp_app];rfl
     exact hc4.trans (congrArg _ (q1 c j b))
    have u7:=aa
     ((G.t' i j k≫q₁).naturality (homOfLE (bU:(G.f j k)⁻¹ᵁ((G.ι j)⁻¹ᵁUk)≤⊤)).op)
     (M j k b c)
    have u2:q6=(G.t i j)⁻¹ᵁ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁUk)):=
     Opens.ext (Set.ext fun z=>by
      have hgc:G.f i j≫G.ι i=G.t i j≫G.f j i≫G.ι j:=(G.glue_condition i j).symm
      change (G.f i j≫G.ι i).base z∈Uk↔(G.t i j≫G.f j i≫G.ι j).base z∈Uk
      rw [hgc])
    have u8:=aa (p1.naturality (eqToHom u2).op)
     ((G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁUk))
      ((G.f j i).app ((G.ι j)⁻¹ᵁUk) (q0 c j b)))
    have q4:p1⁻¹ᵁq6=(G.t' i j k≫q₁)⁻¹ᵁ((G.f j k)⁻¹ᵁ((G.ι j)⁻¹ᵁUk)):=
     Opens.ext (Set.ext fun z=>by
      have u9:p1≫G.f i j≫G.ι i=G.t' i j k≫q₁≫G.f j k≫G.ι j:=by
       have :=u6 =≫G.ι j
       simp only [assoc] at this ⊢
       rw [this,←G.glue_condition i j]
      exact Iff.of_eq (congrArg (fun m : _⟶G.glued=>m.base z∈Uk) u9))
    let z0:=(G.t' i j k≫q₁).appTop (M j k b c)
    have u3:(pullback (G.f i j) (G.f i k)).presheaf.map (homOfLE bU).op z0 =
      (pullback (G.f i j) (G.f i k)).presheaf.map (eqToHom q4).op
       ((G.t' i j k≫q₁).app ((G.f j k)⁻¹ᵁ((G.ι j)⁻¹ᵁUk))
        ((G.V (j,k)).presheaf.map (homOfLE bU).op (M j k b c))):=
     ((congrArg (fun g=>(pullback (G.f i j) (G.f i k)).presheaf.map g z0)
      (elim (homOfLE (bU:p1⁻¹ᵁq6≤⊤)).op
       (((Opens.map (G.t' i j k≫q₁).base).map
        (homOfLE (bU:(G.f j k)⁻¹ᵁ((G.ι j)⁻¹ᵁUk)≤⊤))).op≫
        (eqToHom q4).op))).trans
      (aa
       ((pullback (G.f i j) (G.f i k)).presheaf.map_comp _ _) z0)).trans
      (congrArg ((pullback (G.f i j) (G.f i k)).presheaf.map (eqToHom q4).op) u7.symm)
    refine u3.trans ?_
    rw [←h1L,h1]
    let y0:=(G.t i j).app ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁUk))
     ((G.f j i).app ((G.ι j)⁻¹ᵁUk) (q0 c j b))
    have h1R:(p1≫G.t i j≫G.f j i).app ((G.ι j)⁻¹ᵁUk) (q0 c j b) =
      p1.app ((G.t i j)⁻¹ᵁ((G.f j i)⁻¹ᵁ((G.ι j)⁻¹ᵁUk))) y0:=by
     rw [comp_app,comp_app];rfl
    refine Eq.trans ?_ u8.symm
    change (pullback (G.f i j) (G.f i k)).presheaf.map (eqToHom q4).op
      ((pullback (G.f i j) (G.f i k)).presheaf.map _
       ((p1≫G.t i j≫G.f j i).app _ (q0 c j b))) =
     (pullback (G.f i j) (G.f i k)).presheaf.map _ (p1.app _ y0)
    rw [h1R]
    exact (aa
     ((pullback (G.f i j) (G.f i k)).presheaf.map_comp _ _).symm _).trans
     (congrArg (fun g=>(pullback (G.f i j) (G.f i k)).presheaf.map g (p1.app _ y0))
      (elim _ _))
 exact⟨fun c=>⟨q0 c,q5 c⟩,q7⟩
def gr (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤)) (k:G.J)
  (eSec:gc G r M (G.ι k).opensRange) :
  SheafOfModules.unit (G.ι k).opensRange.toScheme.ringCatSheaf⟶
   (go G r M).restrict (G.ι k).opensRange.ι:=
 let Uk:G.glued.Opens:=(G.ι k).opensRange
 let N:Uk.toScheme.Modules:=(go G r M).restrict Uk.ι
 {
   val:=
   {
    app:=fun V=>
     let W:G.glued.Opens:=Uk.ι ''ᵁ unop V
     have hW:W≤Uk:=fun _ ⟨x,_,hx⟩=>hx▸x.2
     have :IsIso (Uk.ι.app W):=gp Uk.ι W (fun _ ⟨x,_,hx⟩=>⟨x,hx⟩)
     let eV:unop V=Uk.ι⁻¹ᵁW:=Opens.ext (Set.ext fun x=> ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨x',hx',q4⟩=>Subtype.ext q4▸hx'⟩)
     let q1:(Uk.toScheme.presheaf.obj V:Type _)→+*
       (G.glued.presheaf.obj (op W):Type _):=
      (Uk.toScheme.presheaf.map (eqToHom eV.symm).op≫inv (Uk.ι.app W)).hom
     ModuleCat.ofHom (X:=(SheafOfModules.unit Uk.toScheme.ringCatSheaf).val.obj V)
      (Y:=N.val.obj V)
      {
       toFun:=fun f=>
         (show (N.val.obj V:Type _) from
          gi G r M W (ga W (q1 (f9 (unop V) f)))
           (gd G r M hW eSec))
       map_add':=fun f₁ f₂=>Subtype.ext (funext fun i=>funext fun a=>by
         let x1:Uk.toScheme.presheaf.obj V:=f9 (unop V) f₁
         let x2:Uk.toScheme.presheaf.obj V:=f9 (unop V) f₂
         change ((G.ι i).app W).hom (q1 (x1+x2)) * _ = _
         rw [bs,bs,bI];rfl)
       map_smul':=fun a f=>Subtype.ext (funext fun i=>funext fun d=>by
         let a0:Uk.toScheme.presheaf.obj V:=a
         let f0:Uk.toScheme.presheaf.obj V:=f9 (unop V) f
         let rA:G.glued.presheaf.obj (op W):=inv (Uk.ι.app W) (Uk.toScheme.presheaf.map (eqToHom eV.symm).op a0)
         change (G.ι i).app W (q1 (a0*f0)) * _ =(G.ι i).app W rA*((G.ι i).app W (q1 f0) * _)
         rw [br,br,bB];rfl)}
    naturality:=fun {V1 V2} g=>ModuleCat.hom_ext (LinearMap.ext fun f=>Subtype.ext
     (funext fun i=>funext fun a=>by
      let W1:G.glued.Opens:=Uk.ι ''ᵁ unop V1
      let W2:G.glued.Opens:=Uk.ι ''ᵁ unop V2
      have q5:W1≤Uk:=fun _ ⟨x,_,hx⟩=>hx▸x.2
      have q6:W2≤Uk:=fun _ ⟨x,_,hx⟩=>hx▸x.2
      have q0:W2≤W1:=fun _ ⟨x,hx,q4⟩=>⟨x,leOfHom g.unop hx,q4⟩
      have :IsIso (Uk.ι.app W1):=gp Uk.ι W1 (fun _ ⟨x,_,hx⟩=>⟨x,hx⟩)
      have :IsIso (Uk.ι.app W2):=gp Uk.ι W2 (fun _ ⟨x,_,hx⟩=>⟨x,hx⟩)
      let q2:unop V1=Uk.ι⁻¹ᵁW1:=Opens.ext (Set.ext fun x=> ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨x',hx',q4⟩=>Subtype.ext q4▸hx'⟩)
      let q3:unop V2=Uk.ι⁻¹ᵁW2:=Opens.ext (Set.ext fun x=> ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨x',hx',q4⟩=>Subtype.ext q4▸hx'⟩)
      let f0:Uk.toScheme.presheaf.obj V1:=f9 (unop V1) f
      let r1:G.glued.presheaf.obj (op W1):=inv (Uk.ι.app W1) (Uk.toScheme.presheaf.map (eqToHom q2.symm).op f0)
      let r2:G.glued.presheaf.obj (op W2):=
       inv (Uk.ι.app W2) (Uk.toScheme.presheaf.map (eqToHom q3.symm).op
         (Uk.toScheme.presheaf.map g f0))
      have hr:G.glued.presheaf.map (homOfLE q0).op r1=r2:=by
       apply (ConcreteCategory.bijective_of_isIso (Uk.ι.app W2)).1
       have hR:Uk.ι.app W2 r2 =
          Uk.toScheme.presheaf.map (eqToHom q3.symm).op (Uk.toScheme.presheaf.map g f0):=
         aa (IsIso.inv_hom_id (Uk.ι.app W2)) _
       have hL:Uk.ι.app W2 (G.glued.presheaf.map (homOfLE q0).op r1) =
          Uk.toScheme.presheaf.map (homOfLE (fun _ hy=>q0 hy)).op
           (Uk.toScheme.presheaf.map (eqToHom q2.symm).op f0):=
         (aa (Uk.ι.naturality (homOfLE q0).op) r1).trans
          (congrArg (Uk.toScheme.presheaf.map (homOfLE (fun _ hy=>q0 hy)).op)
           (aa (IsIso.inv_hom_id (Uk.ι.app W1))
            (Uk.toScheme.presheaf.map (eqToHom q2.symm).op f0)))
       rw [hL,hR]
       exact (aa (Uk.toScheme.presheaf.map_comp _ _).symm f0).trans
         ((congrArg (fun m=>Uk.toScheme.presheaf.map m f0) (elim _ _)).trans
          (aa (Uk.toScheme.presheaf.map_comp _ _) f0))
      have q7:(G.U i).presheaf.map (homOfLE (fun _ hy=>q0 hy)).op
         ((G.ι i).app W1 r1*(G.U i).presheaf.map (homOfLE (fun _ hy=>q5 hy)).op (eSec.1 i a)) =
         (G.ι i).app W2 r2*(G.U i).presheaf.map (homOfLE (fun _ hy=>q6 hy)).op (eSec.1 i a):=by
       rw [br,←hr];congr 1
       · exact (aa ((G.ι i).naturality (homOfLE q0).op) r1).symm
       · exact aa ((G.U i).presheaf.map_comp _ _).symm
          (eSec.1 i a)
      exact q7.symm))}}
def gs (G:GlueData) (r:ℕ)
  (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤)) (k:G.J) (c:Fin r) :
  (go G r M).restrict (G.ι k).opensRange.ι⟶
   SheafOfModules.unit (G.ι k).opensRange.toScheme.ringCatSheaf:=
 let Uk:G.glued.Opens:=(G.ι k).opensRange
 let N:Uk.toScheme.Modules:=(go G r M).restrict Uk.ι
 {
   val:=
   {
    app:=fun V=>
     let W:G.glued.Opens:=Uk.ι ''ᵁ unop V
     have hW:W≤Uk:=fun _ ⟨x,_,hx⟩=>hx▸x.2
     have :IsIso ((G.ι k).app W):=gp (G.ι k) W hW
     let eV:unop V=Uk.ι⁻¹ᵁW:=Opens.ext (Set.ext fun x=> ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨x',hx',q3⟩=>Subtype.ext q3▸hx'⟩)
     let q1:((G.U k).presheaf.obj (op ((G.ι k)⁻¹ᵁW)):Type _)→+*
       (Uk.toScheme.presheaf.obj V:Type _):=
      (inv ((G.ι k).app W)≫Uk.ι.app W≫Uk.toScheme.presheaf.map (eqToHom eV).op).hom
     ModuleCat.ofHom (X:=N.val.obj V)
      (Y:=(SheafOfModules.unit Uk.toScheme.ringCatSheaf).val.obj V)
      {
       toFun:=fun s=>
        let s0:gc G r M W:=s
        f8 (unop V) (q1 (s0.1 k c))
       map_add':=fun s1 s2=>bs q1 ((s1:gc G r M W).1 k c) ((s2:gc G r M W).1 k c)
       map_smul':=fun a s=>by
        let s:gc G r M W:=s
        let a0:Uk.toScheme.presheaf.obj V:=a
        have :IsIso (Uk.ι.app W):=gp Uk.ι W (fun _ ⟨x,_,hx⟩=>⟨x,hx⟩)
        let rW:G.glued.presheaf.obj (op W):=inv (Uk.ι.app W) (Uk.toScheme.presheaf.map (eqToHom eV.symm).op a0)
        change f8 (unop V) (q1 ((G.ι k).app W rW*s.1 k c)) =f8 (unop V) (a0*q1 (s.1 k c))
        rw [br]
        have h1:inv ((G.ι k).app W) ((G.ι k).app W rW)=rW:=aa (IsIso.hom_inv_id ((G.ι k).app W)) rW
        have h2:Uk.ι.app W rW=Uk.toScheme.presheaf.map (eqToHom eV.symm).op a0:=aa (IsIso.inv_hom_id (Uk.ι.app W)) _
        dsimp only [q1,CommRingCat.hom_comp,RingHom.comp_apply]
        rw [h1,h2]
        exact congrArg (· * _) ((aa
         (Uk.toScheme.presheaf.map_comp (eqToHom eV.symm).op (eqToHom eV).op).symm a0).trans
         ((congrArg (fun m=>Uk.toScheme.presheaf.map m a0) (elim _ (𝟙 V))).trans
          (aa (Uk.toScheme.presheaf.map_id V) a0)))}
    naturality:=fun {V1 V2} g=>ModuleCat.hom_ext (LinearMap.ext fun (s:gc G r M _)=>by
     let W1:G.glued.Opens:=Uk.ι ''ᵁ unop V1
     let W2:G.glued.Opens:=Uk.ι ''ᵁ unop V2
     have q4:W1≤Uk:=fun _ ⟨x,_,hx⟩=>hx▸x.2
     have q5:W2≤Uk:=fun _ ⟨x,_,hx⟩=>hx▸x.2
     have q0:W2≤W1:=fun _ ⟨x,hx,q3⟩=>⟨x,leOfHom g.unop hx,q3⟩
     have :IsIso ((G.ι k).app W1):=gp (G.ι k) W1 q4
     have :IsIso ((G.ι k).app W2):=gp (G.ι k) W2 q5
     let q7:unop V1=Uk.ι⁻¹ᵁW1:=Opens.ext (Set.ext fun x=> ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨x',hx',q3⟩=>Subtype.ext q3▸hx'⟩)
     let q2:unop V2=Uk.ι⁻¹ᵁW2:=Opens.ext (Set.ext fun x=> ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨x',hx',q3⟩=>Subtype.ext q3▸hx'⟩)
     let x1:G.glued.presheaf.obj (op W1):=inv ((G.ι k).app W1) (s.1 k c)
     have q6:inv ((G.ι k).app W2)
       ((G.U k).presheaf.map (homOfLE (fun _ hy=>q0 hy)).op (s.1 k c)) =
       G.glued.presheaf.map (homOfLE q0).op x1:=by
      apply (ConcreteCategory.bijective_of_isIso ((G.ι k).app W2)).1
      refine (aa (IsIso.inv_hom_id ((G.ι k).app W2)) _).trans
       (Eq.trans ?_
        (aa ((G.ι k).naturality (homOfLE q0).op) x1).symm)
      exact congrArg ((G.U k).presheaf.map (homOfLE (fun _ hy=>q0 hy)).op)
       (aa (IsIso.inv_hom_id ((G.ι k).app W1)) (s.1 k c)).symm
     apply congrArg (f8 (unop V2))
     refine (congrArg (fun u=>Uk.toScheme.presheaf.map (eqToHom q2).op (Uk.ι.app W2 u))
      q6).trans ?_
     refine (congrArg (Uk.toScheme.presheaf.map (eqToHom q2).op)
      (aa (Uk.ι.naturality (homOfLE q0).op) x1)).trans ?_
     let z0:=Uk.ι.app W1 x1
     exact (aa (Uk.toScheme.presheaf.map_comp _ _).symm z0).trans
      ((congrArg (fun m=>Uk.toScheme.presheaf.map m z0) (elim _ _)).trans
       (aa (Uk.toScheme.presheaf.map_comp _ _) z0)))}}
def gu (G:GlueData) (r:ℕ)
   (M:∀ i j:G.J,aW (Fin r) (Fin r) Γ(G.V (i,j),⊤))
   (q9:∀ i:G.J,M i i=1)
   (q4:∀ i j k:G.J,
     (M i k).map (pullback.snd (G.f i j) (G.f i k)).appTop.hom =
      (M i j).map (pullback.fst (G.f i j) (G.f i k)).appTop.hom * (M j k).map (G.t' i j k≫pullback.fst (G.f j k) (G.f j i)).appTop.hom)
   (k:G.J) :
   (go G r M).restrict (G.ι k).opensRange.ι≅free (Fin r):=by
 let Uk:G.glued.Opens:=(G.ι k).opensRange
 let N:Uk.toScheme.Modules:=(go G r M).restrict Uk.ι
 have q5:∀(i:G.J) (W:G.glued.Opens),W≤Uk →
     (G.ι i)⁻¹ᵁW≤(G.f i k).opensRange:=by
   intro i W hW y hy
   obtain⟨yk,hyk⟩:=hW hy
   obtain⟨wp,u4,_⟩:=Scheme.Pullback.exists_preimage_pullback y yk hyk.symm
   let u0:G.V (i,k)≅pullback (G.ι i) (G.ι k):=Limits.IsLimit.conePointUniqueUpToIso (G.vPullbackConeIsLimit i k) (Limits.limit.isLimit _)
   have hp1:u0.inv≫G.f i k=pullback.fst (G.ι i) (G.ι k):=
     Limits.IsLimit.conePointUniqueUpToIso_inv_comp (G.vPullbackConeIsLimit i k)
      (Limits.limit.isLimit _) Limits.WalkingCospan.left
   exact⟨u0.inv.base wp,(congrArg (fun m=>m.base wp) hp1).trans u4⟩
 let q8:=(gq G r M q9 q4 k).choose
 have q0:=(gq G r M q9 q4 k).choose_spec
 let q2:Fin r->(SheafOfModules.unit Uk.toScheme.ringCatSheaf⟶N):=
   fun c=>gr G r M k (q8 c)
 let q3:Fin r->(N⟶SheafOfModules.unit Uk.toScheme.ringCatSheaf):=
   fun c=>gs G r M k c
 have q1:∀(W:G.glued.Opens) (hW:W≤Uk) (s:gc G r M W),
     (∀ a:Fin r,s.1 k a=0)->s=0:=fun W hW s hk=>by
   apply Subtype.ext;funext i a
   have :IsIso ((G.f i k).app ((G.ι i)⁻¹ᵁW)):=gp (G.f i k) _ (q5 i W hW)
   apply (ConcreteCategory.bijective_of_isIso ((G.f i k).app ((G.ι i)⁻¹ᵁW))).1
   refine (s.2 i k a).trans (Eq.trans ?_ (bx ((G.f i k).app ((G.ι i)⁻¹ᵁW)).hom).symm)
   refine Finset.sum_eq_zero fun b _=> ?_
   rw [hk b,bx,bx,bx,bF]
 refine gb N r q2 q3 (fun c1 c2=> ?_) ?_
 · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V=>
     ModuleCat.hom_ext (LinearMap.ext fun f=> ?_))
   let W:G.glued.Opens:=Uk.ι ''ᵁ unop V
   have hW:W≤Uk:=fun _ ⟨x,_,hx⟩=>hx▸x.2
   have :IsIso ((G.ι k).app W):=gp (G.ι k) W hW
   have :IsIso (Uk.ι.app W):=gp Uk.ι W (fun _ ⟨x,_,hx⟩=>⟨x,hx⟩)
   let eV:unop V=Uk.ι⁻¹ᵁW:=Opens.ext (Set.ext fun x=> ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨x',hx',u5⟩=>Subtype.ext u5▸hx'⟩)
   let f0:Uk.toScheme.presheaf.obj V:=f9 (unop V) f
   let rW:G.glued.presheaf.obj (op W):=inv (Uk.ι.app W) (Uk.toScheme.presheaf.map (eqToHom eV.symm).op f0)
   change f8 (unop V) (Uk.toScheme.presheaf.map (eqToHom eV).op (Uk.ι.app W
      (inv ((G.ι k).app W) ((G.ι k).app W rW * (G.U k).presheaf.map _ ((q8 c1).1 k c2))))) = _
   rw [q0 c1 c2]
   by_cases u6:c1=c2
   · subst u6
     simp only [↓reduceIte,bw,bD]
     change f8 (unop V) _ = f8 (unop V) f0
     apply congrArg (f8 (unop V))
     refine (congrArg (fun u=>Uk.toScheme.presheaf.map (eqToHom eV).op (Uk.ι.app W u))
      (aa (IsIso.hom_inv_id ((G.ι k).app W)) rW)).trans ?_
     refine (congrArg (Uk.toScheme.presheaf.map (eqToHom eV).op)
      (aa (IsIso.inv_hom_id (Uk.ι.app W)) _)).trans ?_
     exact (aa (Uk.toScheme.presheaf.map_comp _ _).symm f0).trans
      ((congrArg (fun m=>Uk.toScheme.presheaf.map m f0) (elim _ (𝟙 V))).trans
        (aa (Uk.toScheme.presheaf.map_id V) f0))
   · rw [if_neg (Ne.symm u6),if_neg u6,bx,bF,bx,bx,bx];rfl
 · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V=>
     ModuleCat.hom_ext (LinearMap.ext fun s=> ?_))
   let s0:gc G r M (Uk.ι ''ᵁ unop V):=s
   let W:G.glued.Opens:=Uk.ι ''ᵁ unop V
   have hW:W≤Uk:=fun _ ⟨x,_,hx⟩=>hx▸x.2
   have :IsIso ((G.ι k).app W):=gp (G.ι k) W hW
   have :IsIso (Uk.ι.app W):=gp Uk.ι W (fun _ ⟨x,_,hx⟩=>⟨x,hx⟩)
   let eV:unop V=Uk.ι⁻¹ᵁW:=Opens.ext (Set.ext fun x=> ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨x',hx',u5⟩=>Subtype.ext u5▸hx'⟩)
   let u3:gc G r M W:=((∑ c:Fin r,q3 c≫q2 c).val.app V) s0
   suffices hdiff:u3-s0=0 from sub_eq_zero.mp hdiff
   refine q1 W hW (u3-s0) fun a=> ?_
   have u7:u3.1 k a = ∑ c:Fin r,
      ((q3 c≫q2 c).val.app V s:gc G r M W).1 k a:=by
     have q6:∀(S:aJ (Fin r)) (g:Fin r->gc G r M W),
        (∑ c∈S,g c).1 k a = ∑ c∈S,(g c).1 k a:=fun S g=>by
      induction S using Finset.induction_on with
      | empty=>rfl
      | insert c S hcS ih=>rw [Finset.sum_insert hcS,Finset.sum_insert hcS,←ih];rfl
     have q7:∀(S:aJ (Fin r)),
        (((∑ c∈S,q3 c≫q2 c).val.app V) s:gc G r M W) =∑ c∈S,(((q3 c≫q2 c).val.app V) s:gc G r M W):=fun S=>by
      induction S using Finset.induction_on with
      | empty=>rfl
      | insert c S hcS ih=>
         rw [Finset.sum_insert hcS,Finset.sum_insert hcS]
         exact congrArg₂ (· + ·) rfl ih
     exact (congrArg (fun t:gc G r M W=>t.1 k a) (q7 univ)).trans
      (q6 univ _)
   change u3.1 k a+(-s0.1 k a)=0
   rw [u7,Finset.sum_eq_single a]
   · have u1:((q3 a≫q2 a).val.app V s:gc G r M W).1 k a=s0.1 k a:=by
      change (G.ι k).app W (inv (Uk.ι.app W)
         (Uk.toScheme.presheaf.map (eqToHom eV.symm).op
          (Uk.toScheme.presheaf.map (eqToHom eV).op
           (Uk.ι.app W (inv ((G.ι k).app W) (s0.1 k a)))))) *
        (G.U k).presheaf.map _ ((q8 a).1 k a)=s0.1 k a
      rw [q0 a a,if_pos rfl,bw,bD]
      have u2:Uk.toScheme.presheaf.map (eqToHom eV.symm).op
         (Uk.toScheme.presheaf.map (eqToHom eV).op
          (Uk.ι.app W (inv ((G.ι k).app W) (s0.1 k a)))) =
         Uk.ι.app W (inv ((G.ι k).app W) (s0.1 k a)):=by
        refine (aa (Uk.toScheme.presheaf.map_comp _ _).symm _).trans ?_
        rw [←op_comp,bV,bW,op_id,Uk.toScheme.presheaf.map_id];rfl
      rw [u2]
      exact (congrArg ((G.ι k).app W)
        (aa (IsIso.hom_inv_id (Uk.ι.app W)) _)).trans
        (aa (IsIso.inv_hom_id ((G.ι k).app W)) (s0.1 k a))
     rw [u1,add_neg_cancel]
   · intro c _ hca
     change (G.ι k).app W _ * (G.U k).presheaf.map _ ((q8 c).1 k a)=0
     rw [q0 c a,if_neg (Ne.symm hca),bx,bF]
   · intro ha;exact absurd (mem_univ a) ha
def gv {X:aL} :
   (free (R:=X.ringCatSheaf) (Fin 1))≅
    SheafOfModules.unit X.ringCatSheaf:=by
 let U0:X.Modules:=SheafOfModules.unit X.ringCatSheaf
 let F1:X.Modules:=free (R:=X.ringCatSheaf) (Fin 1)
 let e1:U0.sections:=U0.unitHomEquiv (𝟙 U0)
 let b0:F1.sections:=F1.freeHomEquiv (𝟙 F1) 0
 let q4:F1⟶U0:=U0.freeHomEquiv.symm (fun _=>e1)
 let q3:U0⟶F1:=F1.unitHomEquiv.symm b0
 have q0:∀{M N:X.Modules} (f:F1⟶M) (g:M⟶N),
    N.freeHomEquiv (f≫g)=fun i=>SheafOfModules.sectionsMap g (M.freeHomEquiv f i):=
   fun f g=>rfl
 have q1:∀{M N:X.Modules} (f:U0⟶M) (g:M⟶N),
    N.unitHomEquiv (f≫g)=SheafOfModules.sectionsMap g (M.unitHomEquiv f):=
   fun f g=>rfl
 have q2:∀{M:X.Modules} (g:U0⟶M),
    SheafOfModules.sectionsMap g e1=SheafOfModules.unitHomEquiv M g:=fun {M} g=>
   congrArg (SheafOfModules.unitHomEquiv M) (id_comp g)
 refine {hom:=q4,inv:=q3,hom_inv_id:= ?_,inv_hom_id:= ?_}
 · apply (freeHomEquiv F1).injective;funext i;rw [elim i 0]
   exact (congrFun (q0 q4 q3) 0).trans <|
    (congrArg (SheafOfModules.sectionsMap q3)
     (congrFun (Equiv.apply_symm_apply (freeHomEquiv U0) (fun _=>e1)) 0)).trans <|
    (q2 q3).trans (Equiv.apply_symm_apply (SheafOfModules.unitHomEquiv F1) b0)
 · apply (SheafOfModules.unitHomEquiv U0).injective
   exact (q1 q3 q4).trans <|
    (congrArg (SheafOfModules.sectionsMap q4)
     (Equiv.apply_symm_apply (SheafOfModules.unitHomEquiv F1) b0)).trans <|
    (congrArg (fun h=>freeHomEquiv U0 h 0) (id_comp q4)).trans
     (congrFun (Equiv.apply_symm_apply (freeHomEquiv U0) (fun _=>e1)) 0)
structure gw {X:aL} (L:X.Modules) (W:X.Opens) where
 toFun:∀(U:X.Opens),U≤W →
  (L.val.obj (op U)⟶(SheafOfModules.unit X.ringCatSheaf).val.obj (op U))
 invFun:∀(U:X.Opens),U≤W →
  ((SheafOfModules.unit X.ringCatSheaf).val.obj (op U)⟶L.val.obj (op U))
 left_inv:∀(U:X.Opens) (hU:U≤W),toFun U hU≫invFun U hU = 𝟙 _
 right_inv:∀(U:X.Opens) (hU:U≤W),invFun U hU≫toFun U hU = 𝟙 _
 natural:∀{U₁ U₂:X.Opens} (h₁:U₁≤W) (h₂:U₂≤W) (h:U₁≤U₂)
  (x:L.val.obj (op U₂)),
  (toFun U₁ h₁) (L.val.map (homOfLE h).op x) =X.ringCatSheaf.obj.map (homOfLE h).op ((toFun U₂ h₂) x)
def gw.restrict {X:aL} {L:X.Modules} {W W':X.Opens}
  (τ : gw L W) (h:W'≤W):gw L W' where
 toFun U hU:=τ.toFun U (hU.trans h)
 invFun U hU:=τ.invFun U (hU.trans h)
 left_inv U hU:=τ.left_inv U (hU.trans h)
 right_inv U hU:=τ.right_inv U (hU.trans h)
 natural h1 h2 hle:=τ.natural (h1.trans h) (h2.trans h) hle
lemma gw.bX {X:aL} {L:X.Modules} {W:X.Opens}
  (τ : gw L W) (U:X.Opens) (hU:U≤W) (x:L.val.obj (op U)) :
  τ.invFun U hU (τ.toFun U hU x)=x:=
 aa (τ.left_inv U hU) x
lemma gw.bY {X:aL} {L:X.Modules} {W:X.Opens}
  (τ : gw L W) (U:X.Opens) (hU:U≤W)
  (r:(SheafOfModules.unit X.ringCatSheaf).val.obj (op U)) :
  τ.toFun U hU (τ.invFun U hU r)=r:=
 aa (τ.right_inv U hU) r
lemma gw.bZ {X:aL} {L:X.Modules} {W:X.Opens}
  (τ : gw L W) {U1 U2:X.Opens} (h1:U1≤W) (h2:U2≤W) (h:U1≤U2)
  (r:(SheafOfModules.unit X.ringCatSheaf).val.obj (op U2)) :
  L.val.map (homOfLE h).op (τ.invFun U2 h2 r) =τ.invFun U1 h1 (X.ringCatSheaf.obj.map (homOfLE h).op r):=by
 rw [← τ.bX U1 h1 (L.val.map (homOfLE h).op (τ.invFun U2 h2 r)),τ.natural h1 h2 h,τ.bY]
abbrev gx {X:aL} (U:X.Opens) (r:X.presheaf.obj (op U)) :
 X.ringCatSheaf.obj.obj (op U):=r
abbrev gy {X:aL} (U:X.Opens)
 (r:(SheafOfModules.unit X.ringCatSheaf).val.obj (op U)):X.presheaf.obj (op U):=r
abbrev gz {X:aL} (U:X.Opens) (r:X.presheaf.obj (op U)) :
 (SheafOfModules.unit X.ringCatSheaf).val.obj (op U):=r
lemma gw.b4 {X:aL} {L:X.Modules} {W:X.Opens}
  (τ : gw L W) (U:X.Opens) (hU:U≤W) (x:L.val.obj (op U)) :
  x=gx U (gy U (τ.toFun U hU x)) • τ.invFun U hU (gz U 1):=by
 let r:X.ringCatSheaf.obj.obj (op U):=gx U (gy U (τ.toFun U hU x))
 have hsm:(τ.invFun U hU) (r • gz U 1)=r • (τ.invFun U hU) (gz U 1):=(τ.invFun U hU).hom.map_smul r (gz U 1)
 have hm1:r • gz U 1 = τ.toFun U hU x:=bD (gy U (τ.toFun U hU x))
 rw [←hsm,hm1,τ.bX]
def gw.b5 {X:aL} {L:X.Modules} {W:X.Opens}
  (τ₁ τ₂:gw L W):(X.presheaf.obj (op W))ˣ:=
 let u1:X.presheaf.obj (op W):=gy W (τ₂.toFun W le_rfl (τ₁.invFun W le_rfl (gz W 1)))
 let u2:X.presheaf.obj (op W):=gy W (τ₁.toFun W le_rfl (τ₂.invFun W le_rfl (gz W 1)))
 {
  val:=u1
  inv:=u2
  val_inv:=by
   have h1:=τ₂.b4 W le_rfl (τ₁.invFun W le_rfl (gz W 1))
   have h2:gy W (τ₁.toFun W le_rfl (τ₁.invFun W le_rfl (gz W 1)))=u1*u2:=by
    conv_lhs=>rw [h1]
    exact (τ₁.toFun W le_rfl).hom.map_smul (gx W u1) _
   exact h2.symm.trans (τ₁.bY W le_rfl (gz W 1))
  inv_val:=by
   have h1:=τ₁.b4 W le_rfl (τ₂.invFun W le_rfl (gz W 1))
   have h2:gy W (τ₂.toFun W le_rfl (τ₂.invFun W le_rfl (gz W 1)))=u2*u1:=by
    conv_lhs=>rw [h1]
    exact (τ₂.toFun W le_rfl).hom.map_smul (gx W u2) _
   exact h2.symm.trans (τ₂.bY W le_rfl (gz W 1))}
lemma gw.b6 {X:aL} {L:X.Modules} {W:X.Opens}
  (τ₁ τ₂:gw L W) {U:X.Opens} (hU:U≤W) (x:L.val.obj (op U)) :
  gy U (τ₂.toFun U hU x) =
   X.presheaf.map (homOfLE hU).op (τ₁.b5 τ₂).val * gy U (τ₁.toFun U hU x):=by
 let r:X.presheaf.obj (op U):=gy U (τ₁.toFun U hU x)
 have q1:gy U (τ₂.toFun U hU x) =
   r*gy U (τ₂.toFun U hU (τ₁.invFun U hU (gz U 1))):=by
  conv_lhs=>rw [τ₁.b4 U hU x]
  exact (τ₂.toFun U hU).hom.map_smul (gx U r) _
 rw [q1,bC];congr 1
 have q0:=τ₁.bZ hU le_rfl hU (gz W 1)
 have q2:X.ringCatSheaf.obj.map (homOfLE hU).op (gz W 1)=gz U 1:=bw (X.presheaf.map (homOfLE hU).op).hom
 rw [q2] at q0
 rw [←q0];exact τ₂.natural hU le_rfl hU _
lemma gw.b7 {X:aL} {L:X.Modules} {W:X.Opens}
  (τ : gw L W) : τ.b5 τ = 1:=
 Units.ext (τ.bY W le_rfl (1:X.presheaf.obj (op W)))
lemma gw.b8 {X:aL} {L:X.Modules} {W:X.Opens}
  (τ₁ τ₂ τ₃:gw L W) :
  (τ₁.b5 τ₃).val=(τ₂.b5 τ₃).val*(τ₁.b5 τ₂).val:=by
 have h:=τ₂.b6 τ₃ (le_rfl:W≤W) (τ₁.invFun W le_rfl (gz W 1))
 have hid:X.presheaf.map (homOfLE (le_rfl:W≤W)).op (τ₂.b5 τ₃).val=(τ₂.b5 τ₃).val:=by
  rw [show homOfLE (le_rfl:W≤W) = 𝟙 W from elim _ _,op_id,X.presheaf.map_id];rfl
 exact h.trans (congrArg (· * _) hid)
lemma gw.b9 {X:aL} {L:X.Modules} {W W':X.Opens}
  (τ₁ τ₂:gw L W) (h:W'≤W) :
  ((τ₁.restrict h).b5 (τ₂.restrict h)).val =X.presheaf.map (homOfLE h).op (τ₁.b5 τ₂).val:=by
 change τ₂.toFun W' h (τ₁.invFun W' h (1:X.presheaf.obj (op W'))) = _
 have q0:=τ₁.bZ h le_rfl h (gz W 1)
 have q1:X.ringCatSheaf.obj.map (homOfLE h).op (gz W 1)=gz W' 1:=bw (X.presheaf.map (homOfLE h).op).hom
 rw [q1] at q0
 rw [←q0];exact τ₂.natural h le_rfl h _
def gB {X:aL} {L:X.Modules} {W:X.Opens}
   (eL:L.restrict W.ι≅free (Fin 1)):gw L W:=by
 let e:L.restrict W.ι≅SheafOfModules.unit W.toScheme.ringCatSheaf:=eL ≪≫gv
 have q0:∀(U:X.Opens),U≤W->W.ι ''ᵁ (W.ι⁻¹ᵁU)=U:=fun U hU=>by
   ext x;exact⟨fun ⟨_,hy,hx⟩=>hx▸hy,fun hx=>⟨⟨x,hU hx⟩,hx,rfl⟩⟩
 have q2:∀(U:X.Opens),U≤W->IsIso (W.ι.app U):=fun U hU=>by
   have :IsIso (W.ι.app (W.ι ''ᵁ (W.ι⁻¹ᵁU))):=inferInstanceAs (IsIso (W.ι.c.app (op (W.ι ''ᵁ (W.ι⁻¹ᵁU)))))
   have q8:=W.ι.naturality (eqToHom (q0 U hU)).op
   have q9:W.ι.app U=X.presheaf.map (eqToHom (q0 U hU)).op≫
     W.ι.app (W.ι ''ᵁ (W.ι⁻¹ᵁU))≫
     W.toScheme.presheaf.map (eqToHom (congrArg (W.ι⁻¹ᵁ ·) (q0 U hU)).symm).op:=by
    rw [←assoc,q8,assoc,←Functor.map_comp,
     show ((Opens.map W.ι.base).map (eqToHom (q0 U hU)).op.unop).op≫
       (eqToHom (congrArg (W.ι⁻¹ᵁ ·) (q0 U hU)).symm).op = 𝟙 (op (W.ι⁻¹ᵁU))
      from elim _ _,
     W.toScheme.presheaf.map_id,comp_id]
   rw [q9];infer_instance
 let q1:∀(U:X.Opens) (hU:U≤W),
    W.toScheme.presheaf.obj (op (W.ι⁻¹ᵁU))⟶X.presheaf.obj (op U):=
   fun U hU=>@inv _ _ _ _ _ (q2 U hU)
 have q4:∀(U:X.Opens) (hU:U≤W) (r:X.presheaf.obj (op U)),
    q1 U hU (W.ι.app U r)=r:=fun U hU r=>
   aa (@IsIso.hom_inv_id _ _ _ _ _ (q2 U hU)) r
 have q3:∀(U:X.Opens) (hU:U≤W) (s:W.toScheme.presheaf.obj (op (W.ι⁻¹ᵁU))),
    W.ι.app U (q1 U hU s)=s:=fun U hU s=>
   aa (@IsIso.inv_hom_id _ _ _ _ _ (q2 U hU)) s
 let toF:∀(U:X.Opens) (hU:U≤W),
    L.val.obj (op U)⟶(SheafOfModules.unit X.ringCatSheaf).val.obj (op U):=fun U hU=>
   let VU:W.toScheme.Opens:=W.ι⁻¹ᵁU
   have q6:W.ι ''ᵁ VU=U:=q0 U hU
   let q7:(L.val.presheaf.obj (op U):Type _) →+
     ((L.restrict W.ι).val.presheaf.obj (op VU):Type _):=
    (L.val.presheaf.map (eqToHom q6).op).hom
   let eh:((L.restrict W.ι).val.presheaf.obj (op VU):Type _) →+
     (W.toScheme.presheaf.obj (op VU):Type _):=
    (e.hom.val.app (op VU)).hom.toAddMonoidHom
   ModuleCat.ofHom
    {
     toFun:=fun x=>gz U (q1 U hU (eh (q7 x)))
     map_add':=fun x y=>
      (congrArg (q1 U hU).hom ((congrArg eh (q7.map_add x y)).trans (eh.map_add _ _))).trans
       ((q1 U hU).hom.map_add _ _)
     map_smul':=fun r x=>by
      let r0:X.presheaf.obj (op U):=r
      have h1:(q7 (r • x):(L.restrict W.ι).val.obj (op VU)) =
        gx VU (W.ι.app U r0) • (q7 x:(L.restrict W.ι).val.obj (op VU)):=by
       have hm:=PresheafOfModules.map_smul L.val (eqToHom q6).op r x
       refine hm.trans ?_
       have hsc:gx VU (W.ι.app U r0) • (q7 x:(L.restrict W.ι).val.obj (op VU)) =
         (X.ringCatSheaf.obj.map (eqToHom q6).op r) • L.val.map (eqToHom q6).op x:=by
        change gx (W.ι ''ᵁ VU)
          (inv (W.ι.app (W.ι ''ᵁ VU)) (W.toScheme.presheaf.map
           (eqToHom (congrArg (W.ι⁻¹ᵁ ·) q6)).op (W.ι.app U r0))) •
          L.val.map (eqToHom q6).op x = _
        congr 1
        have :IsIso (W.ι.app (W.ι ''ᵁ VU)):=inferInstanceAs (IsIso (W.ι.c.app (op (W.ι ''ᵁ VU))))
        apply (ConcreteCategory.bijective_of_isIso (W.ι.app (W.ι ''ᵁ VU))).1
        exact (aa (IsIso.inv_hom_id (W.ι.app (W.ι ''ᵁ VU))) _).trans
         (aa (W.ι.naturality (eqToHom q6).op) r0)
       exact hsc.symm
      change gz U ((q1 U hU).hom (eh (q7 (r • x)))) =gz U (r0*(q1 U hU).hom (eh (q7 x)))
      rw [h1]
      have h2:eh (gx VU (W.ι.app U r0) • (q7 x:(L.restrict W.ι).val.obj (op VU))) =
        W.ι.app U r0*eh (q7 x):=
       (e.hom.val.app (op VU)).hom.map_smul (gx VU (W.ι.app U r0)) (q7 x)
      rw [h2,br,q4 U hU r0]}
 let u0:∀(U:X.Opens) (hU:U≤W),
    (SheafOfModules.unit X.ringCatSheaf).val.obj (op U)⟶L.val.obj (op U):=fun U hU=>
   let VU:W.toScheme.Opens:=W.ι⁻¹ᵁU
   have q6:W.ι ''ᵁ VU=U:=q0 U hU
   let q5:((L.restrict W.ι).val.presheaf.obj (op VU):Type _) →+
     (L.val.presheaf.obj (op U):Type _):=
    (L.val.presheaf.map (eqToHom q6.symm).op).hom
   let ei:(W.toScheme.presheaf.obj (op VU):Type _) →+
     ((L.restrict W.ι).val.presheaf.obj (op VU):Type _):=
    (e.inv.val.app (op VU)).hom.toAddMonoidHom
   ModuleCat.ofHom
    {
     toFun:=fun r=>q5 (ei (W.ι.app U (gy U r)))
     map_add':=fun r s=>
      (congrArg q5 ((congrArg ei ((W.ι.app U).hom.map_add _ _)).trans (ei.map_add _ _))).trans
       (q5.map_add _ _)
     map_smul':=fun r s=>by
      let r0:X.presheaf.obj (op U):=r
      let s0:X.presheaf.obj (op U):=gy U s
      change q5 (ei ((W.ι.app U).hom (r0*s0)))=r • q5 (ei (W.ι.app U s0))
      rw [br]
      have h1:ei (W.ι.app U r0*W.ι.app U s0) =
        gx VU (W.ι.app U r0) • (ei (W.ι.app U s0):(L.restrict W.ι).val.obj (op VU)):=
       (e.inv.val.app (op VU)).hom.map_smul (gx VU (W.ι.app U r0)) (gz VU (W.ι.app U s0))
      rw [h1]
      let z1:L.val.obj (op (W.ι ''ᵁ VU)):=ei (W.ι.app U s0)
      have h2:(gx VU (W.ι.app U r0) •
         (ei (W.ι.app U s0):(L.restrict W.ι).val.obj (op VU)) :
         L.val.obj (op (W.ι ''ᵁ VU))) =
        (X.ringCatSheaf.obj.map (eqToHom q6).op r) • z1:=by
       change gx (W.ι ''ᵁ VU)
         (inv (W.ι.app (W.ι ''ᵁ VU)) (W.toScheme.presheaf.map
          (eqToHom (congrArg (W.ι⁻¹ᵁ ·) q6)).op (W.ι.app U r0))) • z1 = _
       congr 1
       have :IsIso (W.ι.app (W.ι ''ᵁ VU)):=inferInstanceAs (IsIso (W.ι.c.app (op (W.ι ''ᵁ VU))))
       apply (ConcreteCategory.bijective_of_isIso (W.ι.app (W.ι ''ᵁ VU))).1
       exact (aa (IsIso.inv_hom_id (W.ι.app (W.ι ''ᵁ VU))) _).trans
        (aa (W.ι.naturality (eqToHom q6).op) r0)
      rw [h2]
      refine (PresheafOfModules.map_smul L.val (eqToHom q6.symm).op
       (X.ringCatSheaf.obj.map (eqToHom q6).op r) _).trans ?_
      congr 1
      rw [←Functor.map_comp_apply,←op_comp,bV,bW,op_id,X.ringCatSheaf.obj.map_id];rfl}
 refine {toFun:=toF,invFun:=u0,left_inv:= ?_,right_inv:= ?_,natural:= ?_}
 · intro U hU;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x
   have u1:=q3 U hU
    (e.hom.val.app (op (W.ι⁻¹ᵁU)) (L.val.presheaf.map (eqToHom (q0 U hU)).op x))
   change L.val.presheaf.map (eqToHom (q0 U hU).symm).op
    (e.inv.val.app (op (W.ι⁻¹ᵁU)) (gz _ (W.ι.app U (q1 U hU
     (e.hom.val.app (op (W.ι⁻¹ᵁU)) (L.val.presheaf.map (eqToHom (q0 U hU)).op x))))))=x
   rw [u1]
   let y0:(L.restrict W.ι).val.obj (op (W.ι⁻¹ᵁU)):=L.val.presheaf.map (eqToHom (q0 U hU)).op x
   have he':e.inv.val.app (op (W.ι⁻¹ᵁU)) (e.hom.val.app (op (W.ι⁻¹ᵁU)) y0)=y0:=
    aa
     (congrArg (fun f=>f.val.app (op (W.ι⁻¹ᵁU))) e.hom_inv_id) y0
   refine (congrArg (L.val.presheaf.map (eqToHom (q0 U hU).symm).op) he').trans ?_
   change (L.val.presheaf.map (eqToHom (q0 U hU)).op≫L.val.presheaf.map (eqToHom (q0 U hU).symm).op) x=x
   rw [←Functor.map_comp,←op_comp,bV,bW,op_id,L.val.presheaf.map_id];rfl
 · intro U hU;apply ModuleCat.hom_ext;apply LinearMap.ext;intro r
   let z0:=gz (W.ι⁻¹ᵁU) (W.ι.app U (gy U r))
   let w0:L.val.presheaf.obj (op (W.ι ''ᵁ (W.ι⁻¹ᵁU))):=e.inv.val.app (op (W.ι⁻¹ᵁU)) z0
   have u2:(L.val.presheaf.map (eqToHom (q0 U hU)).op)
     ((L.val.presheaf.map (eqToHom (q0 U hU).symm).op) w0)=w0:=by
    change (L.val.presheaf.map (eqToHom (q0 U hU).symm).op≫L.val.presheaf.map (eqToHom (q0 U hU)).op) w0=w0
    rw [←Functor.map_comp,←op_comp,bV,bW,op_id,L.val.presheaf.map_id];rfl
   have he:e.hom.val.app (op (W.ι⁻¹ᵁU)) (e.inv.val.app (op (W.ι⁻¹ᵁU)) z0)=z0:=
    aa
     (congrArg (fun f=>f.val.app (op (W.ι⁻¹ᵁU))) e.inv_hom_id) z0
   change gz U (q1 U hU (e.hom.val.app (op (W.ι⁻¹ᵁU))
    ((L.val.presheaf.map (eqToHom (q0 U hU)).op)
     ((L.val.presheaf.map (eqToHom (q0 U hU).symm).op) w0))))=r
   rw [u2];exact (congrArg (q1 U hU) he).trans (q4 U hU (gy U r))
 · intro U1 U2 h₁ h₂ h x
   have :IsIso (W.ι.app U1):=q2 U1 h₁
   apply (ConcreteCategory.bijective_of_isIso (W.ι.app U1)).1
   change W.ι.app U1 (q1 U1 h₁ (e.hom.val.app (op (W.ι⁻¹ᵁU1))
     (L.val.presheaf.map (eqToHom (q0 U1 h₁)).op (L.val.map (homOfLE h).op x)))) =
    W.ι.app U1 (X.presheaf.map (homOfLE h).op (q1 U2 h₂
     (e.hom.val.app (op (W.ι⁻¹ᵁU2)) (L.val.presheaf.map (eqToHom (q0 U2 h₂)).op x))))
   let s1:=e.hom.val.app (op (W.ι⁻¹ᵁU1))
    (L.val.presheaf.map (eqToHom (q0 U1 h₁)).op (L.val.map (homOfLE h).op x))
   let s2:=e.hom.val.app (op (W.ι⁻¹ᵁU2))
    (L.val.presheaf.map (eqToHom (q0 U2 h₂)).op x)
   refine (q3 U1 h₁ s1).trans (Eq.trans ?_
    ((aa (W.ι.naturality (homOfLE h).op) (q1 U2 h₂ s2)).trans
     (congrArg (W.toScheme.presheaf.map (homOfLE ((fun _ hy=>h hy:W.ι⁻¹ᵁU1≤W.ι⁻¹ᵁU2))).op)
      (q3 U2 h₂ s2))).symm)
   have u3:W.ι⁻¹ᵁU1≤W.ι⁻¹ᵁU2:=fun _ hy=>h hy
   let y2:(L.restrict W.ι).val.obj (op (W.ι⁻¹ᵁU2)):=L.val.presheaf.map (eqToHom (q0 U2 h₂)).op x
   have hx:=aa
    (PresheafOfModules.Hom.naturality e.hom.val (homOfLE u3).op) y2
   have hx':e.hom.val.app (op (W.ι⁻¹ᵁU1)) ((L.restrict W.ι).val.map (homOfLE u3).op y2) =W.toScheme.presheaf.map (homOfLE u3).op s2:=hx
   refine Eq.trans ?_ hx'
   apply congrArg (e.hom.val.app (op (W.ι⁻¹ᵁU1)))
   change (L.val.presheaf.map (homOfLE h).op≫L.val.presheaf.map (eqToHom (q0 U1 h₁)).op) x =
    (L.val.presheaf.map (eqToHom (q0 U2 h₂)).op≫
     L.val.presheaf.map (homOfLE (by
      rintro _ ⟨y,hy,rfl⟩;exact⟨y,h hy,rfl⟩)).op) x
   rw [←Functor.map_comp,←Functor.map_comp];rfl
def gC {X:aL} (M:X.Modules) (W:X.Opens) :
  Sheaf (Opens.grothendieckTopology X) AddCommGrpCat:=
 let G:(Opens X)ᵒᵖ ⥤ AddCommGrpCat:=
  {
    obj:=fun U=>M.val.presheaf.obj (op (unop U⊓W))
    map:=fun f=>M.val.presheaf.map (homOfLE (inf_le_inf_right W (leOfHom f.unop))).op
    map_id:=fun _=>M.val.presheaf.map_id _
    map_comp:=fun _ _=>M.val.presheaf.map_comp _ _}
 ⟨G,by
  change TopCat.Presheaf.IsSheaf G
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  have hM:TopCat.Presheaf.IsSheaf M.val.presheaf:=M.isSheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing] at hM
  intro ι U sf hsf
  have q0:(⨆ i,U i)⊓W = ⨆ i,(U i⊓W):=Opens.ext (by ext x;simp [mem_iUnion])
  have q1:∀ i j,(U i⊓W)⊓(U j⊓W)=(U i⊓U j)⊓W:=fun i j=>
    Opens.ext (Set.ext fun _=> ⟨fun ⟨⟨a,b⟩,c,_⟩=>⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩=>⟨⟨a,b⟩,c,b⟩⟩)
  let q2:∀ i,(M.val.presheaf.obj (op (U i⊓W)):Type _):=sf
  have q4:TopCat.Presheaf.IsCompatible M.val.presheaf (fun i=>U i⊓W) q2:=by
    intro i j
    have hij:G.map (homOfLE (bR:U i⊓U j≤U i)).op (sf i) =G.map (homOfLE (bS:U i⊓U j≤U j)).op (sf j):=hsf i j
    have h1:M.val.presheaf.map (homOfLE (bR:(U i⊓W)⊓(U j⊓W)≤U i⊓W)).op (q2 i) =
      M.val.presheaf.map (eqToHom (q1 i j)).op
       (G.map (homOfLE (bR:U i⊓U j≤U i)).op (sf i)):=by
     change M.val.presheaf.map _ (sf i) =(M.val.presheaf.map _≫M.val.presheaf.map _) (sf i)
     rw [←Functor.map_comp];rfl
    have h2:M.val.presheaf.map (homOfLE (bS:(U i⊓W)⊓(U j⊓W)≤U j⊓W)).op (q2 j) =
      M.val.presheaf.map (eqToHom (q1 i j)).op
       (G.map (homOfLE (bS:U i⊓U j≤U j)).op (sf j)):=by
     change M.val.presheaf.map _ (sf j) =(M.val.presheaf.map _≫M.val.presheaf.map _) (sf j)
     rw [←Functor.map_comp];rfl
    exact h1.trans ((congrArg (M.val.presheaf.map (eqToHom (q1 i j)).op) hij).trans h2.symm)
  obtain⟨gl,hgl,q3⟩:=hM (fun i=>U i⊓W) q2 q4
  refine⟨M.val.presheaf.map (eqToHom q0).op gl,fun i=> ?_,fun y hy=> ?_⟩
  · change (M.val.presheaf.map (eqToHom q0).op≫M.val.presheaf.map (homOfLE _).op) gl=q2 i
    rw [←Functor.map_comp];exact hgl i
  · have hy':M.val.presheaf.map (eqToHom q0.symm).op y=gl:=q3 _ fun i=>by
     change (M.val.presheaf.map (eqToHom q0.symm).op≫M.val.presheaf.map (homOfLE _).op) y=q2 i
     rw [←Functor.map_comp];exact hy i
    rw [←hy'];symm
    change (M.val.presheaf.map (eqToHom q0.symm).op≫M.val.presheaf.map (eqToHom q0).op) y=y
    rw [←Functor.map_comp,←op_comp,bV,bW,op_id,M.val.presheaf.map_id];rfl⟩
def gD {X:aL} {L V:X.Modules} {W:X.Opens}
  (τ : gw L W) (UW:X.Opens) (q2:UW≤W) :
  let :MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj):=monoidalCategory (R:=X.sheaf.obj)
  (L.val⊗V.val).presheaf.obj (op UW)⟶V.val.presheaf.obj (op UW):=by
 let Rc:CommRingCat:=X.sheaf.obj.obj (op UW)
 let :Module Rc (L.val.obj (op UW)):=(L.val.obj (op UW)).isModule
 let :Module Rc (V.val.obj (op UW)):=(V.val.obj (op UW)).isModule
 let tf:(L.val.obj (op UW):Type _)->Rc:=
  fun l=>gy UW (τ.toFun UW q2 l)
 have q1:∀ l1 l2,tf (l1+l2)=tf l1+tf l2:=
  fun l1 l2=>bs (τ.toFun UW q2).hom l1 l2
 have q0:∀(a:Rc) (l:L.val.obj (op UW)),tf (a • l)=a*tf l:=
  fun a l=>(τ.toFun UW q2).hom.map_smul (gx UW a) l
 let lin:TensorProduct Rc (L.val.obj (op UW)) (V.val.obj (op UW))→ₗ[Rc] (V.val.obj (op UW)):=
  TensorProduct.lift
   {
    toFun:=fun l=>
     {
      toFun:=fun (v:V.val.obj (op UW))=>tf l • v
      map_add':=fun v1 v2=>smul_add (tf l) v1 v2
      map_smul':=fun a v=>by
       dsimp;rw [←mul_smul,bC (tf l) a,mul_smul]}
    map_add':=fun l1 l2=>LinearMap.ext fun v=>by
     change tf (l1+l2) • v=tf l1 • v+tf l2 • v
     rw [q1,add_smul]
    map_smul':=fun a l=>LinearMap.ext fun v=>by
     change tf (a • l) • v=a • (tf l • v)
     rw [q0,mul_smul]}
 exact AddCommGrpCat.ofHom lin.toAddMonoidHom
def gE {X:aL} {L V:X.Modules} {W:X.Opens}
  (τ : gw L W) :
  let :MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj):=monoidalCategory (R:=X.sheaf.obj)
  (L.val⊗V.val).presheaf⟶(gC V W).obj:=
 let :MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj):=monoidalCategory (R:=X.sheaf.obj)
 let P:PresheafOfModules X.ringCatSheaf.obj:=L.val⊗V.val
 {
  app:=fun U=>
   P.presheaf.map (homOfLE (bR:unop U⊓W≤unop U)).op≫gD (V:=V) τ (unop U⊓W) bS
  naturality:=fun {U1 U2} f=>by
   have q0:unop U2⊓W≤unop U1⊓W:=inf_le_inf_right W (leOfHom f.unop)
   let g1:=P.presheaf.map f≫
     (P.presheaf.map (homOfLE (bR:unop U2⊓W≤unop U2)).op≫gD (V:=V) τ (unop U2⊓W) bS)
   let g2:=(P.presheaf.map (homOfLE (bR:unop U1⊓W≤unop U1)).op≫
      gD (V:=V) τ (unop U1⊓W) bS)≫
     (gC V W).obj.map f
   change g1=g2
   apply AddCommGrpCat.ext
   let :Module (X.sheaf.obj.obj U1) (L.val.obj U1):=(L.val.obj U1).isModule
   let :Module (X.sheaf.obj.obj U1) (V.val.obj U1):=(V.val.obj U1).isModule
   intro (z:TensorProduct (X.sheaf.obj.obj U1) (L.val.obj U1) (V.val.obj U1))
   refine TensorProduct.induction_on z
     ((bx g1.hom).trans (bx g2.hom).symm)
     (fun l v=> ?_)
     (fun x y hx hy=>(g1.hom.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (g2.hom.map_add x y).symm))
   have h1:=τ.natural (bS:unop U2⊓W≤W)
     (bS:unop U1⊓W≤W) q0 (L.val.map (homOfLE bR).op l)
   have h2:=PresheafOfModules.map_smul V.val (homOfLE q0).op
     (gx (unop U1⊓W) (gy (unop U1⊓W)
      (τ.toFun (unop U1⊓W) bS (L.val.map (homOfLE bR).op l))))
     (V.val.map (homOfLE bR).op v)
   change gx (unop U2⊓W) (gy (unop U2⊓W)
      (τ.toFun (unop U2⊓W) bS
       (L.val.presheaf.map (homOfLE bR).op (L.val.presheaf.map f l)))) •
      (show (V.val.obj (op (unop U2⊓W)):Type _) from
       V.val.presheaf.map (homOfLE bR).op (V.val.presheaf.map f v)) =
     V.val.map (homOfLE q0).op
      (gx (unop U1⊓W) (gy (unop U1⊓W)
       (τ.toFun (unop U1⊓W) bS
        (L.val.map (homOfLE bR).op l))) •
       V.val.map (homOfLE bR).op v)
   refine Eq.trans ?_ h2.symm
   rw [←h1]
   congr 2
   · apply congrArg (fun x=>gy _ (τ.toFun _ bS x))
     exact (aa (L.val.presheaf.map_comp f (homOfLE bR).op).symm l).trans
      (aa (L.val.presheaf.map_comp (homOfLE bR).op (homOfLE q0).op) l)
   · exact (aa (V.val.presheaf.map_comp f (homOfLE bR).op).symm v).trans
      (aa (V.val.presheaf.map_comp (homOfLE bR).op (homOfLE q0).op) v)}
def gG {X:aL} {L V:X.Modules} {W:X.Opens}
  (τ : gw L W) :
  (tensorModules L V).val.presheaf⟶(gC V W).obj:=
 sheafifyLift (Opens.grothendieckTopology X)
  (gE (V:=V) τ) (gC V W).2
def gH {X:aL} {L V:X.Modules} {W:X.Opens}
  (τ : gw L W) (t:(tensorModules L V).val.obj (op W)):V.val.obj (op W):=
 V.val.presheaf.map (eqToHom (inf_eq_left.mpr (le_rfl:W≤W)).symm).op
  (show (V.val.presheaf.obj (op (W⊓W)):Type _) from (gG (V:=V) τ).app (op W) t)
lemma gI {X:aL} {L V:X.Modules} {W:X.Opens}
  (τ : gw L W):Injective (gH (V:=V) τ):=by
 let :MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj):=monoidalCategory (R:=X.sheaf.obj)
 let J:=Opens.grothendieckTopology X
 let P:PresheafOfModules X.ringCatSheaf.obj:=L.val⊗V.val
 let Q:=tensorModules L V
 let η : P.presheaf⟶Q.val.presheaf:=toSheafify J P.presheaf
 let q4:∀(UW:X.Opens) (u0:UW≤W),
   (V.val.presheaf.obj (op UW))⟶(Q.val.presheaf.obj (op UW)):=fun UW u0=>
  AddCommGrpCat.ofHom
   (let Rc:CommRingCat:=X.sheaf.obj.obj (op UW)
    let :Module Rc (L.val.obj (op UW)):=(L.val.obj (op UW)).isModule
    let :Module Rc (V.val.obj (op UW)):=(V.val.obj (op UW)).isModule
    let l0:L.val.obj (op UW):=τ.invFun UW u0 (gz UW 1)
    (η.app (op UW)).hom.comp
      (TensorProduct.mk Rc (L.val.obj (op UW)) (V.val.obj (op UW)) l0).toAddMonoidHom)
 let β : (gC V W).obj⟶(gC Q W).obj:=
  {
   app:=fun U=>q4 (unop U⊓W) bS
   naturality:=fun {U1 U2} f=>by
     have q0:unop U2⊓W≤unop U1⊓W:=inf_le_inf_right W (leOfHom f.unop)
     let q1:CommRingCat:=X.sheaf.obj.obj (op (unop U1⊓W))
     let q2:CommRingCat:=X.sheaf.obj.obj (op (unop U2⊓W))
     let :Module q1 (L.val.obj (op (unop U1⊓W))):=(L.val.obj (op (unop U1⊓W))).isModule
     let :Module q1 (V.val.obj (op (unop U1⊓W))):=(V.val.obj (op (unop U1⊓W))).isModule
     let :Module q2 (L.val.obj (op (unop U2⊓W))):=(L.val.obj (op (unop U2⊓W))).isModule
     let :Module q2 (V.val.obj (op (unop U2⊓W))):=(V.val.obj (op (unop U2⊓W))).isModule
     apply AddCommGrpCat.ext;intro (v:V.val.obj (op (unop U1⊓W)))
     let t0:P.obj (op (unop U1⊓W)):=(τ.invFun (unop U1⊓W) bS (gz _ 1))⊗ₜ[q1] v
     have q5 : η.app (op (unop U2⊓W)) (P.presheaf.map (homOfLE q0).op t0) =
        Q.val.presheaf.map (homOfLE q0).op (η.app (op (unop U1⊓W)) t0):=
       aa (η.naturality (homOfLE q0).op) t0
     refine Eq.trans ?_ q5
     apply congrArg (η.app (op (unop U2⊓W)))
     have q7:=τ.bZ (bS:unop U2⊓W≤W)
       (bS:unop U1⊓W≤W) q0 (1:X.presheaf.obj (op (unop U1⊓W)))
     have h1:X.ringCatSheaf.obj.map (homOfLE q0).op
        (1:X.presheaf.obj (op (unop U1⊓W))) =
        (1:X.presheaf.obj (op (unop U2⊓W))):=
       bw (X.presheaf.map (homOfLE q0).op).hom
     rw [h1] at q7
     let v2:V.val.obj (op (unop U2⊓W)):=V.val.presheaf.map (homOfLE q0).op v
     let l2a:L.val.obj (op (unop U2⊓W)):=τ.invFun (unop U2⊓W) bS (gz _ 1)
     let l2b:L.val.obj (op (unop U2⊓W)):=L.val.presheaf.map (homOfLE q0).op (τ.invFun (unop U1⊓W) bS (gz _ 1))
     have hl2:l2a=l2b:=q7.symm
     exact congrArg (· ⊗ₜ[q2] v2) hl2}
 let γ : Q.val.presheaf⟶(gC Q W).obj:=
  {
   app:=fun U=>Q.val.presheaf.map (homOfLE (bR:unop U⊓W≤unop U)).op
   naturality:=fun {_ _} _=>by
     change Q.val.presheaf.map _≫Q.val.presheaf.map _ = Q.val.presheaf.map _≫Q.val.presheaf.map _
     rw [←Functor.map_comp,←Functor.map_comp];rfl}
 have q8:gG (V:=V) τ≫β = γ:=by
  apply sheafify_hom_ext J _ _ (gC Q W).2
  refine (assoc _ _ _).symm.trans ?_
  rw [show toSheafify J P.presheaf≫gG (V:=V) τ =gE (V:=V) τ from toSheafify_sheafifyLift J _ _]
  ext U:2;apply AddCommGrpCat.ext
  let :Module (X.sheaf.obj.obj U) (L.val.obj U):=(L.val.obj U).isModule
  let :Module (X.sheaf.obj.obj U) (V.val.obj U):=(V.val.obj U).isModule
  intro (z:TensorProduct (X.sheaf.obj.obj U) (L.val.obj U) (V.val.obj U))
  let g1:=(gE (V:=V) τ≫β).app U
  let g2:=(η≫γ).app U
  change g1.hom z=g2.hom z
  refine TensorProduct.induction_on z ((bx g1.hom).trans (bx g2.hom).symm)
   (fun l v=> ?_) (fun x y hx hy=>(g1.hom.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (g2.hom.map_add x y).symm))
  let UW:X.Opens:=unop U⊓W
  let Rc:CommRingCat:=X.sheaf.obj.obj (op UW)
  let :Module Rc (L.val.obj (op UW)):=(L.val.obj (op UW)).isModule
  let :Module Rc (V.val.obj (op UW)):=(V.val.obj (op UW)).isModule
  let r:Rc:=gy UW (τ.toFun UW bS (L.val.map (homOfLE bR).op l))
  have q5:=aa
   (η.naturality (homOfLE (bR:UW≤unop U)).op) (l⊗ₜ[X.sheaf.obj.obj U] v)
  let l1:L.val.obj (op UW):=τ.invFun UW bS (gz UW 1)
  let v1:V.val.obj (op UW):=V.val.map (homOfLE bR).op v
  change η.app (op UW) (l1⊗ₜ[Rc] (r • v1)) =Q.val.presheaf.map (homOfLE bR).op (η.app U (l⊗ₜ[X.sheaf.obj.obj U] v))
  rw [←TensorProduct.smul_tmul r l1 v1]
  have hl:r • l1=L.val.map (homOfLE bR).op l:=(τ.b4 UW bS (L.val.map (homOfLE bR).op l)).symm
  rw [hl];exact q5
 have q6:W⊓W=W:=inf_eq_left.mpr le_rfl
 have q3:∀ t:Q.val.obj (op W),
   Q.val.presheaf.map (eqToHom q6.symm).op
     (show (Q.val.presheaf.obj (op (W⊓W)):Type _) from
       β.app (op W) (show ((gC V W).obj.obj (op W):Type _) from
        V.val.presheaf.map (eqToHom q6).op (gH (V:=V) τ t)))=t:=fun t=>by
  have q9:(show ((gC V W).obj.obj (op W):Type _) from
     V.val.presheaf.map (eqToHom q6).op (gH (V:=V) τ t)) =
     (gG (V:=V) τ).app (op W) t:=by
   let y0:V.val.presheaf.obj (op (W⊓W)):=(gG (V:=V) τ).app (op W) t
   change (V.val.presheaf.map (eqToHom q6.symm).op≫V.val.presheaf.map (eqToHom q6).op) y0=y0
   rw [←Functor.map_comp,←op_comp,bV,bW,op_id,V.val.presheaf.map_id];rfl
  rw [q9]
  have hc : β.app (op W) ((gG (V:=V) τ).app (op W) t) = γ.app (op W) t:=aa (NatTrans.congr_app q8 (op W)) t
  rw [hc]
  change (Q.val.presheaf.map (homOfLE (bR:W⊓W≤W)).op≫Q.val.presheaf.map (eqToHom q6.symm).op) t=t
  rw [←Functor.map_comp,show (homOfLE (bR:W⊓W≤W)).op≫(eqToHom q6.symm).op =𝟙 (op W) from elim _ _,Q.val.presheaf.map_id];rfl
 intro t1 t2 ht;rw [←q3 t1,←q3 t2,ht]
lemma gJ {X:aL} {L V:X.Modules} {W W':X.Opens}
  (τ : gw L W) (h:W'≤W) (t:(tensorModules L V).val.obj (op W)) :
  V.val.map (homOfLE h).op (gH τ t) =gH (τ.restrict h) ((tensorModules L V).val.map (homOfLE h).op t):=by
 let J:=Opens.grothendieckTopology X
 let q0:(gC V W).obj⟶(gC V W').obj:=
  {
   app:=fun U=>V.val.presheaf.map (homOfLE (inf_le_inf_left (unop U) h)).op
   naturality:=fun {_ _} _=>by
    change V.val.presheaf.map _≫V.val.presheaf.map _ = V.val.presheaf.map _≫V.val.presheaf.map _
    rw [←Functor.map_comp,←Functor.map_comp];rfl}
 have q2:gG (V:=V) τ≫q0 =
   gG (V:=V) (τ.restrict h):=by
  let :MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj):=monoidalCategory (R:=X.sheaf.obj)
  apply sheafify_hom_ext J _ _ (gC V W').2
  refine (assoc _ _ _).symm.trans (Eq.trans ?_
   (toSheafify_sheafifyLift J
    (gE (V:=V) (τ.restrict h)) (gC V W').2).symm)
  rw [show toSheafify J (L.val⊗V.val).presheaf≫
   gG (V:=V) τ = gE (V:=V) τ from
   toSheafify_sheafifyLift J _ _]
  ext U:2;apply AddCommGrpCat.ext
  let :Module (X.sheaf.obj.obj U) (L.val.obj U):=(L.val.obj U).isModule
  let :Module (X.sheaf.obj.obj U) (V.val.obj U):=(V.val.obj U).isModule
  intro (z:TensorProduct (X.sheaf.obj.obj U) (L.val.obj U) (V.val.obj U))
  let g1:=(gE (V:=V) τ≫q0).app U
  let g2:=(gE (V:=V) (τ.restrict h)).app U
  change g1.hom z=g2.hom z
  refine TensorProduct.induction_on z ((bx g1.hom).trans (bx g2.hom).symm)
   (fun l v=> ?_) (fun x y hx hy=>(g1.hom.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (g2.hom.map_add x y).symm))
  have q1:unop U⊓W'≤unop U⊓W:=inf_le_inf_left (unop U) h
  have h1:=τ.natural (inf_le_right.trans h:unop U⊓W'≤W)
   (bS:unop U⊓W≤W) q1 (L.val.map (homOfLE bR).op l)
  have h2:=PresheafOfModules.map_smul V.val (homOfLE q1).op
   (gx (unop U⊓W) (gy (unop U⊓W)
    (τ.toFun (unop U⊓W) bS (L.val.map (homOfLE bR).op l))))
   (V.val.map (homOfLE bR).op v)
  change V.val.map (homOfLE q1).op
    (gx (unop U⊓W) (gy (unop U⊓W)
     (τ.toFun (unop U⊓W) bS (L.val.map (homOfLE bR).op l))) •
     V.val.map (homOfLE bR).op v) =
   gx (unop U⊓W') (gy (unop U⊓W')
    (τ.toFun (unop U⊓W') (inf_le_right.trans h) (L.val.map (homOfLE bR).op l))) •
    V.val.map (homOfLE bR).op v
  refine h2.trans ?_
  rw [←h1]
  have hL:(L.val.map (homOfLE q1).op (L.val.map (homOfLE bR).op l) :
    L.val.obj (op (unop U⊓W')))=L.val.map (homOfLE bR).op l:=
   aa
    (L.val.presheaf.map_comp (homOfLE bR).op (homOfLE q1).op).symm l
  have hV:(V.val.map (homOfLE q1).op (V.val.map (homOfLE bR).op v) :
    V.val.obj (op (unop U⊓W')))=V.val.map (homOfLE bR).op v:=
   aa
    (V.val.presheaf.map_comp (homOfLE bR).op (homOfLE q1).op).symm v
  exact congrArg₂
   (fun (x:L.val.obj (op (unop U⊓W'))) (y:V.val.obj (op (unop U⊓W')))=>
    gx (unop U⊓W')
     (gy (unop U⊓W') (τ.toFun (unop U⊓W') (inf_le_right.trans h) x)) • y)
   hL hV
 have q3:=aa
  ((gG (V:=V) (τ.restrict h)).naturality (homOfLE h).op) t
 have q4:=aa (NatTrans.congr_app q2 (op W)) t
 dsimp only [gH]
 rw [show ((gG (τ.restrict h)).app (op W')) ((tensorModules L V).val.map (homOfLE h).op t) =
  ((gC V W').obj.map (homOfLE h).op) (((gG (τ.restrict h)).app (op W)) t) from q3,
  ←q4]
 let y0:V.val.presheaf.obj (op (W⊓W)):=(gG (V:=V) τ).app (op W) t
 have hww:W⊓W=W:=inf_eq_left.mpr le_rfl
 have q5:W'⊓W'=W':=inf_eq_left.mpr le_rfl
 change (V.val.presheaf.map (eqToHom hww.symm).op≫V.val.presheaf.map (homOfLE h).op) y0 =
  (V.val.presheaf.map (homOfLE (inf_le_inf_left W h)).op≫
   (V.val.presheaf.map (homOfLE (inf_le_inf_right W' h)).op≫V.val.presheaf.map (eqToHom q5.symm).op)) y0
 rw [←assoc,←Functor.map_comp,←Functor.map_comp,←Functor.map_comp];rfl
lemma gK {X:aL} {L V:X.Modules} {W:X.Opens}
  (τ₁ τ₂:gw L W) (t:(tensorModules L V).val.presheaf.obj (op W)) :
  (gH (V:=V) τ₂ t:V.val.obj (op W)) =gx W (τ₁.b5 τ₂).val • (gH (V:=V) τ₁ t:V.val.obj (op W)):=by
 let J:=Opens.grothendieckTopology X
 let u:X.presheaf.obj (op W):=(τ₁.b5 τ₂).val
 let q0:(gC V W).obj⟶(gC V W).obj:=
  {
   app:=fun U=>AddCommGrpCat.ofHom
    {
     toFun:=fun (v:V.val.obj (op (unop U⊓W)))=>
      gx (unop U⊓W)
       (X.presheaf.map (homOfLE (bS:unop U⊓W≤W)).op u) • v
     map_zero':=smul_zero _
     map_add':=fun x y=>smul_add _ x y}
   naturality:=fun {U1 U2} f=>by
    have q1:unop U2⊓W≤unop U1⊓W:=inf_le_inf_right W (leOfHom f.unop)
    ext v;dsimp [gC]
    refine Eq.trans ?_ (PresheafOfModules.map_smul V.val (homOfLE q1).op
     (gx (unop U1⊓W)
      (X.presheaf.map (homOfLE (bS:unop U1⊓W≤W)).op u)) v).symm
    apply congrArg (fun c:X.presheaf.obj (op (unop U2⊓W))=>gx _ c • V.val.map (homOfLE q1).op v)
    change (X.presheaf.map (homOfLE bS).op) u =(X.presheaf.map (homOfLE bS).op≫X.presheaf.map (homOfLE q1).op) u
    rw [←Functor.map_comp];rfl}
 have q2:gG (V:=V) τ₁≫q0=gG (V:=V) τ₂:=by
  let :MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj):=monoidalCategory (R:=X.sheaf.obj)
  apply sheafify_hom_ext J _ _ (gC V W).2
  refine (assoc _ _ _).symm.trans (Eq.trans ?_
   (toSheafify_sheafifyLift J
    (gE (V:=V) τ₂) (gC V W).2).symm)
  rw [show toSheafify J (L.val⊗V.val).presheaf≫
   gG (V:=V) τ₁=gE (V:=V) τ₁ from
   toSheafify_sheafifyLift J _ _]
  ext U:2;apply AddCommGrpCat.ext
  let :Module (X.sheaf.obj.obj U) (L.val.obj U):=(L.val.obj U).isModule
  let :Module (X.sheaf.obj.obj U) (V.val.obj U):=(V.val.obj U).isModule
  intro (z:TensorProduct (X.sheaf.obj.obj U) (L.val.obj U) (V.val.obj U))
  let g1:=(gE (V:=V) τ₁≫q0).app U
  let g2:=(gE (V:=V) τ₂).app U
  change g1.hom z=g2.hom z
  refine TensorProduct.induction_on z ((bx g1.hom).trans (bx g2.hom).symm)
   (fun l v=> ?_) (fun x y hx hy=>(g1.hom.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (g2.hom.map_add x y).symm))
  let UW:X.Opens:=unop U⊓W
  have htr:=τ₁.b6 τ₂ (bS:UW≤W)
   (L.val.map (homOfLE bR).op l)
  let vU:V.val.obj (op UW):=V.val.map (homOfLE (bR:UW≤unop U)).op v
  let lU:L.val.obj (op UW):=L.val.map (homOfLE (bR:UW≤unop U)).op l
  change gx UW (X.presheaf.map (homOfLE (bS:UW≤W)).op u) •
    (gx UW (gy UW (τ₁.toFun UW bS lU)) • vU) =
   gx UW (gy UW (τ₂.toFun UW bS lU)) • vU
  exact (mul_smul (gx UW (X.presheaf.map (homOfLE bS).op u))
   (gx UW (gy UW (τ₁.toFun UW bS
    (L.val.map (homOfLE bR).op l)))) vU).symm.trans
   (congrArg (fun c:X.presheaf.obj (op UW)=>gx UW c • vU) htr.symm)
 have q4:q0.app (op W) ((gG (V:=V) τ₁).app (op W) t) =
   (gG (V:=V) τ₂).app (op W) t:=
  aa (NatTrans.congr_app q2 (op W)) t
 have q3:(W⊓W)=W:=inf_eq_left.mpr le_rfl
 let y1:V.val.obj (op (W⊓W)):=(gG (V:=V) τ₁).app (op W) t
 let vW:V.val.obj (op W):=V.val.map (eqToHom q3.symm).op y1
 change V.val.presheaf.map (eqToHom q3.symm).op
   (show (V.val.presheaf.obj (op (W⊓W)):Type _) from
    (gG (V:=V) τ₂).app (op W) t) =
  gx W u • vW
 rw [←q4]
 have hsm:=PresheafOfModules.map_smul V.val (eqToHom q3.symm).op
  (gx (W⊓W) (X.presheaf.map (homOfLE (bS:W⊓W≤W)).op u)) y1
 refine hsm.trans (congrArg (fun c:X.presheaf.obj (op W)=>gx W c • vW) ?_)
 change (X.presheaf.map (homOfLE (bS:W⊓W≤W)).op≫X.presheaf.map (eqToHom q3.symm).op) u=u
 rw [←Functor.map_comp,show (homOfLE (bS:W⊓W≤W)).op≫(eqToHom q3.symm).op =𝟙 (op W) from elim _ _,X.presheaf.map_id];rfl
lemma gL {R F ι : Type*} [aU R] [IsDomain R]
  [UniqueFactorizationMonoid R] [Field F] [aV R F] [IsFractionRing R F]
  [aI ι] [aH ι] (d : ι->R) (q2:∀ a,d a≠0)
  (s:R) (k9:∀ a,s ∣ d a) (m0:∃ N:ℕ,s^N∈span (range d))
  (toF:∀{x:R},x≠0->(Away x→+*F))
  (w1:∀{x:R} (hx:x≠0) (r:R),toF hx (H R _ r)=H R F r)
  (u:∀ a b : ι,(Away (d a*d b))ˣ)
  (m1:∀ a b c,
    toF (bn (q2 a) (q2 c)) (u a c).val =
      toF (bn (q2 a) (q2 b)) (u a b).val * toF (bn (q2 b) (q2 c)) (u b c).val) :
  ∃ w:∀ a : ι,(Away (d a))ˣ,
    ∀ a b : ι,
      toF (bn (q2 a) (q2 b)) (u a b).val =toF (q2 b) (w b).val*(toF (q2 a) (w a).val)⁻¹:=by
 classical
 let :NormalizationMonoid R:=UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
 let :NormalizedGCDMonoid R:=UniqueFactorizationMonoid.toNormalizedGCDMonoid R
 let a0 : ι:=arbitrary ι
 let vp:∀{p:R},Prime p->∀{x:R},x≠0->ℕ:=fun {p} _ {x} _=>(normalizedFactors x).count (normalize p)
 have u3:∀{p:R} (hp:Prime p) {x y:R} (hx:x≠0) (hy:y≠0),
    vp hp (bn hx hy)=vp hp hx+vp hp hy:=fun {p} hp {x y} hx hy=>by
  dsimp only [vp]
  rw [normalizedFactors_mul hx hy,count_add]
 have u0:∀{p:R} (hp:Prime p) {x:R} (hx:x≠0) (k:ℕ),
    p^k ∣ x↔k≤vp hp hx:=fun {p} hp {x} hx k=>by
  have hpn:Prime (normalize p):=hp.irreducible |> fun _=>associated_normalize p |> fun hassoc=>hassoc.prime_iff.mp hp
  have z3:p^k ∣ x↔(normalize p)^k ∣ x:=(associated_normalize p).pow_pow.dvd_iff_dvd_left
  rw [z3,pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hpn.irreducible hx,
    normalize_idem,Nat.cast_le]
 have u1:∀{p:R} (hp:Prime p) {x:R} (hx:x≠0),
    vp hp hx=0↔¬ p ∣ x:=fun {p} hp {x} hx=>by
  have h1:=u0 hp hx 1
  rw [pow_one] at h1
  exact⟨fun h0 hd=>by have :=h1.mp hd;omega,fun b5=>Nat.eq_zero_of_not_pos fun b6=>b5 (h1.mpr b6)⟩
 have q5:∀(z:F),z≠0->∃(num den:R),num≠0∧den≠0∧
    z*H R F den=H R F num:=fun z hz=>by
  obtain⟨⟨num,den⟩,h⟩:=surj (aT R) z
  have m2:(den:R)≠0:=be den.2
  refine⟨num,den,fun hn=> ?_,m2,h⟩
  rw [hn,bx] at h
  exact bn hz (fun hd=>m2 ((aQ R F) (by rwa [bx]))) h
 let vF:∀{p:R},Prime p->∀{z:F},z≠0->ℤ:=fun {p} hp {z} hz=>
  ((vp hp (q5 z hz).choose_spec.choose_spec.1:ℕ):ℤ) -
    ((vp hp (q5 z hz).choose_spec.choose_spec.2.1:ℕ):ℤ)
 have q0:∀{p:R} (hp:Prime p) {z:F} (hz:z≠0) {num den:R}
    (hn:num≠0) (hd:den≠0),z*H R F den=H R F num →
    vF hp hz=(vp hp hn:ℤ)-(vp hp hd:ℤ):=by
  intro p hp z hz num den hn hd e2
  dsimp only [vF]
  set n₀:=(q5 z hz).choose
  set d₀:=(q5 z hz).choose_spec.choose
  have k3:n₀≠0:=(q5 z hz).choose_spec.choose_spec.1
  have k4:d₀≠0:=(q5 z hz).choose_spec.choose_spec.2.1
  have n0:z*H R F d₀=H R F n₀:=(q5 z hz).choose_spec.choose_spec.2.2
  have w7:n₀*den=num*d₀:=(aQ R F) (by
    simp only [br,←n0,←e2];ring)
  have hvc:vp hp k3+vp hp hd=vp hp hn+vp hp k4:=by
    rw [←u3 hp k3 hd,←u3 hp hn k4];dsimp only [vp];rw [w7]
  omega
 have q6:∀{p:R} (hp:Prime p) {z₁ z₂:F} (h₁:z₁≠0) (h₂:z₂≠0),
    z₁=z₂->vF hp h₁=vF hp h₂:=by
  intro p hp z₁ z₂ h₁ h₂ e2;subst e2;rfl
 have q7:∀{p:R} (hp:Prime p) {z₁ z₂:F} (h₁:z₁≠0) (h₂:z₂≠0),
    vF hp (bn h₁ h₂)=vF hp h₁+vF hp h₂:=by
  intro p hp z₁ z₂ h₁ h₂
  obtain⟨n₁,d₁,z4,z5,u4⟩:=q5 z₁ h₁
  obtain⟨n₂,d₂,z6,z7,w2⟩:=q5 z₂ h₂
  rw [q0 hp h₁ z4 z5 u4,q0 hp h₂ z6 z7 w2,
    q0 hp (bn h₁ h₂) (bn z4 z6) (bn z5 z7)
      (by
           simp only [br];calc z₁*z₂*(H R F d₁*H R F d₂)
           = (z₁*H R F d₁)*(z₂*H R F d₂):=by ring
          _ = _ :=by rw [u4,w2]),
    u3 hp z4 z6,u3 hp z5 z7]
  omega
 have q8:∀{x:R} (hx:x≠0) (v:(Away x)ˣ)
    {p:R} (hp:Prime p),¬ p ∣ x →
    ∃(hv:toF hx v.val≠0),vF hp hv=0:=by
  intro x hx v p hp n1
  have w3:toF hx v.val*toF hx v.inv=1:=by
    rw [←br,v.val_inv,bw]
  have hv:toF hx v.val≠0:=bf w3
  refine⟨hv,?_⟩
  obtain⟨⟨r1,_,k₁,rfl⟩,m3⟩:=surj (powers x) v.val
  obtain⟨⟨r2,_,k₂,rfl⟩,m4⟩:=surj (powers x) v.inv
  have u4:toF hx v.val*H R F (x^k₁)=H R F r1:=by
    rw [←w1 hx,←w1 hx,←br,m3]
  have u5:r1≠0:=fun h0=>by
    rw [h0,bx] at u4
    exact bn hv (fun h=>bo k₁ hx
      ((aQ R F) (by rwa [bx]))) u4
  have w2:toF hx v.inv*H R F (x^k₂)=H R F r2:=by
    rw [←w1 hx,←w1 hx,←br,m4]
  have m5:r2≠0:=fun h0=>by
    rw [h0,bx] at w2
    exact bn (right_ne_zero_of_mul_eq_one w3) (fun h=>bo k₂ hx
      ((aQ R F) (by rwa [bx]))) w2
  have m6:r1*r2=x^(k₁+k₂):=(aQ R F) (by
    rw [br,←u4,←w2,bJ,br]
    calc
     toF hx v.val*H R F (x^k₁)*(toF hx v.inv*H R F (x^k₂))
        = (toF hx v.val*toF hx v.inv)*(H R F (x^k₁)*H R F (x^k₂)):=by ring
      _ = _ :=by rw [w3,bE])
  have m7:∀ k,¬ p ∣ x^k:=fun k hk=>n1 (hp.dvd_of_dvd_pow hk)
  have n2:vp hp u5=0:=(u1 hp u5).mpr fun hd=>m7 (k₁+k₂) (m6▸dvd_mul_of_dvd_left hd r2)
  have b7:vp hp (bo k₁ hx)=0:=(u1 hp (bo k₁ hx)).mpr (m7 k₁)
  rw [q0 hp hv u5 (bo k₁ hx) u4,n2,b7,bN]
 have w4:∀{x:R} (hx:x≠0) {z:F} (hz:z≠0),
    (∀{p:R} (hp:Prime p),¬ p ∣ x->vF hp hz=0) →
    ∃ v:(Away x)ˣ,toF hx v.val=z:=by
  intro x hx z hz k0
  have m8:∀{y:F} (hy:y≠0),
      (∀{p:R} (hp:Prime p),¬ p ∣ x->0≤vF hp hy) →
      ∃ w:Away x,toF hx w=y:=by
    intro y hy k1
    obtain⟨num,den,hn,hd,he⟩:=q5 y hy
    have z8:∀ q∈normalizedFactors den,¬ q ∣ x →
        q^((normalizedFactors den).count q) ∣ num:=by
      intro q hq b3
      have z0:Prime q:=UniqueFactorizationMonoid.prime_of_normalized_factor q hq
      have n9:normalize q=q:=UniqueFactorizationMonoid.normalize_normalized_factor q hq
      have h0:=k1 z0 b3
      rw [q0 z0 hy hn hd he] at h0
      refine (u0 z0 hn _).mpr ?_
      dsimp only [vp] at h0 ⊢;rw [n9] at h0 ⊢;omega
    let K:=(normalizedFactors den).card
    have q9:Associated (normalizedFactors den).prod den:=UniqueFactorizationMonoid.prod_normalizedFactors hd
    have w5:(normalizedFactors den).prod≠0:=
      fun h0=>hd (q9.eq_zero_iff.mp h0)
    have u2:normalizedFactors
        (normalizedFactors den).prod =
        normalizedFactors den:=
      (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
        w5 hd).mp q9
    have z1:den ∣ num*x^K:=by
      rw [←q9.dvd_iff_dvd_left,
        UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          w5 (bn hn (bo K hx)),
        Multiset.le_iff_count]
      intro q
      by_cases hq:q∈normalizedFactors den
      · have z0:Prime q:=UniqueFactorizationMonoid.prime_of_normalized_factor q hq
        have n9:normalize q=q:=UniqueFactorizationMonoid.normalize_normalized_factor q hq
        have z9:(normalizedFactors
           (normalizedFactors den).prod).count q =
           (normalizedFactors den).count q:=by rw [u2]
        rw [z9,normalizedFactors_mul hn (bo K hx),count_add]
        by_cases b3:q ∣ x
        · have h1:1≤(normalizedFactors x).count q:=by
           have :=(u0 z0 hx 1).mp (by simpa using b3)
           simpa only [vp,n9] using this
          have k2:normalizedFactors (x^K) =
            K • normalizedFactors x:=
           normalizedFactors_pow K
          rw [k2,Multiset.count_nsmul]
          have b8:(normalizedFactors den).count q≤K:=Multiset.count_le_card q _
          exact le_add_of_le_right (bT b8 (Nat.le_mul_of_pos_right K (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)))
        · have m9:=(u0 z0 hn _).mp (z8 q hq b3)
          simp only [vp,n9] at m9;omega
      · rw [u2,Multiset.count_eq_zero.mpr hq];exact zero_le _
    obtain⟨r,hr⟩:=z1
    let ux:(Away x)ˣ:=(O x).unit
    refine⟨H R _ r*(ux⁻¹.val)^K,?_⟩
    have hux:toF hx ux.val*toF hx ux⁻¹.val=1:=by
      rw [←br,Units.mul_inv ux,bw]
    have hxK:H R F x^K≠0:=bo K (fun h=>hx ((aQ R F) (by rwa [bx])))
    have hdF:H R F den≠0:=fun h=>hd ((aQ R F) (by rwa [bx]))
    apply bj hxK;apply bj hdF
    rw [br,bv,w1 hx r]
    have d0:toF hx ux⁻¹.val^K*H R F x^K=1:=by
      have n3:toF hx ux.val=H R F x:=w1 hx x
      rw [←bL,bC,←n3,hux,bM]
    have j4:=congrArg (H R F) hr
    simp only [br,bv] at j4
    calc
     H R F r*toF hx ux⁻¹.val^K*H R F x^K*H R F den
        = H R F r*(toF hx ux⁻¹.val^K*H R F x^K) * H R F den:=by ring
      _ = H R F num*H R F x^K:=by rw [d0,bD,bC,←j4]
      _ = y*H R F x^K*H R F den:=by rw [←he];ring
  obtain⟨w₁,k5⟩:=m8 hz (fun hp n1=>le_of_eq (k0 hp n1).symm)
  have n4:∀{p:R} (hp:Prime p),¬ p ∣ x->vF hp (bp hz)=0:=by
    intro p hp n1
    have h1:vF hp (bn hz (bp hz))=vF hp hz+vF hp (bp hz):=q7 hp hz (bp hz)
    have hone:vF hp (bq:(1:F)≠0)=0:=by
      rw [q0 hp bq (bq:(1:R)≠0) bq (by simp)]
      simp only [vp,UniqueFactorizationMonoid.normalizedFactors_one,Multiset.count_zero,bN]
    have e2:vF hp (bn hz (bp hz))=0:=by
      rw [q0 hp (bn hz (bp hz)) (bq:(1:R)≠0) bq (by rw [bw,bD,bl hz])];simp only [vp,UniqueFactorizationMonoid.normalizedFactors_one,Multiset.count_zero,bN]
    rw [e2,k0 hp n1,zero_add] at h1;exact h1.symm
  obtain⟨w₂,d1⟩:=m8 (bp hz) (fun hp n1=>le_of_eq (n4 hp n1).symm)
  have b9:Injective (toF hx):=by
    intro s1 s2 hs
    obtain⟨⟨p1,m₁⟩,k6⟩:=surj (powers x) s1
    obtain⟨⟨p2,m₂⟩,k7⟩:=surj (powers x) s2
    have j5:(m₁:R)≠0:=by rcases m₁ with ⟨_,k,rfl⟩;exact bo k hx
    have j6:(m₂:R)≠0:=by rcases m₂ with ⟨_,k,rfl⟩;exact bo k hx
    have w7:p1*m₂.1=p2*m₁.1:=(aQ R F) (by
      rw [br,br,←w1 hx p1,←w1 hx p2,←k6,←k7,br,br,w1 hx,w1 hx,hs];ring)
    apply (map_units (Away x) m₁).mul_right_inj.mp
    apply (map_units (Away x) m₂).mul_right_inj.mp
    exact (by
      calc
       H R (Away x) m₂.1*(H R _ m₁.1*s1)
          = (s1*H R _ m₁.1)*H R _ m₂.1:=by ring
        _ = H R _ (p1*m₂.1):=by rw [k6,br]
        _ = H R _ (p2*m₁.1):=by rw [w7]
        _ = (s2*H R _ m₂.1)*H R _ m₁.1:=by rw [k7,br]
        _ = H R _ m₂.1*(H R _ m₁.1*s2):=by ring)
  have d2:w₁*w₂=1:=b9 (by rw [br,bw,k5,d1,bl hz])
  exact⟨⟨w₁,w₂,d2,bC w₂ w₁▸d2⟩,k5⟩
 have q3:∀ a b,toF (bn (q2 a) (q2 b)) (u a b).val≠0:=fun a b=>
  bf (by
    rw [←br,(u a b).val_inv,bw])
 let P0:aJ R:=(normalizedFactors (d a0)).toFinset.filter fun q=>¬ q ∣ s
 have q1:∀{q:R},q∈P0 →
    q∈normalizedFactors (d a0):=
  fun hq=>Multiset.mem_toFinset.mp (Finset.mem_of_mem_filter _ hq)
 have u6:∀{q:R},q∈P0->¬ q ∣ s:=
  fun hq=>(Finset.mem_filter.mp hq).2
 have u7:∀ q:R,Prime q->¬ q ∣ s->∃ c : ι,¬ q ∣ d c:=fun q hq hqs=>by
  by_contra k0
  have hle:span (range d)≤span {q}:=by
    rw [span_le];rintro _ ⟨c,rfl⟩
    change d c∈span {q};rw [Ideal.mem_span_singleton]
    exact Classical.not_not.mp fun b5=>k0 ⟨c,b5⟩
  obtain⟨N,hN⟩:=m0
  exact hqs (hq.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp (hle hN)))
 let q4:R->ℤ:=fun q=>
  if hq:q∈P0 then
    -(vF (UniqueFactorizationMonoid.prime_of_normalized_factor q (q1 hq))
      (q3 a0 (u7 q (UniqueFactorizationMonoid.prime_of_normalized_factor q
        (q1 hq)) (u6 hq)).choose))
  else 0
 let j7:F:=∏ q∈P0,(H R F q)^(q4 q)
 have u8:∀ q∈P0,H R F q≠0:=fun q hq h0=>
  (UniqueFactorizationMonoid.prime_of_normalized_factor q
    (q1 hq)).ne_zero
    ((aQ R F) (by rwa [bx]))
 have w8:j7≠0:=Finset.prod_ne_zero_iff.mpr fun q hq=>zpow_ne_zero _ (u8 q hq)
 have e0:∀{p q:R} (hp:Prime p) (hq:Prime q) (u9:H R F q≠0) (e:ℤ),
    vF hp (zpow_ne_zero e u9)=if normalize q=normalize p then e else 0:=by
  intro p q hp hq u9 e
  have w9:vF hp u9=if normalize q=normalize p then 1 else 0:=by
    rw [q0 hp u9 hq.ne_zero (bq:(1:R)≠0) (by rw [bw,bD])]
    have h1:vp hp (bq:(1:R)≠0)=0:=by
      simp only [vp,UniqueFactorizationMonoid.normalizedFactors_one,Multiset.count_zero]
    have h2:vp hp hq.ne_zero=if normalize q=normalize p then 1 else 0:=by
      dsimp only [vp]
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hq.irreducible,Multiset.count_singleton]
      by_cases h:normalize q=normalize p
      · rw [if_pos h.symm,if_pos h]
      · rw [if_neg (fun h'=>h h'.symm),if_neg h]
    rw [h1,h2];split_ifs <;> simp
  have d3:∀ n:ℕ,vF hp (bo n u9)=(n:ℤ)*vF hp u9:=by
    intro n;induction n with
    | zero=>
        simp only [Nat.cast_zero,bG]
        rw [q0 hp (bo 0 u9) (bq:(1:R)≠0) bq
          (by rw [bK,bw,bD])];simp only [vp,UniqueFactorizationMonoid.normalizedFactors_one,Multiset.count_zero,bN]
    | succ n ih=>
        rw [q6 hp (bo (n+1) u9)
           (bn (bo n u9) u9) (pow_succ _ n),
          q7 hp (bo n u9) u9,ih];push_cast;ring
  cases e with
  | ofNat n=>
      have :vF hp (zpow_ne_zero (Int.ofNat n) u9)=vF hp (bo n u9):=q6 hp (zpow_ne_zero (Int.ofNat n) u9) (bo n u9) (bQ _ n)
      rw [this,d3 n,w9];split_ifs <;> simp
  | negSucc n=>
      have w3:(H R F q)^Int.negSucc n*(H R F q)^(n+1)=1:=by
        rw [←bQ,←zpow_add₀ u9]
        have :Int.negSucc n+((n+1:ℕ):ℤ)=0:=by omega
        rw [this,zpow_zero]
      have z2:=q7 hp (zpow_ne_zero (Int.negSucc n) u9) (bo (n+1) u9)
      have b0:vF hp (bn (zpow_ne_zero (Int.negSucc n) u9)
          (bo (n+1) u9))=0:=by
        rw [q0 hp (bn (zpow_ne_zero (Int.negSucc n) u9) (bo (n+1) u9)) (bq:(1:R)≠0) bq (by rw [bw,bD];exact w3)]
        simp only [vp,UniqueFactorizationMonoid.normalizedFactors_one,Multiset.count_zero,bN]
      rw [b0,d3 (n+1),w9] at z2
      split_ifs at z2 ⊢ <;> omega
 have e1:∀{p:R} (hp:Prime p) (S:aJ R) (n5:S⊆P0)
    (b1:(∏ q∈S,(H R F q)^q4 q)≠0),
    vF hp b1 = ∑ q∈S,if normalize q=normalize p then q4 q else 0:=by
  intro p hp S
  induction S using Finset.induction_on with
  | empty=>
      intro _ b1
      rw [Finset.sum_empty,q0 hp b1 (bq:(1:R)≠0) bq
        (by rw [Finset.prod_empty,bw,bD])]
      simp only [vp,UniqueFactorizationMonoid.normalizedFactors_one,Multiset.count_zero,bN]
  | insert q S hqS ih=>
      intro n5 b1
      have b4:q∈P0:=n5 (Finset.mem_insert_self q S)
      have k8:S⊆P0:=fun x hx=>n5 (Finset.mem_insert_of_mem hx)
      have z0:Prime q:=UniqueFactorizationMonoid.prime_of_normalized_factor q
        (q1 b4)
      have n6:(∏ r∈S,(H R F r)^q4 r)≠0:=Finset.prod_ne_zero_iff.mpr fun r hr=>zpow_ne_zero (q4 r) (u8 r (k8 hr))
      rw [q6 hp b1 (bn (zpow_ne_zero (q4 q) (u8 q b4)) n6)
          (Finset.prod_insert hqS),
        q7 hp (zpow_ne_zero (q4 q) (u8 q b4)) n6,
        Finset.sum_insert hqS,ih k8 n6,e0 hp z0 (u8 q b4)]
 have w0:∀ b : ι,∃ wb:(Away (d b))ˣ,
    toF (q2 b) wb.val=toF (bn (q2 a0) (q2 b)) (u a0 b).val*j7:=by
  intro b
  refine w4 (q2 b) (bn (q3 a0 b) w8) ?_
  intro p hp j0
  rw [q7 hp (q3 a0 b) w8,e1 hp P0 (Finset.Subset.refl P0) w8]
  by_cases j1:p ∣ d a0
  · have w6:normalize p∈P0:=by
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_,fun hns=>j0 (((associated_normalize p).dvd.trans hns).trans (k9 b))⟩
      have h1:1≤vp hp (q2 a0):=(u0 hp (q2 a0) 1).mp (by simpa using j1)
      exact Multiset.count_pos.mp (by dsimp only [vp] at h1;omega)
    have z2:(∑ q∈P0,if normalize q=normalize p then q4 q else 0) =
        q4 (normalize p):=by
      rw [Finset.sum_eq_single (normalize p)]
      · rw [if_pos (normalize_idem p)]
      · intro q hq hne;refine if_neg fun e2=>hne ?_
        rwa [UniqueFactorizationMonoid.normalize_normalized_factor q
          (q1 hq)] at e2
      · intro hn;exact absurd w6 hn
    rw [z2];simp only [q4,dif_pos w6]
    set z0:Prime (normalize p):=UniqueFactorizationMonoid.prime_of_normalized_factor _
      (q1 w6)
    set c:=(u7 (normalize p) z0 (u6 w6)).choose
    have hpc:¬ p ∣ d c:=fun hd=>(u7 (normalize p) z0 (u6 w6)).choose_spec ((associated_normalize p).symm.dvd.trans hd)
    have n7:vF z0 (q3 a0 c)=vF hp (q3 a0 c):=by
      obtain⟨num,den,hn,hd,he⟩:=q5 _ (q3 a0 c)
      rw [q0 z0 (q3 a0 c) hn hd he,q0 hp (q3 a0 c) hn hd he]
      have hni:normalize (normalize p)=normalize p:=normalize_idem p
      change ((Multiset.count (normalize (normalize p)) _ : ℕ):ℤ) -
          ((Multiset.count (normalize (normalize p)) _ : ℕ):ℤ) =
        ((Multiset.count (normalize p) _ : ℕ):ℤ) -
          ((Multiset.count (normalize p) _ : ℕ):ℤ)
      rw [hni]
    rw [n7]
    have j2:¬ p ∣ d b*d c:=fun hd=>(hp.dvd_or_dvd hd).elim j0 hpc
    have b2:vF hp (q3 b c)=0:=(q8 _ (u b c) hp j2).2
    have n8:vF hp (q3 a0 c)=vF hp (q3 a0 b)+vF hp (q3 b c):=
      (q6 hp (q3 a0 c) (bn (q3 a0 b) (q3 b c))
        (m1 a0 b c)).trans (q7 hp (q3 a0 b) (q3 b c))
    rw [n8,b2,bH,add_neg_cancel]
  · have z2:(∑ q∈P0,if normalize q=normalize p then q4 q else 0)=0:=
      Finset.sum_eq_zero fun q hq=>if_neg fun e2=>j1 (by
        have hqd:q ∣ d a0:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
          (q1 hq)
        have n9:normalize q=q:=UniqueFactorizationMonoid.normalize_normalized_factor q
          (q1 hq)
        rw [n9] at e2
        exact (associated_normalize p).dvd.trans (e2▸hqd))
    have j3:¬ p ∣ d a0*d b:=fun hd=>(hp.dvd_or_dvd hd).elim j1 j0
    rw [z2,bH,(q8 _ (u a0 b) hp j3).2]
 refine⟨fun b=>(w0 b).choose,fun a b=> ?_⟩
 rw [(w0 b).choose_spec,(w0 a).choose_spec,m1 a0 a b]
 have h1:=q3 a0 a
 field_simp
lemma gM {c1 c2:ℂˣ} {d:ℤ}
   (h:H ℂ (aR (aO ℂ)) c1.val =
    H ℂ (aR (aO ℂ)) c2.val * (H (aO ℂ) (aR (aO ℂ)) Polynomial.X)^d) :
   d=0:=by
 let K:=aR (aO ℂ)
 have hX:H (aO ℂ) K Polynomial.X≠0:=fun h0=>bb ((aQ (aO ℂ) K) (by rwa [bx]))
 have q0:∀(a b:ℂˣ) (n:ℕ),
    Polynomial.C a.val=Polynomial.C b.val*(Polynomial.X:aO ℂ)^n->n=0:=by
   intro a b n hn
   by_contra hne
   have h0:=congrArg (fun p=>Polynomial.coeff p 0) hn
   simp only [bc,Polynomial.coeff_C_zero,coeff_X_pow,if_neg (Ne.symm hne),bF] at h0
   exact a.ne_zero h0
 cases d with
 | ofNat n=>
    have hp:Polynomial.C c1.val=Polynomial.C c2.val*Polynomial.X^n:=
     (aQ (aO ℂ) K) (by
      rw [br,bv]
      exact h)
    exact congrArg Int.ofNat (q0 c1 c2 n hp)
 | negSucc n=>
    have q1:H ℂ K c1.val*H (aO ℂ) K Polynomial.X^(n+1) =
      H ℂ K c2.val:=by
     rw [h,bB,←bQ,←zpow_add₀ hX,
      show Int.negSucc n+((n+1:ℕ):ℤ)=0 by omega,zpow_zero,bD]
    have hp:Polynomial.C c2.val=Polynomial.C c1.val*Polynomial.X^(n+1):=
     (aQ (aO ℂ) K) (by
      rw [br,bv]
      exact q1.symm)
    exact absurd (q0 c2 c1 (n+1) hp) (Nat.succ_ne_zero n)
lemma gN (k:Fin 3)
   (u:(Away (MvPolynomial.X k:aN (Fin 3) ℂ))ˣ)
   (toF:Away (MvPolynomial.X k:aN (Fin 3) ℂ)→+* aR (aN (Fin 3) ℂ))
   (q3:∀ p:aN (Fin 3) ℂ,toF (H _ _ p)=H _ _ p) :
   ∃(c:ℂˣ) (d:ℤ),
     toF u.val =
      H ℂ (aR (aN (Fin 3) ℂ)) c.val * (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ)) (MvPolynomial.X k))^d:=by
 let R:=aN (Fin 3) ℂ
 let L:=Away (MvPolynomial.X k:R)
 let F:=aR R
 have q4:(MvPolynomial.X k:R)≠0:=X_ne_zero k
 obtain⟨⟨p,_,m,rfl⟩,hp⟩:=surj (powers (MvPolynomial.X k:R)) u.val
 obtain⟨⟨q,_,n,rfl⟩,hq⟩:=surj (powers (MvPolynomial.X k:R)) u.inv
 have q5:p*q=(MvPolynomial.X k:R)^(m+n):=by
   apply ba L
     (Submonoid.powers_le.mpr (bd q4))
   rw [br,←hp,←hq,bJ,br]
   calc
    u.val*H R L (MvPolynomial.X k^m) *
       (u.inv*H R L (MvPolynomial.X k^n))
      = (u.val*u.inv) * (H R L (MvPolynomial.X k^m)*H R L (MvPolynomial.X k^n)):=by ring
     _ = _ :=by rw [u.val_inv,bE]
 have q2:Prime (MvPolynomial.X k:R):=
   UniqueFactorizationMonoid.irreducible_iff_prime.mp
     ⟨fun hu=>by
       obtain⟨w,hw⟩:=isUnit_iff_exists_inv.mp hu
       have hd:=MvPolynomial.totalDegree_mul_of_isDomain q4 (right_ne_zero_of_mul_eq_one hw)
       rw [hw,MvPolynomial.totalDegree_one,MvPolynomial.totalDegree_X] at hd;omega,
      fun a b q8=>by
       have ha:a≠0:=fun h=>q4 (by rw [q8,h,bG])
       have hb:b≠0:=fun h=>q4 (by rw [q8,h,bF])
       have hd:=MvPolynomial.totalDegree_mul_of_isDomain ha hb
       rw [←q8,MvPolynomial.totalDegree_X] at hd
       rcases (show a.totalDegree=0∨b.totalDegree=0 by omega) with h0 | h0
       · left;have u1:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
         set ca:ℂ:=MvPolynomial.coeff 0 a
         have q9:ca≠0:=fun hc=>ha (by rw [u1,hc,bx])
         rw [u1];exact isUnit_iff_exists_inv.mpr
          ⟨aM ca⁻¹,by rw [←br,bl q9,bw]⟩
       · right;have u2:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
         set cb:ℂ:=MvPolynomial.coeff 0 b
         have q9:cb≠0:=fun hc=>hb (by rw [u2,hc,bx])
         rw [u2];exact isUnit_iff_exists_inv.mpr
          ⟨aM cb⁻¹,by rw [←br,bl q9,bw]⟩⟩
 obtain⟨r,_,hassoc⟩:=(dvd_prime_pow q2 (m+n)).mp ⟨q,q5.symm⟩
 obtain⟨v,hv⟩:=hassoc.symm
 have q0:∃ c:ℂˣ,v.val=aM c.val:=by
   have q6:v.val.totalDegree=0:=by
     have u0:(v.val*v.inv).totalDegree=v.val.totalDegree+v.inv.totalDegree:=
      MvPolynomial.totalDegree_mul_of_isDomain (bf v.val_inv)
       (right_ne_zero_of_mul_eq_one v.val_inv)
     rw [v.val_inv,MvPolynomial.totalDegree_one] at u0;omega
   have hc1:v.val=aM (MvPolynomial.constantCoeff v.val):=(MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp q6)
   have q1:MvPolynomial.constantCoeff v.val*MvPolynomial.constantCoeff v.inv=1:=by
     rw [←br,v.val_inv,bw]
   exact⟨⟨MvPolynomial.constantCoeff v.val,MvPolynomial.constantCoeff v.inv,q1,bC (MvPolynomial.constantCoeff v.val) (MvPolynomial.constantCoeff v.inv)▸q1⟩,hc1⟩
 obtain⟨c,hvc⟩:=q0
 have q7:p=aM c.val*(MvPolynomial.X k:R)^r:=by
   rw [←hv,hvc,bC ((MvPolynomial.X k:R)^r)]
 refine⟨c,(r:ℤ)-(m:ℤ),?_⟩
 have u3:H R F (MvPolynomial.X k)≠0:=fun h=>q4 ((aQ R F) (by rwa [bx]))
 apply bj (bo m u3)
 calc
  toF u.val*H R F (MvPolynomial.X k)^m
     = toF (u.val*H R L (MvPolynomial.X k^m)):=by
      rw [br,q3,bv]
   _ = H R F (aM c.val*MvPolynomial.X k^r):=by rw [hp,q3,q7]
   _ = H ℂ F c.val*(H R F (MvPolynomial.X k))^((r:ℤ)-m) *
       H R F (MvPolynomial.X k)^m:=by
      rw [br,bv,show H R F (aM c.val)=H ℂ F c.val from
       (algebraMap_apply ℂ R F c.val).symm,bB,
       ←bQ (H R F (MvPolynomial.X k)) m,←zpow_add₀ u3,
       sub_add_cancel,bQ]
lemma gO {f p:aN (Fin 3) ℂ}
   (h:H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ)) f =
    -(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
      (MvPolynomial.X 0)) *
     (aeval
      ![(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
        (MvPolynomial.X 0))⁻¹,
       H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
        (MvPolynomial.X 1) *
        (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 0))⁻¹,
       H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
        (MvPolynomial.X 2) *
        (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 0))⁻¹] :
      aN (Fin 3) ℂ→ₐ[ℂ] _) p) :
   f.totalDegree≤1:=by
 let R:=aN (Fin 3) ℂ
 let F:=aR R
 let tF:R→+*F:=H R F
 have hv0:tF (MvPolynomial.X 0)≠0:=fun h0=>X_ne_zero (0:Fin 3) ((aQ R F) (by rwa [bx]))
 let D:=p.totalDegree
 let q0:(Fin 3 →₀ ℕ)->(Fin 3 →₀ ℕ):=fun m=>Finsupp.equivFunOnFinite.symm ![D-(m 0+m 1+m 2),m 1,m 2]
 let q4:R:=∑ m∈p.support,monomial (q0 m) (p.coeff m)
 have q7:tF q4 =
    (aeval ![(tF (MvPolynomial.X 0))⁻¹,
     tF (MvPolynomial.X 1)*(tF (MvPolynomial.X 0))⁻¹,
     tF (MvPolynomial.X 2)*(tF (MvPolynomial.X 0))⁻¹] p)*tF (MvPolynomial.X 0)^D:=by
   conv_rhs=>rw [as_sum p]
   simp only [q4,bz,aE]
   refine aC rfl fun m hm=> ?_
   have q9:m 0+m 1+m 2≤D:=by
    refine bT ?_ (le_totalDegree hm)
    rw [sum_fintype _ _ (fun _=>rfl),sum_univ_three]
   rw [monomial_eq,monomial_eq,br,br,prod_pow,prod_pow,prod_univ_three,prod_univ_three]
   have h0:q0 m 0=D-(m 0+m 1+m 2):=rfl
   have h1:q0 m 1=m 1:=rfl
   have h2:q0 m 2=m 2:=rfl
   rw [h0,h1,h2]
   simp only [br,bv,aA,aeval_C,ah,ai,Matrix.cons_val]
   have q3:tF (MvPolynomial.X 0)^D =
     tF (MvPolynomial.X 0)^(m 0+m 1+m 2) * tF (MvPolynomial.X 0)^(D-(m 0+m 1+m 2)):=by
    rw [←bJ,ay q9]
   have q8:(tF (MvPolynomial.X 0))⁻¹ ^ m 0*(tF (MvPolynomial.X 0))⁻¹ ^ m 1 *
     (tF (MvPolynomial.X 0))⁻¹ ^ m 2*tF (MvPolynomial.X 0)^(m 0+m 1+m 2)=1:=by
    rw [inv_pow,inv_pow,inv_pow,←mul_inv,←mul_inv,←bJ,←bJ,bm (bo _ hv0)]
   have hc:(H ℂ F) (p.coeff m)=tF (aM (p.coeff m)):=(algebraMap_apply ℂ R F (p.coeff m)).symm
   rw [hc,bL,bL,q3]
   linear_combination tF (aM (p.coeff m))*tF (MvPolynomial.X 1)^m 1 * tF (MvPolynomial.X 2)^m 2*tF (MvPolynomial.X 0)^(D-(m 0+m 1+m 2))*q8.symm
 have q5:f*(MvPolynomial.X 0)^D = -(MvPolynomial.X 0)*q4:=
   (aQ R F) (by
    change tF (f*MvPolynomial.X 0^D)=tF (-(MvPolynomial.X 0)*q4)
    rw [br,br,bu,bv,q7,h];ring)
 have q1:q4.totalDegree≤D:=by
   refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm=> ?_)
   refine (MvPolynomial.totalDegree_monomial_le (s:=q0 m) (p.coeff m)).trans ?_
   have q9:m 0+m 1+m 2≤D:=by
    refine bT ?_ (le_totalDegree hm)
    rw [sum_fintype _ _ (fun _=>rfl),sum_univ_three]
   rw [sum_fintype _ _ (fun _=>rfl),sum_univ_three]
   change (D-(m 0+m 1+m 2))+m 1+m 2≤D;omega
 by_cases hf:f=0
 · simp [hf]
 · have q2:(f*(MvPolynomial.X 0)^D).totalDegree=f.totalDegree+D:=by
    rw [MvPolynomial.totalDegree_mul_of_isDomain hf (bo D (X_ne_zero 0)),MvPolynomial.totalDegree_X_pow]
   have q6:(-(MvPolynomial.X 0)*q4).totalDegree≤1+D:=by
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ q1)
    rw [MvPolynomial.totalDegree_neg,MvPolynomial.totalDegree_X]
   rw [q5] at q2;omega
lemma gP {f:aN (Fin 3) ℂ} (hf:f.totalDegree≤1) :
   ∃ a0 a1 a2 a3:ℂ,
     f=aM a0+aM a1*MvPolynomial.X 0 + aM a2*MvPolynomial.X 1+aM a3*MvPolynomial.X 2:=by
 let e:Fin 3->(Fin 3 →₀ ℕ):=fun i=>Finsupp.single i 1
 refine⟨f.coeff 0,f.coeff (e 0),f.coeff (e 1),f.coeff (e 2),?_⟩
 ext m
 simp only [MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C,MvPolynomial.coeff_X]
 by_cases hm:m∈f.support
 · have hsum:m 0+m 1+m 2≤1:=by
     refine bT ?_ ((le_totalDegree hm).trans hf)
     rw [sum_fintype _ _ (fun _=>rfl),sum_univ_three]
   have q4:m=0∨m=e 0∨m=e 1∨m=e 2:=by
     by_cases h0:m 0=1
     · right;left;ext j;fin_cases j <;> simp [e] <;> omega
     · by_cases h1:m 1=1
       · right;right;left;ext j;fin_cases j <;> simp [e] <;> omega
       · by_cases h2:m 2=1
         · right;right;right;ext j;fin_cases j <;> simp [e] <;> omega
         · left;ext j;fin_cases j <;> simp <;> omega
   have q1:e 0≠e 1:=fun h=>by simpa [e] using Finsupp.ext_iff.mp h 0
   have q2:e 0≠e 2:=fun h=>by simpa [e] using Finsupp.ext_iff.mp h 0
   have q3:e 1≠e 2:=fun h=>by simpa [e] using Finsupp.ext_iff.mp h 1
   have q0:∀ i,e i≠0:=fun i h=>by simpa [e] using Finsupp.ext_iff.mp h i
   rcases q4 with rfl | rfl | rfl | rfl
   · simp [show ∀ i:Fin 3,Finsupp.single i 1≠(0:Fin 3 →₀ ℕ) from q0]
   · dsimp only [e];rw [if_neg (q0 0).symm,if_pos rfl,if_neg q1.symm,if_neg q2.symm];ring
   · dsimp only [e];rw [if_neg (q0 1).symm,if_neg q1,if_pos rfl,if_neg q3.symm];ring
   · dsimp only [e];rw [if_neg (q0 2).symm,if_neg q2,if_neg q3,if_pos rfl];ring
 · have hfc:f.coeff m=0:=MvPolynomial.notMem_support_iff.mp hm
   rw [hfc]
   split_ifs with h0 h1 h2 h3
   all_goals simp_all [e]
lemma gQ (f g p1 q1 p2:aN (Fin 3) ℂ)
  (q4:Injective (aeval
    ![(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
       (MvPolynomial.X 0))⁻¹,
     H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
       (MvPolynomial.X 1) *
       (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
        (MvPolynomial.X 0))⁻¹,
     H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
       (MvPolynomial.X 2) *
       (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
        (MvPolynomial.X 0))⁻¹] :
    aN (Fin 3) ℂ→ₐ[ℂ] aR (aN (Fin 3) ℂ)))
  (z1:H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ)) f =
    -(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
       (MvPolynomial.X 0)) *
     (aeval
       ![(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 0))⁻¹,
        H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 1) *
         (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
          (MvPolynomial.X 0))⁻¹,
        H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 2) *
         (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
          (MvPolynomial.X 0))⁻¹] p1))
  (hg2:H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ)) g =
    -(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
       (MvPolynomial.X 1)) *
     (aeval
       ![(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 1))⁻¹,
        H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 0) *
         (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
          (MvPolynomial.X 1))⁻¹,
        H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 2) *
         (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
          (MvPolynomial.X 1))⁻¹] p2))
  (hg1:H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ)) g =
    (-(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
        (MvPolynomial.X 1)) -
     H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
       (MvPolynomial.X 2) *
       (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
        (MvPolynomial.X 0))⁻¹) *
     (aeval
       ![(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 0))⁻¹,
        H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 1) *
         (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
          (MvPolynomial.X 0))⁻¹,
        H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 2) *
         (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
          (MvPolynomial.X 0))⁻¹] p1) +
     (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
       (MvPolynomial.X 0))⁻¹ *
     (aeval
       ![(H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 0))⁻¹,
        H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 1) *
         (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
          (MvPolynomial.X 0))⁻¹,
        H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
         (MvPolynomial.X 2) *
         (H (aN (Fin 3) ℂ) (aR (aN (Fin 3) ℂ))
          (MvPolynomial.X 0))⁻¹] q1)) :
  f=0∧g=0:=by
 let R:=aN (Fin 3) ℂ
 let F:=aR R
 let sw:R ≃ₐ[ℂ] R:=MvPolynomial.renameEquiv ℂ (swap 0 1)
 let q6:F ≃+* F:=IsLocalization.ringEquivOfRingEquiv F F sw.toRingEquiv
  (Submonoid.ext fun z=>by
    simp only [Submonoid.mem_map]
    refine⟨fun ⟨w,hw,hwz⟩=>mem_nonZeroDivisors_iff_ne_zero.mpr fun h0=>
       be hw (sw.injective (by rw [bx,←h0];exact hwz)),
     fun hz=>⟨sw.symm z,mem_nonZeroDivisors_iff_ne_zero.mpr fun h0=>
       be hz (by rw [←sw.apply_symm_apply z,h0,bx]),
       sw.apply_symm_apply z⟩⟩)
 have q0:∀ r:R,q6 (H R F r)=H R F (sw r):=
  fun r=>IsLocalization.ringEquivOfRingEquiv_eq _ r
 have q7:f.totalDegree≤1:=gO z1
 have q8:g.totalDegree≤1:=by
  have u1:(sw g).totalDegree≤1:=by
    refine gO (p:=p2) ?_
    have h2:=congrArg q6 hg2
    rw [q0,br,bu,q0] at h2
    have hX1:sw (MvPolynomial.X 1)=MvPolynomial.X 0:=az _ 1
    rw [hX1] at h2;refine h2.trans (congrArg (-(H R F (MvPolynomial.X 0)) * ·) ?_)
    have u7:q6.toRingHom.comp (aeval
       ![(H R F (MvPolynomial.X 1))⁻¹,
        H R F (MvPolynomial.X 0)*(H R F (MvPolynomial.X 1))⁻¹,
        H R F (MvPolynomial.X 2)*(H R F (MvPolynomial.X 1))⁻¹]:R→ₐ[ℂ] F).toRingHom =
       (aeval
        ![(H R F (MvPolynomial.X 0))⁻¹,
         H R F (MvPolynomial.X 1)*(H R F (MvPolynomial.X 0))⁻¹,
         H R F (MvPolynomial.X 2)*(H R F (MvPolynomial.X 0))⁻¹]:R→ₐ[ℂ] F).toRingHom:=by
     refine MvPolynomial.ringHom_ext' (by
       ext c
       have hc1:(aeval ![(H R F (MvPolynomial.X 1))⁻¹,
         H R F (MvPolynomial.X 0)*(H R F (MvPolynomial.X 1))⁻¹,
         H R F (MvPolynomial.X 2)*(H R F (MvPolynomial.X 1))⁻¹]:R→ₐ[ℂ] F)
         (aM c)=H ℂ F c:=AlgHom.commutes _ c
       have hc2:(aeval ![(H R F (MvPolynomial.X 0))⁻¹,
         H R F (MvPolynomial.X 1)*(H R F (MvPolynomial.X 0))⁻¹,
         H R F (MvPolynomial.X 2)*(H R F (MvPolynomial.X 0))⁻¹]:R→ₐ[ℂ] F)
         (aM c)=H ℂ F c:=AlgHom.commutes _ c
       have u8:q6 (H ℂ F c)=H ℂ F c:=by
        rw [algebraMap_apply ℂ R F c,q0]
        exact congrArg (H R F) (sw.commutes c)
       exact (congrArg q6 hc1).trans (u8.trans hc2.symm)) fun j=> ?_
     fin_cases j
     · refine (congrArg q6 (aA _ 0)).trans (Eq.trans ?_
        (aA _ 0).symm)
       dsimp;rw [bA,q0,
        show sw (MvPolynomial.X 1)=MvPolynomial.X 0 from az _ 1]
     · refine (congrArg q6 (aA _ 1)).trans (Eq.trans ?_
        (aA _ 1).symm)
       dsimp;rw [br,bA,q0,q0,
        show sw (MvPolynomial.X 0)=MvPolynomial.X 1 from az _ 0,
        show sw (MvPolynomial.X 1)=MvPolynomial.X 0 from az _ 1]
     · refine (congrArg q6 (aA _ 2)).trans (Eq.trans ?_
        (aA _ 2).symm)
       dsimp;rw [br,bA,q0,q0,
        show sw (MvPolynomial.X 2)=MvPolynomial.X 2 from az _ 2,
        show sw (MvPolynomial.X 1)=MvPolynomial.X 0 from az _ 1]
    exact a6 u7 p2
  have u2:sw (sw g)=g:=by
    change (rename (swap 0 1)) ((rename (swap 0 1)) g)=g
    rw [MvPolynomial.rename_rename,show swap (0:Fin 3) 1 ∘ swap 0 1=id by ext i;fin_cases i <;> rfl,MvPolynomial.rename_id_apply]
  calc
   g.totalDegree=(sw (sw g)).totalDegree:=by rw [u2]
    _≤(sw g).totalDegree:=MvPolynomial.totalDegree_rename_le _ _
    _≤1:=u1
 obtain⟨a0,a1,a2,a3,rfl⟩:=gP q7
 obtain⟨b0,b1,b2,b3,rfl⟩:=gP q8
 let w0:R:=MvPolynomial.X 0
 let w2:R:=MvPolynomial.X 1
 let w3:R:=MvPolynomial.X 2
 let q5:R:=
  (aM b0*w0+aM b1+aM b2*w2+aM b3*w3) -
    (w2+w0*w3) * (aM a0*w0+aM a1+aM a2*w2+aM a3*w3)
 let q2:R→ₐ[ℂ] F:=aeval
  ![(H R F w0)⁻¹,H R F w2*(H R F w0)⁻¹,H R F w3*(H R F w0)⁻¹]
 have q3:q5=w0^2*q1:=by
  have hv0:H R F w0≠0:=fun h0=>X_ne_zero (0:Fin 3) ((aQ R F) (by rwa [bx]))
  refine q4 ?_
  have hp0:q2 w0=(H R F w0)⁻¹:=aA _ 0
  have hp2:q2 w2=H R F w2*(H R F w0)⁻¹:=aA _ 1
  have hp3:q2 w3=H R F w3*(H R F w0)⁻¹:=aA _ 2
  have hpC:∀ c:ℂ,q2 (aM c)=H R F (aM c):=
    fun c=>(q2.commutes c).trans (algebraMap_apply ℂ R F c).symm
  have u3:H R F w0*(H R F w0)⁻¹=1:=bl hv0
  let fF:F:=H R F (aM a0+aM a1*w0 + aM a2*w2+aM a3*w3)
  let gF:F:=H R F (aM b0+aM b1*w0 + aM b2*w2+aM b3*w3)
  have u9:fF = -(H R F w0)*q2 p1:=z1
  have w1:gF=(-(H R F w2)-H R F w3*(H R F w0)⁻¹) * q2 p1+(H R F w0)⁻¹*q2 q1:=hg1
  have hq:q2 q1=H R F w0*gF -
     (H R F w2+H R F w3*(H R F w0)⁻¹)*fF:=by
    have w4:H R F w0*((H R F w0)⁻¹*q2 q1)=q2 q1:=by
     rw [←bB,u3,bE]
    rw [w1,u9];linear_combination -w4
  change q2 q5=q2 (w0^2*q1)
  simp only [q5,bs,bt,br,bv,hp0,hp2,hp3,hpC,hq]
  simp only [fF,gF,bs,br]
  have w5:∀(x0 x2 x3 i0 c0 c1 c2 c3 d0 d1 d2 d3:F),x0*i0=1 →
     d0*i0+d1+d2*(x2*i0)+d3*(x3*i0) -
       (x2*i0+i0*(x3*i0))*(c0*i0+c1+c2*(x2*i0)+c3*(x3*i0)) =
     i0^2*(x0*(d0+d1*x0+d2*x2+d3*x3) -
       (x2+x3*i0)*(c0+c1*x0+c2*x2+c3*x3)):=
    fun x0 x2 x3 i0 c0 c1 c2 c3 d0 d1 d2 d3 h=>by
     linear_combination
       (-(d0*i0+d2*x2*i0+d3*x3*i0+d1*(1+x0*i0)) + c1*x2*i0+c1*x3*i0^2)*h
  exact w5 _ _ _ _ _ _ _ _ _ _ _ _ u3
 have u4:∀(z0 z2 z3:ℂ),aeval ![z0,z2,z3] q5 =
    z0^2*aeval ![z0,z2,z3] q1:=fun z0 z2 z3=>by
  rw [q3,br,bv];simp [w0]
 have u0:b1=0:=by simpa [q5,w0,w2,w3] using u4 0 0 0
 have u5:b3=0:=by simpa [q5,w0,w2,w3,u0] using u4 0 0 1
 have z4:b2-a1-a2=0:=by
  have :=u4 0 1 0;simp [q5,w0,w2,w3,u0,u5] at this;linear_combination this
 have h20:2*b2-2*a1-4*a2=0:=by
  have :=u4 0 2 0;simp [q5,w0,w2,w3,u0,u5] at this;linear_combination this
 have u6:a2=0:=by linear_combination (z4*2-h20)/2
 have w6:b2=a1:=by linear_combination z4+u6
 have z5:a3=0:=by
  have :=u4 0 1 1;simp [q5,w0,w2,w3,u0,u5,u6,w6] at this;exact this
 have w7:q5=w0*(aM b0-aM a0*w2 -
    aM a1*w3-aM a0*w0*w3):=by
  simp only [q5,u0,u5,u6,w6,z5,bx];ring
 have w8:aM b0-aM a0*w2 -
    aM a1*w3-aM a0*w0*w3=w0*q1:=
  bk (X_ne_zero (0:Fin 3))
    (by rw [←w7,q3,sq,bB])
 have q9:∀(z2 z3:ℂ),aeval ![0,z2,z3]
    (aM b0-aM a0*w2 -
     aM a1*w3-aM a0*w0*w3)=0:=fun z2 z3=>by
  rw [w8,br];simp [w0]
 have w9:b0=0:=by simpa [w0,w2,w3] using q9 0 0
 have z6:a0=0:=by
  have :=q9 1 0;simp [w0,w2,w3,w9] at this;exact this
 have ha1:a1=0:=by
  have :=q9 0 1;simp [w0,w2,w3,w9,z6] at this;exact this
 simp [z6,ha1,u6,z5,w9,u0,w6,u5]
lemma gR {R:Type*} [aU R] {F:Type*} [aU F] [aV R F]
   {ι : Type*} [aI ι] (y:R) (g : ι->R) (q4:span (range g) = ⊤)
   (z:F) (q8:∀ a : ι,∃(k:ℕ) (r:R),z*H R F ((y*g a)^k)=H R F r) :
   ∃(N:ℕ) (r:R),z*H R F (y^N)=H R F r:=by
 choose k r hkr using q8
 have h1:(1:R)∈span (range g):=q4.symm▸mem_top
 obtain⟨c,hc⟩:=(Finsupp.mem_span_range_iff_exists_finsupp).mp h1
 let S:aJ ι:=univ
 have q5 : ∑ a∈S,c a*g a=1:=by
   have q9:c.support⊆S:=fun _ _=>mem_univ _
   rw [←hc,Finsupp.sum,Finset.sum_subset q9 (fun a _ ha=>by
     rw [Finsupp.notMem_support_iff.mp ha,zero_smul])]
   exact aC rfl fun _ _=>rfl
 let M:ℕ:=S.sum k+1
 have q2:(∑ a∈S,c a*g a)^M=1:=by rw [q5,bM]
 classical
 rw [Finset.sum_pow_eq_sum_piAntidiag S (fun a=>c a*g a) M] at q2
 have q6:∀ f∈S.piAntidiag M,
     ∃ a∈S,k a≤ f a:=fun f hf=>by
   by_contra u0
   have hlt:∀ a∈S,f a≤k a:=fun a ha=>by
     have :¬ k a≤ f a:=fun u2=>u0 ⟨a,ha,u2⟩
     omega
   have u2:S.sum f≤S.sum k:=Finset.sum_le_sum hlt
   have heq:S.sum f=M:=(Finset.mem_piAntidiag.mp hf).1
   omega
 have q0:∀ f∈S.piAntidiag M,
     ∃ rf:R,z*H R F (y^M*((Nat.multinomial S f:R) * ∏ a∈S,(c a*g a)^f a))=H R F rf:=by
   intro f hf
   obtain⟨a0,q3,q1⟩:=q6 f hf
   have u1:k a0≤M:=bT q1 (by
     rw [← (Finset.mem_piAntidiag.mp hf).1]
     exact Finset.single_le_sum (fun _ _=>zero_le _) q3)
   have q7:g a0^k a0 ∣ (Nat.multinomial S f:R) * ∏ a∈S,(c a*g a)^f a:=
     dvd_trans (dvd_trans (pow_dvd_pow (g a0) q1) (by rw [bL];exact dvd_mul_left _ _))
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun a=>(c a*g a)^f a) q3) _)
   obtain⟨q,hq⟩:=q7
   refine⟨r a0*y^(M-k a0)*q,?_⟩
   have hyM:y^M=y^k a0*y^(M-k a0):=by rw [←bJ,ay u1]
   calc
    z*H R F (y^M*((Nat.multinomial S f:R) * ∏ a∈S,(c a*g a)^f a))
      = (z*H R F ((y*g a0)^k a0)) *
        H R F (y^(M-k a0)*q):=by
       rw [hyM,hq,bL];simp only [br];ring
     _ = H R F (r a0*y^(M-k a0)*q):=by
       rw [hkr a0];simp only [br];ring
 choose rf hrf using q0
 refine⟨M,∑ f∈(S.piAntidiag M).attach,rf f.1 f.2,?_⟩
 calc
  z*H R F (y^M)
     = z*H R F (y^M * ∑ f∈S.piAntidiag M,(Nat.multinomial S f:R) * ∏ a∈S,(c a*g a)^f a):=by
      rw [q2,bD]
   _ = ∑ f∈(S.piAntidiag M).attach,
       z*H R F (y^M*((Nat.multinomial S f.1:R) * ∏ a∈S,(c a*g a)^f.1 a)):=by
      rw [aD,bz,aD,←Finset.sum_attach]
   _ = H R F (∑ f∈(S.piAntidiag M).attach,rf f.1 f.2):=by
      rw [bz];exact aC rfl fun f _=>hrf f.1 f.2
lemma gS {R:Type*} [aU R] {F:Type*} [aU F] [aV R F]
  {ι : Type*} [aI ι] (g : ι->R) (q0:span (range g) = ⊤)
  (z:F) (q1:∀ a : ι,∃(k:ℕ) (r:R),z*H R F (g a^k)=H R F r) :
  ∃ r:R,H R F r=z:=by
 obtain⟨N,r,hr⟩:=gR 1 g q0 z fun a=>by simpa only [bE] using q1 a
 exact⟨r,by simpa only [bM,bw,bD] using hr.symm⟩
def gT:aW (Fin 2) (Fin 2) cc:=!![1,0;(v2+4)*cq,1] * !![1,cq;0,1]
def gU:aW (Fin 2) (Fin 2) cc:=!![1,-cq;0,1] * !![1,0;-((v2+4)*cq),1]
def gV:aW (Fin 2) (Fin 2) cc:=!![1,-cq;0,1] * !![1,0;(1-v2)*cq,1]
def gW:aW (Fin 2) (Fin 2) cc:=!![1,0;-((1-v2)*cq),1] * !![1,cq;0,1]
lemma gX:gT*gU=1:=by
 ext a b;fin_cases a <;> fin_cases b <;>
  simp [gT,gU];try ring
lemma gY:gU*gT=1:=by
 ext a b;fin_cases a <;> fin_cases b <;>
  simp [gT,gU];try ring
lemma gZ:gV*gW=1:=by
 ext a b;fin_cases a <;> fin_cases b <;>
  simp [gV,gW];try ring
lemma g5:gW*gV=1:=by
 ext a b;fin_cases a <;> fin_cases b <;>
  simp [gV,gW];try ring
def g6:aW (Fin 2) (Fin 2) cd:=!![-ce v0,0;-ce v1-ce v2*(ce v0)⁻¹,(ce v0)⁻¹]
def g7:aW (Fin 2) (Fin 2) cd:=!![-(ce v0)⁻¹,0;-ce v1-ce v2*(ce v0)⁻¹,ce v0]
def g8:aW (Fin 2) (Fin 2) cd:=!![-ce v0+ce v2*(ce v1)⁻¹,-(ce v1)⁻¹;-ce v1,0]
def g9:aW (Fin 2) (Fin 2) cd:=!![0,-(ce v1)⁻¹;-ce v1,ce v0-ce v2*(ce v1)⁻¹]
def hh:aW (Fin 2) (Fin 2) cd:=
 !![ce v0^2*(ce v2)⁻¹,1-ce v0*ce v1*(ce v2)⁻¹;
  1+ce v0*ce v1*(ce v2)⁻¹,-(ce v1^2*(ce v2)⁻¹)]
def ho:aW (Fin 2) (Fin 2) cd:=
 !![ce v1^2*(ce v2)⁻¹,1-ce v0*ce v1*(ce v2)⁻¹;
  1+ce v0*ce v1*(ce v2)⁻¹,-(ce v0^2*(ce v2)⁻¹)]
lemma hC:g7*g6=1:=by
 have h0:ce v0≠0:=cf cg
 ext a b;fin_cases a <;> fin_cases b <;>
  (simp [g6,g7,ak];try (field_simp;try ring))
lemma hE:g6*g7=1:=by
 have h0:ce v0≠0:=cf cg
 ext a b;fin_cases a <;> fin_cases b <;>
  (simp [g6,g7,ak];try (field_simp;try ring))
lemma hG:g9*g8=1:=by
 have h1:ce v1≠0:=cf ch
 ext a b;fin_cases a <;> fin_cases b <;>
  (simp [g8,g9,ak];try (field_simp;try ring))
lemma hH:g8*g9=1:=by
 have h1:ce v1≠0:=cf ch
 ext a b;fin_cases a <;> fin_cases b <;>
  (simp [g8,g9,ak];try (field_simp;try ring))
lemma hI:hh*ho=1:=by
 have h2:ce v2≠0:=cf ci
 ext a b;fin_cases a <;> fin_cases b <;>
  simp [hh,ho] <;> field_simp <;> ring
lemma hJ:ho*hh=1:=by
 have h2:ce v2≠0:=cf ci
 ext a b;fin_cases a <;> fin_cases b <;>
  simp [hh,ho] <;> field_simp <;> ring
def hO:Fin 4->aW (Fin 2) (Fin 2) cd
 | 0=>gT.map ce
 | 1=>g7
 | 2=>g9
 | 3=>gW.map (d7 3)*ho
def hT:Fin 4->aW (Fin 2) (Fin 2) cd
 | 0=>gU.map ce
 | 1=>g6
 | 2=>g8
 | 3=>hh*gV.map (d7 3)
lemma hY (j:Fin 4):hT j*hO j=1:=by
 fin_cases j
 · change gU.map ce*gT.map ce=1
   rw [←Matrix.map_mul,gY]
   ext a b;fin_cases a <;> fin_cases b <;> simp
 · exact hE
 · exact hH
 · change (hh*gV.map (d7 3))*(gW.map (d7 3)*ho)=1
   have hg3:gV.map (d7 3)*gW.map (d7 3)=1:=by
    rw [←Matrix.map_mul,gZ]
    ext a b;fin_cases a <;> fin_cases b <;> simp
   rw [Matrix.mul_assoc,←Matrix.mul_assoc (gV.map (d7 3)),hg3,Matrix.one_mul,hI]
lemma hZ (j:Fin 4):hO j*hT j=1:=by
 fin_cases j
 · change gT.map ce*gU.map ce=1
   rw [←Matrix.map_mul,gX]
   ext a b;fin_cases a <;> fin_cases b <;> simp
 · exact hC
 · exact hG
 · change (gW.map (d7 3)*ho)*(hh*gV.map (d7 3))=1
   rw [Matrix.mul_assoc,←Matrix.mul_assoc ho,hJ,Matrix.one_mul, ←Matrix.map_mul,g5]
   ext a b;fin_cases a <;> fin_cases b <;> simp
def h5 (i j:Fin 4):aW (Fin 2) (Fin 2) cd:=hO i*hT j
lemma h6 (i:Fin 4):h5 i i=1:=hZ i
lemma h7 (i j k:Fin 4):h5 i k=h5 i j*h5 j k:=by
 dsimp only [h5]
 rw [Matrix.mul_assoc,←Matrix.mul_assoc (hT j),hY j,Matrix.one_mul]
def h8:aW (Fin 2) (Fin 2) df:=
 let y1:=H cc df v0
 let y2:=H cc df v1
 let q0:=invSelf (S:=df) v2
 !![y1^2*q0,1-y1*y2*q0;1+y1*y2*q0,-(y2^2*q0)]
def h9:aW (Fin 2) (Fin 2) df:=
 let y1:=H cc df v0
 let y2:=H cc df v1
 let q0:=invSelf (S:=df) v2
 !![y2^2*q0,1-y1*y2*q0;1+y1*y2*q0,-(y1^2*q0)]
def ia:aW (Fin 2) (Fin 2) df:=
 gT.map (H cc df)*h8 * gV.map (dG.toRingHom.comp (H cc df))
def ib:aW (Fin 2) (Fin 2) df:=
 gW.map (dG.toRingHom.comp (H cc df))*h9 * gU.map (H cc df)
lemma ic (a b:Fin 2) :
  dh (ia a b)=(!![1,0;2,-1]:aW (Fin 2) (Fin 2) dg) a b:=by
 let t:dg:=H (aO ℂ) dg Polynomial.X
 let ti:dg:=invSelf (S:=dg) (Polynomial.X:aO ℂ)
 have ht:t*ti=1:=mul_invSelf (S:=dg) (Polynomial.X:aO ℂ)
 have h1i:dh (invSelf (S:=df) v2)=ti:=by
  have hm:t*dh (invSelf (S:=df) v2)=1:=by
   have :=congrArg dh (mul_invSelf (S:=df) v2)
   rwa [br,bw,dj,show cj v2=Polynomial.X from cp _ _ _] at this
  linear_combination ti*hm-dh (invSelf (S:=df) v2)*ht
 have h2i:di (invSelf (S:=df) v2)=ti^2:=by
  have hm:t^2*di (invSelf (S:=df) v2)=1:=by
   have :=congrArg di (mul_invSelf (S:=df) v2)
   rwa [br,bw,dk,show ck v2=Polynomial.X^2 from cp _ _ _,bv] at this
  have ht2:t^2*ti^2=1:=by rw [←bL,ht,bM]
  linear_combination ti^2*hm-di (invSelf (S:=df) v2)*ht2
 have q1:(gT.map (H cc df)).map dh =
   !![1,1;t+4,t+5]:=by
  ext r c;fin_cases r <;> fin_cases c <;>
   (simp [gT,dj,cr,map_ofNat,show cj v2=Polynomial.X from cp _ _ _,t];try ring)
 have q2:(gV.map (dG.toRingHom.comp (H cc df))).map dh =
   !![ti,-1;1-ti,1]:=by
  ext r c;fin_cases r <;> fin_cases c <;>
   (simp [gV,Function.comp_apply,dJ,dj,cr,show cj v2=Polynomial.X from cp _ _ _,dI,cY,ti];try ring)
 have q6:h8.map dh =
   !![(1+t)^2*ti,1+(1+t)^2*ti;1-(1+t)^2*ti,-((1+t)^2*ti)]:=by
  have q3:dh (H cc df v0)=1+t:=by
   rw [dj,show cj v0=1+Polynomial.X from cn _ _ _,bs,bw]
  have q4:dh (H cc df v1) = -(1+t):=by
   rw [dj,show cj v1 = -(1+Polynomial.X) from co _ _ _,bu,bs,bw]
  have q7:∀{R S:Type} [aU R] [aU S] (φ : R→+*S) (t0 ti0:S)
     (x0 x1 xi:R),φ x0=1+t0->φ x1 = -(1+t0)->φ xi=ti0 →
     (!![x0^2*xi,1-x0*x1*xi;1+x0*x1*xi,-(x1^2*xi)]).map φ =!![(1+t0)^2*ti0,1+(1+t0)^2*ti0;1-(1+t0)^2*ti0,-((1+t0)^2*ti0)]:=
   fun φ t0 ti0 x0 x1 xi hx0 hx1 hxi=>by
     ext r c;fin_cases r <;> fin_cases c <;>
      (simp only [al,ao,ah,ai,
       aj,zero_eta,mk_one,isValue,
       bt,bs,bu,br,bv,bw,hx0,hx1,hxi];try ring)
  exact q7 dh.toRingHom t ti _ _ _ q3 q4 h1i
 have q0:∀(A B:aW (Fin 2) (Fin 2) df),
   (A*B).map dh.toRingHom=A.map dh.toRingHom*B.map dh.toRingHom:=
  fun A B=>Matrix.ext fun r c=>by simp [ak]
 have he1:ia.map dh=!![1,0;2,-1]:=by
  change ia.map ⇑dh.toRingHom = _
  rw [show ia=gT.map (H cc df)*h8 *
   gV.map (dG.toRingHom.comp (H cc df)) from rfl,
   q0,q0,
   show (gT.map _).map ⇑dh.toRingHom = _ from q1,
   show h8.map ⇑dh.toRingHom = _ from q6,
   show (gV.map _).map ⇑dh.toRingHom = _ from q2]
  have q5:∀{S:Type} [aU S] (t0 ti0:S),t0*ti0=1 →
     (!![1,1;t0+4,t0+5]:aW (Fin 2) (Fin 2) S) *
      !![(1+t0)^2*ti0,1+(1+t0)^2*ti0;1-(1+t0)^2*ti0,-((1+t0)^2*ti0)] *
      !![ti0,-1;1-ti0,1]=!![1,0;2,-1]:=fun t0 ti0 ht0=>by
   ext r c;fin_cases r <;> fin_cases c <;>
     simp only [ak,ag,isValue,ao,ah,ai,aj,zero_eta,mk_one]
   · ring
   · ring
   · linear_combination -(t0+2)*ht0
   · ring
  exact q5 t ti ht
 exact congrFun (congrFun he1 a) b
lemma ie (a b:Fin 2):di (ia a b)=(!![1,0;2,-1]:aW (Fin 2) (Fin 2) dg) a b:=by
 let t:dg:=H (aO ℂ) dg Polynomial.X
 let ti:dg:=invSelf (S:=dg) (Polynomial.X:aO ℂ)
 have ht:t*ti=1:=mul_invSelf (S:=dg) (Polynomial.X:aO ℂ)
 have q4:di (invSelf (S:=df) v2)=ti^2:=by
  have hm:t^2*di (invSelf (S:=df) v2)=1:=by
    have :=congrArg di (mul_invSelf (S:=df) v2)
    rwa [br,bw,dk,show ck v2=Polynomial.X^2 from cp _ _ _,bv] at this
  have ht2:t^2*ti^2=1:=by rw [←bL,ht,bM]
  linear_combination ti^2*hm-di (invSelf (S:=df) v2)*ht2
 have q2:(gT.map (H cc df)).map di=1:=by
  ext r c;fin_cases r <;> fin_cases c <;> simp [gT,dk,cs]
 have q3:(gV.map (dG.toRingHom.comp (H cc df))).map di=1:=by
  let φ : cc→+*dg:=di.toRingHom.comp (dG.toRingHom.comp (H cc df))
  have hφh : φ cq=0:=by
    change di (dG (H cc df cq))=0
    rw [dK,dk,cs,bx,bx]
  exact (Matrix.ext fun _ _=>rfl : _ = gV.map φ).trans
    (by ext r c;fin_cases r <;> fin_cases c <;> simp [gV,hφh])
 have q5:h8.map di=!![1,0;2,-1]:=by
  have q1:di (H cc df v0)*di (H cc df v1) *
     di (invSelf (S:=df) v2)=1:=by
    rw [dk,dk,q4,show ck v0=Polynomial.X from cn _ _ _,
     show ck v1=Polynomial.X from co _ _ _]
    change t*t*ti^2=1;rw [←sq,←bL,ht,bM]
  have h00:di (h8 0 0)=1:=by
    dsimp only [h8,of_apply,cons_val_zero,isValue]
    rw [sq,br,br,dk,show ck v0=Polynomial.X from cn _ _ _,q4]
    change t*t*ti^2=1;rw [←sq,←bL,ht,bM]
  have h01:di (h8 0 1)=0:=by
    dsimp only [h8,of_apply,cons_val_zero,cons_val_one,isValue]
    rw [bt,bw,br,br,q1,bN]
  have h10:di (h8 1 0)=2:=by
    dsimp only [h8,of_apply,cons_val_zero,cons_val_one,isValue]
    rw [bs,bw,br,br,q1];norm_num
  have h11:di (h8 1 1) = -1:=by
    dsimp only [h8,of_apply,cons_val_one,cons_val_zero,isValue]
    rw [sq,bu,br,br,dk,show ck v1=Polynomial.X from co _ _ _,q4]
    change -(t*t*ti^2) = -1;rw [←sq,←bL,ht,bM]
  ext r c;fin_cases r <;> fin_cases c
  · exact h00
  · exact h01
  · exact h10
  · exact h11
 have q0:∀(A B:aW (Fin 2) (Fin 2) df),
    (A*B).map di.toRingHom=A.map di.toRingHom*B.map di.toRingHom:=
  fun A B=>Matrix.ext fun r c=>by simp [ak]
 have he2:ia.map di=!![1,0;2,-1]:=by
  change ia.map ⇑di.toRingHom = _
  rw [show ia=gT.map (H cc df)*h8 *
    gV.map (dG.toRingHom.comp (H cc df)) from rfl,
    q0,q0,
    show (gT.map _).map ⇑di.toRingHom = _ from q2,
    show h8.map ⇑di.toRingHom = _ from q5,
    show (gV.map _).map ⇑di.toRingHom = _ from q3,
    Matrix.one_mul,Matrix.mul_one]
 exact congrFun (congrFun he2 a) b
lemma ig (a b:Fin 2) :
  dh (ia a b)=di (ia a b):=
 (ic a b).trans (ie a b).symm
lemma ii (a b:Fin 2) :
  dh (ib a b)=di (ib a b):=by
 have q1:ia*ib=1:=by
  have hm:h8*h9=1:=by
    have hv:H cc df v2*invSelf (S:=df) v2=1:=mul_invSelf (S:=df) v2
    ext r c;fin_cases r <;> fin_cases c <;>
     (simp [h8,h9];try ring)
  have q4:gT.map (H cc df)*gU.map (H cc df)=1:=by
    rw [←Matrix.map_mul,gX];ext r c;fin_cases r <;> fin_cases c <;> simp
  have q5:gV.map (dG.toRingHom.comp (H cc df)) *
     gW.map (dG.toRingHom.comp (H cc df))=1:=by
    rw [←Matrix.map_mul,gZ];ext r c;fin_cases r <;> fin_cases c <;> simp
  change gT.map _ * h8*gV.map _ * (gW.map _ * h9*gU.map _)=1
  have q0:∀(A B C D E F:aW (Fin 2) (Fin 2) df),
     A*B*C*(D*E*F)=A*(B*((C*D)*E))*F:=fun _ _ _ _ _ _=>by
    simp only [Matrix.mul_assoc]
  rw [q0,q5,Matrix.one_mul,hm,Matrix.mul_one,q4]
 have q2:ia.map dh=ia.map di:=Matrix.ext fun r c=>ig r c
 have h1:ia.map dh*ib.map dh=1:=by
  rw [←Matrix.map_mul,q1];ext r c;fin_cases r <;> fin_cases c <;> simp
 have h2:ia.map dh*ib.map di=1:=by
  rw [q2,←Matrix.map_mul,q1];ext r c;fin_cases r <;> fin_cases c <;> simp
 have q3:ib.map dh*ia.map dh=1:=by
  have :ib*ia=1:=by
    have hm:h9*h8=1:=by
     ext r c;fin_cases r <;> fin_cases c <;>
      (simp [h8,h9];try ring)
    have q4:gU.map (H cc df)*gT.map (H cc df)=1:=by
     rw [←Matrix.map_mul,gY];ext r c;fin_cases r <;> fin_cases c <;> simp
    have q5:gW.map (dG.toRingHom.comp (H cc df)) *
      gV.map (dG.toRingHom.comp (H cc df))=1:=by
     rw [←Matrix.map_mul,g5];ext r c;fin_cases r <;> fin_cases c <;> simp
    change gW.map _ * h9*gU.map _ * (gT.map _ * h8*gV.map _)=1
    have q0:∀(A B C D E F:aW (Fin 2) (Fin 2) df),
      A*B*C*(D*E*F)=A*(B*((C*D)*E))*F:=fun _ _ _ _ _ _=>by
     simp only [Matrix.mul_assoc]
    rw [q0,q4,Matrix.one_mul,hm,Matrix.mul_one,q5]
  rw [←Matrix.map_mul,this];ext r c;fin_cases r <;> fin_cases c <;> simp
 have heq:ib.map dh=ib.map di:=
  calc
   ib.map dh
     = ib.map dh*(ia.map dh*ib.map di):=by rw [h2,Matrix.mul_one]
    _ = (ib.map dh*ia.map dh)*ib.map di:=by rw [Matrix.mul_assoc]
    _ = ib.map di:=by rw [q3,Matrix.one_mul]
 exact congrFun (congrFun heq a) b
def ij:aW (Fin 2) (Fin 2) dm:=
 fun a b=>⟨ia a b,ig a b⟩
def ik:aW (Fin 2) (Fin 2) dm:=
 fun a b=>dL ⟨ib a b,ii a b⟩
def il:∀(i j:Fin 4),aW (Fin 2) (Fin 2) (eA i j)
 | 0,0=>1
 | 1,1=>1
 | 2,2=>1
 | 3,3=>1
 | 0,3=>ij
 | 3,0=>ik
 | 0,1=>
  let hv:IsUnit (H cc (Away c5) v0):=
   bh (bh
    (by have h:IsUnit (H cc (Away c5) (v0*(1+v2-v0)*(v0^2-v2))):=O (S:=Away c5) c5;rwa [br,br] at h))
  let u:=hv.unit⁻¹.val
  let q0:=H cc (Away c5)
  (gT.map q0 * !![-q0 v0,0;-q0 v1-q0 v2*u,u]).map
   (cZ c5 c7 c8).symm
 | 1,0=>
  let hv:IsUnit (H cc (Away c5) v0):=
   bh (bh
    (by have h:IsUnit (H cc (Away c5) (v0*(1+v2-v0)*(v0^2-v2))):=O (S:=Away c5) c5;rwa [br,br] at h))
  let u:=hv.unit⁻¹.val
  let q0:=H cc (Away c5)
  (!![-u,0;-q0 v1-q0 v2*u,q0 v0]*gU.map q0).map
   ((eK 1 0).comp (cZ c5 c7 c8).symm.toAlgHom)
 | 0,2=>
  let hv:IsUnit (H cc (Away c6) v1):=
   bh (bh
    (by have h:IsUnit (H cc (Away c6) (v1*(1+v2+v1)*(v1^2-v2))):=O (S:=Away c6) c6;rwa [br,br] at h))
  let u:=hv.unit⁻¹.val
  let q0:=H cc (Away c6)
  (gT.map q0 * !![-q0 v0+q0 v2*u,-u;-q0 v1,0]).map
   (cZ c6 c9 da).symm
 | 2,0=>
  let hv:IsUnit (H cc (Away c6) v1):=
   bh (bh
    (by have h:IsUnit (H cc (Away c6) (v1*(1+v2+v1)*(v1^2-v2))):=O (S:=Away c6) c6;rwa [br,br] at h))
  let u:=hv.unit⁻¹.val
  let q0:=H cc (Away c6)
  (!![0,-u;-q0 v1,q0 v0-q0 v2*u]*gU.map q0).map
   ((eK 2 0).comp (cZ c6 c9 da).symm.toAlgHom)
 | 1,2=>
  let q0:cc→ₐ[ℂ] Away (H cc A1 dW):=(aF ℂ A1 (Away (H cc A1 dW))).comp (aF ℂ cc A1)
  let hv:IsUnit (q0 v1):=bh (bh
   (by
     have h:IsUnit (q0 (v1*(v0+v2+v1)*(v1^2-v0*v2))):=O (H cc A1 dW)
     rwa [br,br] at h))
  let u:=hv.unit⁻¹.val
  (!![1-q0 v0*q0 v2*u,q0 v0^2*u;-(q0 v2^2*u),1+q0 v0*q0 v2*u] :
   aW (Fin 2) (Fin 2) (Away (H cc A1 dW)))
 | 2,1=>
  let q0:cc→ₐ[ℂ] Away (H cc A1 dW):=(aF ℂ A1 (Away (H cc A1 dW))).comp (aF ℂ cc A1)
  let hv:IsUnit (q0 v1):=bh (bh
   (by
     have h:IsUnit (q0 (v1*(v0+v2+v1)*(v1^2-v0*v2))):=O (H cc A1 dW)
     rwa [br,br] at h))
  let u:=hv.unit⁻¹.val
  (!![1+q0 v0*q0 v2*u,-(q0 v0^2*u);
    q0 v2^2*u,1-q0 v0*q0 v2*u]).map (eK 2 1)
 | 1,3=>
  let q0:cc→ₐ[ℂ] Away (H cc A1 v2):=(aF ℂ A1 (Away (H cc A1 v2))).comp (aF ℂ cc A1)
  let hv:IsUnit (q0 v2):=
   (O (H cc A1 v2) :
    IsUnit (H A1 (Away (H cc A1 v2)) (H cc A1 v2)))
  let u:=hv.unit⁻¹.val
  let φ3:cc→ₐ[ℂ] Away (H cc A1 v2):=aeval ![u,q0 v1*u,q0 v0*u]
  !![-u,-q0 v0+q0 v1*u;0,-q0 v2]*gV.map φ3
 | 3,1=>
  let q0:cc→ₐ[ℂ] Away (H cc A1 v2):=(aF ℂ A1 (Away (H cc A1 v2))).comp (aF ℂ cc A1)
  let hv:IsUnit (q0 v2):=
   (O (H cc A1 v2) :
    IsUnit (H A1 (Away (H cc A1 v2)) (H cc A1 v2)))
  let u:=hv.unit⁻¹.val
  let φ3:cc→ₐ[ℂ] Away (H cc A1 v2):=aeval ![u,q0 v1*u,q0 v0*u]
  (gW.map φ3 * !![-q0 v2,q0 v0-q0 v1*u;0,-u]).map (eK 3 1)
 | 2,3=>
  let q0:cc→ₐ[ℂ] Away (H cc A2 v2):=(aF ℂ A2 (Away (H cc A2 v2))).comp (aF ℂ cc A2)
  let hv:IsUnit (q0 v2):=
   (O (H cc A2 v2) :
    IsUnit (H A2 (Away (H cc A2 v2)) (H cc A2 v2)))
  let u:=hv.unit⁻¹.val
  let φ3:cc→ₐ[ℂ] Away (H cc A2 v2):=aeval ![q0 v1*u,u,q0 v0*u]
  !![-q0 v0-q0 v1*u,u;-q0 v2,0]*gV.map φ3
 | 3,2=>
  let q0:cc→ₐ[ℂ] Away (H cc A2 v2):=(aF ℂ A2 (Away (H cc A2 v2))).comp (aF ℂ cc A2)
  let hv:IsUnit (q0 v2):=
   (O (H cc A2 v2) :
    IsUnit (H A2 (Away (H cc A2 v2)) (H cc A2 v2)))
  let u:=hv.unit⁻¹.val
  let φ3:cc→ₐ[ℂ] Away (H cc A2 v2):=aeval ![q0 v1*u,u,q0 v0*u]
  (gW.map φ3 * !![0,-u;q0 v2,-q0 v0-q0 v1*u]).map (eK 3 2)
lemma im {R S T:Type} (M:aW (Fin 2) (Fin 2) R) (f:R->S) (g:S->T) :
 (M.map f).map g=M.map (g ∘ f):=Matrix.ext fun _ _=>rfl
lemma io {R S:Type} [Semiring R] [Semiring S] (f:R→+*S) (A B:aW (Fin 2) (Fin 2) R) :
  (A*B).map f=A.map f*B.map f:=Matrix.ext fun r c=>by
 simp only [al,ak,ag,bs,br]
lemma ip {R:Type} [aU R] (φ : R→+*cd) {x:R} (hx:IsUnit x)
  {y:cd} (hy : φ x=y) : φ hx.unit⁻¹.val=y⁻¹:=by
 have q0:y≠0:=fun h=>by
  have :=congrArg φ hx.mul_val_inv
  rw [br,bw,hy,h,bG] at this;exact zero_ne_one this
 apply bk q0
 rw [bl q0,←hy,←br,hx.mul_val_inv,bw]
lemma iq (p:cc) :
   e6 0 1 ((cZ c5 c7 c8).symm
    (H cc (Away c5) p))=ce p:=by
 let ψ : Away c5→ₐ[ℂ] cd:=(e6 0 1).comp (cZ c5 c7 c8).symm.toAlgHom
 have hψA:∀ a:A0,ψ (H cc _ a.1)=ce a.1:=fun a=>by
   change e6 0 1 ((cZ c5 c7 c8).symm _) = _
   rw [←c4 c5 c7 c8 a,AlgEquiv.symm_apply_apply]
   exact aZ (e7 0 1) a
 apply bk (cf dd)
 have q0:c5*p∈cl:=by simp only [cm,br,c7,c8,bG]
 calc
  ce c5 * ψ (H cc _ p)
    = ψ (H cc _ c5) * ψ (H cc _ p):=congrArg (· * _) (hψA db).symm
  _ = ψ (H cc _ (⟨c5*p,q0⟩: A0).1):=by rw [←br,←br]
  _ = ce c5*ce p:=by rw [hψA ⟨c5*p,q0⟩,br]
lemma ir (p:cc) :
   e6 0 2 ((cZ c6 c9 da).symm
    (H cc (Away c6) p))=ce p:=by
 let ψ : Away c6→ₐ[ℂ] cd:=(e6 0 2).comp (cZ c6 c9 da).symm.toAlgHom
 have hψA:∀ a:A0,ψ (H cc _ a.1)=ce a.1:=fun a=>by
   change e6 0 2 ((cZ c6 c9 da).symm _) = _
   rw [←c4 c6 c9 da a,AlgEquiv.symm_apply_apply]
   exact aZ (e7 0 2) a
 apply bk (cf de)
 have q0:c6*p∈cl:=by simp only [cm,br,c9,da,bG]
 calc
  ce c6 * ψ (H cc _ p)
    = ψ (H cc _ c6) * ψ (H cc _ p):=congrArg (· * _) (hψA dc).symm
  _ = ψ (H cc _ (⟨c6*p,q0⟩: A0).1):=by rw [←br,←br]
  _ = ce c6*ce p:=by rw [hψA ⟨c6*p,q0⟩,br]
lemma it (a b:Fin 4) (N:aW (Fin 2) (Fin 2) (eA b a)) {X:aW (Fin 2) (Fin 2) cd} (h:N.map (e6 b a)=X) :
  (N.map (eK a b)).map (e6 a b)=X:=(Matrix.ext fun r c=>
 aZ (fg a b) (N r c)).trans h
lemma iu (p:cc) :
  e6 1 2 (H A1 (Away (H cc A1 dW)) (H cc A1 p))=d7 1 p:=
 (aZ (e7 1 2) _).trans (cY dN (d7 1) _ p)
lemma iv (p:cc) :
  e6 1 3 (H A1 (Away (H cc A1 v2)) (H cc A1 p))=d7 1 p:=
 (aZ (e7 1 3) _).trans (cY dN (d7 1) _ p)
lemma iw (p:cc) :
  e6 2 3 (H A2 (Away (H cc A2 v2)) (H cc A2 p))=d7 2 p:=
 (aZ (e7 2 3) _).trans (cY dO (d7 2) _ p)
def φ03:df→ₐ[ℂ] cd:=cX v2 ce (mk0 _ (cf ci))
lemma ix (p:cc) : φ03 (H cc df p)=ce p:=cY v2 ce (mk0 _ (cf ci)) p
lemma h03_inv:φ03 (invSelf (S:=df) v2)=(ce v2)⁻¹:=by
 apply bk (cf ci)
 rw [bl (cf ci),←ix v2,←br,mul_invSelf (S:=df) v2,bw]
lemma iy (p:cc):φ03 (dG (H cc df p))=d7 3 p:=by
 refine ac (f:=(φ03.comp dG).comp (aF ℂ cc df)) (g:=d7 3) (aB fun k=>?_) p
 fin_cases k
 · simp [dG,cY,d7,ix,h03_inv]
 · simp [dG,cY,d7,ix,h03_inv]
 · simp [dG,cY,d7,h03_inv]
lemma iz (j:Fin 4):(il 0 j).map (e6 0 j)=h5 0 j:=by
 have h0:ce v0≠0:=cf cg
 have h1:ce v1≠0:=cf ch
 have h2:ce v2≠0:=cf ci
 fin_cases j
 · change (il 0 0).map (e6 0 0)=h5 0 0;rw [h6];ext r c;fin_cases r <;> fin_cases c <;> simp [il,one_apply]
 · dsimp only [il,h5,hO,hT]
   let ψ:=((e6 0 1).comp (cZ c5 c7 c8).symm.toAlgHom).toRingHom
   have hu:∀ hx:IsUnit (H cc (Away c5) v0),ψ hx.unit⁻¹.val=(ce v0)⁻¹:=fun hx=>ip ψ hx (iq v0)
   refine (im _ _ _).trans ((io ψ _ _).trans ?_)
   congr 1
   · ext r c;exact iq (gT r c)
   · have hψa:∀ p,ψ (H cc _ p)=ce p:=iq
     ext r c;fin_cases r <;> fin_cases c <;>
       simp only [g6,al,ao,ah,ai,aj,zero_eta,mk_one,isValue,bu,bt,br,bx,hψa,hu]
 · dsimp only [il,h5,hO,hT]
   let ψ:=((e6 0 2).comp (cZ c6 c9 da).symm.toAlgHom).toRingHom
   have hu:∀ hx:IsUnit (H cc (Away c6) v1),ψ hx.unit⁻¹.val=(ce v1)⁻¹:=fun hx=>ip ψ hx (ir v1)
   refine (im _ _ _).trans ((io ψ _ _).trans ?_)
   congr 1
   · ext r c;exact ir (gT r c)
   · have hψa:∀ p,ψ (H cc _ p)=ce p:=ir
     ext r c;fin_cases r <;> fin_cases c <;>
       simp only [g8,al,ao,ah,ai,aj,zero_eta,mk_one,isValue,bu,bs,br,bx,hψa,hu]
 · have q2:(il 0 3).map (e6 0 3)=ia.map φ03:=by
     have q0:(cX v2 (aF ℂ cc cd)
        (mk0 (ce v2) (cf ci))).toRingHom = φ03.toRingHom:=
       a9 (powers v2) (a7 fun p=>(cY v2 (aF ℂ cc cd) (mk0 (ce v2) (cf ci)) p).trans (ix p).symm)
     have q1:e6 0 3 = φ03.comp dl.val:=AlgHom.ext fun x=>a6 q0 x.1
     rw [q1];exact Matrix.ext fun _ _=>rfl
   refine q2.trans ?_
   change ia.map ⇑φ03.toRingHom =gT.map ce*(hh*gV.map (d7 3))
   dsimp only [ia]
   refine (io φ03.toRingHom _ _).trans ?_
   rw [io φ03.toRingHom,Matrix.mul_assoc]
   congr 1
   · ext r c;exact ix (gT r c)
   · congr 1
     · ext r c;fin_cases r <;> fin_cases c <;>
        simp [h8,hh,ix,h03_inv]
     · ext r c;exact iy (gV r c)
lemma iA (j:Fin 4):(il 1 j).map (e6 1 j)=h5 1 j:=by
 have h0:ce v0≠0:=cf cg
 have h1:ce v1≠0:=cf ch
 have h2:ce v2≠0:=cf ci
 fin_cases j
 · refine it 1 0 _ ?_
   dsimp only [h5,hO,hT]
   let ψ:=((e6 0 1).comp (cZ c5 c7 c8).symm.toAlgHom).toRingHom
   have hu:∀ hx:IsUnit (H cc (Away c5) v0),ψ hx.unit⁻¹.val=(ce v0)⁻¹:=fun hx=>ip ψ hx (iq v0)
   refine (im _ _ _).trans ((io ψ _ _).trans ?_)
   congr 1
   · have hψa:∀ p,ψ (H cc _ p)=ce p:=iq
     ext r c;fin_cases r <;> fin_cases c <;>
      simp only [g7,al,ao,ah,ai,aj,zero_eta,mk_one,isValue,bu,bt,br,bx,hψa,hu]
   · ext r c;exact iq (gU r c)
 · change (il 1 1).map (e6 1 1)=h5 1 1;rw [h6];ext r c;fin_cases r <;> fin_cases c <;> simp [il,one_apply]
 · dsimp only [il,h5,hO,hT]
   have q3:e6 1 2 (H A1 (Away (H cc A1 dW)) (H cc A1 v0))=(ce v0)⁻¹:=by
     simpa [d7,cn] using iu v0
   have q4:e6 1 2 (H A1 (Away (H cc A1 dW)) (H cc A1 v1)) =ce v1*(ce v0)⁻¹:=(iu v1).trans (by simp [d7,v1])
   have q5:e6 1 2 (H A1 (Away (H cc A1 dW)) (H cc A1 v2)) =ce v2*(ce v0)⁻¹:=(iu v2).trans (by simp [d7,v2])
   have hu:∀ hx:IsUnit (H A1 (Away (H cc A1 dW)) (H cc A1 v1)),e6 1 2 hx.unit⁻¹.val=(ce v1*(ce v0)⁻¹)⁻¹:=fun hx=>ip (e6 1 2).toRingHom hx q4
   have q0:e6 1 2 ((aF ℂ A1 (Away (H cc A1 dW))).comp (aF ℂ cc A1) v0)=(ce v0)⁻¹:=q3
   have q1:e6 1 2 ((aF ℂ A1 (Away (H cc A1 dW))).comp (aF ℂ cc A1) v2)=ce v2*(ce v0)⁻¹:=q5
   have q2:∀ hx:IsUnit ((aF ℂ A1 (Away (H cc A1 dW))).comp (aF ℂ cc A1) v1),
      e6 1 2 hx.unit⁻¹.val=ce v0*(ce v1)⁻¹:=fun hx=>
     (hu hx).trans (by field_simp)
   have q7:∀(M:aW (Fin 2) (Fin 2) (Away (H cc A1 dW))) r c,(M.map (e6 1 2)) r c=e6 1 2 (M r c):=fun _ _ _=>rfl
   have q6:∀{R:Type} [aU R] (φ : R→+*cd) (a0 a2 u:R),
      φ a0=(ce v0)⁻¹->φ a2=ce v2*(ce v0)⁻¹->φ u=ce v0*(ce v1)⁻¹ →
      (!![1-a0*a2*u,a0^2*u;-(a2^2*u),1+a0*a2*u]).map φ = g7*g8:=
     fun φ a0 a2 u ha0 ha2 hu'=>by
      ext r c;fin_cases r <;> fin_cases c <;>
        (simp only [g7,g8,al,ak,ag,
          ao,ah,ai,aj,
          zero_eta,mk_one,isValue,
          bt,bs,bu,br,bv,bw,ha0,ha2,hu'];
         field_simp;try ring)
   exact q6 (e6 1 2).toRingHom _ _ _ q0 q1 (q2 _)
 · have hM:∀{R:Type} [aU R] [aV ℂ R] (φ : R→ₐ[ℂ] cd) (f:cc->R) (u:R),
      φ (f v0)=(ce v0)⁻¹->φ (f v1)=ce v1*(ce v0)⁻¹ →
      φ (f v2)=ce v2*(ce v0)⁻¹->φ u=(ce v2*(ce v0)⁻¹)⁻¹ →
      ((!![-u,-f v0+f v1*u;0,-f v2]:aW (Fin 2) (Fin 2) R) * gV.map (aeval ![u,f v1*u,f v0*u])).map φ = g7*(hh*gV.map (d7 3)):=
     fun φ f u q3 q4 q5 hu'=>by
      have hφ3:∀ p:cc,φ (aeval ![u,f v1*u,f v0*u] p)=d7 3 p:=fun p=>
        ac (f:=φ.comp (aeval ![u,f v1*u,f v0*u])) (g:=d7 3)
          (aB fun k=>by
            fin_cases k
            · simp only [a4,aA,d7];change φ u=ce v0/ce v2;rw [hu'];field_simp
            · simp only [a4,aA,d7];change φ (f v1*u)=ce v1/ce v2;rw [br,q4,hu'];field_simp
            · simp only [a4,aA,d7];change φ (f v0*u)=(ce v2)⁻¹;rw [br,q3,hu'];field_simp) p
      refine (io φ.toRingHom _ _).trans ?_
      rw [←Matrix.mul_assoc];congr 1
      · ext r c;fin_cases r <;> fin_cases c <;>
          (simp only [g7,hh,al,ak,ag,ao,
            ah,ai,aj,zero_eta,mk_one,isValue,
            AlgHom.toRingHom_eq_coe,RingHom.coe_coe,bu,bs,br,bx,q3,q4,q5,hu'];
           try (field_simp;try ring))
      · ext r c;exact hφ3 (gV r c)
   exact hM (e6 1 3)
     ((aF ℂ A1 (Away (H cc A1 v2))).comp (aF ℂ cc A1)) _
     ((iv v0).trans (by simp [d7,v0]))
     ((iv v1).trans (by simp [d7,v1]))
     ((iv v2).trans (by simp [d7,v2]))
     (ip (e6 1 3).toRingHom _ ((iv v2).trans (by simp [d7,v2])))
lemma iB (j:Fin 4):(il 2 j).map (e6 2 j)=h5 2 j:=by
 have h0:ce v0≠0:=cf cg
 have h1:ce v1≠0:=cf ch
 have h2:ce v2≠0:=cf ci
 fin_cases j
 · refine it 2 0 _ ?_
   dsimp only [h5,hO,hT]
   let ψ:=((e6 0 2).comp (cZ c6 c9 da).symm.toAlgHom).toRingHom
   have hu:∀ hx:IsUnit (H cc (Away c6) v1),ψ hx.unit⁻¹.val=(ce v1)⁻¹:=fun hx=>ip ψ hx (ir v1)
   refine (im _ _ _).trans ((io ψ _ _).trans ?_)
   congr 1
   · have hψa:∀ p,ψ (H cc _ p)=ce p:=ir
     ext r c;fin_cases r <;> fin_cases c <;>
      simp only [g9,al,ao,ah,ai,aj,zero_eta,mk_one,isValue,bu,bt,br,bx,hψa,hu]
   · ext r c;exact ir (gU r c)
 · refine it 2 1 _ ?_
   dsimp only [h5,hO,hT]
   have hw0:e6 1 2 (H A1 (Away (H cc A1 dW)) (H cc A1 v0))=(ce v0)⁻¹:=by
     simpa [d7,cn] using iu v0
   have hw1:e6 1 2 (H A1 (Away (H cc A1 dW)) (H cc A1 v1)) =ce v1*(ce v0)⁻¹:=(iu v1).trans (by simp [d7,v1])
   have hw2:e6 1 2 (H A1 (Away (H cc A1 dW)) (H cc A1 v2)) =ce v2*(ce v0)⁻¹:=(iu v2).trans (by simp [d7,v2])
   have hu:∀ hx:IsUnit (H A1 (Away (H cc A1 dW)) (H cc A1 v1)),e6 1 2 hx.unit⁻¹.val=(ce v1*(ce v0)⁻¹)⁻¹:=fun hx=>ip (e6 1 2).toRingHom hx hw1
   have q0:e6 1 2 ((aF ℂ A1 (Away (H cc A1 dW))).comp (aF ℂ cc A1) v0)=(ce v0)⁻¹:=hw0
   have q1:e6 1 2 ((aF ℂ A1 (Away (H cc A1 dW))).comp (aF ℂ cc A1) v2)=ce v2*(ce v0)⁻¹:=hw2
   have q2:∀ hx:IsUnit ((aF ℂ A1 (Away (H cc A1 dW))).comp (aF ℂ cc A1) v1),
      e6 1 2 hx.unit⁻¹.val=ce v0*(ce v1)⁻¹:=fun hx=>
     (hu hx).trans (by field_simp)
   have q4:∀(M:aW (Fin 2) (Fin 2) (Away (H cc A1 dW))) r c,(M.map (e6 1 2)) r c=e6 1 2 (M r c):=fun _ _ _=>rfl
   have q3:∀{R:Type} [aU R] (φ : R→+*cd) (a0 a2 u:R),
      φ a0=(ce v0)⁻¹->φ a2=ce v2*(ce v0)⁻¹->φ u=ce v0*(ce v1)⁻¹ →
      (!![1+a0*a2*u,-(a0^2*u);a2^2*u,1-a0*a2*u]).map φ = g9*g6:=
     fun φ a0 a2 u ha0 ha2 hu'=>by
      ext r c;fin_cases r <;> fin_cases c <;>
        (simp only [g9,g6,al,ak,ag,
          ao,ah,ai,aj,
          zero_eta,mk_one,isValue,
          bt,bs,bu,br,bv,bw,ha0,ha2,hu'];
         field_simp;try ring)
   exact q3 (e6 1 2).toRingHom _ _ _ q0 q1 (q2 _)
 · change (il 2 2).map (e6 2 2)=h5 2 2;rw [h6];ext r c;fin_cases r <;> fin_cases c <;> simp [il,one_apply]
 · have hM:∀{R:Type} [aU R] [aV ℂ R] (φ : R→ₐ[ℂ] cd) (f:cc->R) (u:R),
      φ (f v0)=(ce v1)⁻¹->φ (f v1)=ce v0*(ce v1)⁻¹ →
      φ (f v2)=ce v2*(ce v1)⁻¹->φ u=(ce v2*(ce v1)⁻¹)⁻¹ →
      ((!![-f v0-f v1*u,u;-f v2,0]:aW (Fin 2) (Fin 2) R) * gV.map (aeval ![f v1*u,u,f v0*u])).map φ = g9*(hh*gV.map (d7 3)):=
     fun φ f u q5 q6 hu2 hu'=>by
      have hφ3:∀ p:cc,φ (aeval ![f v1*u,u,f v0*u] p)=d7 3 p:=fun p=>
        ac (f:=φ.comp (aeval ![f v1*u,u,f v0*u])) (g:=d7 3)
          (aB fun k=>by
            fin_cases k
            · simp only [a4,aA,d7];change φ (f v1*u)=ce v0/ce v2;rw [br,q6,hu'];field_simp
            · simp only [a4,aA,d7];change φ u=ce v1/ce v2;rw [hu'];field_simp
            · simp only [a4,aA,d7];change φ (f v0*u)=(ce v2)⁻¹;rw [br,q5,hu'];field_simp) p
      refine (io φ.toRingHom _ _).trans ?_
      rw [←Matrix.mul_assoc];congr 1
      · ext r c;fin_cases r <;> fin_cases c <;>
          (simp only [g9,hh,al,ak,ag,ao,
            ah,ai,aj,zero_eta,mk_one,isValue,
            AlgHom.toRingHom_eq_coe,RingHom.coe_coe,bu,bt,br,bx,q5,q6,hu2,hu'];
           try (field_simp;try ring))
      · ext r c;exact hφ3 (gV r c)
   exact hM (e6 2 3)
     ((aF ℂ A2 (Away (H cc A2 v2))).comp (aF ℂ cc A2)) _
     ((iw v0).trans (by simp [d7,v0]))
     ((iw v1).trans (by simp [d7,v1]))
     ((iw v2).trans (by simp [d7,v2]))
     (ip (e6 2 3).toRingHom _ ((iw v2).trans (by simp [d7,v2])))
lemma iC (j:Fin 4):(il 3 j).map (e6 3 j)=h5 3 j:=by
 have h0:ce v0≠0:=cf cg
 have h1:ce v1≠0:=cf ch
 have h2:ce v2≠0:=cf ci
 fin_cases j
 · refine it 3 0 (fun a b=>⟨ib a b,ii a b⟩) ?_
   change ib.map (φ03) =gW.map (d7 3)*ho*gU.map ce
   dsimp only [ib]
   change ib.map ⇑φ03.toRingHom = _
   refine (io φ03.toRingHom _ _).trans ?_
   rw [io φ03.toRingHom]
   congr 1
   · congr 1
     · ext r c;exact iy (gW r c)
     · ext r c;fin_cases r <;> fin_cases c <;>
        simp [h9,ho,ix,h03_inv]
   · ext r c;exact ix (gU r c)
 · refine it 3 1 _ ?_
   dsimp only [h5,hO,hT]
   let φ:Away (H cc A1 v2)→+*cd:=(e6 1 3).toRingHom
   have q5:φ (H A1 (Away (H cc A1 v2)) (H cc A1 v0))=(ce v0)⁻¹:=(iv v0).trans (by simp [d7,v0])
   have q6:φ (H A1 (Away (H cc A1 v2)) (H cc A1 v1))=ce v1*(ce v0)⁻¹:=(iv v1).trans (by simp [d7,v1])
   have q7:φ (H A1 (Away (H cc A1 v2)) (H cc A1 v2))=ce v2*(ce v0)⁻¹:=(iv v2).trans (by simp [d7,v2])
   have hu:∀ hx:IsUnit (H A1 (Away (H cc A1 v2)) (H cc A1 v2)),φ hx.unit⁻¹.val=(ce v2*(ce v0)⁻¹)⁻¹:=fun hx=>ip φ hx q7
   have hφ3:∀(hx:IsUnit (H A1 (Away (H cc A1 v2)) (H cc A1 v2))) (p:cc),
       e6 1 3 (aeval ![hx.unit⁻¹.val,H A1 (Away (H cc A1 v2)) (H cc A1 v1)*hx.unit⁻¹.val,H A1 (Away (H cc A1 v2)) (H cc A1 v0)*hx.unit⁻¹.val] p)=d7 3 p:=fun hx p=>
     ac (f:=(e6 1 3).comp (aeval ![hx.unit⁻¹.val,H A1 (Away (H cc A1 v2)) (H cc A1 v1)*hx.unit⁻¹.val,H A1 (Away (H cc A1 v2)) (H cc A1 v0)*hx.unit⁻¹.val])) (g:=d7 3)
       (aB fun k=>by
        fin_cases k
        · simp only [a4,aA,d7];change φ hx.unit⁻¹.val=ce v0*(ce v2)⁻¹;rw [hu hx];field_simp
        · simp only [a4,aA,d7]
          exact (br φ _ hx.unit⁻¹.val).trans (by change _=ce v1*(ce v2)⁻¹;rw [q6,hu hx];field_simp)
        · simp only [a4,aA,d7]
          exact (br φ _ hx.unit⁻¹.val).trans (by change _=(ce v2)⁻¹;rw [q5,hu hx];field_simp)) p
   refine (io (e6 1 3).toRingHom _ _).trans ?_
   rw [Matrix.mul_assoc]
   congr 1
   · ext r c;exact hφ3 _ (gW r c)
   · have hM:∀{R:Type} [aU R] (φ : R→+*cd) (a0 a1 a2 u:R),
        φ a0=(ce v0)⁻¹->φ a1=ce v1*(ce v0)⁻¹->φ a2=ce v2*(ce v0)⁻¹ →
        φ u=(ce v2*(ce v0)⁻¹)⁻¹ →
        (!![-a2,a0-a1*u;0,-u]).map φ = ho*g6:=fun φ a0 a1 a2 u q0 q1 q2 hu'=>by
       ext r c;fin_cases r <;> fin_cases c <;>
        (simp only [ho,g6,al,ak,ag,ao,ah,ai,aj,zero_eta,mk_one,isValue,bu,bt,br,bx,q0,q1,q2,hu'];field_simp;try ring)
     let q3:cc->Away (H cc A1 v2):=fun p=>H A1 (Away (H cc A1 v2)) (H cc A1 p)
     exact hM (R:=Away (H cc A1 v2)) (e6 1 3).toRingHom (q3 v0) (q3 v1) (q3 v2) _ q5 q6 q7 (hu _)
 · refine it 3 2 _ ?_
   dsimp only [h5,hO,hT]
   let φ:Away (H cc A2 v2)→+*cd:=(e6 2 3).toRingHom
   have q8:φ (H A2 (Away (H cc A2 v2)) (H cc A2 v0))=(ce v1)⁻¹:=(iw v0).trans (by simp [d7,v0])
   have q9:φ (H A2 (Away (H cc A2 v2)) (H cc A2 v1))=ce v0*(ce v1)⁻¹:=(iw v1).trans (by simp [d7,v1])
   have u0:φ (H A2 (Away (H cc A2 v2)) (H cc A2 v2))=ce v2*(ce v1)⁻¹:=(iw v2).trans (by simp [d7,v2])
   have hu:∀ hx:IsUnit (H A2 (Away (H cc A2 v2)) (H cc A2 v2)),φ hx.unit⁻¹.val=(ce v2*(ce v1)⁻¹)⁻¹:=fun hx=>ip φ hx u0
   have hφ3:∀(hx:IsUnit (H A2 (Away (H cc A2 v2)) (H cc A2 v2))) (p:cc),
       e6 2 3 (aeval ![H A2 (Away (H cc A2 v2)) (H cc A2 v1)*hx.unit⁻¹.val,hx.unit⁻¹.val,H A2 (Away (H cc A2 v2)) (H cc A2 v0)*hx.unit⁻¹.val] p)=d7 3 p:=fun hx p=>
     ac (f:=(e6 2 3).comp (aeval ![H A2 (Away (H cc A2 v2)) (H cc A2 v1)*hx.unit⁻¹.val,hx.unit⁻¹.val,H A2 (Away (H cc A2 v2)) (H cc A2 v0)*hx.unit⁻¹.val])) (g:=d7 3)
       (aB fun k=>by
        fin_cases k
        · simp only [a4,aA,d7]
          exact (br φ _ hx.unit⁻¹.val).trans (by change _=ce v0*(ce v2)⁻¹;rw [q9,hu hx];field_simp)
        · simp only [a4,aA,d7];change φ hx.unit⁻¹.val=ce v1*(ce v2)⁻¹;rw [hu hx];field_simp
        · simp only [a4,aA,d7]
          exact (br φ _ hx.unit⁻¹.val).trans (by change _=(ce v2)⁻¹;rw [q8,hu hx];field_simp)) p
   refine (io (e6 2 3).toRingHom _ _).trans ?_
   rw [Matrix.mul_assoc]
   congr 1
   · ext r c;exact hφ3 _ (gW r c)
   · have hM:∀{R:Type} [aU R] (φ : R→+*cd) (a0 a1 a2 u:R),
        φ a0=(ce v1)⁻¹->φ a1=ce v0*(ce v1)⁻¹->φ a2=ce v2*(ce v1)⁻¹ →
        φ u=(ce v2*(ce v1)⁻¹)⁻¹ →
        (!![0,-u;a2,-a0-a1*u]).map φ = ho*g8:=fun φ a0 a1 a2 u q0 q1 q2 hu'=>by
       ext r c;fin_cases r <;> fin_cases c <;>
        (simp only [ho,g8,al,ak,ag,ao,ah,ai,aj,zero_eta,mk_one,isValue,bu,bt,br,bx,q0,q1,q2,hu'];field_simp;try ring)
     let q4:cc->Away (H cc A2 v2):=fun p=>H A2 (Away (H cc A2 v2)) (H cc A2 p)
     exact hM (R:=Away (H cc A2 v2)) (e6 2 3).toRingHom (q4 v0) (q4 v1) (q4 v2) _ q8 q9 u0 (hu _)
 · change (il 3 3).map (e6 3 3)=h5 3 3;rw [h6];ext r c;fin_cases r <;> fin_cases c <;> simp [il,one_apply]
lemma iD (i j:Fin 4):(il i j).map (e6 i j)=h5 i j:=by
 fin_cases i
 · exact iz j
 · exact iA j
 · exact iB j
 · exact iC j
def iE (i j:fx.J) :
  aW (Fin 2) (Fin 2) Γ(fx.V (i,j),⊤):=
 (il i j).map (ΓSpecIso (.of (eA i j))).inv.hom
lemma iF (i:fx.J):iE i i=1:=by
 have h1:il i i=1:=by
  change Fin 4 at i
  fin_cases i <;> (ext r c;fin_cases r <;> fin_cases c <;> simp [il,one_apply])
 dsimp only [iE];rw [h1]
 ext a b;fin_cases a <;> fin_cases b <;> simp
lemma iG (i j:Fin 4):(il i j).map (e6 i j)=h5 i j:=iD i j
lemma iH {φ g:dm→+*cd}
   (hg:g (dn cB)≠0) (h : φ.comp dn.toRingHom=g.comp dn.toRingHom) :
   φ = g:=a7 fun u=>by
 obtain⟨m,a0,hu⟩:=ds u
 apply bj (bo m hg)
 calc
  φ u*g (dn cB)^m
    = φ (u*(dn cB)^m):=by rw [br,bv,show φ (dn cB)=g (dn cB) from a6 h cB]
   _ = g (u*(dn cB)^m):=by rw [hu];exact a6 h a0
   _ = g u*g (dn cB)^m:=by rw [br,bv]
lemma iI:(e6 0 3) (dn cB)≠0:=by
 rw [show (e6 0 3) (dn cB)=ec 0 cB from
  aZ (e7 0 3) cB]
 exact fun h=>cE (ef 0 (h.trans (bx _).symm))
lemma iJ:(e6 3 0) (dn cB)≠0:=by
 rw [show (e6 3 0) (dn cB)=ec 3 cB from
  aZ (e7 3 0) cB]
 exact fun h=>cE (ef 3 (h.trans (bx _).symm))
lemma iK (i j k:fx.J) :
  (iE i k).map (pullback.snd (fx.f i j) (fx.f i k)).appTop.hom =
   (iE i j).map (pullback.fst (fx.f i j) (fx.f i k)).appTop.hom *
     (iE j k).map (fx.t' i j k≫pullback.fst (fx.f j k) (fx.f j i)).appTop.hom:=by
 have :=eS i j;have :=eS i k
 let P:Scheme:=pullback (eQ i j) (eQ i k)
 let p1:P⟶eO (i,j):=pullback.fst (eQ i j) (eQ i k)
 let p2:P⟶eO (i,k):=pullback.snd (eQ i j) (eQ i k)
 let p3:P⟶eO (j,k):=ovT' i j k≫pullback.fst (eQ j k) (eQ j i)
 let ιP:P⟶eN i:=p1≫eQ i j
 have :aG ιP:=inferInstance
 have q6:∀{A:Type} [aU A] {B:CommRingCat} (g:Spec B⟶Spec (.of A)) (a:A),
   g.appTop ((ΓSpecIso (.of A)).inv a) =(ΓSpecIso B).inv ((Spec.preimage g).hom a):=fun g a=>by
  have q7:=aa (Scheme.ΓSpecIso_inv_naturality (Spec.preimage g)) a
  rw [Spec.map_preimage g] at q7
  exact q7.symm
 have hdom:IsDomain (dY i):=d5 i
 let α : dY i→+*cd:=(ec i).toRingHom
 let ηD:Spec (.of cd)⟶eN i:=Spec.map (ofHom α)
 have hα_mem:∀(U:(eN i).Opens),U.1.Nonempty →
   ηD.base (⟨⊥,isPrime_bot⟩: aP cd)∈U.1:=fun U ⟨pt,hpt⟩=>by
  have w0 : ηD.base (⟨⊥,isPrime_bot⟩: aP cd) =
     ⟨⊥,isPrime_bot⟩:=by
   apply PrimeSpectrum.ext;ext r;change α r=0↔r=0
   exact⟨fun h=>ef i (by rwa [bx]),fun h=>by rw [h,bx]⟩
  rw [w0]
  obtain⟨d,hpd,hdU⟩:=ft i U.2 hpt
  exact hdU fun w1:d∈(⊥ : aY (dY i))=>hpd (by rw [Ideal.mem_bot.mp w1];exact pt.asIdeal.zero_mem)
 have q1:∀(a b:Fin 4) (φ : eA a b→+*cd),
   φ.comp (eE a b).toRingHom=(ec a).toRingHom->φ = (e6 a b).toRingHom:=by
  intro a b φ hφ
  have u5:(e6 a b).toRingHom.comp (eE a b).toRingHom=(ec a).toRingHom:=congrArg AlgHom.toRingHom (e7 a b)
  have q4:=hφ.trans u5.symm
  fin_cases a <;> fin_cases b
  all_goals
   first
   | exact q4
   | exact (fun {A:Type} [aU A] (x:A) (g1 g2:Away x→+*cd)
      (h:g1.comp (H A _)=g2.comp (H A _))=>
      a9 (powers x) h) _ _ _ q4
   | exact iH iI q4
   | exact iH iJ q4
 ext a b
 simp only [iE,al,ak]
 refine section_ext P.sheaf ⊤ _ _ fun x hx=> ?_
 obtain⟨U0,u3,u6,-⟩:=Opens.isBasis_iff_nbhd.mp
  P.isBasis_affineOpens hx
 let U:P.Opens:=U0
 have hUa:IsAffineOpen U:=u3
 refine (P.presheaf.germ_res_apply (homOfLE (bU:U≤⊤)) x u6 _).symm.trans
  ((congrArg (P.presheaf.germ U x u6) ?_).trans
   (P.presheaf.germ_res_apply (homOfLE (bU:U≤⊤)) x u6 _))
 let B:CommRingCat:=Γ(P,U)
 let eU:Spec B≅U.toScheme:=hUa.isoSpec.symm
 let jB:Spec B⟶P:=eU.hom≫U.ι
 have :aG jB:=inferInstance
 have hne:(range (jB≫ιP).base).Nonempty:=⟨ιP.base x,eU.inv.base ⟨x,u6⟩,by
  change ((eU.inv≫eU.hom≫U.ι≫ιP).base ⟨x,u6⟩) = _
  rw [←assoc eU.inv,eU.inv_hom_id,id_comp];rfl⟩
 have w2:range ηD.base⊆range (jB≫ιP).base:=by
  rintro _ ⟨pt,rfl⟩
  have :pt=(⟨⊥,isPrime_bot⟩: aP cd):=
   PrimeSpectrum.ext (Ideal.ext fun z=>⟨fun hz=>Classical.byContradiction fun w3=>
     pt.isPrime.ne_top (pt.asIdeal.eq_top_of_isUnit_mem hz (mk0 z w3)),
     fun hz=>(Ideal.mem_bot.mp hz)▸pt.asIdeal.zero_mem⟩)
  rw [this];exact hα_mem ⟨_,(jB≫ιP).isOpenEmbedding.isOpen_range⟩ hne
 let ηB:Spec (.of cd)⟶Spec B:=IsOpenImmersion.lift (jB≫ιP) ηD w2
 have hηB : ηB≫jB≫ιP = ηD:=IsOpenImmersion.lift_fac _ _ _
 have hηB_inj:Injective (Spec.preimage ηB).hom:=fun b1 b2 heq=>by
  let d:=b1-b2
  have w1:(Spec.preimage ηB).hom d=0:=by simp only [d,bt,heq,bN]
  suffices hd:d=0 from sub_eq_zero.mp hd
  have :IsReduced (Spec (.of (dY i))):=inferInstance
  have :IsReduced (Spec B):=isReduced_of_isOpenImmersion (jB≫ιP)
  have q8 : _root_.IsReduced Γ(Spec B,⊤):=inferInstance
  have : _root_.IsReduced B:=⟨fun z hz=>by
   rcases hz with ⟨n,hzn⟩
   have w3:(ΓSpecIso B).inv z=0:=q8.eq_zero ((ΓSpecIso B).inv z) ⟨n,by rw [←bv,hzn,bx]⟩
   exact (ConcreteCategory.bijective_of_isIso (ΓSpecIso B).inv).1
     (w3.trans (bx _).symm)⟩
  refine IsNilpotent.eq_zero ((nilradical_eq_sInf B▸Ideal.mem_sInf).mpr fun I hIp=> ?_)
  let q:Spec B:=⟨I,hIp⟩
  by_contra w4
  have u1 : ηD.base (⟨⊥,isPrime_bot⟩: aP cd)∈
     (jB≫ιP).base '' (basicOpen d).1:=
   hα_mem ⟨_,(jB≫ιP).isOpenEmbedding.isOpenMap _ (basicOpen d).isOpen⟩
     ⟨(jB≫ιP).base q,q,w4,rfl⟩
  obtain⟨q',u7,u8⟩:=u1
  have hqq : ηB.base (⟨⊥,isPrime_bot⟩: aP cd)=q':=(jB≫ιP).isOpenEmbedding.injective ((congrArg (fun m:Spec (.of cd)⟶Spec (.of (dY i))=>m.base ⟨⊥,isPrime_bot⟩) hηB).trans u8.symm)
  rw [←hqq,←Spec.map_preimage ηB] at u7
  exact u7 (show (Spec.preimage ηB).hom d∈(⊥ : aY cd) from Ideal.mem_bot.mpr w1)
 let q3 : Γ(P,⊤)→+*cd:=(Spec.preimage ηB).hom.comp ((ΓSpecIso B).hom.hom.comp jB.appTop.hom)
 have u4:∀ s1 s2 : Γ(P,⊤),q3 s1=q3 s2 →
   P.presheaf.map (homOfLE (bU:U≤⊤)).op s1 =P.presheaf.map (homOfLE (bU:U≤⊤)).op s2:=fun s1 s2 hs=>by
  have hj:jB.appTop s1=jB.appTop s2:=(ConcreteCategory.bijective_of_isIso (ΓSpecIso B).hom).1 (hηB_inj hs)
  have u2:∀ s : Γ(P,⊤),jB.appTop s=eU.hom.appTop (U.ι.appTop s):=fun s=>by
   change (eU.hom≫U.ι).appTop s = _;rw [Scheme.Hom.comp_appTop];rfl
  have q5:∀ t : Γ(U.toScheme,⊤),eU.inv.appTop (eU.hom.appTop t)=t:=fun t=>by
   change (eU.hom.appTop≫eU.inv.appTop) t=t
   rw [←Scheme.Hom.comp_appTop,eU.inv_hom_id,Scheme.Hom.id_appTop];rfl
  have u9:U.ι.appTop s1=U.ι.appTop s2:=(q5 _).symm.trans ((congrArg eU.inv.appTop ((u2 s1).symm.trans (hj.trans (u2 s2)))).trans (q5 _))
  have hiu:IsIso (U.ι.app U):=gp U.ι U (fun y hy=>⟨⟨y,hy⟩,rfl⟩)
  apply (ConcreteCategory.bijective_of_isIso (U.ι.app U)).1
  have q7:∀ s : Γ(P,⊤),U.ι.app U (P.presheaf.map (homOfLE bU).op s) =
     U.toScheme.presheaf.map (homOfLE bU).op (U.ι.appTop s):=fun s=>
   (aa (U.ι.naturality (homOfLE (bU:U≤⊤)).op) s).trans
     (congrArg (fun g=>U.toScheme.presheaf.map g (U.ι.appTop s)) (elim _ _))
  rw [q7 s1,q7 s2,u9]
 have q0:∀{a0 b0:Fin 4} (q:P⟶eO (a0,b0))
   (hq:(Spec.preimage (ηB≫jB≫q)).hom=(e6 a0 b0).toRingHom) (r:eA a0 b0),
   q3 (q.appTop ((ΓSpecIso (.of (eA a0 b0))).inv r))=e6 a0 b0 r:=by
  intro a0 b0 q hq r
  have h1:jB.appTop (q.appTop ((ΓSpecIso (.of (eA a0 b0))).inv r)) =
     (jB≫q).appTop ((ΓSpecIso (.of (eA a0 b0))).inv r):=by
   rw [Scheme.Hom.comp_appTop];rfl
  have h2:(ΓSpecIso B).hom.hom
     (jB.appTop (q.appTop ((ΓSpecIso (.of (eA a0 b0))).inv r))) =
     (Spec.preimage (jB≫q)).hom r:=by
   rw [h1,q6 (jB≫q) r]
   exact aa (ΓSpecIso B).inv_hom_id _
  change (Spec.preimage ηB).hom ((ΓSpecIso B).hom.hom _) = _
  rw [h2];exact (a6 (congrArg CommRingCat.Hom.hom (Spec.preimage_comp ηB (jB≫q))) r).symm.trans (congrArg (fun f=>f r) hq)
 have q2:(Spec.preimage (ηB≫jB≫p1)).hom=(e6 i j).toRingHom:=
  q1 i j _ (by
   refine a7 fun r=> ?_
   have :(ηB≫jB≫p1)≫eQ i j = ηD:=by simpa only [ιP,assoc] using hηB
   have hc:=congrArg (fun m=>(Spec.preimage m).hom r) this
   change (Spec.preimage ((ηB≫jB≫p1)≫Spec.map (ofHom (eE i j).toRingHom))).hom r =(Spec.preimage (Spec.map (ofHom (ec i).toRingHom))).hom r at hc
   rw [Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map] at hc
   exact hc)
 have q9:(Spec.preimage (ηB≫jB≫p2)).hom=(e6 i k).toRingHom:=
  q1 i k _ (by
   refine a7 fun r=> ?_
   have :(ηB≫jB≫p2)≫eQ i k = ηD:=by
     rw [assoc,assoc, ←pullback.condition (f:=eQ i j) (g:=eQ i k)];exact hηB
   have hc:=congrArg (fun m=>(Spec.preimage m).hom r) this
   change (Spec.preimage ((ηB≫jB≫p2)≫Spec.map (ofHom (eE i k).toRingHom))).hom r =(Spec.preimage (Spec.map (ofHom (ec i).toRingHom))).hom r at hc
   rw [Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map] at hc
   exact hc)
 have u0:(Spec.preimage (ηB≫jB≫p3)).hom=(e6 j k).toRingHom:=
  q1 j k _ (by
   refine a7 fun r=> ?_
   have u2:p3≫eQ j k=p1≫eR i j≫eQ j i:=by
     dsimp only [p3]
     rw [assoc,pullback.condition (f:=eQ j k) (g:=eQ j i), ←assoc,fr i j k,assoc]
   have h1:(ηB≫jB≫p3)≫eQ j k=(ηB≫jB≫p1)≫eR i j≫eQ j i:=by
     simp only [assoc,u2]
   have hc:=congrArg (fun m=>(Spec.preimage m).hom r) h1
   change (Spec.preimage ((ηB≫jB≫p3)≫Spec.map (ofHom (eE j k).toRingHom))).hom r =
     (Spec.preimage ((ηB≫jB≫p1)≫Spec.map (ofHom (eK i j).toRingHom)≫Spec.map (ofHom (eE j i).toRingHom))).hom r at hc
   rw [Spec.preimage_comp (ηB≫jB≫p3),Spec.preimage_map,
     ←Spec.map_comp (ofHom (eE j i).toRingHom) (ofHom (eK i j).toRingHom),
     Spec.preimage_comp (ηB≫jB≫p1),Spec.preimage_map] at hc
   refine hc.trans ?_
   change (Spec.preimage (ηB≫jB≫p1)).hom (eK i j (eE j i r))=ec j r
   rw [q2]
   exact (aZ (fg i j) _).trans
     (aZ (e7 j i) r))
 refine u4 _ _ ?_
 rw [q0 p2 q9,bz]
 have h1:=congrFun (congrFun (iG i k) a) b
 have h2:=congrFun (congrFun (h7 i j k) a) b
 simp only [al,ak] at h1 h2
 rw [h1,h2]
 refine aC rfl fun c _=> ?_
 rw [br,q0 p1 q2,q0 p3 u0]
 exact congrArg₂ (· * ·) (congrFun (congrFun (iG i j) a) c).symm
  (congrFun (congrFun (iG j k) c) b).symm
def iM:fy.Modules:=go fx 2 iE
lemma iN :
  IsLocallyFreeOfRank iM 2:=fun x=>by
 obtain⟨k,y,rfl⟩:=fx.ι_jointly_surjective x
 exact⟨(fx.ι k).opensRange,⟨y,rfl⟩, ⟨gu fx 2 iE iF iK k⟩⟩
lemma iO {R F:Type*} [aU R] [IsDomain R]
  [UniqueFactorizationMonoid R] [Field F] [aV R F] [IsFractionRing R F] {a b r1 r2:R} (ha:a≠0)
  (q1:IsRelPrime a b) {z:F}
  (h1:z*H R F a=H R F r1)
  (h2:z*H R F b=H R F r2) :
  ∃ q:R,H R F q=z:=by
 have q0:a ∣ b*r1:=⟨r2,(aQ R F) (by
  rw [br,br,←h1,←h2];ring)⟩
 obtain⟨q,hq⟩:=q1.dvd_of_dvd_mul_left q0
 refine⟨q,bj
  (fun h0=>ha ((aQ R F) (by rwa [bx]))) ?_⟩
 rw [h1,hq,br,bC]
lemma iP {R F ι : Type*} [aU R] [aU F] [aV R F]
   [aI ι] (y s:R) (g : ι->R) (q3:∃ M₀:ℕ,s^M₀∈span (range g))
   (z:F)
   (q7:∀ a : ι,∃(k:ℕ) (r:R),z*H R F ((y*g a)^k)=H R F r) :
   ∃(N:ℕ) (r:R),z*H R F ((y*s)^N)=H R F r:=by
 classical
 choose k r hkr using q7
 obtain⟨M₀,q4⟩:=q3
 obtain⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp q4
 let S:aJ ι:=univ
 have q8 : ∑ a∈S,c a*g a=s^M₀:=by
   rw [←hc,Finsupp.sum]
   exact (Finset.sum_subset (Finset.subset_univ c.support)
     (fun a _ ha=>by change c a • g a=0;rw [Finsupp.notMem_support_iff.mp ha,zero_smul])).symm
 let M:ℕ:=S.sum k+1
 have q5:(∑ a∈S,c a*g a)^M=s^(M₀*M):=by rw [q8,←pow_mul]
 rw [Finset.sum_pow_eq_sum_piAntidiag S (fun a=>c a*g a) M] at q5
 have q6:∀ f∈S.piAntidiag M,
     ∃ rf:R,z*H R F
      (y^M*((Nat.multinomial S f:R) * ∏ a∈S,(c a*g a)^f a)) =H R F rf:=fun f hf=>by
   have hex:∃ a∈S,k a≤ f a:=by
     by_contra q9
     have u2:S.sum f≤S.sum k:=Finset.sum_le_sum fun a ha=>Nat.le_of_not_le fun h=>q9 ⟨a,ha,h⟩
     have heq:S.sum f=M:=(Finset.mem_piAntidiag.mp hf).1
     omega
   obtain⟨a0,q2,q0⟩:=hex
   have u0:k a0≤M:=bT q0 (by
     rw [← (Finset.mem_piAntidiag.mp hf).1]
     exact Finset.single_le_sum (fun _ _=>zero_le _) q2)
   obtain⟨q,hq⟩: g a0^k a0 ∣ (Nat.multinomial S f:R) * ∏ a∈S,(c a*g a)^f a:=
     dvd_trans (dvd_trans (pow_dvd_pow (g a0) q0) (by rw [bL];exact dvd_mul_left _ _))
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun a=>(c a*g a)^f a) q2) _)
   refine⟨r a0*y^(M-k a0)*q,?_⟩
   have hyM:y^M=y^k a0*y^(M-k a0):=by rw [←bJ,ay u0]
   calc
    z*H R F (y^M*((Nat.multinomial S f:R) * ∏ a∈S,(c a*g a)^f a))
      = (z*H R F ((y*g a0)^k a0)) *
        H R F (y^(M-k a0)*q):=by
       rw [hyM,hq,bL];simp only [br];ring
     _ = H R F (r a0*y^(M-k a0)*q):=by
       rw [hkr a0];simp only [br];ring
 choose rf hrf using q6
 have u1:z*H R F (y^M*s^(M₀*M)) =
     H R F (∑ f∈(S.piAntidiag M).attach,rf f.1 f.2):=by
   rw [←q5,aD,bz,aD,←Finset.sum_attach,bz]
   exact aC rfl fun f _=>hrf f.1 f.2
 by_cases q1:M₀=0
 · subst q1
   refine⟨M,(∑ f∈(S.piAntidiag M).attach,rf f.1 f.2)*s^M,?_⟩
   rw [bG,bK,bD] at u1
   rw [bL,br,←bB,u1,br]
 · have u2:M≤M₀*M:=Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero q1)
   refine⟨M₀*M,(∑ f∈(S.piAntidiag M).attach,rf f.1 f.2)*y^(M₀*M-M),?_⟩
   have hy:y^(M₀*M)=y^M*y^(M₀*M-M):=by
     rw [←bJ,ay u2]
   calc
    z*H R F ((y*s)^(M₀*M))
      = (z*H R F (y^M*s^(M₀*M)))*H R F (y^(M₀*M-M)):=by
       rw [bL,hy];simp only [br];ring
     _ = _ :=by rw [u1,br]
lemma pmap_op2' (X:aL) {U1 U2 U3 U4:X.Opens} (f1:op U1⟶op U2) (f2:op U2⟶op U3) (g1:op U1⟶op U4) (g2:op U4⟶op U3) (t:X.presheaf.obj (op U1)):X.presheaf.map f2 (X.presheaf.map f1 t)=X.presheaf.map g2 (X.presheaf.map g1 t):=(aa (X.presheaf.map_comp f1 f2).symm t).trans ((congrArg (fun h:op U1⟶op U3=>X.presheaf.map h t) (elim _ _)).trans (aa (X.presheaf.map_comp g1 g2) t))
lemma iQ (X:aL) {U1 U2 U3:X.Opens} (f₁:U2⟶U1) (f₂:U3⟶U2)
  (t:X.presheaf.obj (op U1)) :
  X.presheaf.map f₂.op (X.presheaf.map f₁.op t)=X.presheaf.map (f₂≫f₁).op t:=
 aa (X.presheaf.map_comp f₁.op f₂.op).symm t
lemma iS (X:aL) {U1 U2 U3:X.Opens} (f₁:U2⟶U1) (f₂:U3⟶U2)
  (g:U3⟶U1) (t:X.presheaf.obj (op U1)) :
  X.presheaf.map f₂.op (X.presheaf.map f₁.op t)=X.presheaf.map g.op t:=
 (iQ X f₁ f₂ t).trans (congrArg (fun h:U3⟶U1=>X.presheaf.map h.op t) (elim _ _))
def iT {R:Type} [aU R] (φ : R→+*cd)
  (d:R) (hd : φ d≠0) :
  (Spec (.of R)).presheaf.obj (op (basicOpen d))→+*cd:=
 let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d))
 let _ : aV R cd:=φ.toAlgebra
 have :IsLocalization.Away d ↑((structureSheaf R).obj.obj (op (basicOpen d))):=to_basicOpen R d
 IsLocalization.Away.lift (x:=d)
  (S:=↑((structureSheaf R).obj.obj (op (basicOpen d))))
  (mk0 (H R cd d) hd)
lemma iU {R:Type} [aU R] (φ : R→+*cd)
  (d:R) (hd : φ d≠0) (r:R) :
  iT φ d hd ((let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d));H R ↑((structureSheaf R).obj.obj (op (basicOpen d))) r)) = φ r:=by
 let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d))
 let _ : aV R cd:=φ.toAlgebra
 have :IsLocalization.Away d ↑((structureSheaf R).obj.obj (op (basicOpen d))):=to_basicOpen R d
 exact lift_eq (x:=d)
  (S:=↑((structureSheaf R).obj.obj (op (basicOpen d))))
  (mk0 (H R cd d) hd) r
lemma iV {R:Type} [aU R] (φ : R→+*cd)
  (d:R) (hd : φ d≠0)
  (x:(Spec (.of R)).presheaf.obj (op (basicOpen d))) :
  ∃(k:ℕ) (r:R),iT φ d hd x * φ (d^k) = φ r:=by
 let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d))
 have :IsLocalization.Away d ↑((structureSheaf R).obj.obj (op (basicOpen d))):=to_basicOpen R d
 obtain⟨⟨r,_,k,rfl⟩,hx⟩:=surj (M:=powers d)
  (S:=↑((structureSheaf R).obj.obj (op (basicOpen d)))) x
 refine⟨k,r,?_⟩
 have hc:=(br (iT φ d hd) x
  ((let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d));H R ↑((structureSheaf R).obj.obj (op (basicOpen d))) (d^k)))).symm.trans
  (congrArg (iT φ d hd) hx)
 rwa [iU,iU] at hc
lemma iW {R:Type} [aU R] (φ : R→+*cd)
  (hφ : Injective φ) (d:R) (hd : φ d≠0) :
  Injective (iT φ d hd):=fun x1 x2 heq=>by
 let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d))
 have :IsLocalization.Away d ↑((structureSheaf R).obj.obj (op (basicOpen d))):=to_basicOpen R d
 obtain⟨⟨r,_,k,rfl⟩,hx⟩:=surj (M:=powers d)
  (S:=↑((structureSheaf R).obj.obj (op (basicOpen d)))) (x1-x2)
 have hc : φ r=0:=(iU φ d hd r).symm.trans
  ((congrArg (iT φ d hd) hx.symm).trans
   ((br (iT φ d hd) (x1-x2) _).trans (by
    rw [bt,heq,bN,bG])))
 have hr0:r=0:=hφ (hc.trans (bx φ).symm)
 rw [hr0,bx] at hx
 exact sub_eq_zero.mp ((map_units
  (↑((structureSheaf R).obj.obj (op (basicOpen d))))
  (⟨d^k,k,rfl⟩: powers d)).mul_left_inj.mp (hx.trans (bG _).symm))
lemma iX {R S:Type} [aU R] [aU S]
  (ψ : R→+*S) (φR:R→+*cd) (φS:S→+*cd)
  (q0 : φS.comp ψ = φR) (d:R) (hd : φR d≠0) (e:S) (he : φS e≠0)
  (q1:basicOpen e≤(Spec.map (ofHom ψ))⁻¹ᵁ
   basicOpen d)
  (x:(Spec (.of R)).presheaf.obj (op (basicOpen d))) :
  iT φS e he
   ((Spec (.of S)).presheaf.map (homOfLE q1).op
    ((Spec.map (ofHom ψ)).app (basicOpen d) x)) =
   iT φR d hd x:=by
 let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d))
 have :IsLocalization.Away d ↑((structureSheaf R).obj.obj (op (basicOpen d))):=to_basicOpen R d
 let lhs:↑((structureSheaf R).obj.obj (op (basicOpen d)))→+*cd:=
  (iT φS e he).comp
   (((Spec (.of S)).presheaf.map (homOfLE q1).op).hom.comp
    ((Spec.map (ofHom ψ)).app (basicOpen d)).hom)
 refine a6 (f:=lhs) (g:=iT φR d hd)
  (a9 (powers d) (a7 fun r=> ?_)) x
 change iT φS e he ((Spec (.of S)).presheaf.map (homOfLE q1).op
  ((Spec.map (ofHom ψ)).app (basicOpen d)
   ((let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d));H R ↑((structureSheaf R).obj.obj (op (basicOpen d))) r)))) =
  iT φR d hd ((let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d));H R ↑((structureSheaf R).obj.obj (op (basicOpen d))) r))
 rw [iU]
 have q2:=aa ((Spec.map (ofHom ψ)).naturality
  (homOfLE (bU:basicOpen d≤⊤)).op) ((ΓSpecIso (.of R)).inv r)
 have q3:=aa (Scheme.ΓSpecIso_inv_naturality (ofHom ψ)) r
 have h1:(Spec.map (ofHom ψ)).app (basicOpen d)
   ((let _ : aV R ↑((structureSheaf R).obj.obj (op (basicOpen d))):=openAlgebra R (op (basicOpen d));H R ↑((structureSheaf R).obj.obj (op (basicOpen d))) r)) =
   (Spec (.of S)).presheaf.map (homOfLE bU).op ((ΓSpecIso (.of S)).inv (ψ r)):=
  q2.trans ((congrArg _ q3.symm).trans
   (congrArg (fun g=>(Spec (.of S)).presheaf.map g ((ΓSpecIso (.of S)).inv (ψ r)))
    (elim _ _)))
 rw [h1]
 have h2:(Spec (.of S)).presheaf.map (homOfLE q1).op
   ((Spec (.of S)).presheaf.map (homOfLE bU).op ((ΓSpecIso (.of S)).inv (ψ r))) =
   (let _ : aV S ↑((structureSheaf S).obj.obj (op (basicOpen e))):=openAlgebra S (op (basicOpen e));H S ↑((structureSheaf S).obj.obj (op (basicOpen e))) (ψ r)):=
  iS (Spec (.of S)) _ _ (homOfLE bU) _
 rw [h2,iU];exact a6 q0 r
def iY (i:Fin 4) (d:dY i):(eN i).Opens:= ⟨(basicOpen d).1,fu i d⟩
def iZ (i:Fin 4) (d:dY i):fy.Opens:=(fx.ι i) ''ᵁ iY i d
lemma i1 (i:Fin 4) (d:dY i) :
  (fx.ι i)⁻¹ᵁiZ i d=iY i d:=
 Opens.ext (Set.ext fun y=>
  ⟨fun ⟨_,hy',hyy⟩=>(fx.ι i).isOpenEmbedding.injective hyy▸hy',
   fun hy=>⟨y,hy,rfl⟩⟩)
lemma i2 (i:Fin 4) {d:dY i} (hd:d≠0) :
  ec i d≠0:=fun h0=>
 hd (ef i (h0.trans (bx (ec i)).symm))
def i3 (i:Fin 4) (d:dY i) (hd:d≠0) :
  fy.presheaf.obj (op (iZ i d))→+*cd:=
 (iT (ec i).toRingHom d (i2 i hd)).comp
  (((eN i).presheaf.map (eqToHom (i1 i d).symm).op).hom.comp
   ((fx.ι i).app (iZ i d)).hom)
def i4 (i j:Fin 4) (d1:dY i) (d2:dY j):eA i j:=eE i j d1*eK i j (eE j i d2)
lemma i5 (i j:Fin 4) (d1:dY i) (d2:dY j) :
  e6 i j (i4 i j d1 d2)=ec i d1*ec j d2:=by
 dsimp only [i4];rw [br]
 exact congrArg₂ (· * ·) (aZ (e7 i j) d1)
  ((aZ (fg i j) _).trans
   (aZ (e7 j i) d2))
lemma i6 (i j:Fin 4) (d1:dY i) (d2:dY j) :
   (eQ i j≫fx.ι i)⁻¹ᵁ(iZ i d1⊓iZ j d2) =basicOpen (i4 i j d1 d2):=by
 apply Opens.ext;ext z
 have q0:(fx.ι j).base ((eQ j i).base ((eR i j).base z)) =
     (fx.ι i).base ((eQ i j).base z):=
   congrArg (fun m=>m.base z) (fx.glue_condition i j)
 constructor
 · rintro⟨⟨y1,q3,q4⟩,⟨y2,q5,q6⟩⟩
   have q1:y1=(eQ i j).base z:=(fx.ι i).isOpenEmbedding.injective q4
   have q2:y2=(eQ j i).base ((eR i j).base z):=(fx.ι j).isOpenEmbedding.injective (q6.trans q0.symm)
   subst q1;subst q2
   intro q7
   rcases z.isPrime.mul_mem_iff_mem_or_mem.mp q7 with h1 | h2
   · exact q3 h1
   · exact q5 h2
 · intro hz
   have h1:eE i j d1∉z.asIdeal:=fun h=>hz (z.asIdeal.mul_mem_right _ h)
   have h2:eK i j (eE j i d2)∉z.asIdeal:=fun h=>hz (z.asIdeal.mul_mem_left _ h)
   exact⟨⟨(eQ i j).base z,h1,rfl⟩, ⟨(eQ j i).base ((eR i j).base z),h2,q0⟩⟩
def i7 (i j:Fin 4) (d1:dY i) (q0:d1≠0)
  (d2:dY j) (q1:d2≠0) :
  fy.presheaf.obj (op (iZ i d1⊓iZ j d2))→+*cd:=
 have he:e6 i j (i4 i j d1 d2)≠0:=by
  rw [i5];exact bn (i2 i q0) (i2 j q1)
 (iT (e6 i j).toRingHom (i4 i j d1 d2) he).comp
  (((eO (i,j)).presheaf.map
    (eqToHom (i6 i j d1 d2).symm).op).hom.comp
   ((eQ i j≫fx.ι i).app (iZ i d1⊓iZ j d2)).hom)
lemma i8 (i j:Fin 4) (d1:dY i) (q0:d1≠0)
  (d2:dY j) (q1:d2≠0) (x:fy.presheaf.obj (op (iZ i d1))) :
  i7 i j d1 q0 d2 q1 (fy.presheaf.map (homOfLE bR).op x) =i3 i d1 q0 x:=by
 have he:e6 i j (i4 i j d1 d2)≠0:=by
  rw [i5];exact bn (i2 i q0) (i2 j q1)
 have q7:basicOpen (i4 i j d1 d2)≤
   (eQ i j)⁻¹ᵁbasicOpen d1:=fun z hz h1=>
  hz (z.asIdeal.mul_mem_right _ h1)
 let x0:(Spec (.of (dY i))).presheaf.obj (op (basicOpen d1)):=
  (eN i).presheaf.map (eqToHom (i1 i d1).symm).op
   ((fx.ι i).app (iZ i d1) x)
 refine Eq.trans ?_
  (iX (eE i j).toRingHom (ec i).toRingHom (e6 i j).toRingHom
   (congrArg AlgHom.toRingHom (e7 i j)) d1 (i2 i q0)
   (i4 i j d1 d2) he q7 x0)
 apply congrArg (iT (e6 i j).toRingHom (i4 i j d1 d2) he)
 have q3:=aa ((fx.ι i).naturality
  (homOfLE (bR:iZ i d1⊓iZ j d2≤ iZ i d1)).op) x
 have q4:=aa ((eQ i j).naturality
  (eqToHom (i1 i d1).symm).op) ((fx.ι i).app (iZ i d1) x)
 have q5:=aa ((eQ i j).naturality
  (homOfLE (fun _ hy=>hy.1 :
   (fx.ι i)⁻¹ᵁ(iZ i d1⊓iZ j d2)≤
    (fx.ι i)⁻¹ᵁiZ i d1)).op)
  ((fx.ι i).app (iZ i d1) x)
 have q6:(eQ i j≫fx.ι i).app (iZ i d1⊓iZ j d2)
   (fy.presheaf.map (homOfLE bR).op x) =
   (eQ i j).app ((fx.ι i)⁻¹ᵁ(iZ i d1⊓iZ j d2))
    ((fx.ι i).app (iZ i d1⊓iZ j d2)
     (fy.presheaf.map (homOfLE bR).op x)):=by
  rw [comp_app];rfl
 change (eO (i,j)).presheaf.map _ ((eQ i j≫fx.ι i).app _ _) =(eO (i,j)).presheaf.map (homOfLE q7).op ((eQ i j).app _ x0)
 have h1':(fx.ι i).app (iZ i d1⊓iZ j d2)
   (fy.presheaf.map (homOfLE bR).op x) =
   (eN i).presheaf.map _ ((fx.ι i).app (iZ i d1) x):=q3
 refine (congrArg _ (q6.trans (congrArg ((eQ i j).app _) h1'))).trans ?_
 have q2:(fx.ι i)⁻¹ᵁ(iZ i d1⊓iZ j d2)≤(fx.ι i)⁻¹ᵁiZ i d1:=fun _ hy=>hy.1
 have h3':(eQ i j).app _ ((eN i).presheaf.map (homOfLE q2).op ((fx.ι i).app (iZ i d1) x)) =(eO (i,j)).presheaf.map ((Opens.map (eQ i j).base).map (homOfLE q2)).op ((eQ i j).app _ ((fx.ι i).app (iZ i d1) x)):=q5
 have h2':(eO (i,j)).presheaf.map ((Opens.map (eQ i j).base).map (eqToHom (i1 i d1).symm)).op ((eQ i j).app _ ((fx.ι i).app (iZ i d1) x)) =(eQ i j).app _ x0:=q4.symm
 exact (congrArg ((eO (i,j)).presheaf.map (eqToHom (i6 i j d1 d2).symm).op) h3').trans
  ((pmap_op2' (eO (i,j)) _ (eqToHom (i6 i j d1 d2).symm).op _ (homOfLE q7).op _).trans
   (congrArg ((eO (i,j)).presheaf.map (homOfLE q7).op) h2'))
lemma i9 (i j:Fin 4) (d1:dY i) (q3:d1≠0)
  (d2:dY j) (q1:d2≠0) (y:fy.presheaf.obj (op (iZ j d2))) :
  i7 i j d1 q3 d2 q1 (fy.presheaf.map (homOfLE bS).op y) =i3 j d2 q1 y:=by
 have he:e6 i j (i4 i j d1 d2)≠0:=by
  rw [i5];exact bn (i2 i q3) (i2 j q1)
 let ψ : dY j→+*eA i j:=(eK i j).toRingHom.comp (eE j i).toRingHom
 have hψ_ff:(e6 i j).toRingHom.comp ψ = (ec j).toRingHom:=
  a7 fun r=>(aZ (fg i j) _).trans
   (aZ (e7 j i) r)
 have u1:basicOpen (i4 i j d1 d2)≤
   (Spec.map (ofHom ψ))⁻¹ᵁbasicOpen d2:=fun z hz h2=>
  hz (z.asIdeal.mul_mem_left _ h2)
 let y0:(Spec (.of (dY j))).presheaf.obj (op (basicOpen d2)):=
  (eN j).presheaf.map (eqToHom (i1 j d2).symm).op
   ((fx.ι j).app (iZ j d2) y)
 refine Eq.trans ?_
  (iX ψ (ec j).toRingHom (e6 i j).toRingHom hψ_ff
   d2 (i2 j q1) (i4 i j d1 d2) he u1 y0)
 apply congrArg (iT (e6 i j).toRingHom (i4 i j d1 d2) he)
 let q0:eO (i,j)⟶eN j:=Spec.map (ofHom ψ)
 have q2:eQ i j≫fx.ι i=q0≫fx.ι j:=by
  have hsp:q0=eR i j≫eQ j i:=
   Spec.map_comp (ofHom (eE j i).toRingHom)
    (ofHom (eK i j).toRingHom)
  rw [hsp,assoc];exact (fx.glue_condition i j).symm
 let W:=iZ i d1⊓iZ j d2
 let yr:=fy.presheaf.map (homOfLE (bS:W≤ iZ j d2)).op y
 have hgc:=aa (congr_app q2 W) yr
 have q6:(q0≫fx.ι j).app W yr =
   q0.app ((fx.ι j)⁻¹ᵁW) ((fx.ι j).app W yr):=by
  rw [comp_app];rfl
 have q7:=aa
  ((fx.ι j).naturality (homOfLE (bS:W≤ iZ j d2)).op) y
 have q8:=aa
  (q0.naturality (eqToHom (i1 j d2).symm).op)
  ((fx.ι j).app (iZ j d2) y)
 have q9:=aa
  (q0.naturality (homOfLE (fun _ hy=>hy.2 :
   (fx.ι j)⁻¹ᵁW≤(fx.ι j)⁻¹ᵁiZ j d2)).op)
  ((fx.ι j).app (iZ j d2) y)
 change (eO (i,j)).presheaf.map _ ((eQ i j≫fx.ι i).app W yr) =(eO (i,j)).presheaf.map (homOfLE u1).op (q0.app _ y0)
 refine (congrArg _ hgc).trans ?_
 have q5:basicOpen (i4 i j d1 d2)=(q0≫fx.ι j)⁻¹ᵁW:=(i6 i j d1 d2).symm.trans (congrArg (· ⁻¹ᵁW) q2)
 have u0:(eO (i,j)).presheaf.map (eqToHom (i6 i j d1 d2).symm).op
   ((eO (i,j)).presheaf.map (eqToHom (congrArg (· ⁻¹ᵁW) q2)).op
    ((q0≫fx.ι j).app W yr)) =
   (eO (i,j)).presheaf.map (eqToHom q5).op ((q0≫fx.ι j).app W yr):=by
  exact iS (eO (i,j)) _ _ _ _
 refine u0.trans ?_
 have h1':(fx.ι j).app W yr =(eN j).presheaf.map _ ((fx.ι j).app (iZ j d2) y):=q7
 refine (congrArg _ (q6.trans (congrArg (q0.app _) h1'))).trans ?_
 have q4:(fx.ι j)⁻¹ᵁW≤(fx.ι j)⁻¹ᵁiZ j d2:=fun _ hy=>hy.2
 have h3':q0.app _ ((eN j).presheaf.map (homOfLE q4).op ((fx.ι j).app (iZ j d2) y)) =(eO (i,j)).presheaf.map ((Opens.map q0.base).map (homOfLE q4)).op (q0.app _ ((fx.ι j).app (iZ j d2) y)):=q9
 have h2':(eO (i,j)).presheaf.map ((Opens.map q0.base).map (eqToHom (i1 j d2).symm)).op (q0.app _ ((fx.ι j).app (iZ j d2) y)) =q0.app _ y0:=q8.symm
 exact (congrArg ((eO (i,j)).presheaf.map (eqToHom q5).op) h3').trans
  ((pmap_op2' (eO (i,j)) _ (eqToHom q5).op _ (homOfLE u1).op _).trans
   (congrArg ((eO (i,j)).presheaf.map (homOfLE u1).op) h2'))
lemma ja (i j:Fin 4):Injective (e6 i j):=by
 have q0:∀{A:Type} [aU A] [aV ℂ A] (a:A) (g:A→ₐ[ℂ] cd)
   (hg:IsUnit (g a)) (q1:Injective g),
   Injective (cX a g hg):=fun a g hg q1 x1 x2 h=>by
  suffices h0:x1-x2=0 from sub_eq_zero.mp h0
  obtain⟨⟨r,_,k,rfl⟩,hr⟩:=surj (powers a) (x1-x2)
  have hc:=congrArg (cX a g hg) hr
  rw [br,bt,h,bN,bG,cY] at hc
  have hr0:r=0:=q1 (hc.symm.trans (bx g).symm)
  rw [hr0,bx] at hr
  exact (map_units (Away a)
   (⟨a^k,k,rfl⟩: powers a)).mul_left_inj.mp (hr.trans (bG _).symm)
 have q2:∀(g:cc→ₐ[ℂ] cd) (hg:IsUnit (g v2)) (q1:Injective g),
   Injective ((cX v2 g hg).comp dl.val):=
  fun g hg q1 x1 x2 h=>Subtype.ext (q0 v2 g hg q1 h)
 fin_cases i <;> fin_cases j
 exacts [ef 0,
  q0 db ((aF ℂ cc cd).comp cl.val) _ (ef 0),
  q0 dc ((aF ℂ cc cd).comp cl.val) _ (ef 0),
  q2 (aF ℂ cc cd) _ (ee 0),
  q0 (H cc A1 v0) (cX dN (d7 1) _) _ (ef 1),
  ef 1,
  q0 (H cc A1 dW) (cX dN (d7 1) _) _ (ef 1),
  q0 (H cc A1 v2) (cX dN (d7 1) _) _ (ef 1),
  q0 (H cc A2 v0) (cX dO (d7 2) _) _ (ef 2),
  q0 (H cc A2 dX) (cX dO (d7 2) _) _ (ef 2),
  ef 2,
  q0 (H cc A2 v2) (cX dO (d7 2) _) _ (ef 2),
  q2 (d7 3) _ (ee 3),
  q0 db ((d7 3).comp cl.val) _ (ef 3),
  q0 dc ((d7 3).comp cl.val) _ (ef 3),
  ef 3]
lemma jb (i j:Fin 4) (d1:dY i) (q1:d1≠0)
  (d2:dY j) (q2:d2≠0)
  (u:(fy.presheaf.obj (op (iZ i d1⊓iZ j d2)))ˣ) :
  let e:=i4 i j d1 d2
  have he:e6 i j e≠0:=by
    rw [i5];exact bn (i2 i q1) (i2 j q2)
  ∃ v:(Away e)ˣ,
    (IsLocalization.Away.lift e (mk0 (e6 i j e) he) :
     Away e→+*cd) v.val=i7 i j d1 q1 d2 q2 u.val:=by
 intro e he
 let φ : eA i j→+*cd:=(e6 i j).toRingHom
 let _ : aV (eA i j) cd:=φ.toAlgebra
 let q3:Away e→+*cd:=IsLocalization.Away.lift e (mk0 (e6 i j e) he)
 have q4:Injective q3:=fun x1 x2 h=>by
  suffices h0:x1-x2=0 from sub_eq_zero.mp h0
  obtain⟨⟨r,_,k,rfl⟩,hx⟩:=surj (powers e) (x1-x2)
  have hc:=congrArg q3 hx
  rw [br,bt,h,bN,bG,lift_eq] at hc
  have hr0:r=0:=ja i j (hc.symm.trans (bx (e6 i j)).symm)
  rw [hr0,bx] at hx
  exact (map_units (Away e)
    (⟨e^k,k,rfl⟩: powers e)).mul_left_inj.mp (hx.trans (bG _).symm)
 obtain⟨k1,r1,q5⟩:=iV (e6 i j).toRingHom e he
  ((eO (i,j)).presheaf.map (eqToHom (i6 i j d1 d2).symm).op
    ((eQ i j≫fx.ι i).app _ u.val))
 obtain⟨k2,r2,q6⟩:=iV (e6 i j).toRingHom e he
  ((eO (i,j)).presheaf.map (eqToHom (i6 i j d1 d2).symm).op
    ((eQ i j≫fx.ι i).app _ u.inv))
 let q0:IsUnit (H (eA i j) (Away e) e):=O e
 let v1:Away e:=H _ _ r1*(q0.unit⁻¹.val)^k1
 let v2:Away e:=H _ _ r2*(q0.unit⁻¹.val)^k2
 have q7:q3 v1=i7 i j d1 q1 d2 q2 u.val:=by
  apply bj (bo k1 he)
  have q8:q3 (q0.unit⁻¹.val)^k1*(e6 i j e)^k1=1:=by
    rw [←bL,show e6 i j e=q3 (H _ _ e) from
     (lift_eq e _ e).symm,←br,q0.val_inv_mul,bw,bM]
  calc
   q3 v1*(e6 i j e)^k1
     = q3 (H _ _ r1)*(q3 (q0.unit⁻¹.val)^k1*(e6 i j e)^k1):=by
      simp only [v1,br,bv,bB]
    _ = e6 i j r1:=by rw [q8,bD];exact lift_eq e _ r1
    _ = _ :=by rw [bv] at q5;exact q5.symm
 have q9:q3 v2=i7 i j d1 q1 d2 q2 u.inv:=by
  apply bj (bo k2 he)
  have q8:q3 (q0.unit⁻¹.val)^k2*(e6 i j e)^k2=1:=by
    rw [←bL,show e6 i j e=q3 (H _ _ e) from
     (lift_eq e _ e).symm,←br,q0.val_inv_mul,bw,bM]
  calc
   q3 v2*(e6 i j e)^k2
     = q3 (H _ _ r2)*(q3 (q0.unit⁻¹.val)^k2*(e6 i j e)^k2):=by
      simp only [v2,br,bv,bB]
    _ = e6 i j r2:=by rw [q8,bD];exact lift_eq e _ r2
    _ = _ :=by rw [bv] at q6;exact q6.symm
 have u0:v1*v2=1:=q4 (by
  rw [br,bw,q7,q9,←br,u.val_inv,bw])
 exact⟨⟨v1,v2,u0,bC v2 v1▸u0⟩,q7⟩
def jc (i:Fin 4) (d:dY i) (hd:d≠0)
  (σ : gc fx 2 iE (iZ i d)) (r:Fin 2):cd:=
 iT (ec i).toRingHom d (i2 i hd)
  ((eN i).presheaf.map (eqToHom (i1 i d).symm).op (σ.1 i r))
lemma jd (i:Fin 4) (d:dY i) (hd:d≠0)
  (σ : gc fx 2 iE (iZ i d))
  (h0:∀ r:Fin 2,jc i d hd σ r=0) : σ = 0:=by
 have hi:∀ r:Fin 2,σ.1 i r=0:=fun r=>by
  have q1:=iW (ec i).toRingHom (ef i)
   d (i2 i hd)
  have hm:(eN i).presheaf.map (eqToHom (i1 i d).symm).op (σ.1 i r)=0:=q1 ((h0 r).trans (bx _).symm)
  have :=congrArg ((eN i).presheaf.map (eqToHom (i1 i d)).op) hm
  rw [bx,←ConcreteCategory.comp_apply,←Functor.map_comp,←op_comp,bV,bW,op_id,(eN i).presheaf.map_id] at this
  exact this
 apply Subtype.ext;funext j r
 have :aG (fx.f j i):=eS j i
 have q2:(fx.ι j)⁻¹ᵁiZ i d≤(fx.f j i).opensRange:=fun y hy=>by
  obtain⟨z,_,hzy⟩:=hy
  obtain⟨wp,q3,_⟩:=Scheme.Pullback.exists_preimage_pullback y z hzy.symm
  let q0:fx.V (j,i)≅pullback (fx.ι j) (fx.ι i):=
   Limits.IsLimit.conePointUniqueUpToIso (fx.vPullbackConeIsLimit j i)
    (Limits.limit.isLimit _)
  have hp1:q0.inv≫fx.f j i=pullback.fst (fx.ι j) (fx.ι i):=
   Limits.IsLimit.conePointUniqueUpToIso_inv_comp (fx.vPullbackConeIsLimit j i)
    (Limits.limit.isLimit _) Limits.WalkingCospan.left
  exact⟨q0.inv.base wp,(congrArg (fun m=>m.base wp) hp1).trans q3⟩
 have :=eS j i
 have :IsIso ((fx.f j i).app ((fx.ι j)⁻¹ᵁiZ i d)):=gp (eQ j i) _ q2
 apply (ConcreteCategory.bijective_of_isIso ((fx.f j i).app _)).1
 refine (σ.2 j i r).trans (Eq.trans ?_ (bx ((fx.f j i).app _).hom).symm)
 refine Finset.sum_eq_zero fun c _=> ?_
 rw [hi c,bx,bx,bx,bF]
lemma je (i j:Fin 4) (d1:dY i) (q2:d1≠0)
  (d2:dY j) (q3:d2≠0)
  (σ₁:gc fx 2 iE (iZ i d1))
  (σ₂:gc fx 2 iE (iZ j d2))
  (u:fy.presheaf.obj (op (iZ i d1⊓iZ j d2)))
  (u6:gd fx 2 iE bS σ₂ =
   gi fx 2 iE (iZ i d1⊓iZ j d2)
    (gx _ u) (gd fx 2 iE bR σ₁))
  (r:Fin 2) :
  i7 i j d1 q2 d2 q3 u*jc i d1 q2 σ₁ r =∑ c:Fin 2,h5 i j r c*jc j d2 q3 σ₂ c:=by
 let W:=iZ i d1⊓iZ j d2
 let e:=i4 i j d1 d2
 have he:e6 i j e≠0:=by
  rw [i5];exact bn (i2 i q2) (i2 j q3)
 let q6:=iT (e6 i j).toRingHom e he
 have q0:(eQ i j)⁻¹ᵁ((fx.ι i)⁻¹ᵁW)=basicOpen e:=i6 i j d1 d2
 let σ₁':=gd fx 2 iE (bR:W≤ iZ i d1) σ₁
 have u3:=congrArg (fun z=>q6 ((eO (i,j)).presheaf.map (eqToHom q0.symm).op z))
  (σ₁'.2 i j r)
 have u7:q6 ((eO (i,j)).presheaf.map (eqToHom q0.symm).op
   ((eQ i j).app ((fx.ι i)⁻¹ᵁW) (σ₁'.1 i r)))=jc i d1 q2 σ₁ r:=by
  have q7:basicOpen e≤(eQ i j)⁻¹ᵁbasicOpen d1:=
   fun z hz h1=>hz (z.asIdeal.mul_mem_right _ h1)
  let x0:=(eN i).presheaf.map (eqToHom (i1 i d1).symm).op (σ₁.1 i r)
  refine Eq.trans ?_ (iX (eE i j).toRingHom (ec i).toRingHom
   (e6 i j).toRingHom (congrArg AlgHom.toRingHom (e7 i j))
   d1 (i2 i q2) e he q7 x0)
  apply congrArg q6
  have u8:=(aa ((eQ i j).naturality
   (homOfLE (fun _ hy=>hy.1 :
    (fx.ι i)⁻¹ᵁW≤(fx.ι i)⁻¹ᵁiZ i d1)).op) (σ₁.1 i r)).symm
  have u9:=(aa ((eQ i j).naturality
   (eqToHom (i1 i d1).symm).op) (σ₁.1 i r)).symm
  change (eO (i,j)).presheaf.map _ ((eQ i j).app _ ((eN i).presheaf.map _ (σ₁.1 i r))) =(eO (i,j)).presheaf.map (homOfLE q7).op ((eQ i j).app _ x0)
  have q8:(fx.ι i)⁻¹ᵁW≤(fx.ι i)⁻¹ᵁiZ i d1:=fun _ hy=>hy.1
  have q9:(eQ i j).app _ ((eN i).presheaf.map (homOfLE q8).op (σ₁.1 i r)) =(eO (i,j)).presheaf.map ((Opens.map (eQ i j).base).map (homOfLE q8)).op ((eQ i j).app _ (σ₁.1 i r)):=u8.symm
  have u0:(eO (i,j)).presheaf.map ((Opens.map (eQ i j).base).map (eqToHom (i1 i d1).symm)).op ((eQ i j).app _ (σ₁.1 i r)) =(eQ i j).app _ x0:=u9
  exact (congrArg ((eO (i,j)).presheaf.map (eqToHom q0.symm).op) q9).trans
   ((pmap_op2' (eO (i,j)) _ (eqToHom q0.symm).op _ (homOfLE q7).op _).trans
    (congrArg ((eO (i,j)).presheaf.map (homOfLE q7).op) u0))
 rw [u7,bz,bz] at u3
 rw [u3,aD]
 refine aC rfl fun c _=> ?_
 rw [br,br]
 have hM:q6 ((eO (i,j)).presheaf.map (eqToHom q0.symm).op
   ((eO (i,j)).presheaf.map (homOfLE bU).op (iE i j r c)))=h5 i j r c:=by
  have hto:(eO (i,j)).presheaf.map (eqToHom q0.symm).op
    ((eO (i,j)).presheaf.map (homOfLE bU).op (iE i j r c)) =
    (let _ : aV (eA i j) ↑((structureSheaf (eA i j)).obj.obj (op (basicOpen e))):=openAlgebra (eA i j) (op (basicOpen e));H (eA i j) ↑((structureSheaf (eA i j)).obj.obj (op (basicOpen e))) (il i j r c)):=
   iS (eO (i,j)) (homOfLE bU) (eqToHom q0.symm) (homOfLE bU) _
  exact (congrArg q6 hto).trans ((iU (e6 i j).toRingHom e he
   (il i j r c)).trans (congrFun (congrFun (iG i j) r) c))
 rw [hM,show ∀ a b d:cd,a*(b*d)=b*(a*d) from fun _ _ _=>by ring]
 congr 1
 have hcj:(gd fx 2 iE bS σ₂).1 j c =
   (fx.ι j).app W u * σ₁'.1 j c:=
  congrFun (congrFun (congrArg Subtype.val u6) j) c
 let ψ : dY j→+*eA i j:=(eK i j).toRingHom.comp (eE j i).toRingHom
 have hψ_ff:(e6 i j).toRingHom.comp ψ = (ec j).toRingHom:=
  a7 fun x=>(aZ (fg i j) _).trans
   (aZ (e7 j i) x)
 have q7:basicOpen e≤
   (Spec.map (ofHom ψ))⁻¹ᵁbasicOpen d2:=
  fun z hz h2=>hz (z.asIdeal.mul_mem_left _ h2)
 let q1:eO (i,j)⟶eN j:=Spec.map (ofHom ψ)
 have w1:eR i j≫eQ j i=q1:=
  (Spec.map_comp (ofHom (eE j i).toRingHom)
   (ofHom (eK i j).toRingHom)).symm
 have u1:eQ i j≫fx.ι i=q1≫fx.ι j:=by
  rw [←w1,assoc,fx.glue_condition i j]
 have q4:q1⁻¹ᵁ((fx.ι j)⁻¹ᵁW)=basicOpen e:=(congrArg (· ⁻¹ᵁW) u1).symm.trans q0
 have u4:(eQ i j)⁻¹ᵁ((fx.ι i)⁻¹ᵁW) =
   (eR i j)⁻¹ᵁ((eQ j i)⁻¹ᵁ((fx.ι j)⁻¹ᵁW)):=
  congrArg (· ⁻¹ᵁW) (fx.glue_condition i j).symm
 have u2:∀ y:(eN j).presheaf.obj (op ((fx.ι j)⁻¹ᵁW)),
   q6 ((eO (i,j)).presheaf.map (eqToHom q0.symm).op
    ((eO (i,j)).presheaf.map (eqToHom u4).op ((eR i j).app _ ((eQ j i).app _ y)))) =
   q6 ((eO (i,j)).presheaf.map (eqToHom q4.symm).op
    (q1.app ((fx.ι j)⁻¹ᵁW) y)):=fun y=>by
  apply congrArg q6
  have w0:(eR i j).app _ ((eQ j i).app _ y)=(eR i j≫eQ j i).app _ y:=by
   rw [comp_app];rfl
  rw [w0,aa (congr_app w1 ((fx.ι j)⁻¹ᵁW)) y]
  exact iS (eO (i,j)) _ _ (eqToHom q4.symm) (q1.app ((fx.ι j)⁻¹ᵁW) y)
 have u5:q6 ((eO (i,j)).presheaf.map (eqToHom q4.symm).op
   (q1.app ((fx.ι j)⁻¹ᵁW) ((fx.ι j).app W u))) =
   i7 i j d1 q2 d2 q3 u:=by
  apply congrArg q6
  have w0:q1.app _ ((fx.ι j).app W u)=(q1≫fx.ι j).app W u:=by
   rw [comp_app];rfl
  rw [w0,aa (congr_app u1.symm W) u]
  exact iS (eO (i,j)) (eqToHom (congrArg (· ⁻¹ᵁW) u1.symm)) (eqToHom q4.symm)
   (eqToHom (i6 i j d1 d2).symm) ((eQ i j≫fx.ι i).app W u)
 have hσ₂_eq:q6 ((eO (i,j)).presheaf.map (eqToHom q4.symm).op
   (q1.app ((fx.ι j)⁻¹ᵁW)
    ((gd fx 2 iE bS σ₂).1 j c))) =
   jc j d2 q3 σ₂ c:=by
  let y0:=(eN j).presheaf.map (eqToHom (i1 j d2).symm).op (σ₂.1 j c)
  refine Eq.trans ?_ (iX ψ (ec j).toRingHom (e6 i j).toRingHom
   hψ_ff d2 (i2 j q3) e he q7 y0)
  apply congrArg q6
  have q5:(fx.ι j)⁻¹ᵁW≤(fx.ι j)⁻¹ᵁiZ j d2:=fun _ hy=>hy.2
  have u8:=(aa (q1.naturality (homOfLE q5).op) (σ₂.1 j c)).symm
  have u9:=(aa (q1.naturality
   (eqToHom (i1 j d2).symm).op) (σ₂.1 j c)).symm
  change (eO (i,j)).presheaf.map (eqToHom q4.symm).op
    (q1.app _ ((eN j).presheaf.map (homOfLE q5).op (σ₂.1 j c))) =
   (eO (i,j)).presheaf.map (homOfLE q7).op (q1.app _ y0)
  have q9:q1.app _ ((eN j).presheaf.map (homOfLE q5).op (σ₂.1 j c)) =(eO (i,j)).presheaf.map ((Opens.map q1.base).map (homOfLE q5)).op (q1.app _ (σ₂.1 j c)):=u8.symm
  have u0:(eO (i,j)).presheaf.map ((Opens.map q1.base).map (eqToHom (i1 j d2).symm)).op (q1.app _ (σ₂.1 j c)) =q1.app _ y0:=u9
  exact (congrArg ((eO (i,j)).presheaf.map (eqToHom q4.symm).op) q9).trans
   ((pmap_op2' (eO (i,j)) _ (eqToHom q4.symm).op _ (homOfLE q7).op _).trans
    (congrArg ((eO (i,j)).presheaf.map (homOfLE q7).op) u0))
 rw [←hσ₂_eq,hcj,br,br,br,u5,u2]
def jf (i:Fin 4):cd→+*cd:=
 IsLocalization.lift (M:=aT cc) (g:=(d7 i).toRingHom)
  (fun ⟨_,hy⟩=>mk0 _ fun h0=>be hy
   (ee i (h0.trans (bx (d7 i)).symm)))
lemma jg (i:Fin 4) (p:cc) :
  jf i (ce p)=d7 i p:=
 IsLocalization.lift_eq (M:=aT cc) _ p
lemma jh :
  (jf 0).comp (jf 0)=RingHom.id cd∧
  (jf 1).comp (jf 1)=RingHom.id cd∧
  ((jf 2).comp (jf 2)).comp (jf 2)=RingHom.id cd∧
  (jf 3).comp (jf 3)=RingHom.id cd:=by
 have h0:ce v0≠0:=cf cg
 have h1:ce v1≠0:=cf ch
 have h2:ce v2≠0:=cf ci
 have q5:∀ ψ : cd→+*cd,
    (∀ c:ℂ,ψ (ce (aM c))=ce (aM c)) →
    (∀ k:Fin 3,ψ (ce (MvPolynomial.X k))=ce (MvPolynomial.X k)) →
    ψ = RingHom.id cd:=fun ψ hc hX=>
  a9 (aT cc)
    (MvPolynomial.ringHom_ext' (a7 hc) hX)
 have q8:∀(i:Fin 4) (c:ℂ),jf i (ce (aM c)) =
    ce (aM c):=fun i c=>
  (jg i _).trans ((d7 i).commutes c)
 have q0:∀ i:Fin 4,jf i (ce v0)=d7 i v0:=fun i=>jg i v0
 have q3:∀ i:Fin 4,jf i (ce v1)=d7 i v1:=fun i=>jg i v1
 have q4:∀ i:Fin 4,jf i (ce v2)=d7 i v2:=fun i=>jg i v2
 have q2:∀(i:Fin 4) (k:Fin 3),d7 i (MvPolynomial.X k) =
    (match i with
     | 0=>![ce v0,ce v1,ce v2]
     | 1=>![(ce v0)⁻¹,ce v1*(ce v0)⁻¹,ce v2*(ce v0)⁻¹]
     | 2=>![(ce v1)⁻¹,ce v0*(ce v1)⁻¹,ce v2*(ce v1)⁻¹]
     | 3=>![ce v0*(ce v2)⁻¹,ce v1*(ce v2)⁻¹,(ce v2)⁻¹]) k:=fun i k=>by
  fin_cases i <;> fin_cases k <;> simp [d7,v0,v1,v2]
 have hk:∀(k:Fin 3),ce (MvPolynomial.X k)=![ce v0,ce v1,ce v2] k:=fun k=>by
  fin_cases k <;> rfl
 have q9:d7 0 v0=ce v0∧d7 0 v1=ce v1∧d7 0 v2=ce v2:= ⟨q2 0 0,q2 0 1,q2 0 2⟩
 have q6:d7 1 v0=(ce v0)⁻¹∧d7 1 v1=ce v1*(ce v0)⁻¹∧d7 1 v2=ce v2*(ce v0)⁻¹:= ⟨q2 1 0,q2 1 1,q2 1 2⟩
 have q1:d7 2 v0=(ce v1)⁻¹∧d7 2 v1=ce v0*(ce v1)⁻¹∧d7 2 v2=ce v2*(ce v1)⁻¹:= ⟨q2 2 0,q2 2 1,q2 2 2⟩
 have q7:d7 3 v0=ce v0*(ce v2)⁻¹∧d7 3 v1=ce v1*(ce v2)⁻¹∧d7 3 v2=(ce v2)⁻¹:= ⟨q2 3 0,q2 3 1,q2 3 2⟩
 have u1:∀(f:cd→+*cd),
    f (ce v0)=ce v0->f (ce v1)=ce v1->f (ce v2)=ce v2 →
    ∀ k:Fin 3,f (ce (MvPolynomial.X k))=ce (MvPolynomial.X k):=fun f e0 e1 e2 k=>by
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
 refine⟨q5 ((jf 0).comp (jf 0)) (fun c=>by simp only [a5];rw [q8,q8])
    (u1 _ (by simp only [a5];rw [q0,q9.1,q0,q9.1])
      (by simp only [a5];rw [q3,q9.2.1,q3,q9.2.1])
      (by simp only [a5];rw [q4,q9.2.2,q4,q9.2.2])),
  q5 ((jf 1).comp (jf 1)) (fun c=>by simp only [a5];rw [q8,q8])
    (u1 _ (by simp only [a5];rw [q0,q6.1,bA,q0,q6.1,bP])
      (by simp only [a5];rw [q3,q6.2.1,br,bA,q3,q0,q6.2.1,q6.1,bP,bB,bm h0,bD])
      (by simp only [a5];rw [q4,q6.2.2,br,bA,q4,q0,q6.2.2,q6.1,bP,bB,bm h0,bD])),
  q5 (((jf 2).comp (jf 2)).comp (jf 2)) (fun c=>by simp only [a5,q8])
    (u1 _ (by
       simp only [a5]
       have u0:jf 2 (jf 2 (ce v0))=(ce v0)⁻¹*ce v1:=by
        rw [q0,q1.1,bA,q3,q1.2.1,bO,bP,bC]
       rw [u0,br,bA,q0,q3,q1.1,q1.2.1,bP,bC (ce v1),bB,bm h1,bD])
      (by
       simp only [a5]
       have u0:jf 2 (jf 2 (ce v1))=(ce v0)⁻¹:=by
        rw [q3,q1.2.1,br,bA,q0,q3,q1.1,q1.2.1,bO,bP, ←bB,bm h1,bE]
       rw [u0,bA,q0,q1.1,bP])
      (by
       simp only [a5]
       have u0:jf 2 (jf 2 (ce v2))=ce v2*(ce v0)⁻¹:=by
        rw [q4,q1.2.2,br,bA,q4,q3,q1.2.2,q1.2.1,bO,bP,bB,←bB (ce v1)⁻¹,bm h1,bE]
       rw [u0,br,bA,q4,q0,q1.2.2,q1.1,bP,bB,bm h1,bD])),
  q5 ((jf 3).comp (jf 3)) (fun c=>by simp only [a5];rw [q8,q8])
    (u1 _ (by simp only [a5];rw [q0,q7.1,br,bA,q0,q4,q7.1,q7.2.2,bP,bB,bm h2,bD])
      (by simp only [a5];rw [q3,q7.2.1,br,bA,q3,q4,q7.2.1,q7.2.2,bP,bB,bm h2,bD])
      (by simp only [a5];rw [q4,q7.2.2,bA,q4,q7.2.2,bP]))⟩
lemma ji (i:Fin 4):Function.Bijective (jf i):=by
 refine⟨(jf i).injective,fun y=> ?_⟩
 fin_cases i
 · exact⟨jf 0 y,a6 jh.1 y⟩
 · exact⟨jf 1 y,a6 jh.2.1 y⟩
 · exact⟨jf 2 (jf 2 y),a6 jh.2.2.1 y⟩
 · exact⟨jf 3 y,a6 jh.2.2.2 y⟩
def jj (i:Fin 4):cd ≃+* cd:=RingEquiv.ofBijective (jf i) (ji i)
lemma jk (i:Fin 4) (p:cc):jj i (ce p)=d7 i p:=jg i p
def jl {x:cc} (hx:x≠0) :
  Away x→+*cd:=
 IsLocalization.Away.lift x (mk0 (ce x) (cf hx))
lemma jm {x:cc} (hx:x≠0) (p:cc) :
  jl hx (H cc (Away x) p)=ce p:=
 lift_eq x _ p
lemma jn (L:fy.Modules)
  (hL:IsLocallyFreeOfRank L 1) (i:Fin 4) :
  ∃(ι : Type) (_ : aI ι) (_ : aH ι) (d : ι->dY i),
   (∀ a,d a≠0)∧span (range d) = ⊤∧
   ∃ _ : ∀ a : ι,gw L (iZ i (d a)),True:=by
 classical
 have hpt:∀ p:eN i,∃ d:dY i,p∈(iY i d).1∧d≠0∧
   aH (gw L (iZ i d)):=fun p=>by
  obtain⟨U,hpU,⟨eU⟩⟩:=hL ((fx.ι i).base p)
  obtain⟨d,q9,q2⟩:=ft i
   (U.isOpen.preimage (fx.ι i).continuous) hpU
  have q3:d≠0:=fun h0=>q9 (h0▸p.asIdeal.zero_mem)
  have q6:iZ i d≤U:=by rintro _ ⟨q,hq,rfl⟩;exact q2 hq
  exact⟨d,q9,q3,⟨(gB eU).restrict q6⟩⟩
 choose dp hdp q1 hτp using hpt
 have q4:IsCompact (Set.univ:Set (eN i)):=by
  fin_cases i <;> exact isCompact_univ
 obtain⟨S,q0⟩:=q4.elim_finite_subcover (fun p=>(iY i (dp p)).1)
  (fun p=>(iY i (dp p)).isOpen)
  (fun p _=>Set.mem_iUnion.mpr ⟨p,hdp p⟩)
 have _ : IsDomain (dY i):=d5 i
 have q7:aH S:=by
  let p0:eN i:=⟨⊥,isPrime_bot⟩
  obtain⟨p,hp⟩:=Set.mem_iUnion.mp (q0 (Set.mem_univ p0))
  obtain⟨q8,_⟩:=Set.mem_iUnion.mp hp
  exact⟨⟨p,q8⟩⟩
 have q5:span (range fun a:S=>dp a.1) = ⊤:=by
  by_contra hne
  obtain⟨m,hm,q6⟩:=Ideal.exists_le_maximal _ hne
  let pm:eN i:=⟨m,hm.isPrime⟩
  obtain⟨p,hp⟩:=Set.mem_iUnion.mp (q0 (Set.mem_univ pm))
  obtain⟨q8,hpm⟩:=Set.mem_iUnion.mp hp
  exact hpm (q6 (aq ⟨⟨p,q8⟩,rfl⟩))
 exact⟨S,inferInstance,q7,fun a=>dp a.1,fun a=>q1 a.1,q5,
  fun a=>(hτp a.1).some,trivial⟩
lemma jo
   (ι : Fin 4->Type) (d:∀ i,ι i->dY i) (q0:∀ i a,d i a≠0)
   (uX:∀ i (a : ι i) j (b : ι j),(fy.presheaf.obj (op (iZ i (d i a)⊓iZ j (d j b))))ˣ)
   (i:Fin 4) (hi:i=0∨i=3)
   (g : ι i->cc) (hg:∀ a,g a=(match i,hi,d i a with
    | 0,_,x=>x | 3,_,x=>x
    | 1,h,_=>False.elim (h.elim (fun e=>nomatch e) (fun e=>nomatch e))
    | 2,h,_=>False.elim (h.elim (fun e=>nomatch e) (fun e=>nomatch e))).1)
   (q2:∀ a,g a≠0) (a b : ι i) :
   ∃ v:(Away (g a*g b))ˣ,
    jl (bn (q2 a) (q2 b)) v.val =(jj i).symm (i7 i i (d i a) (q0 i a) (d i b) (q0 i b) (uX i a i b).val):=by
 rcases hi with rfl | rfl
 · obtain⟨v0,q3⟩:=jb 0 0 (d 0 a) (q0 0 a) (d 0 b) (q0 0 b) (uX 0 a 0 b)
   let e:A0:=d 0 a*d 0 b
   have u3:g a*g b=e.1:=by rw [hg a,hg b];rfl
   have q9:g a*g b≠0:=bn (q2 a) (q2 b)
   let _ : aV A0 (Away (g a*g b)):=((H cc (Away (g a*g b))).comp cl.val.toRingHom).toAlgebra
   let lift:Away e→+*Away (g a*g b):=
    IsLocalization.Away.lift e (show IsUnit (H A0 (Away (g a*g b)) e) from
      show IsUnit (H cc (Away (g a*g b)) e.1) by
       rw [←u3];exact O (g a*g b))
   refine⟨Units.map lift.toMonoidHom v0,?_⟩
   have u1:(jj 0).symm (i7 0 0 (d 0 a) (q0 0 a) (d 0 b) (q0 0 b) (uX 0 a 0 b).val) =
      i7 0 0 (d 0 a) (q0 0 a) (d 0 b) (q0 0 b) (uX 0 a 0 b).val:=by
    apply (jj 0).injective;rw [ad]
    exact (a6 (f:=(jj 0).toRingHom) (g:=RingHom.id cd)
      (a9 (aT cc)
       (a7 fun p=>(jk 0 p).trans
        (ac (f:=d7 0) (g:=aF ℂ cc cd)
         (aB fun k=>by fin_cases k <;> simp [d7]) p))) _).symm
   rw [u1,←q3]
   let _ : aV (eA 0 0) cd:=(e6 0 0).toRingHom.toAlgebra
   have u0:e6 0 0 (i4 0 0 (d 0 a) (d 0 b))≠0:=by
    rw [i5];exact bn (i2 0 (q0 0 a)) (i2 0 (q0 0 b))
   have q1:IsUnit (H (eA 0 0) cd (i4 0 0 (d 0 a) (d 0 b))):=mk0 _ u0
   obtain⟨⟨r0,_,k0,rfl⟩,q4⟩:=surj (M:=powers (i4 0 0 (d 0 a) (d 0 b))) v0.val
   let v0e:Away e:=v0.val
   let r0a:A0:=r0
   have q7:v0e*H A0 (Away e) (e^k0)=H A0 (Away e) r0a:=q4
   have h1:=congrArg (jl q9) (congrArg lift q7)
   have h2:=congrArg (IsLocalization.Away.lift (i4 0 0 (d 0 a) (d 0 b)) q1) q4
   have u2:∀ r:A0,jl q9 (lift (H A0 (Away e) r))=ce r.1:=fun r=>by
    rw [show lift (H A0 (Away e) r)=H cc _ r.1 from
      lift_eq e _ r,jm]
   rw [br,br,u2 (e^k0),u2 r0a] at h1
   have u4:jl q9 (lift v0.val)*ce (e.1^k0)=ce r0a.1:=h1
   rw [br,lift_eq,lift_eq] at h2
   have u5:IsLocalization.Away.lift (i4 0 0 (d 0 a) (d 0 b)) q1 v0.val*ce (e.1^k0)=ce r0a.1:=h2
   exact bj (cf (bo k0 (u3▸q9))) (u4.trans u5.symm)
 · obtain⟨v0,q3⟩:=jb 3 3 (d 3 a) (q0 3 a) (d 3 b) (q0 3 b) (uX 3 a 3 b)
   let e:A0:=d 3 a*d 3 b
   have u3:g a*g b=e.1:=by rw [hg a,hg b];rfl
   have q9:g a*g b≠0:=bn (q2 a) (q2 b)
   let _ : aV A0 (Away (g a*g b)):=((H cc (Away (g a*g b))).comp cl.val.toRingHom).toAlgebra
   let lift:Away e→+*Away (g a*g b):=
    IsLocalization.Away.lift e (show IsUnit (H A0 (Away (g a*g b)) e) from
      show IsUnit (H cc (Away (g a*g b)) e.1) by
       rw [←u3];exact O (g a*g b))
   refine⟨Units.map lift.toMonoidHom v0,?_⟩
   apply (jj 3).injective;rw [ad,←q3]
   let _ : aV (eA 3 3) cd:=(e6 3 3).toRingHom.toAlgebra
   have q5:e6 3 3 (i4 3 3 (d 3 a) (d 3 b))≠0:=by
    rw [i5];exact bn (i2 3 (q0 3 a)) (i2 3 (q0 3 b))
   have q1:IsUnit (H (eA 3 3) cd (i4 3 3 (d 3 a) (d 3 b))):=mk0 _ q5
   obtain⟨⟨r3,_,k3,rfl⟩,q6⟩:=surj (M:=powers (i4 3 3 (d 3 a) (d 3 b))) v0.val
   let v3e:Away e:=v0.val
   have q8:v3e*H A0 (Away e) (e^k3)=H A0 (Away e) r3:=q6
   have h1:=congrArg (jj 3) (congrArg (jl q9) (congrArg lift q8))
   have h2:=congrArg (IsLocalization.Away.lift (i4 3 3 (d 3 a) (d 3 b)) q1) q6
   have u2:∀ r:A0,jj 3 (jl q9 (lift (H A0 (Away e) r)))=d7 3 r.1:=fun r=>by
    rw [show lift (H A0 (Away e) r)=H cc _ r.1 from
      lift_eq e _ r,jm,jk]
   rw [br,br,br,u2 (e^k3),u2 r3] at h1
   have u4:jj 3 (jl q9 (lift v0.val))*d7 3 (e.1^k3)=d7 3 r3.1:=h1
   rw [br,lift_eq,lift_eq] at h2
   have u5:IsLocalization.Away.lift (i4 3 3 (d 3 a) (d 3 b)) q1 v0.val*d7 3 (e.1^k3)=d7 3 r3.1:=h2
   have hpe:d7 3 (e.1^k3)≠0:=by rw [bv];exact bo k3 q5
   exact bj hpe (u4.trans u5.symm)
lemma jp
  (ι : Fin 4->Type) [∀ i,aI (ι i)]
  (d:∀ i,ι i->dY i) (q6:∀ i a,d i a≠0)
  (u9:∀ i,span (range (d i)) = ⊤)
  (uX:∀ i (a : ι i) j (b : ι j),(fy.presheaf.obj (op (iZ i (d i a)⊓iZ j (d j b))))ˣ)
  (i:Fin 4) (hi:i=0∨i=3)
  (g : ι i->cc) (hg:∀ a,g a=(match i,hi,d i a with
    | 0,_,x=>x | 3,_,x=>x
    | 1,h,_=>False.elim (h.elim (fun e=>nomatch e) (fun e=>nomatch e))
    | 2,h,_=>False.elim (h.elim (fun e=>nomatch e) (fun e=>nomatch e))).1)
  (q5:∀ a,g a≠0)
  (w:∀ a,(Away (g a))ˣ)
  (hw:∀ a b,(jj i).symm
      (i7 i i (d i a) (q6 i a) (d i b) (q6 i b) (uX i a i b).val) =
    jl (q5 b) (w b).val*(jl (q5 a) (w a).val)⁻¹) :
  ∃(a0 : ι i) (q1:cj (g a0)≠0) (lam:ℂˣ),
    let KT:=aR (aO ℂ)
    let q2:=H (aO ℂ) KT
    let _ : aV cc KT:=(q2.comp ck.toRingHom).toAlgebra
    IsLocalization.Away.lift (R:=cc) (S:=Away (g a0)) (g a0)
      (show IsUnit (H cc KT (g a0)) from mk0 (q2 (ck (g a0))) (by
        have heq:cj (g a0)=ck (g a0):=by rw [hg a0];rcases hi with rfl | rfl <;> exact (d _ a0).2
        rw [←heq];exact fun h=>q1 ((aQ (aO ℂ) KT) (by rwa [bx]))))
      (w a0).val =
    H ℂ KT lam.val *
      (let _ : aV cc KT:=(q2.comp cj.toRingHom).toAlgebra
       IsLocalization.Away.lift (R:=cc) (S:=Away (g a0)) (g a0)
        (show IsUnit (H cc KT (g a0)) from mk0 (q2 (cj (g a0)))
          (fun h=>q1 ((aQ (aO ℂ) KT) (by rwa [bx]))))
        (w a0).val):=by
 classical
 let KT:=aR (aO ℂ)
 let q2:aO ℂ→+*KT:=H (aO ℂ) KT
 let k4:∀ i,ι i->∀ j,ι j->cd:=fun i a j b=>i7 i j (d i a) (q6 i a) (d j b) (q6 j b) (uX i a j b).val
 let z7:∀(i:Fin 4),i=0∨i=3->dY i->A0
  | 0,_,x=>x
  | 3,_,x=>x
  | 1,h,_=>False.elim (h.elim (fun e=>nomatch e) (fun e=>nomatch e))
  | 2,h,_=>False.elim (h.elim (fun e=>nomatch e) (fun e=>nomatch e))
 have w7:∀{p:aO ℂ},p≠0->q2 p≠0:=fun hp h0=>hp ((aQ (aO ℂ) KT) (by rwa [bx]))
 let z8:∀{x:cc},cj x≠0->Away x→+*KT:=fun {x} hx=>
  let _ : aV cc KT:=(q2.comp cj.toRingHom).toAlgebra
  IsLocalization.Away.lift (R:=cc) (S:=Away x) x
    (show IsUnit (H cc KT x) from mk0 (q2 (cj x)) (w7 hx))
 let z9:∀{x:cc},ck x≠0->Away x→+*KT:=fun {x} hx=>
  let _ : aV cc KT:=(q2.comp ck.toRingHom).toAlgebra
  IsLocalization.Away.lift (R:=cc) (S:=Away x) x
    (show IsUnit (H cc KT x) from mk0 (q2 (ck x)) (w7 hx))
 have u6:∀(i:Fin 4) (hi:i=0∨i=3)
    (g : ι i->cc) (hg:∀ a,g a=(z7 i hi (d i a)).1) (q5:∀ a,g a≠0)
    (w:∀ a,(Away (g a))ˣ)
    (hw:∀ a b,(jj i).symm (k4 i a i b) =jl (q5 b) (w b).val*(jl (q5 a) (w a).val)⁻¹),
    ∃(a0 : ι i) (q1:cj (g a0)≠0) (lam:ℂˣ),
      z9 (by
             have :cj (g a0)=ck (g a0):=hg a0▸(z7 i hi (d i a0)).2
             rwa [←this]) (w a0).val =
        H ℂ KT lam.val*z8 q1 (w a0).val:=by
  intro i hi g hg q5 w hw
  have q0:∀ a,cj (g a)=ck (g a):=fun a=>by
    rw [hg a];rcases hi with rfl | rfl <;> exact (d _ a).2
  have u7:span (range fun a=>cj (g a)) = ⊤:=by
    rw [eq_top_iff_one]
    have h1:(1:A0)∈span (range fun a=>(⟨g a,q0 a⟩: A0)):=by
      rcases hi with rfl | rfl
      · have hs:(range fun a=>(⟨g a,q0 a⟩: A0))=range (d 0):=by
          ext x;exact⟨fun ⟨a,ha⟩=>⟨a,(Subtype.ext (hg a)).symm.trans ha⟩,
           fun ⟨a,ha⟩=>⟨a,(Subtype.ext (hg a)).trans ha⟩⟩
        rw [hs];change (1:dY 0)∈span (range (d 0))
        rw [u9 0];exact mem_top
      · have hs:(range fun a=>(⟨g a,q0 a⟩: A0))=range (d 3):=by
          ext x;exact⟨fun ⟨a,ha⟩=>⟨a,(Subtype.ext (hg a)).symm.trans ha⟩,
           fun ⟨a,ha⟩=>⟨a,(Subtype.ext (hg a)).trans ha⟩⟩
        rw [hs];change (1:dY 3)∈span (range (d 3))
        rw [u9 3];exact mem_top
    obtain⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp h1
    have hcv:(∑ a∈c.support,cj (c a).1*cj (g a))=1:=by
      have h0:cj (c.sum fun a r=>r • (⟨g a,q0 a⟩: A0)).1=1:=by
        rw [hc];exact bw cj
      rw [←h0,Finsupp.sum,coe_finsetSum,bz]
      exact aC rfl fun a _=>(br cj (c a).1 (g a)).symm
    rw [←hcv];exact sum_mem _ fun a _=>ar _ _ (aq ⟨a,rfl⟩)
  have e0:∃ a0 : ι i,cj (g a0)≠0:=by
    by_contra k5
    have :span (range fun a=>cj (g a))≤⊥:=by
      rw [span_le];rintro _ ⟨a,rfl⟩
      exact Ideal.mem_bot.mpr (Classical.not_not.mp fun h=>k5 ⟨a,h⟩)
    rw [u7,top_le_iff] at this
    exact bq (Ideal.mem_bot.mp (this▸mem_top))
  obtain⟨a0,q1⟩:=e0
  have w1:∀{p:aO ℂ},p≠0->q2 p≠0:=fun hp h0=>hp ((aQ (aO ℂ) KT) (by rwa [bx]))
  let _ :=@w1
  let q3:∀{x:cc},cj x≠0->Away x→+*KT:=fun hx=>z8 hx
  let q4:∀{x:cc},cj x≠0->cj x=ck x->Away x→+*KT:=
    fun hx z0=>z9 (z0▸hx)
  have u2:∀{x:cc} (hx:cj x≠0) (v:(Away x)ˣ),
      q3 hx v.val≠0:=fun hx v=>
    bf (by rw [←br,v.val_inv,bw])
  have w2:∀{x:cc} (hx:cj x≠0) (z0:cj x=ck x)
      (v:(Away x)ˣ),q4 hx z0 v.val≠0:=fun hx z0 v=>
    bf (by rw [←br,v.val_inv,bw])
  let w6:KT:=q4 q1 (q0 a0) (w a0).val*(q3 q1 (w a0).val)⁻¹
  have q7:∀{x:cc} (hx:cj x≠0) (p:cc),
      q3 hx (H cc (Away x) p)=q2 (cj p):=fun {x} hx p=>by
    let _ : aV cc KT:=(q2.comp cj.toRingHom).toAlgebra
    exact lift_eq (R:=cc) (S:=Away x) x
      (show IsUnit (H cc KT x) from mk0 (q2 (cj x)) (w7 hx)) p
  have q8:∀{x:cc} (hx:cj x≠0) (z0:cj x=ck x) (p:cc),
      q4 hx z0 (H cc (Away x) p)=q2 (ck p):=fun {x} hx z0 p=>by
    let _ : aV cc KT:=(q2.comp ck.toRingHom).toAlgebra
    exact lift_eq (R:=cc) (S:=Away x) x
      (show IsUnit (H cc KT x) from mk0 (q2 (ck x)) (w7 (z0▸hx))) p
  have u0:∀{x:cc} (hx:x≠0) {q₁ q₂:Away x},
      jl hx q₁=jl hx q₂->q₁=q₂:=fun {x} hx {q₁ q₂} hq=>by
    suffices h0:q₁-q₂=0 from sub_eq_zero.mp h0
    obtain⟨⟨p,_,m,rfl⟩,hp⟩:=surj (powers x) (q₁-q₂)
    have hc:=congrArg (jl hx) hp
    rw [br,bt,hq,bN,bG,jm] at hc
    have hp0:p=0:=(aQ cc cd) (hc.symm.trans (bx ce).symm)
    rw [hp0,bx] at hp
    let ym:powers x:=⟨x^m,m,rfl⟩
    exact (map_units (Away x) ym).mul_left_inj.mp
      ((hp:(q₁-q₂)*H cc (Away x) ym.1=0).trans (bG _).symm)
  have w0:∀(b : ι i) (hb:cj (g b)≠0),
      w6=q4 hb (q0 b) (w b).val*(q3 hb (w b).val)⁻¹:=fun b hb=>by
    obtain⟨uab,z1⟩:=jo ι d q6 uX i hi g hg q5 a0 b
    have u1:g a0*g b≠0:=bn (q5 a0) (q5 b)
    have u3:cj (g a0*g b)≠0:=by rw [br];exact bn q1 hb
    have q9:cj (g a0*g b)=ck (g a0*g b):=by rw [br,br,q0,q0]
    have e1:∃(k:ℕ) (rA:A0),
        uab.val*H cc (Away (g a0*g b)) ((g a0*g b)^k) =H cc (Away (g a0*g b)) rA.1:=by
      rcases hi with rfl | rfl
      · obtain⟨v0,w3⟩:=jb 0 0 (d 0 a0) (q6 0 a0) (d 0 b) (q6 0 b) (uX 0 a0 0 b)
        obtain⟨⟨rA,_,k,rfl⟩,k6⟩:=surj (M:=powers (i4 0 0 (d 0 a0) (d 0 b))) v0.val
        refine⟨k,rA,u0 u1 ?_⟩
        rw [br,jm,jm,z1]
        have hid:(jj 0).symm (k4 0 a0 0 b)=k4 0 a0 0 b:=by
          apply (jj 0).injective
          rw [ad]
          exact (a6 (f:=(jj 0).toRingHom) (g:=RingHom.id cd)
           (a9 (aT cc) (a7 fun p=>
            (jk 0 p).trans (ac (f:=d7 0)
              (g:=aF ℂ cc cd)
              (aB fun c=>by fin_cases c <;> simp [d7]) p))) _).symm
        rw [hid];dsimp only [k4];rw [←w3]
        let _ : aV (eA 0 0) cd:=(e6 0 0).toRingHom.toAlgebra
        have he0:e6 0 0 (i4 0 0 (d 0 a0) (d 0 b))≠0:=by
          rw [i5];exact bn (i2 0 (q6 0 a0)) (i2 0 (q6 0 b))
        have hc:=congrArg (IsLocalization.Away.lift (i4 0 0 (d 0 a0) (d 0 b)) (mk0 _ he0)) k6
        rw [br,lift_eq,lift_eq] at hc
        have k7:ce ((g a0*g b)^k)=e6 0 0 (i4 0 0 (d 0 a0) (d 0 b)^k):=by
          rw [bv,bv,hg a0,hg b];rfl
        rw [k7];exact hc
      · obtain⟨v0,w3⟩:=jb 3 3 (d 3 a0) (q6 3 a0) (d 3 b) (q6 3 b) (uX 3 a0 3 b)
        obtain⟨⟨rA,_,k,rfl⟩,k6⟩:=surj (M:=powers (i4 3 3 (d 3 a0) (d 3 b))) v0.val
        refine⟨k,rA,u0 u1 ?_⟩
        apply (jj 3).injective
        rw [br,jm,jm,br,z1,ad,jk,jk,←w3]
        let _ : aV (eA 3 3) cd:=(e6 3 3).toRingHom.toAlgebra
        have he3:e6 3 3 (i4 3 3 (d 3 a0) (d 3 b))≠0:=by
          rw [i5];exact bn (i2 3 (q6 3 a0)) (i2 3 (q6 3 b))
        have hc:=congrArg (IsLocalization.Away.lift (i4 3 3 (d 3 a0) (d 3 b)) (mk0 _ he3)) k6
        rw [br,lift_eq,lift_eq] at hc
        have k7:d7 3 ((g a0*g b)^k)=e6 3 3 (i4 3 3 (d 3 a0) (d 3 b)^k):=by
          rw [bv,bv,hg a0,hg b];rfl
        rw [k7];exact hc
    obtain⟨k,rA,heq_p⟩:=e1
    have w8:q3 u3 uab.val=q4 u3 q9 uab.val:=by
      apply bj (w1 (p:=cj (g a0*g b)^k) (bo k u3))
      have c1:=congrArg (q3 u3) heq_p
      have c2:=congrArg (q4 u3 q9) heq_p
      rw [br,q7 u3,q7 u3,bv cj] at c1
      rw [br,q8 u3 q9,q8 u3 q9,bv ck,←q9,←rA.2] at c2
      exact c1.trans c2.symm
    let iL:Away (g a0)→+*Away (g a0*g b):=
      IsLocalization.Away.lift (g a0) (bh
        (by rw [←br];exact O (g a0*g b)))
    let iR:Away (g b)→+*Away (g a0*g b):=
      IsLocalization.Away.lift (g b) (bi
        (by rw [←br];exact O (g a0*g b)))
    have z2:(jl u1).comp iL=jl (q5 a0):=
      a9 (powers (g a0)) (a7 fun p=>by
        simp only [a5,iL,lift_eq,jm])
    have z3:(jl u1).comp iR=jl (q5 b):=
      a9 (powers (g b)) (a7 fun p=>by
        simp only [a5,iR,lift_eq,jm])
    have e2:uab.val*iL (w a0).val=iR (w b).val:=u0 u1 (by
      have k8:jl (q5 a0) (w a0).val≠0:=bf (by rw [←br,(w a0).val_inv,bw])
      rw [br,show jl u1 (iL (w a0).val)=jl (q5 a0) (w a0).val from a6 z2 (w a0).val,
        show jl u1 (iR (w b).val)=jl (q5 b) (w b).val from a6 z3 (w b).val,
        z1,hw a0 b,bB,bm k8,bD])
    have k0:(q3 u3).comp iL=q3 q1:=
      a9 (powers (g a0)) (a7 fun p=>by
        simp only [a5,iL,lift_eq,q7])
    have k1:(q3 u3).comp iR=q3 hb:=
      a9 (powers (g b)) (a7 fun p=>by
        simp only [a5,iR,lift_eq,q7])
    have k2:(q4 u3 q9).comp iL=q4 q1 (q0 a0):=
      a9 (powers (g a0)) (a7 fun p=>by
        simp only [a5,iL,lift_eq,q8])
    have k3:(q4 u3 q9).comp iR=q4 hb (q0 b):=
      a9 (powers (g b)) (a7 fun p=>by
        simp only [a5,iR,lift_eq,q8])
    have n2:=congrArg (q3 u3) e2
    have n3:=congrArg (q4 u3 q9) e2
    rw [br,show q3 u3 (iL (w a0).val)=q3 q1 (w a0).val from a6 k0 _,
      show q3 u3 (iR (w b).val)=q3 hb (w b).val from a6 k1 _] at n2
    rw [br,show q4 u3 q9 (iL (w a0).val)=q4 q1 (q0 a0) (w a0).val from a6 k2 _,
      show q4 u3 q9 (iR (w b).val)=q4 hb (q0 b) (w b).val from a6 k3 _,←w8] at n3
    have n4:=u2 u3 uab;have k9:=u2 q1 (w a0)
    dsimp only [w6];apply bj (bn n4 k9)
    rw [←n2,←n3,inv_mul_cancel_right₀ (bn n4 k9)]
    calc
     q4 q1 (q0 a0) (w a0).val*(q3 q1 (w a0).val)⁻¹*(q3 u3 uab.val*q3 q1 (w a0).val)
        = q4 q1 (q0 a0) (w a0).val*((q3 q1 (w a0).val)⁻¹*q3 q1 (w a0).val)*q3 u3 uab.val:=by ring
      _ = q3 u3 uab.val*q4 q1 (q0 a0) (w a0).val:=by rw [bm k9];ring
  have w9:w6≠0:=bn (w2 q1 (q0 a0) (w a0)) (bp (u2 q1 (w a0)))
  have u4:∀ z:KT,z=w6∨z=w6⁻¹->∃ p:aO ℂ,q2 p=z:=fun z hz=>
    gS (fun b=>cj (g b)) u7 z fun b=>by
      by_cases hb:cj (g b)=0
      · exact⟨1,0,by rw [hb,pow_one,bx,bF]⟩
      · have w4:∀ q:Away (g b),∃(k:ℕ) (p:aO ℂ),
           q3 hb q*q2 (cj (g b)^k)=q2 p:=fun q=>by
          obtain⟨⟨r,_,k,rfl⟩,hr⟩:=surj (powers (g b)) q
          refine⟨k,cj r,?_⟩
          have hc:=congrArg (q3 hb) hr
          rwa [br,q7 hb,q7 hb,bv cj] at hc
        have w5:∀ q:Away (g b),∃(k:ℕ) (p:aO ℂ),
           q4 hb (q0 b) q*q2 (cj (g b)^k)=q2 p:=fun q=>by
          obtain⟨⟨r,_,k,rfl⟩,hr⟩:=surj (powers (g b)) q
          refine⟨k,ck r,?_⟩
          have hc:=congrArg (q4 hb (q0 b)) hr
          rwa [br,q8 hb (q0 b),q8 hb (q0 b),bv ck,←q0 b] at hc
        rcases hz with rfl | rfl
        · obtain⟨k₂,p2,u8⟩:=w5 (w b).val
          obtain⟨k₁,p1,u5⟩:=w4 (w b).inv
          have z4:(q3 hb (w b).val)⁻¹=q3 hb (w b).inv:=bg (by rw [←br,(w b).val_inv,bw])
          refine⟨k₂+k₁,p2*p1,?_⟩
          change w6*q2 (cj (g b)^(k₂+k₁))=q2 (p2*p1)
          rw [w0 b hb,z4,bJ,br,br,
           show q4 hb (q0 b) (w b).val*q3 hb (w b).inv *
              (q2 (cj (g b)^k₂)*q2 (cj (g b)^k₁)) =
            (q4 hb (q0 b) (w b).val*q2 (cj (g b)^k₂)) * (q3 hb (w b).inv*q2 (cj (g b)^k₁)) by ring,u8,u5]
        · obtain⟨k₁,p1,u5⟩:=w4 (w b).val
          obtain⟨k₂,p2,u8⟩:=w5 (w b).inv
          have z4:(q4 hb (q0 b) (w b).val)⁻¹=q4 hb (q0 b) (w b).inv:=bg (by rw [←br,(w b).val_inv,bw])
          refine⟨k₁+k₂,p1*p2,?_⟩
          change w6⁻¹*q2 (cj (g b)^(k₁+k₂))=q2 (p1*p2)
          rw [w0 b hb,bO,bP,z4,bJ,br,br,
           show q3 hb (w b).val*q4 hb (q0 b) (w b).inv *
              (q2 (cj (g b)^k₁)*q2 (cj (g b)^k₂)) =
            (q3 hb (w b).val*q2 (cj (g b)^k₁)) * (q4 hb (q0 b) (w b).inv*q2 (cj (g b)^k₂)) by ring,u5,u8]
  obtain⟨p1,u5⟩:=u4 w6 (Or.inl rfl)
  obtain⟨p2,u8⟩:=u4 w6⁻¹ (Or.inr rfl)
  have n0:p1*p2=1:=(aQ (aO ℂ) KT) (by
    rw [br,bw,u5,u8,bl w9])
  have huP:IsUnit p1:=isUnit_iff_exists_inv.mpr ⟨p2,n0⟩
  obtain⟨lam,z5,n1⟩:=Polynomial.isUnit_iff.mp huP
  refine⟨a0,q1,z5.unit,?_⟩
  have z6:q4 q1 (q0 a0) (w a0).val*(q3 q1 (w a0).val)⁻¹=H ℂ KT lam:=by
    change w6 = _;rw [←u5,←n1];rfl
  change q4 q1 (q0 a0) (w a0).val=H ℂ KT lam*q3 q1 (w a0).val
  rw [←z6,bB,bm (u2 q1 (w a0)),bD]
 exact u6 i hi g hg q5 w hw
lemma jq {K:Type} [Field K]
  (l0 l3 c3 x p0 pu g3 p3 g0 e0:K) (nPos nNeg kw0 kw3 ku:ℕ) (n3:ℤ)
  (hn:n3=(nPos:ℤ)-(nNeg:ℤ))
  (he1:p0*pu*(c3*x^nPos)*g3^kw3 =p3*g0^kw0*e0^ku*x^nNeg)
  (he2:l0*p0*pu*(c3*(x^2)^nPos)*g3^kw3 =l3*p3*g0^kw0*e0^ku*(x^2)^nNeg)
  (h1:p0≠0) (h2:pu≠0) (h3:c3≠0) (hx:x≠0) (h4:g3^kw3≠0) :
  l3=l0*x^n3:=by
 have q0:l0*x^nPos*(p0*pu*(c3*x^nPos)*g3^kw3) =
    l3*x^nNeg*(p3*g0^kw0*e0^ku*x^nNeg):=by
  calc
   l0*x^nPos*(p0*pu*(c3*x^nPos)*g3^kw3)
     = l0*p0*pu*(c3*(x^2)^nPos)*g3^kw3:=by ring
    _ = l3*p3*g0^kw0*e0^ku*(x^2)^nNeg:=he2
    _ = l3*x^nNeg*(p3*g0^kw0*e0^ku*x^nNeg):=by ring
 rw [←he1] at q0
 have hne:p0*pu*(c3*x^nPos)*g3^kw3≠0:=bn (bn (bn h1 h2) (bn h3 (bo nPos hx))) h4
 have q1:=bj hne q0
 rw [hn,zpow_sub₀ hx,bQ,bQ]
 field_simp;linear_combination -q1
lemma jr {R K:Type} [aU R] [Field K] (φ : R→+*K) (d p:R)
  (w:Away d) (k:ℕ)
  (hm:w*H R (Away d) (d^k)=H R (Away d) p)
  (hd : φ d≠0) :
  (let _ : aV R K:=φ.toAlgebra
   IsLocalization.Away.lift d (show IsUnit (H R K d) from mk0 (φ d) hd) w) * φ (d^k) = φ p:=by
 let _ : aV R K:=φ.toAlgebra
 have hc:=congrArg (IsLocalization.Away.lift d
  (show IsUnit (H R K d) from mk0 (φ d) hd)) hm
 rwa [br,lift_eq,lift_eq] at hc
lemma js {R:Type} [aU R] (d p:R)
  (u:(Away d)ˣ) (k:ℕ)
  (hm:u.val*H R (Away d) (d^k)=H R (Away d) p) :
  ∃(q:R) (m:ℕ),d^m=p*q:=by
 obtain⟨⟨q,_,l,rfl⟩,hq⟩:=surj (M:=powers d) u.inv
 have q0:H R (Away d) (d^(k+l)) =
   H R (Away d) (p*q):=by
  rw [br,←hm,←hq,bJ,br,
   show u.val*H R (Away d) (d^k) *
     (u.inv*H R (Away d) (d^l)) =
    (u.val*u.inv)*(H R (Away d) (d^k) * H R (Away d) (d^l)) by ring,
   u.val_inv,bE]
 obtain⟨⟨_,r,rfl⟩,hr⟩:=(IsLocalization.eq_iff_exists (powers d) _).mp q0
 exact⟨q*d^r,r+(k+l),by dsimp only at hr;rw [bJ];linear_combination hr⟩
lemma jt :
  let q4:=H (aO ℂ) (aR (aO ℂ))
  ∃(q0:dg→+*aR (aO ℂ))
   (q1:aR (aO ℂ)→+*aR (aO ℂ)),
   (∀ p:aO ℂ,q0 (H (aO ℂ) dg p)=q4 p)∧
   q1.comp q0=q0.comp dI.toRingHom∧
   (∀ c:ℂ,q1 (H ℂ (aR (aO ℂ)) c) =H ℂ (aR (aO ℂ)) c):=by
 let KT:=aR (aO ℂ)
 let q4:aO ℂ→+*KT:=H (aO ℂ) KT
 have q7:q4 Polynomial.X≠0:=fun h=>bb
  ((aQ (aO ℂ) KT) (by rwa [bx]))
 let q0:dg→+*KT:=IsLocalization.Away.lift (Polynomial.X:aO ℂ)
  (mk0 (q4 Polynomial.X) q7)
 have q5:Injective q0:=fun q₁ q₂ hq=>by
  suffices h0:q₁-q₂=0 from sub_eq_zero.mp h0
  obtain⟨⟨p,_,m,rfl⟩,hp⟩:=surj (M:=powers (Polynomial.X:aO ℂ)) (q₁-q₂)
  have hc:=congrArg q0 hp
  rw [br,bt,hq,bN,bG,lift_eq] at hc
  have hp0:p=0:=(aQ (aO ℂ) KT) (hc.symm.trans (bx q4).symm)
  rw [hp0,bx] at hp
  let ym:powers (Polynomial.X:aO ℂ):=⟨Polynomial.X^m,m,rfl⟩
  exact (map_units dg ym).mul_left_inj.mp
   ((hp:(q₁-q₂)*H (aO ℂ) dg ym.1=0).trans (bG _).symm)
 have q2:Injective
   (q0.comp (dI.toRingHom.comp (H (aO ℂ) dg))):=
  (injective_iff_map_eq_zero _).mpr fun y0 h0=>by
   let y : {p:aO ℂ // True}:=⟨y0,trivial⟩
   have h1:dI (H (aO ℂ) dg y.1)=0:=q5 (h0.trans (bx q0).symm)
   have h2:H (aO ℂ) dg y.1=0:=by
    have hX:=mul_invSelf (S:=dg) (Polynomial.X:aO ℂ)
    have hti:dI (invSelf (S:=dg) (Polynomial.X:aO ℂ)) =
      H (aO ℂ) dg Polynomial.X:=by
     have hc:=congrArg dI hX
     rw [br,bw,show dI (H (aO ℂ) dg Polynomial.X) =
      invSelf (S:=dg) (Polynomial.X:aO ℂ) by
      simp [dI,cY]] at hc
     linear_combination (H (aO ℂ) dg Polynomial.X)*hc -
      dI (invSelf (S:=dg) (Polynomial.X:aO ℂ))*hX
    have q8:dI (dI (H (aO ℂ) dg y.1)) =
      H (aO ℂ) dg y.1:=
     ac (f:=(dI.comp dI).comp (aF ℂ (aO ℂ) dg))
      (g:=aF ℂ (aO ℂ) dg)
      (Polynomial.algHom_ext (by
       change dI (dI (H (aO ℂ) dg Polynomial.X)) =H (aO ℂ) dg Polynomial.X
       rw [show dI (H (aO ℂ) dg Polynomial.X) =
        invSelf (S:=dg) (Polynomial.X:aO ℂ) by
        simp [dI,cY],hti])) y.1
    have :=congrArg dI h1;rwa [q8,bx] at this
   exact ba dg
    (Submonoid.powers_le.mpr (bd bb))
    (h2.trans (bx _).symm)
 let q1:KT→+*KT:=IsFractionRing.lift (A:=aO ℂ) (K:=KT)
  (g:=q0.comp (dI.toRingHom.comp (H (aO ℂ) dg))) q2
 have q3:q1.comp q0=q0.comp dI.toRingHom:=
  a9 (powers Polynomial.X) (a7 fun p=>by
   change q1 (q0 (H (aO ℂ) dg p)) =q0 (dI (H (aO ℂ) dg p))
   rw [show q0 (H (aO ℂ) dg p)=H (aO ℂ) KT p from
    lift_eq (R:=aO ℂ) (S:=dg) Polynomial.X _ p]
   exact lift_algebraMap (K:=KT) q2 p)
 have q6:∀ c:ℂ,q1 (H ℂ KT c)=H ℂ KT c:=fun c=>by
  change q1 (H (aO ℂ) KT (Polynomial.C c))=q4 (Polynomial.C c)
  rw [lift_algebraMap (K:=KT) q2];simp only [a5]
  change q0 (dI (H ℂ dg c)) = _
  rw [dI.commutes c]
  exact lift_eq (Polynomial.X:aO ℂ) _ (Polynomial.C c)
 exact⟨q0,q1,
  fun p=>lift_eq (Polynomial.X:aO ℂ) _ p,
  q3,q6⟩
lemma ju (d0:dY 0) (h0:d0≠0) (d3:dY 3) (h3:d3≠0)
  (ux:(fy.presheaf.obj (op (iZ 0 d0⊓iZ 3 d3)))ˣ) :
  ∃(pu qu:dm) (ku mu:ℕ),
   i7 0 3 d0 h0 d3 h3 ux.val * φ03 ((i4 0 3 d0 d3:dm).1^ku) = φ03 pu.1∧
   (i4 0 3 d0 d3:dm).1^mu=pu.1*qu.1:=by
 obtain⟨u03,q0⟩:=jb 0 3 d0 h0 d3 h3 ux
 obtain⟨⟨pu,_,ku,rfl⟩,q1⟩:=surj (M:=powers (i4 0 3 d0 d3)) u03.val
 obtain⟨qu,mu,hmu⟩:=js (i4 0 3 d0 d3) pu u03 ku q1
 refine⟨pu,qu,ku,mu,?_,congrArg (fun x:dm=>x.1) hmu⟩
 rw [←q0]
 let _ : aV (eA 0 3) cd:=(e6 0 3).toRingHom.toAlgebra
 have he:e6 0 3 (i4 0 3 d0 d3)≠0:=by
  rw [i5];exact bn (i2 0 h0) (i2 3 h3)
 have hc:=congrArg (IsLocalization.Away.lift (i4 0 3 d0 d3) (mk0 _ he)) q1
 rwa [br,lift_eq,lift_eq] at hc
lemma jv (pw0 pw3 g0a g3b:cc) (pu1 e031:df)
   (w0f w3f uf:cd) (c3:ℂ) (n3:ℤ) (nPos nNeg kw0 kw3 ku:ℕ)
   (hn:n3=(nPos:ℤ)-(nNeg:ℤ))
   (hwa:w0f≠0) (hu:uf≠0)
   (q2:w0f*ce (g0a^kw0)=ce pw0)
   (q3:w3f*d7 3 (g3b^kw3)=d7 3 pw3)
   (q4:uf * φ03 (e031^ku) = φ03 pu1)
   (ht:H ℂ cd c3*(ce v2)^n3=w3f*w0f⁻¹*uf⁻¹) :
   H cc df pw0*pu1 *
     (H ℂ df c3*H cc df (v2^nPos)) *
     dG (H cc df (g3b^kw3)) =
    dG (H cc df pw3) * H cc df (g0a^kw0)*e031^ku*H cc df (v2^nNeg):=by
 have q0:Injective φ03:=fun q₁ q₂ hq=>by
   suffices h0:q₁-q₂=0 from sub_eq_zero.mp h0
   obtain⟨⟨p,_,m,rfl⟩,hp⟩:=surj (powers v2) (q₁-q₂)
   have hc:=congrArg φ03 hp
   rw [br,bt,hq,bN,bG] at hc
   have hp0:p=0:=(aQ cc cd)
    (((ix p).symm.trans hc.symm).trans (bx ce).symm)
   rw [hp0,bx] at hp
   exact (map_units df (⟨v2^m,m,rfl⟩: powers v2)).mul_left_inj.mp
    (hp.trans (bG _).symm)
 apply q0
 have q1:w0f*uf*(H ℂ cd c3*(ce v2)^nPos) =
    w3f*(ce v2)^nNeg:=by
   have hv2:ce v2≠0:=cf ci
   rw [hn,zpow_sub₀ hv2,bQ,bQ] at ht
   field_simp at ht ⊢;linear_combination ht
 have hcc : φ03 (H ℂ df c3)=H ℂ cd c3:=φ03.commutes c3
 simp only [br,bv,ix,iy,hcc]
 simp only [bv] at q2 q3 q4
 calc
  ce pw0 * φ03 pu1*(H ℂ cd c3*ce v2^nPos)*d7 3 g3b^kw3
    = (w0f*uf*(H ℂ cd c3*ce v2^nPos)) *
      (ce g0a^kw0 * φ03 e031^ku*d7 3 g3b^kw3):=by
     rw [←q2,←q4];ring
   _ = d7 3 pw3*ce g0a^kw0 * φ03 e031^ku*ce v2^nNeg:=by
     rw [q1,←q3];ring
lemma jw
  (pw0 pw3 g0a g3b:cc) (pu1 qu1 e031:df)
  (lam0 lam3:ℂˣ) (c3:ℂ) (n3:ℤ) (nPos nNeg kw0 kw3 ku mu:ℕ)
  (q7:n3=(nPos:ℤ)-(nNeg:ℤ))
  (q5:H cc df pw0*pu1 *
    (H ℂ df c3*H cc df (v2^nPos)) *
    dG (H cc df (g3b^kw3)) =
   dG (H cc df pw3) * H cc df (g0a^kw0)*e031^ku*H cc df (v2^nNeg))
  (u8:dh pu1=di pu1) (u3:dh e031=di e031)
  (q8:e031=H cc df g0a*dG (H cc df g3b))
  (hmu:e031^mu=pu1*qu1)
  (u9:cj g0a=ck g0a) (w0:cj g3b=ck g3b)
  (ha0:cj g0a≠0) (w9:cj g3b≠0) (w6:c3≠0)
  (q9:H (aO ℂ) (aR (aO ℂ)) (ck pw0) =
   H ℂ (aR (aO ℂ)) lam0.val * H (aO ℂ) (aR (aO ℂ)) (cj pw0))
  (u0:H (aO ℂ) (aR (aO ℂ)) (ck pw3) =
   H ℂ (aR (aO ℂ)) lam3.val * H (aO ℂ) (aR (aO ℂ)) (cj pw3))
  (u4:H (aO ℂ) (aR (aO ℂ)) (cj pw0)≠0) :
  n3=0:=by
 let KT:=aR (aO ℂ)
 let q0:aO ℂ→+*KT:=H (aO ℂ) KT
 have w7:q0 Polynomial.X≠0:=fun h=>bb
  ((aQ (aO ℂ) KT) (by rwa [bx]))
 obtain⟨laurToKT,tauKT,q2,q1,u1⟩:=jt
 have q3:∀ p:cc,laurToKT (dh (H cc df p))=q0 (cj p):=
  fun p=>by rw [dj,q2]
 have q6:∀ p:cc,laurToKT (di (H cc df p))=q0 (ck p):=
  fun p=>by rw [dk,q2]
 have q4:∀ p:cc,laurToKT (dh (dG (H cc df p))) =
   tauKT (q0 (cj p)):=fun p=>by
  rw [dJ];exact (a6 q1 _).symm.trans (congrArg tauKT (q3 p))
 have u2:∀ p:cc,laurToKT (di (dG (H cc df p))) =
   tauKT (q0 (ck p)):=fun p=>by
  rw [dK];exact (a6 q1 _).symm.trans (congrArg tauKT (q6 p))
 have w1:laurToKT (dh pu1)≠0:=by
  have u5:laurToKT (dh e031)≠0:=by
   rw [q8,br,br,q3,q4]
   refine bn (fun h=>ha0 ((aQ (aO ℂ) KT) (by rwa [bx])))
    (fun h=>w9 ((aQ (aO ℂ) KT) ?_))
   rw [bx];exact tauKT.injective (h.trans (bx tauKT).symm)
  have h1:=congrArg (fun x:df=>laurToKT (dh x)) hmu
  rw [bv,bv,br,br] at h1
  exact fun h0=>bo mu u5 (by rw [h1,h0,bG])
 have w2:H ℂ KT c3≠0:=fun h=>w6
  ((H ℂ KT).injective (h.trans (bx _).symm))
 have u6:tauKT (q0 (cj g3b))^kw3≠0:=bo kw3 fun h=>
  w9 ((aQ (aO ℂ) KT)
   (by rw [bx];exact tauKT.injective (h.trans (bx tauKT).symm)))
 have w3:laurToKT (dh (H ℂ df c3))=H ℂ KT c3:=by
  rw [dh.commutes];exact q2 (Polynomial.C c3)
 have w4:laurToKT (di (H ℂ df c3))=H ℂ KT c3:=by
  rw [di.commutes];exact q2 (Polynomial.C c3)
 have w8:laurToKT (di pu1)=laurToKT (dh pu1):=congrArg laurToKT u8.symm
 have u7:laurToKT (di e031)=laurToKT (dh e031):=congrArg laurToKT u3.symm
 have z0:=congrArg (fun x=>laurToKT (dh x)) q5
 have z1:=congrArg (fun x=>laurToKT (di x)) q5
 simp only [br,bv,q3,q4,w3,
  show cj v2=Polynomial.X from cp _ _ _] at z0
 have w5:H ℂ KT lam0.val*q0 (cj pw0)*laurToKT (dh pu1) *
    (H ℂ KT c3*(q0 Polynomial.X^2)^nPos)*tauKT (q0 (cj g3b))^kw3 =
   H ℂ KT lam3.val*tauKT (q0 (cj pw3)) * q0 (cj g0a)^kw0*laurToKT (dh e031)^ku*(q0 Polynomial.X^2)^nNeg:=by
  have h0:q0 (ck pw0)=H ℂ KT lam0.val*q0 (cj pw0):=q9
  have h3:tauKT (q0 (ck pw3))=H ℂ KT lam3.val*tauKT (q0 (cj pw3)):=by
   change tauKT (H (aO ℂ) (aR (aO ℂ)) (ck pw3)) = _
   rw [u0,br,u1]
  simp only [br,bv,q6,u2,w4,w8,u7,
   show ck v2=Polynomial.X^2 from cp _ _ _,
   ←u9,←w0,h0,h3] at z1
  exact z1
 exact @gM lam3 lam0 n3 (jq
  (H ℂ KT lam0.val) (H ℂ KT lam3.val) (H ℂ KT c3)
  (q0 Polynomial.X) (q0 (cj pw0)) (laurToKT (dh pu1))
  (tauKT (q0 (cj g3b))) (tauKT (q0 (cj pw3)))
  (q0 (cj g0a)) (laurToKT (dh e031))
  nPos nNeg kw0 kw3 ku n3 q7 z0 w5
  u4 w1 w2 w7 u6)
lemma jx
 (ι : Fin 4->Type) [∀ i,aI (ι i)] [∀ i,aH (ι i)]
 (d:∀ i,ι i->dY i) (q1:∀ i a,d i a≠0) (u5:∀ i,span (range (d i)) = ⊤)
 (uX:∀ i (a : ι i) j (b : ι j),(fy.presheaf.obj (op (iZ i (d i a)⊓iZ j (d j b))))ˣ)
 (g0 : ι 0->cc) (q6:∀ a,g0 a=(d 0 a).1) (q3:∀ a,g0 a≠0)
 (w0:∀ a,(Away (g0 a))ˣ)
 (hw0:∀ a b,(jj 0).symm (i7 0 0 (d 0 a) (q1 0 a) (d 0 b) (q1 0 b) (uX 0 a 0 b).val) =jl (q3 b) (w0 b).val*(jl (q3 a) (w0 a).val)⁻¹)
 (g3 : ι 3->cc) (q7:∀ b,g3 b=(d 3 b).1) (q4:∀ b,g3 b≠0)
 (q5:∀ b,(Away (g3 b))ˣ)
 (w3:∀ a b,(jj 3).symm (i7 3 3 (d 3 a) (q1 3 a) (d 3 b) (q1 3 b) (uX 3 a 3 b).val) =jl (q4 b) (q5 b).val*(jl (q4 a) (q5 a).val)⁻¹)
 (t03:cd)
 (u0:∀ a b,t03=jj 3 (jl (q4 b) (q5 b).val) *
  (jl (q3 a) (w0 a).val)⁻¹ *
  (i7 0 3 (d 0 a) (q1 0 a) (d 3 b) (q1 3 b) (uX 0 a 3 b).val)⁻¹)
 (c3:ℂˣ) (n3:ℤ) (q9:t03=H ℂ cd c3.val*(ce v2)^n3) :
 n3=0:=by
 let z4:∀ i,ι i->∀ j,ι j->cd:=fun i a j b=>i7 i j (d i a) (q1 i a) (d j b) (q1 j b) (uX i a j b).val
 let KT:=aR (aO ℂ)
 let q0:aO ℂ→+*KT:=H (aO ℂ) KT
 have q2:=jp ι d q1 u5 uX
 obtain⟨a0,u1,lam0,w5⟩:=q2 0 (Or.inl rfl) g0 q6 q3 w0 hw0
 obtain⟨b0,w2,lam3,w6⟩:=q2 3 (Or.inr rfl) g3 q7 q4 q5 w3
 let w7:dm:=i4 0 3 (d 0 a0) (d 3 b0)
 obtain⟨pu,qu,ku,mu,w8,w9⟩:=ju (d 0 a0) (q1 0 a0) (d 3 b0) (q1 3 b0) (uX 0 a0 3 b0)
 obtain⟨⟨pw0,_,kw0,rfl⟩,u6⟩:=surj (powers (g0 a0)) (w0 a0).val
 obtain⟨⟨pw3,_,kw3,rfl⟩,w4⟩:=surj (powers (g3 b0)) (q5 b0).val
 let u7:ℕ:=n3.toNat
 let u8:ℕ:=(-n3).toNat
 have q8:n3=(u7:ℤ)-(u8:ℤ):=by omega
 let z0:df:=H cc df pw0*pu.1 *
  (H ℂ df c3.val*H cc df (v2^u7)) *
  dG (H cc df (g3 b0^kw3))
 let z1:df:=dG (H cc df pw3) * H cc df (g0 a0^kw0)*w7.1^ku*H cc df (v2^u8)
 have u9:z0=z1:=
  jv pw0 pw3 (g0 a0) (g3 b0) pu.1 w7.1
   (jl (q3 a0) (w0 a0).val)
   (jj 3 (jl (q4 b0) (q5 b0).val))
   (z4 0 a0 3 b0) c3.val n3 u7 u8 kw0 kw3 ku q8
   (bf (by rw [←br,(w0 a0).val_inv,bw]))
   (bf (by dsimp only [z4];rw [←br,(uX 0 a0 3 b0).val_inv,bw]))
   (by simpa only [br,jm] using congrArg (jl (q3 a0)) u6)
   (by
    simpa only [br,jm,jk] using
    congrArg (fun q=>jj 3 (jl (q4 b0) q)) w4)
   w8 (q9.symm.trans (u0 a0 b0))
 have z5:ck (g0 a0)=cj (g0 a0):=by rw [q6 a0];exact (d 0 a0).2.symm
 have z6:ck (g3 b0)=cj (g3 b0):=by rw [q7 b0];exact (d 3 b0).2.symm
 have u2:q0 (ck pw0)=H ℂ KT lam0.val*q0 (cj pw0):=by
  have z2:q0 (cj (g0 a0))≠0:=fun h=>u1
   ((aQ (aO ℂ) KT) (by rwa [bx]))
  have c1:=jr (q0.comp cj.toRingHom) (g0 a0) pw0 (w0 a0).val kw0 u6 z2
  have c2:=jr (q0.comp ck.toRingHom) (g0 a0) pw0 (w0 a0).val kw0 u6
   (by change q0 (ck (g0 a0))≠0;rwa [z5])
  change _ * q0 (cj (g0 a0^kw0))=q0 (cj pw0) at c1
  change _ * q0 (ck (g0 a0^kw0))=q0 (ck pw0) at c2
  rw [←c2,show ck (g0 a0^kw0)=cj (g0 a0^kw0) by rw [bv,bv,z5],w5,bB,c1]
 have u3:q0 (ck pw3)=H ℂ KT lam3.val*q0 (cj pw3):=by
  have z2:q0 (cj (g3 b0))≠0:=fun h=>w2
   ((aQ (aO ℂ) KT) (by rwa [bx]))
  have c1:=jr (q0.comp cj.toRingHom) (g3 b0) pw3 (q5 b0).val kw3 w4 z2
  have c2:=jr (q0.comp ck.toRingHom) (g3 b0) pw3 (q5 b0).val kw3 w4
   (by change q0 (ck (g3 b0))≠0;rwa [z6])
  change _ * q0 (cj (g3 b0^kw3))=q0 (cj pw3) at c1
  change _ * q0 (ck (g3 b0^kw3))=q0 (ck pw3) at c2
  rw [←c2,show ck (g3 b0^kw3)=cj (g3 b0^kw3) by rw [bv,bv,z6],w6,bB,c1]
 have w1:q0 (cj pw0)≠0:=by
  obtain⟨qw,mw,hmw⟩:=js (g0 a0) pw0 (w0 a0) kw0 u6
  have h1:=congrArg (fun x=>q0 (cj x)) hmw
  rw [bv,bv,br,br] at h1
  have z3:q0 (cj (g0 a0))≠0:=
   fun h=>u1 ((aQ (aO ℂ) KT) (by rwa [bx]))
  exact fun h0=>bo mw z3 (by rw [h1,h0,bG])
 have u4:w7.1=H cc df (g0 a0)*dG (H cc df (g3 b0)):=by
  rw [q6 a0,q7 b0];rfl
 exact jw pw0 pw3 (g0 a0) (g3 b0) pu.1 qu.1 w7.1
  lam0 lam3 c3.val n3 u7 u8 kw0 kw3 ku mu q8 u9
  pu.2 w7.2 u4 w9
  (by rw [q6 a0];exact (d 0 a0).2) (by rw [q7 b0];exact (d 3 b0).2)
  u1 w2 c3.ne_zero u2 u3 w1
lemma jy {L:fy.Modules}
 (ι : Fin 4->Type) (d:∀ i,ι i->dY i) (q1:∀ i a,d i a≠0)
 (τ : ∀ i (a : ι i),gw L (iZ i (d i a)))
 (i:Fin 4) (a : ι i) (j:Fin 4) (b : ι j) (k:Fin 4) (c : ι k) :
 let uX:=fun i (a : ι i) j (b : ι j)=>
  ((τ i a).restrict (bR:iZ i (d i a)⊓iZ j (d j b)≤_)).b5
   ((τ j b).restrict bS)
 i7 i k (d i a) (q1 i a) (d k c) (q1 k c) (uX i a k c).val =
  i7 i j (d i a) (q1 i a) (d j b) (q1 j b) (uX i a j b).val * i7 j k (d j b) (q1 j b) (d k c) (q1 k c) (uX j b k c).val:=by
 intro uX
 let W3:fy.Opens:=iZ i (d i a)⊓iZ j (d j b)⊓iZ k (d k c)
 have h1:W3≤ iZ i (d i a)⊓iZ k (d k c):=le_inf (inf_le_left.trans bR) bS
 have h2:W3≤ iZ i (d i a)⊓iZ j (d j b):=bR
 have h3:W3≤ iZ j (d j b)⊓iZ k (d k c):=le_inf (inf_le_left.trans bS) bS
 have w9:fy.presheaf.map (homOfLE h1).op (uX i a k c).val =
   fy.presheaf.map (homOfLE h2).op (uX i a j b).val * fy.presheaf.map (homOfLE h3).op (uX j b k c).val:=by
  have hr1:=((τ i a).restrict bR).b9 ((τ k c).restrict bS) h1
  have hr2:=((τ i a).restrict bR).b9 ((τ j b).restrict bS) h2
  have hr3:=((τ j b).restrict bR).b9 ((τ k c).restrict bS) h3
  exact hr1.symm.trans ((gw.b8
   ((τ i a).restrict (h1.trans bR))
   ((τ j b).restrict (h2.trans bS))
   ((τ k c).restrict (h3.trans bS))).trans ((bC _ _).trans (congrArg₂ (· * ·) hr2 hr3)))
 have q6:∀ m (a' : ι m),(iZ m (d m a')).1.Nonempty:=fun m a'=>by
  have :IsDomain (dY m):=d5 m
  exact⟨(fx.ι m).base ⟨⊥,isPrime_bot⟩,⟨⊥,isPrime_bot⟩,
   fun h=>q1 m a' (Ideal.mem_bot.mp h),rfl⟩
 have u6:∀(U V:fy.Opens),U.1.Nonempty->V.1.Nonempty->(U⊓V).1.Nonempty:=
  fun U V ⟨x,hx⟩ ⟨y,hy⟩=>
   let ⟨z,_,hz⟩:=PreirreducibleSpace.isPreirreducible_univ (X:=fy) U.1 V.1 U.isOpen V.isOpen
    ⟨x,trivial,hx⟩ ⟨y,trivial,hy⟩
   ⟨z,hz⟩
 have u7:W3.1.Nonempty:=u6 _ _ (u6 _ _ (q6 i a) (q6 j b)) (q6 k c)
 obtain⟨x0,w4⟩:=u7
 obtain⟨y0,_,z0⟩:=w4.1.1
 have u8:y0∈((fx.ι i)⁻¹ᵁW3).1:=by
  change (fx.ι i).base y0∈W3.1;exact z0.symm▸w4
 obtain⟨d0,w5,u3⟩:=ft i ((fx.ι i)⁻¹ᵁW3).isOpen u8
 have q0:d0≠0:=fun h0=>w5 (h0▸y0.asIdeal.zero_mem)
 have q3:iZ i d0≤W3:=by rintro _ ⟨q,hq,rfl⟩;exact u3 hq
 have q8:∀ m (am : ι m) n (an : ι n)
   (q9:iZ i d0≤ iZ m (d m am)⊓iZ n (d n an))
   (z:fy.presheaf.obj (op (iZ m (d m am)⊓iZ n (d n an)))),
   i3 i d0 q0 (fy.presheaf.map (homOfLE q9).op z) =i7 m n (d m am) (q1 m am) (d n an) (q1 n an) z:=by
  intro m am n an q9 z
  have h1':iZ i d0⊓iZ m (d m am)=iZ i d0:=inf_eq_left.mpr (q9.trans bR)
  have h2':iZ i d0⊓iZ n (d n an)=iZ i d0:=inf_eq_left.mpr (q9.trans bS)
  let e:=i4 m n (d m am) (d n an)
  have he:e6 m n e≠0:=by
   rw [i5]
   exact bn (i2 m (q1 m am)) (i2 n (q1 n an))
  let zV:=(eO (m,n)).presheaf.map
   (eqToHom (i6 m n (d m am) (d n an)).symm).op
   ((eQ m n≫fx.ι m).app _ z)
  let q4:eO (m,n)⟶fy:=eQ m n≫fx.ι m
  have :aG q4:=
   let _ :=eS m n;inferInstance
  have z1:iZ i d0≤q4.opensRange:=fun w hw=>by
   obtain⟨⟨ym,hym,rfl⟩,⟨yn,hyn,w6⟩⟩:=q9 hw
   obtain⟨wp,z5,_⟩:=Scheme.Pullback.exists_preimage_pullback ym yn w6.symm
   let z2:fx.V (m,n)≅pullback (fx.ι m) (fx.ι n):=
    Limits.IsLimit.conePointUniqueUpToIso (fx.vPullbackConeIsLimit m n)
      (Limits.limit.isLimit _)
   have hp1:z2.inv≫eQ m n=pullback.fst (fx.ι m) (fx.ι n):=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp (fx.vPullbackConeIsLimit m n)
      (Limits.limit.isLimit _) Limits.WalkingCospan.left
   exact⟨z2.inv.base wp,congrArg (fx.ι m).base
    ((congrArg (fun g=>g.base wp) hp1).trans z5)⟩
  have :IsIso (q4.app (iZ i d0)):=gp q4 _ z1
  let u9:∀(R:Type) [aU R] (U:(Spec (.of R)).Opens),
    R→+*(Spec (.of R)).presheaf.obj (op U):=fun R _ U=>
   ((ΓSpecIso (.of R)).inv≫(Spec (.of R)).presheaf.map (homOfLE (bU:U≤⊤)).op).hom
  let q2:eA m n→+*fy.presheaf.obj (op (iZ i d0)):=(inv (q4.app (iZ i d0))).hom.comp (u9 (eA m n) (q4⁻¹ᵁiZ i d0))
  have u4:∀ r:dY m,
    i3 i d0 q0 (q2 (eE m n r))=ec m r:=fun r=>by
   have :IsIso ((fx.ι m).app (iZ m (d m am))):=gp (fx.ι m) _ (fun _ ⟨q,_,hq⟩=>⟨q,hq⟩)
   let rm:fy.presheaf.obj (op (iZ m (d m am))):=
    inv ((fx.ι m).app (iZ m (d m am)))
      ((eN m).presheaf.map (eqToHom (i1 m (d m am))).op
       (u9 (dY m) (basicOpen (d m am)) r))
   have w7:q2 (eE m n r) =
      fy.presheaf.map (homOfLE (q9.trans bR)).op rm:=by
    apply (ConcreteCategory.bijective_of_isIso (q4.app (iZ i d0))).1
    have hL:q4.app (iZ i d0) (q2 (eE m n r)) =
       u9 (eA m n) (q4⁻¹ᵁiZ i d0) (eE m n r):=
      aa (IsIso.inv_hom_id (q4.app (iZ i d0)))
       (u9 (eA m n) (q4⁻¹ᵁiZ i d0) (eE m n r))
    have hR:q4.app (iZ i d0)
       (fy.presheaf.map (homOfLE (q9.trans bR)).op rm) =
       (eQ m n).app ((fx.ι m)⁻¹ᵁiZ i d0) ((eN m).presheaf.map
        (homOfLE (fun _ hy=>(q9 hy).1)).op
        ((fx.ι m).app (iZ m (d m am)) rm)):=by
      change (eQ m n≫fx.ι m).app _ _ = _
      rw [comp_app];dsimp only [CommRingCat.hom_comp,RingHom.comp_apply]
      exact congrArg ((eQ m n).app _) (aa ((fx.ι m).naturality
       (homOfLE (q9.trans bR)).op) rm)
    rw [hL,hR,show (fx.ι m).app (iZ m (d m am)) rm = _ from aa (IsIso.inv_hom_id ((fx.ι m).app (iZ m (d m am)))) _]
    have w0:(fx.ι m)⁻¹ᵁiZ i d0≤
       (fx.ι m)⁻¹ᵁiZ m (d m am):=fun _ hy=>(q9 hy).1
    have hcm:(eN m).presheaf.map (homOfLE w0).op
       ((eN m).presheaf.map (eqToHom (i1 m (d m am))).op
        (u9 (dY m) (basicOpen (d m am)) r)) =
       u9 (dY m) ((fx.ι m)⁻¹ᵁiZ i d0) r:=
      (congrArg ((eN m).presheaf.map (homOfLE w0).op)
       (iQ (eN m) (homOfLE bU) (eqToHom (i1 m (d m am)))
        ((ΓSpecIso (.of (dY m))).inv r))).trans
       (iS (eN m) _ (homOfLE w0) (homOfLE bU) _)
    refine Eq.symm ((congrArg ((eQ m n).app ((fx.ι m)⁻¹ᵁiZ i d0)) hcm).trans ?_)
    have w1:(eQ m n).app ((fx.ι m)⁻¹ᵁiZ i d0)
       (u9 (dY m) ((fx.ι m)⁻¹ᵁiZ i d0) r) =
       (eO (m,n)).presheaf.map ((Opens.map (eQ m n).base).map
        (homOfLE (bU:(fx.ι m)⁻¹ᵁiZ i d0≤⊤))).op
        ((eQ m n).app ⊤ ((ΓSpecIso (.of (dY m))).inv r)):=
      (aa ((eQ m n).naturality
       (homOfLE (bU:(fx.ι m)⁻¹ᵁiZ i d0≤⊤)).op)
       ((ΓSpecIso (.of (dY m))).inv r)).symm
    have z6:(eQ m n).app ⊤ ((ΓSpecIso (.of (dY m))).inv r) =
       (ΓSpecIso (.of (eA m n))).inv (eE m n r):=
      (aa
       (Scheme.ΓSpecIso_inv_naturality (ofHom (eE m n).toRingHom)) r).symm
    exact w1.trans ((congrArg ((eO (m,n)).presheaf.map
       ((Opens.map (eQ m n).base).map
        (homOfLE (bU:(fx.ι m)⁻¹ᵁiZ i d0≤⊤))).op) z6).trans
      (congrArg (fun g:op (⊤ : (eO (m,n)).Opens)⟶op (q4⁻¹ᵁiZ i d0)=>
       (eO (m,n)).presheaf.map g
        ((ΓSpecIso (.of (eA m n))).inv (eE m n r))) (elim _ _)))
   rw [w7]
   have hl:=i8 i m d0 q0 (d m am) (q1 m am)
    (fy.presheaf.map (homOfLE (q9.trans bR)).op rm)
   have hr:=i9 i m d0 q0 (d m am) (q1 m am) rm
   have z3:fy.presheaf.map (homOfLE (bR :
      iZ i d0⊓iZ m (d m am)≤ iZ i d0)).op
      (fy.presheaf.map (homOfLE (q9.trans bR)).op rm) =
      fy.presheaf.map (homOfLE bS).op rm:=
    (aa (fy.presheaf.map_comp _ _).symm rm).trans
      (congrArg (fun g=>fy.presheaf.map g rm) (elim _ _))
   rw [←hl,z3,hr]
   change iT (ec m).toRingHom (d m am) (i2 m (q1 m am))
    ((eN m).presheaf.map (eqToHom (i1 m (d m am)).symm).op
      ((fx.ι m).app (iZ m (d m am)) rm))=ec m r
   have w3:(fx.ι m).app (iZ m (d m am)) rm =
      (eN m).presheaf.map (eqToHom (i1 m (d m am))).op
       (u9 (dY m) (basicOpen (d m am)) r):=
    aa
      (IsIso.inv_hom_id ((fx.ι m).app (iZ m (d m am)))) _
   change iT (ec m).toRingHom (d m am) _
    ((eN m).presheaf.map _ _) = _
   rw [w3]
   have z7:(eN m).presheaf.map (eqToHom (i1 m (d m am)).symm).op
      ((eN m).presheaf.map (eqToHom (i1 m (d m am))).op
       (u9 (dY m) (basicOpen (d m am)) r)) =
      u9 (dY m) (basicOpen (d m am)) r:=by
    refine (iS (eN m) (eqToHom (i1 m (d m am)))
      (eqToHom (i1 m (d m am)).symm) (𝟙 _) _).trans ?_
    rw [op_id,(eN m).presheaf.map_id];rfl
   exact (congrArg (iT (ec m).toRingHom (d m am) (i2 m (q1 m am))) z7).trans
    (iU (ec m).toRingHom (d m am) (i2 m (q1 m am)) r)
  have q7:(i3 i d0 q0).comp q2=(e6 m n).toRingHom:=by
   have h1c:((i3 i d0 q0).comp q2).comp (eE m n).toRingHom =(ec m).toRingHom:=a7 u4
   have h2c:(e6 m n).toRingHom.comp (eE m n).toRingHom =(ec m).toRingHom:=congrArg AlgHom.toRingHom (e7 m n)
   have u1:=h1c.trans h2c.symm
   fin_cases m <;> fin_cases n
   all_goals
    first
    | exact u1
    | exact (fun {A:Type} [aU A] (x:A) (g1 g2:Away x→+*cd)
       (h:g1.comp (H A _)=g2.comp (H A _))=>
       a9 (powers x) h) _ _ _ u1
    | exact iH iI u1
    | exact iH iJ u1
  let _ : aV (eA m n) ((structureSheaf (eA m n)).obj.obj
   (op (basicOpen e))):=
   openAlgebra (eA m n) (op (basicOpen e))
  have :IsLocalization.Away e ((structureSheaf (eA m n)).obj.obj
   (op (basicOpen e))):=
   to_basicOpen (eA m n) e
  obtain⟨⟨r,_,K,rfl⟩,z9⟩:=surj (M:=powers e)
   (S:=↑((structureSheaf (eA m n)).obj.obj (op (basicOpen e)))) zV
  apply bj (bo K he)
  have z8:i7 m n (d m am) (q1 m am) (d n an) (q1 n an) z *
    (e6 m n e)^K=e6 m n r:=by
   have hc:=congrArg (iT (e6 m n).toRingHom e he) z9
   have z4:=iU (e6 m n).toRingHom e he
   exact ((congrArg (_ * ·) ((bv (e6 m n).toRingHom e K).symm.trans (z4 (e^K)).symm)).trans ((br (iT (e6 m n).toRingHom e he) zV _).symm.trans (hc.trans (z4 r))))
  have w2:fy.presheaf.map (homOfLE q9).op z*q2 (e^K)=q2 r:=by
   apply (ConcreteCategory.bijective_of_isIso (q4.app (iZ i d0))).1
   have u5:q4⁻¹ᵁiZ i d0≤basicOpen e:=fun q hq=>by
    rw [←i6 m n (d m am) (d n an)];exact q9 hq
   have u0:∀ w,q4.app (iZ i d0) (inv (q4.app (iZ i d0)) w)=w:=
    fun w=>aa (IsIso.inv_hom_id (q4.app (iZ i d0))) w
   rw [br]
   dsimp only [q2,RingHom.comp_apply]
   have hjn:q4.app (iZ i d0) (fy.presheaf.map (homOfLE q9).op z) =
      (eO (m,n)).presheaf.map ((Opens.map q4.base).map (homOfLE q9)).op (q4.app _ z):=
    aa (q4.naturality (homOfLE q9).op) z
   rw [u0,u0,hjn]
   have w8:(eO (m,n)).presheaf.map ((Opens.map q4.base).map (homOfLE q9)).op
      (q4.app _ z)=(eO (m,n)).presheaf.map (homOfLE u5).op zV:=
    (iS (eO (m,n)) (eqToHom (i6 m n (d m am) (d n an)).symm)
      (homOfLE u5) ((Opens.map q4.base).map (homOfLE q9)) (q4.app _ z)).symm
   have u2:∀ a:eA m n,(eO (m,n)).presheaf.map (homOfLE u5).op
      ((let _ : aV (eA m n) ↑((structureSheaf (eA m n)).obj.obj (op (basicOpen e))):=openAlgebra (eA m n) (op (basicOpen e));H (eA m n) ↑((structureSheaf (eA m n)).obj.obj (op (basicOpen e))) a)) =
      u9 (eA m n) (q4⁻¹ᵁiZ i d0) a:=fun a=>
    iS (eO (m,n)) (homOfLE bU) (homOfLE u5) (homOfLE bU)
      ((ΓSpecIso (.of (eA m n))).inv a)
   rw [w8,←u2 (e^K),←u2 r]
   exact (br ((eO (m,n)).presheaf.map (homOfLE u5).op).hom zV _).symm.trans
    (congrArg ((eO (m,n)).presheaf.map (homOfLE u5).op) z9)
  rw [z8,show e6 m n r=i3 i d0 q0 (q2 r) from
    (a6 q7 r).symm,
   show e6 m n e=i3 i d0 q0 (q2 e) from
    (a6 q7 e).symm,
   ←bv,←bv,←br,w2]
 have hc:=congrArg (fun z=>i3 i d0 q0
  (fy.presheaf.map (homOfLE q3).op z)) w9
 have q5:∀{W':fy.Opens} (h':W3≤W') (z:fy.presheaf.obj (op W')),
   fy.presheaf.map (homOfLE q3).op (fy.presheaf.map (homOfLE h').op z) =fy.presheaf.map (homOfLE (q3.trans h')).op z:=fun h' z=>
  iS fy _ _ _ z
 rw [br,q5 h1,q5 h2,q5 h3,br] at hc
 exact ((q8 i a k c (q3.trans h1) _).symm.trans hc).trans
  (congrArg₂ (· * ·) (q8 i a j b (q3.trans h2) _) (q8 j b k c (q3.trans h3) _))
lemma jz {A:Type} [aU A] [aV cc A]
  (p0 vk:cc) [IsLocalization.Away p0 A]
  (fA:A→+*cd) (fP:cc→+*cd)
  (q0:∀ r,fA (H cc A r)=fP r)
  (fO:Away (H cc A vk)→+*cd)
  (q1:∀ a,fO (H A _ a)=fA a)
  (x:Away (H cc A vk)) :
  ∃(kx mx:ℕ) (px:cc),fO x*fP (vk^kx*p0^mx)=fP px:=by
 obtain⟨⟨rA,_,kx,rfl⟩,hx⟩:=surj (powers (H cc A vk)) x
 obtain⟨⟨px,_,mx,rfl⟩,hA⟩:=surj (M:=powers p0) (S:=A) rA
 refine⟨kx,mx,px,?_⟩
 have c1:fO x*fP vk^kx=fA rA:=by
  have h:=(br fO x _).symm.trans (congrArg fO hx)
  rw [bv,bv,q1,q0,q1] at h;exact h
 have c2:fA rA*fP (p0^mx)=fP px:=by
  have h:=(br fA rA _).symm.trans (congrArg fA hA)
  rw [q0,q0] at h;exact h
 rw [br,bv,←bB,c1,c2]
lemma jA (j:Fin 4) (hj:j=1∨j=2)
  (m:Fin 4) (vk:cc) (hm:(m=0∧vk=v0)∨(m=3∧vk=v2)) (p:cc) :
  ∃(D:ℕ) (q:cc),(if m=0 then ce p else d7 3 p)*d7 j (vk^D)=d7 j q:=by
 let q1:cc:=if j=1 then 1 else v1
 let q2:cc:=if j=1 then v1 else 1
 let q3:cc:=if m=0 then v2 else v0
 refine⟨p.totalDegree,p.support.sum fun s=>
  aM (p.coeff s)*(q1^s 0*q2^s 1*q3^s 2) * vk^(p.totalDegree-(s 0+s 1+s 2)),?_⟩
 have h0:ce v0≠0:=cf cg
 have h1:ce v1≠0:=cf ch
 have h2:ce v2≠0:=cf ci
 have q0 (s:Fin 3 →₀ ℕ) (hs:s∈p.support) :
    (if m=0 then ce (monomial s (p.coeff s))
     else d7 3 (monomial s (p.coeff s)))*d7 j (vk^p.totalDegree) =
    d7 j (aM (p.coeff s)*(q1^s 0*q2^s 1*q3^s 2) * vk^(p.totalDegree-(s 0+s 1+s 2))):=by
  have hle:s 0+s 1+s 2≤p.totalDegree:=bT
    (by rw [sum_fintype _ _ (fun _=>rfl),sum_univ_three]) (le_totalDegree hs)
  set r:ℕ:=p.totalDegree-(s 0+s 1+s 2)
  have hD:p.totalDegree=s 0+s 1+s 2+r:=(ay hle).symm
  rw [hD,monomial_eq,prod_pow,prod_univ_three,
    show (MvPolynomial.X 0:cc)=v0 from rfl,
    show (MvPolynomial.X 1:cc)=v1 from rfl,
    show (MvPolynomial.X 2:cc)=v2 from rfl]
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hj with rfl | rfl <;>
  · simp only [↓reduceIte,isValue,if_neg (fun h:(2:Fin 4)=1=>nomatch h),
     if_neg (fun h:(3:Fin 4)=0=>nomatch h),q1,q2,q3,
     br,bv,bM,bE,bD,d7,aeval_C,
     cn,co,cp,bL,bJ,inv_pow,
     show algebraMap ℂ cd (p.coeff s)=ce (MvPolynomial.C (p.coeff s)) from rfl]
    field_simp
 conv_lhs=>arg 1;rw [p.as_sum]
 rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
  simp only [↓reduceIte,if_neg (fun h:(3:Fin 4)=0=>nomatch h),bz,aE] <;>
  exact aC rfl fun s hs=>by simpa using q0 s hs
lemma jC
   (ι : Fin 4->Type) [∀ i,aI (ι i)] [∀ i,aH (ι i)]
   (d:∀ i,ι i->dY i) (q1:∀ i a,d i a≠0)
   (k1:∀ i,span (range (d i)) = ⊤)
   (uX:∀ i (a : ι i) j (b : ι j),(fy.presheaf.obj (op (iZ i (d i a)⊓iZ j (d j b))))ˣ)
   (q5:∀ i a j b k c,
     i7 i k (d i a) (q1 i a) (d k c) (q1 k c) (uX i a k c).val =
       i7 i j (d i a) (q1 i a) (d j b) (q1 j b) (uX i a j b).val * i7 j k (d j b) (q1 j b) (d k c) (q1 k c) (uX j b k c).val)
   (g0 : ι 0->cc) (hg0:∀ a,g0 a=(d 0 a).1) (q3:∀ a,g0 a≠0)
   (z2:span (range g0) = ⊤)
   (w0:∀ a,(Away (g0 a))ˣ)
   (g3 : ι 3->cc) (hg3:∀ a,g3 a=(d 3 a).1) (q8:∀ a,g3 a≠0)
   (z3:span (range g3) = ⊤)
   (w3:∀ b,(Away (g3 b))ˣ)
   (u4:∀(a : ι 0) (b : ι 3),
     i7 0 3 (d 0 a) (q1 0 a) (d 3 b) (q1 3 b) (uX 0 a 3 b).val =jj 3 (jl (q8 b) (w3 b).val)*(jl (q3 a) (w0 a).val)⁻¹)
   (j:Fin 4) (hj:j=1∨j=2) :
   let pj:cc:=if j=1 then dN else dO
   ∃(wFF : ι j->cd),(∀ b,wFF b≠0)∧
     (∃(g : ι j->cc) (_ : ∀ b,g b≠0),
       (∃ M₀:ℕ,pj^M₀∈span (range g))∧
       (∀ b,∃ kd nj',g b=pj*nj'∧ec j (d j b)*d7 j (pj^(kd+1))=d7 j (g b))∧
       (∀ b,(∃(k:ℕ) (p:cc),wFF b*d7 j (g b^k)=d7 j p)∧(∃(k:ℕ) (p:cc),(wFF b)⁻¹*d7 j (g b^k)=d7 j p)))∧
     (∀(a : ι 0) (b : ι j),
       i7 0 j (d 0 a) (q1 0 a) (d j b) (q1 j b) (uX 0 a j b).val =wFF b*(jl (q3 a) (w0 a).val)⁻¹):=by
 classical
 let q9:∀ i,ι i->∀ j,ι j->cd:=fun i a j b=>i7 i j (d i a) (q1 i a) (d j b) (q1 j b) (uX i a j b).val
 have q7:∀ i a j b,q9 i a j b≠0:=fun i a j b=>
   bf (by
     change i7 i j (d i a) (q1 i a) (d j b) (q1 j b) (uX i a j b).val * i7 i j (d i a) (q1 i a) (d j b) (q1 j b) (uX i a j b).inv=1
     rw [←br,(uX i a j b).val_inv,bw])
 have u3:∀ i a,q9 i a i a=1:=fun i a=>bk (q7 i a i a) ((q5 i a i a i a).symm.trans (bD _).symm)
 have m2:∀ i a j b,q9 j b i a=(q9 i a j b)⁻¹:=fun i a j b=>eq_inv_of_mul_eq_one_left ((q5 j b i a j b).symm.trans (u3 j b))
 have q2 : ι 0:=arbitrary (ι 0)
 have q6 : ι 3:=arbitrary (ι 3)
 have z4:∀ a,jl (q3 a) (w0 a).val≠0:=fun a=>bf (by rw [←br,(w0 a).val_inv,bw])
 have hw0:∀ a b : ι 0,q9 0 a 0 b =
     jl (q3 b) (w0 b).val*(jl (q3 a) (w0 a).val)⁻¹:=fun a b=>by
   have h1:=u4 a q6;have h2:=u4 b q6
   have hc:=(q5 0 a 0 b 3 q6).symm.trans h1
   rw [h2] at hc
   have b3:jj 3 (jl (q8 q6) (w3 q6).val)≠0:=bf (by rw [←br,←br,(w3 q6).val_inv,bw,bw])
   have hwa:=z4 a;have hwb:=z4 b
   have w9:q9 0 a 0 b*(jj 3 (jl (q8 q6) (w3 q6).val) *
       (jl (q3 b) (w0 b).val)⁻¹) =
     (jl (q3 b) (w0 b).val*(jl (q3 a) (w0 a).val)⁻¹) *
       (jj 3 (jl (q8 q6) (w3 q6).val) * (jl (q3 b) (w0 b).val)⁻¹):=by
     rw [hc];field_simp
   exact bj (bn b3 (bp hwb)) w9
 intro pj
 have u9:pj≠0:=by
   rcases hj with rfl | rfl
   · intro h;have this:=d8;change dN=0 at h;rw [h,bx] at this
     exact bn (cf dd)
       (bo 4 (bp (cf cg))) this.symm
   · intro h;have this:=d9;change dO=0 at h;rw [h,bx] at this
     exact bn (cf de)
       (bo 4 (bp (cf ch))) this.symm
 have k9:∀ b : ι j,∃(kb:ℕ) (nb:cc),nb≠0∧
     ec j (d j b)*d7 j (pj^kb)=d7 j nb:=fun b=>by
   rcases hj with rfl | rfl
   · let d1:A1:=d 1 b
     obtain⟨⟨nb,_,kb,rfl⟩,b4⟩:=surj (M:=powers dN) (S:=A1) d1
     have n0:d1*H cc A1 (dN^kb)=H cc A1 nb:=b4
     have hc:=(br (ec 1) d1 (H cc A1 (dN^kb))).symm.trans (congrArg (ec 1) n0)
     have h1:ec 1 (d 1 b)*d7 1 (dN^kb)=d7 1 nb:=by
       have ea:ec 1 (H cc A1 (dN^kb))=d7 1 (dN^kb):=cY dN (d7 1) _ _;have eb:ec 1 (H cc A1 nb)=d7 1 nb:=cY dN (d7 1) _ _;exact (congrArg (_ * ·) ea.symm).trans (hc.trans eb)
     refine⟨kb,nb,fun h0=> ?_,h1⟩
     rw [h0,bx] at h1
     exact bn (i2 1 (q1 1 b))
       (fun h=>bo kb u9 (ee 1 (h.trans (bx _).symm))) h1
   · let d2:A2:=d 2 b
     obtain⟨⟨nb,_,kb,rfl⟩,b4⟩:=surj (M:=powers dO) (S:=A2) d2
     have n0:d2*H cc A2 (dO^kb)=H cc A2 nb:=b4
     have hc:=(br (ec 2) d2 (H cc A2 (dO^kb))).symm.trans (congrArg (ec 2) n0)
     have h1:ec 2 (d 2 b)*d7 2 (dO^kb)=d7 2 nb:=by
       have ea:ec 2 (H cc A2 (dO^kb))=d7 2 (dO^kb):=cY dO (d7 2) _ _;have eb:ec 2 (H cc A2 nb)=d7 2 nb:=cY dO (d7 2) _ _;exact (congrArg (_ * ·) ea.symm).trans (hc.trans eb)
     refine⟨kb,nb,fun h0=> ?_,h1⟩
     rw [h0,bx] at h1
     exact bn (i2 2 (q1 2 b))
       (fun h=>bo kb u9 (ee 2 (h.trans (bx _).symm))) h1
 choose kj nj n1 u0 using k9
 let gj : ι j->cc:=fun b=>pj*nj b
 have q0:∀ b,gj b≠0:=fun b=>bn u9 (n1 b)
 have u1:∃ M₀:ℕ,pj^M₀∈span (range gj):=by
   have h1:(1:dY j)∈span (range (d j)):=by
     rw [k1 j];exact mem_top
   obtain⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp h1
   have hcc:∀ b : ι j,∃(mc:ℕ) (nc:cc),
       ec j (c b)*d7 j (pj^mc)=d7 j nc:=fun b=>by
     rcases hj with rfl | rfl
     · let c1:A1:=c b
       obtain⟨⟨nc,_,mc,rfl⟩,b5⟩:=surj (M:=powers dN) (S:=A1) c1
       exact⟨mc,nc,by have n2:=(br (ec 1) c1 (H cc A1 (dN^mc))).symm.trans (congrArg (ec 1) b5);have ea:ec 1 (H cc A1 (dN^mc))=d7 1 (dN^mc):=cY dN (d7 1) _ _;have eb:ec 1 (H cc A1 nc)=d7 1 nc:=cY dN (d7 1) _ _;exact (congrArg (_ * ·) ea.symm).trans (n2.trans eb)⟩
     · let c2:A2:=c b
       obtain⟨⟨nc,_,mc,rfl⟩,b5⟩:=surj (M:=powers dO) (S:=A2) c2
       exact⟨mc,nc,by have n2:=(br (ec 2) c2 (H cc A2 (dO^mc))).symm.trans (congrArg (ec 2) b5);have ea:ec 2 (H cc A2 (dO^mc))=d7 2 (dO^mc):=cY dO (d7 2) _ _;have eb:ec 2 (H cc A2 nc)=d7 2 nc:=cY dO (d7 2) _ _;exact (congrArg (_ * ·) ea.symm).trans (n2.trans eb)⟩
   choose mc nc n3 using hcc
   let K:ℕ:=c.support.sup (fun b=>mc b+kj b)
   have n4:pj^(K+1) = ∑ b∈c.support,
       nc b*pj^(K-(mc b+kj b))*gj b:=ee j (by
     have b0:=congrArg (fun z=>ec j z*d7 j (pj^(K+1))) hc
     simp only [bw,bE,Finsupp.sum,bz,aE,smul_eq_mul] at b0
     rw [←b0,bz];refine aC rfl fun b hb=> ?_
     have hle:mc b+kj b≤K:=Finset.le_sup (f:=fun b=>mc b+kj b) hb
     have hK:pj^(K+1)=pj^mc b*pj^kj b*pj^(K-(mc b+kj b))*pj:=by
       rw [←bJ,←bJ,←pow_succ];congr 1;omega
     calc
      ec j (c b*d j b)*d7 j (pj^(K+1))
         = (ec j (c b)*d7 j (pj^mc b)) *
             (ec j (d j b)*d7 j (pj^kj b)) *
             d7 j (pj^(K-(mc b+kj b))*pj):=by
           rw [hK];simp only [br];ring
       _ = d7 j (nc b*pj^(K-(mc b+kj b))*gj b):=by
           rw [n3 b,u0 b];simp only [gj,br];ring)
   exact⟨K+1,n4▸sum_mem _ fun b _=>ar _ _ (aq ⟨b,rfl⟩)⟩
 have k2:∀ b₁ b₂ : ι j,∃ v:(Away (gj b₁*gj b₂))ˣ,
     jl (bn (q0 b₁) (q0 b₂)) v.val =(jj j).symm (q9 j b₁ j b₂):=fun b₁ b₂=>by
   obtain⟨v₀,k7⟩:=jb j j (d j b₁) (q1 j b₁) (d j b₂) (q1 j b₂)
     (uX j b₁ j b₂)
   have z5:∀ q:Away (i4 j j (d j b₁) (d j b₂)),
       ∃(K:ℕ) (p:cc),
         (jj j).symm (IsLocalization.Away.lift (i4 j j (d j b₁) (d j b₂))
           (mk0 (e6 j j _) (by
             rw [i5]
             exact bn (i2 j (q1 j b₁))
               (i2 j (q1 j b₂)))) q) *
           ce ((gj b₁*gj b₂)^K)=ce p:=fun q=>by
     let _ : aV (eA j j) cd:=(e6 j j).toRingHom.toAlgebra
     obtain⟨⟨rA,_,k,rfl⟩,hq⟩:=surj
       (powers (i4 j j (d j b₁) (d j b₂))) q
     have hcr:∃(mr:ℕ) (nr:cc),
         e6 j j rA*d7 j (pj^mr)=d7 j nr:=by
       rcases hj with rfl | rfl
       · let r1:A1:=rA
         obtain⟨⟨nr,_,mr,rfl⟩,m3⟩:=surj (M:=powers dN) (S:=A1) r1
         exact⟨mr,nr,by have n2:=(br (ec 1) r1 (H cc A1 (dN^mr))).symm.trans (congrArg (ec 1) m3);have ea:ec 1 (H cc A1 (dN^mr))=d7 1 (dN^mr):=cY dN (d7 1) _ _;have eb:ec 1 (H cc A1 nr)=d7 1 nr:=cY dN (d7 1) _ _;exact (congrArg (_ * ·) ea.symm).trans (n2.trans eb)⟩
       · let r2:A2:=rA
         obtain⟨⟨nr,_,mr,rfl⟩,m3⟩:=surj (M:=powers dO) (S:=A2) r2
         exact⟨mr,nr,by have n2:=(br (ec 2) r2 (H cc A2 (dO^mr))).symm.trans (congrArg (ec 2) m3);have ea:ec 2 (H cc A2 (dO^mr))=d7 2 (dO^mr):=cY dO (d7 2) _ _;have eb:ec 2 (H cc A2 nr)=d7 2 nr:=cY dO (d7 2) _ _;exact (congrArg (_ * ·) ea.symm).trans (n2.trans eb)⟩
     obtain⟨mr,nr,m3⟩:=hcr
     refine⟨k+mr,nr*pj^(2*k+mr)*nj b₁^mr*nj b₂^mr * pj^(k*(kj b₁+kj b₂)),?_⟩
     apply (jj j).injective
     rw [br,ad,jk,jk]
     let _ : aV (eA j j) cd:=(e6 j j).toRingHom.toAlgebra
     have m4:e6 j j (i4 j j (d j b₁) (d j b₂))≠0:=by rw [i5];exact bn (i2 j (q1 j b₁)) (i2 j (q1 j b₂))
     have hc:=congrArg (IsLocalization.Away.lift (i4 j j (d j b₁) (d j b₂)) (mk0 _ m4)) hq
     rw [br,lift_eq,lift_eq] at hc
     have hce:e6 j j (i4 j j (d j b₁) (d j b₂)^k) *
         d7 j (pj^(k*(kj b₁+kj b₂)))=d7 j ((nj b₁*nj b₂)^k):=by
       have h1k:=congrArg (· ^ k) (u0 b₁)
       have h2k:=congrArg (· ^ k) (u0 b₂)
       have w9:(ec j (d j b₁)*d7 j (pj^kj b₁))^k *
           (ec j (d j b₂)*d7 j (pj^kj b₂))^k =
           d7 j ((nj b₁*nj b₂)^k):=by
         rw [h1k,h2k,bv (d7 j),br (d7 j),bL]
       rw [←w9,bv (e6 j j),i5,mul_add,bJ,
         Nat.mul_comm k (kj b₁),pow_mul,Nat.mul_comm k (kj b₂),pow_mul,
         br (d7 j),bv (d7 j) (pj^kj b₁) k,bv (d7 j) (pj^kj b₂) k]
       simp only [bL];ring
     set z:cd:=IsLocalization.Away.lift (i4 j j (d j b₁) (d j b₂)) (mk0 _ m4) q
     have b6:e6 j j (i4 j j (d j b₁) (d j b₂))^k *
         d7 j pj^(k*(kj b₁+kj b₂))=(d7 j (nj b₁)*d7 j (nj b₂))^k:=by
       rw [←bv,←bv,hce,bv,br]
     calc
      z*d7 j ((gj b₁*gj b₂)^(k+mr))
         = (z*e6 j j (i4 j j (d j b₁) (d j b₂)^k)) *
             d7 j (pj^mr) *
             d7 j (pj^(2*k+mr)*nj b₁^mr*nj b₂^mr * pj^(k*(kj b₁+kj b₂))):=by
           symm;simp only [gj,br,bv]
           calc
            z*e6 j j (i4 j j (d j b₁) (d j b₂))^k*d7 j pj^mr *
                  (d7 j pj^(2*k+mr)*d7 j (nj b₁)^mr*d7 j (nj b₂)^mr * d7 j pj^(k*(kj b₁+kj b₂)))
               = z*(e6 j j (i4 j j (d j b₁) (d j b₂))^k *
                  d7 j pj^(k*(kj b₁+kj b₂))) *
                  (d7 j pj^(2*k+mr)*d7 j pj^mr * d7 j (nj b₁)^mr*d7 j (nj b₂)^mr):=by ring
             _ = _ :=by rw [b6];simp only [bJ,two_mul,bL];ring
       _ = _ :=by rw [show z*e6 j j (i4 j j (d j b₁) (d j b₂)^k)=e6 j j rA from hc,m3];simp only [br];ring
   obtain⟨K1,p1,m5⟩:=z5 v₀.val
   obtain⟨K2,p2,m6⟩:=z5 v₀.inv
   let eP:=gj b₁*gj b₂
   have z6:eP≠0:=bn (q0 b₁) (q0 b₂)
   let m1:IsUnit (H cc (Away eP) eP):=O eP
   let y1:Away eP:=H _ _ p1*(m1.unit⁻¹.val)^K1
   let y2:Away eP:=H _ _ p2*(m1.unit⁻¹.val)^K2
   have k8:jl z6 y1=(jj j).symm (q9 j b₁ j b₂):=by
     rw [show q9 j b₁ j b₂ = _ from k7.symm];apply bj (cf (bo K1 z6))
     rw [m5];simp only [y1,br,bv,bB,←bL,
       show jl z6 m1.unit⁻¹.val*ce eP=1 by
         rw [←jm z6 eP,←br,m1.val_inv_mul,bw],
       bM,bD,jm]
   have m7:jl z6 y2=((jj j).symm (q9 j b₁ j b₂))⁻¹:=by
     apply bj (cf (bo K2 z6))
     let _ : aV (eA j j) cd:=(e6 j j).toRingHom.toAlgebra
     have n5:((jj j).symm (q9 j b₁ j b₂))⁻¹ =
         (jj j).symm (IsLocalization.Away.lift (i4 j j (d j b₁) (d j b₂))
           (mk0 _ (by
             change e6 j j (i4 j j (d j b₁) (d j b₂))≠0
             rw [i5]
             exact bn (i2 j (q1 j b₁))
               (i2 j (q1 j b₂)))) v₀.inv):=
       bg (by
         rw [←br,show q9 j b₁ j b₂ = _ from k7.symm,←br,v₀.val_inv,bw,bw])
     rw [n5,m6];simp only [y2,br,bv,bB,←bL,
       show jl z6 m1.unit⁻¹.val*ce eP=1 by
         rw [←jm z6 eP,←br,m1.val_inv_mul,bw],
       bM,bD,jm]
   have w9:y1*y2=1:=by
     have hff:jl z6 (y1*y2)=jl z6 1:=by
       rw [br,bw,k8,m7,bl
         (fun h=>q7 j b₁ j b₂ ((jj j).symm.injective (h.trans (bx _).symm)))]
     obtain⟨⟨p,_,m,rfl⟩,hp⟩:=surj (powers eP) (y1*y2-1)
     have hc:=congrArg (jl z6) hp
     rw [br,bt,hff,bN,bG,jm] at hc
     have hp0:p=0:=(aQ cc cd) (hc.symm.trans (bx ce).symm)
     rw [hp0,bx] at hp
     exact sub_eq_zero.mp ((map_units (Away eP)
       (⟨eP^m,m,rfl⟩: powers eP)).mul_left_inj.mp (hp.trans (bG _).symm))
   exact⟨⟨y1,y2,w9,bC y2 y1▸w9⟩,k8⟩
 choose ujLoc u5 using k2
 obtain⟨wj0,n6⟩:=gL gj q0 pj (fun b=>dvd_mul_right pj (nj b))
   u1 (fun hx=>jl hx) (fun hx r=>jm hx r) ujLoc
   (fun a b c=>by rw [u5,u5,u5,←br];dsimp only [q9];rw [q5 j a j b j c])
 have z0:∀ b₁ b₂ : ι j,q9 j b₁ j b₂ =
     jj j (jl (q0 b₂) (wj0 b₂).val) * (jj j (jl (q0 b₁) (wj0 b₁).val))⁻¹:=fun b₁ b₂=>by
   have h:=congrArg (jj j) ((u5 b₁ b₂).symm.trans (n6 b₁ b₂))
   rwa [ad,br,bA] at h
 let z1 : ι j:=arbitrary (ι j)
 let u7:cd:=
   jj j (jl (q0 z1) (wj0 z1).val) * (jl (q3 q2) (w0 q2).val)⁻¹*(q9 0 q2 j z1)⁻¹
 have w1:∀(a : ι 0) (b : ι j),u7 =
     jj j (jl (q0 b) (wj0 b).val) * (jl (q3 a) (w0 a).val)⁻¹*(q9 0 a j b)⁻¹:=fun a b=>by
   have b7:=q5 0 q2 0 a j b
   have b8:=q5 0 q2 j z1 j b
   change q9 0 q2 j b=q9 0 q2 0 a*q9 0 a j b at b7;change q9 0 q2 j b=q9 0 q2 j z1*q9 j z1 j b at b8;rw [hw0 q2 a] at b7;rw [z0 z1 b] at b8
   have hwa:jl (q3 a) (w0 a).val≠0:=bf (by rw [←br,(w0 a).val_inv,bw])
   have b9:jl (q3 q2) (w0 q2).val≠0:=bf (by rw [←br,(w0 q2).val_inv,bw])
   have hu1:=q7 0 a j b;have hu0:=q7 0 q2 j z1
   have j5:=b7.symm.trans b8
   have hwj0:jj j (jl (q0 z1) (wj0 z1).val)≠0:=bf (by rw [←br,←br,(wj0 z1).val_inv,bw,bw])
   dsimp only [u7]
   field_simp at j5 ⊢;linear_combination j5
 have n7:∀(c : ι 3) (b : ι j),u7 =
     jj j (jl (q0 b) (wj0 b).val) * (jj 3 (jl (q8 c) (w3 c).val))⁻¹*(q9 3 c j b)⁻¹:=fun c b=>by
   rw [w1 q2 b];dsimp only [q9];rw [q5 0 q2 3 c j b,u4 q2 c]
   have b9:jl (q3 q2) (w0 q2).val≠0:=bf (by rw [←br,(w0 q2).val_inv,bw])
   have hwc:jj 3 (jl (q8 c) (w3 c).val)≠0:=
     bf (by
       rw [←br,←br,(w3 c).val_inv,bw,bw])
   have hu:=q7 3 c j b
   field_simp
 have w4:∀(z:cd),(z=u7∨z=u7⁻¹) →
     ∃(N:ℕ) (r:cc),(jj j).symm z*ce (pj^N)=ce r:=fun z hz=>by
   have b1:∀(vk:cc),(vk=v0∨vk=v2) →
       ∃(N:ℕ) (r:cc),(jj j).symm z*ce ((vk*pj)^N)=ce r:=by
     intro vk b1
     refine iP vk pj gj u1 ((jj j).symm z) fun b=> ?_
     have u6:=fun (m:Fin 4) (hm:(m=0∧vk=v0)∨(m=3∧vk=v2)) (p:cc)=>jA j hj m vk hm p
     have n8:∀(m:Fin 4) (hm:(m=0∧vk=v0)∨(m=3∧vk=v2))
         (x:eA j m),∃(kx mx:ℕ) (px:cc),
         e6 j m x*d7 j (vk^kx*pj^mx)=d7 j px:=by
       rintro m (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) x <;> rcases hj with rfl | rfl
       · exact jz (A:=A1) dN v0 (ec 1).toRingHom (d7 1).toRingHom (fun r=>cY dN _ _ r) (e6 1 0).toRingHom (ac (e7 1 0)) x
       · exact jz (A:=A2) dO v0 (ec 2).toRingHom (d7 2).toRingHom (fun r=>cY dO _ _ r) (e6 2 0).toRingHom (ac (e7 2 0)) x
       · exact jz (A:=A1) dN v2 (ec 1).toRingHom (d7 1).toRingHom (fun r=>cY dN _ _ r) (e6 1 3).toRingHom (ac (e7 1 3)) x
       · exact jz (A:=A2) dO v2 (ec 2).toRingHom (d7 2).toRingHom (fun r=>cY dO _ _ r) (e6 2 3).toRingHom (ac (e7 2 3)) x
     have w5:∀(m:Fin 4) (hm:(m=0∧vk=v0)∨(m=3∧vk=v2))
         (gm : ι m->cc) (q4:∀ am,gm am≠0)
         (u8:span (range gm) = ⊤)
         (z7:∀ am,ec m (d m am)=if m=0 then ce (gm am) else d7 3 (gm am))
         (wm:∀ am,(Away (gm am))ˣ)
         (z8:∀ am,u7=jj j (jl (q0 b) (wj0 b).val) *
           (if m=0 then jl (q4 am) (wm am).val
            else jj 3 (jl (q4 am) (wm am).val))⁻¹ *
           (q9 m am j b)⁻¹),
         ∃(K:ℕ) (p:cc),(jj j).symm z*ce ((vk*gj b)^K)=ce p:=by
       intro m hm gm q4 u8 z7 wm z8
       have k3:∀ am : ι m,∃(km kj':ℕ) (p:cc),
           z*(if m=0 then ce (gm am) else d7 3 (gm am))^km * d7 j ((vk*gj b)^kj')=d7 j p:=fun am=>by
         let mf:cc->cd:=fun q=>if m=0 then ce q else d7 3 q
         let b2:cd:=
           if m=0 then jl (q4 am) (wm am).val
           else jj 3 (jl (q4 am) (wm am).val)
         let w2:cd:=
           if m=0 then jl (q4 am) (wm am).inv
           else jj 3 (jl (q4 am) (wm am).inv)
         have k4:b2⁻¹=w2:=bg (by
           dsimp only [b2,w2];split_ifs
           · rw [←br,(wm am).val_inv,bw]
           · rw [←br,←br,(wm am).val_inv,bw,bw])
         have k5:(jj j (jl (q0 b) (wj0 b).val))⁻¹ =
             jj j (jl (q0 b) (wj0 b).inv):=
           bg (by rw [←br,←br,(wj0 b).val_inv,bw,bw])
         have z9:(q9 m am j b)⁻¹=q9 j b m am:=bg (by dsimp only [q9];rw [←q5 m am j b m am];exact u3 m am)
         obtain⟨vU,j6⟩:=jb j m (d j b) (q1 j b) (d m am) (q1 m am)
           (uX j b m am)
         have w6:∀ wv:Away (gj b),∃(k₁:ℕ) (p1:cc),
             jj j (jl (q0 b) wv)*d7 j ((vk*gj b)^k₁)=d7 j p1:=
           fun wv=>by
             obtain⟨⟨pw,_,k₁,rfl⟩,hpw⟩:=surj (powers (gj b)) wv
             refine⟨k₁,pw*vk^k₁,?_⟩
             have hc:=congrArg (fun x=>jj j (jl (q0 b) x)) hpw
             simp only [br,jm,jk] at hc
             rw [bL,br,bC (d7 j (vk^k₁)),←bB,hc,br]
         have w7:∀ mv:Away (gm am),∃(k₂ D2:ℕ) (p2:cc),
             (if m=0 then jl (q4 am) mv else jj 3 (jl (q4 am) mv)) * mf (gm am)^k₂*d7 j ((vk*gj b)^D2)=d7 j p2:=fun mv=>by
           obtain⟨⟨pm,_,k₂,rfl⟩,j7⟩:=surj (powers (gm am)) mv
           obtain⟨D2,q₂,m8⟩:=u6 m hm pm
           refine⟨k₂,D2,q₂*gj b^D2,?_⟩
           have hcm:(if m=0 then jl (q4 am) mv
               else jj 3 (jl (q4 am) mv))*mf (gm am)^k₂=mf pm:=by
             dsimp only [mf];split_ifs
             · simpa only [br,bv,jm] using congrArg (jl (q4 am)) j7
             · simpa only [br,bv,jm,jk] using
                congrArg (fun x=>jj 3 (jl (q4 am) x)) j7
           rw [hcm,bL,br,←bB,m8,br]
         let eU:=i4 j m (d j b) (d m am)
         have n9:e6 j m eU≠0:=by
           rw [i5];exact bn (i2 j (q1 j b))
             (i2 m (q1 m am))
         have e0:∀ uv:Away eU,∃(k₃ kj3:ℕ) (p3:cc),
             (IsLocalization.Away.lift eU (mk0 (e6 j m eU) n9) uv) * mf (gm am)^k₃*d7 j ((vk*gj b)^kj3)=d7 j p3:=fun uv=>by
           obtain⟨⟨r3,_,k₃,rfl⟩,m9⟩:=surj (powers eU) uv
           obtain⟨kr,mr,pr,hpr⟩:=n8 m hm r3
           refine⟨k₃,k₃+kr+mr,pr*(pj^(kj b+1))^k₃*(pj^kr*vk^(k₃+mr))*nj b^(kr+mr),?_⟩
           set uL:=IsLocalization.Away.lift eU (mk0 (e6 j m eU) n9) uv
           have d0:uL*(ec j (d j b)*mf (gm am))^k₃=e6 j m r3:=by
             have h:=congrArg (IsLocalization.Away.lift eU (mk0 (e6 j m eU) n9)) m9
             rw [br,lift_eq,lift_eq,bv] at h
             have m0:(e6 j m).toRingHom eU=ec j (d j b)*mf (gm am):=(i5 j m (d j b) (d m am)).trans (by rw [z7 am])
             rwa [m0] at h
           have d3:d7 j (gj b)=ec j (d j b)*d7 j (pj^(kj b+1)):=by
             symm;rw [pow_succ,br,←bB,u0 b];dsimp only [gj];rw [br,bC]
           calc
            uL*mf (gm am)^k₃*d7 j ((vk*gj b)^(k₃+kr+mr))
               = (uL*(ec j (d j b)*mf (gm am))^k₃) *
                  d7 j (vk^kr*pj^mr) *
                  (d7 j (pj^(kj b+1))^k₃*d7 j (pj^kr*vk^(k₃+mr)) * d7 j (nj b^(kr+mr))):=by
                have j0:d7 j ((vk*gj b)^(k₃+kr+mr)) =
                   d7 j vk^k₃*(ec j (d j b)*d7 j (pj^(kj b+1)))^k₃ * (d7 j vk^(kr+mr)*(d7 j pj*d7 j (nj b))^(kr+mr)):=by
                  rw [←d3,show d7 j pj*d7 j (nj b)=d7 j (gj b) from (br (d7 j) pj (nj b)).symm,bv,br (d7 j) vk (gj b)]
                  simp only [bJ,bL];ring
                rw [j0];simp only [br,bv,bL,bJ];ring
             _ = _ :=by
                rw [d0,hpr];simp only [br,bv];ring
         rcases hz with rfl | rfl
         · obtain⟨k₁,p1,h₁⟩:=w6 (wj0 b).val
           obtain⟨k₂,D2,p2,h₂⟩:=w7 (wm am).inv
           obtain⟨k₃,kj3,p3,h3⟩:=e0 vU.val
           refine⟨k₂+k₃,k₁+D2+kj3,p1*p2*p3,?_⟩
           rw [z8 am,k4,z9];dsimp only [q9];rw [←j6]
           calc
            _ = (jj j (jl (q0 b) (wj0 b).val)*d7 j ((vk*gj b)^k₁)) *
                  (w2*mf (gm am)^k₂*d7 j ((vk*gj b)^D2)) *
                  (IsLocalization.Away.lift eU (mk0 _ n9) vU.val*mf (gm am)^k₃ * d7 j ((vk*gj b)^kj3)):=by
                simp only [bJ,br];ring
             _ = _ :=by rw [h₁,h₂,h3];simp only [br]
         · obtain⟨k₁,p1,h₁⟩:=w6 (wj0 b).inv
           obtain⟨k₂,D2,p2,h₂⟩:=w7 (wm am).val
           obtain⟨k₃,kj3,p3,h3⟩:=e0 vU.inv
           have k6:(q9 j b m am)⁻¹ =
               IsLocalization.Away.lift eU (mk0 (e6 j m eU) n9) vU.inv:=
             bg (by dsimp only [q9];rw [←j6,←br,vU.val_inv,bw])
           refine⟨k₂+k₃,k₁+D2+kj3,p1*p2*p3,?_⟩
           have hzi:u7⁻¹=jj j (jl (q0 b) (wj0 b).inv)*b2 *
               IsLocalization.Away.lift eU (mk0 (e6 j m eU) n9) vU.inv:=by
             rw [z8 am,z9,bO,bO,bP,k5,k6];ring
           rw [hzi]
           calc
            _ = (jj j (jl (q0 b) (wj0 b).inv)*d7 j ((vk*gj b)^k₁)) *
                  (b2*mf (gm am)^k₂*d7 j ((vk*gj b)^D2)) *
                  (IsLocalization.Away.lift eU (mk0 _ n9) vU.inv*mf (gm am)^k₃ * d7 j ((vk*gj b)^kj3)):=by
                simp only [bJ,br];ring
             _ = _ :=by rw [h₁,h₂,h3];simp only [br]
       choose Dm qm j8 using fun am=>u6 m hm (gm am)
       have e1:∃ M₀:ℕ,vk^M₀∈span (range qm):=by
         have h1:(1:cc)∈span (range gm):=u8.symm▸mem_top
         obtain⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp h1
         choose Dc qc hqc using fun am=>u6 m hm (c am)
         let M₀:ℕ:=c.support.sup fun am=>Dc am+Dm am
         have n4:vk^M₀ = ∑ am∈c.support,
             qc am*vk^(M₀-(Dc am+Dm am))*qm am:=ee j (by
           have b0:(∑ am∈c.support,(if m=0 then ce (c am) else d7 3 (c am)) *
               (if m=0 then ce (gm am) else d7 3 (gm am)))=1:=by
             split_ifs with hm0
             · simpa only [Finsupp.sum,smul_eq_mul,bz,br,bw] using congrArg ce hc
             · simpa only [Finsupp.sum,smul_eq_mul,bz,br,bw] using congrArg (d7 3) hc
           rw [bz,show d7 j (vk^M₀)=1*d7 j (vk^M₀) from (bE _).symm, ←b0,aE]
           refine aC rfl fun am ham=> ?_
           have hle:Dc am+Dm am≤M₀:=Finset.le_sup (f:=fun am=>Dc am+Dm am) ham
           have hM:vk^M₀=vk^Dc am*vk^Dm am*vk^(M₀-(Dc am+Dm am)):=by
             simp only [←bJ];congr 1;omega
           calc
            _ = ((if m=0 then ce (c am) else d7 3 (c am))*d7 j (vk^Dc am)) *
                  ((if m=0 then ce (gm am) else d7 3 (gm am))*d7 j (vk^Dm am)) *
                  d7 j (vk^(M₀-(Dc am+Dm am))):=by
                rw [hM];simp only [br];ring
             _ = _ :=by rw [hqc am,j8 am];simp only [br];ring)
         exact⟨M₀,n4▸sum_mem _ fun am _=>ar _ _ (aq ⟨am,rfl⟩)⟩
       obtain⟨N,p,hp⟩:=iP (vk*gj b) vk qm e1 ((jj j).symm z)
         (fun am=>by
           obtain⟨km,kj',p,hp⟩:=k3 am
           let K:ℕ:=max km kj'
           have h1:km≤K:=le_max_left _ _
           have h2:kj'≤K:=le_max_right _ _
           refine⟨K,p*qm am^(K-km)*(vk*gj b)^(K-kj')*vk^(km*Dm am),?_⟩
           apply (jj j).injective
           change jj j ((jj j).symm z*ce _)=jj j (ce _);rw [br,ad,jk,jk]
           have hK1:d7 j (qm am)^K =
               d7 j (qm am)^km*d7 j (qm am)^(K-km):=by
             rw [←bJ,ay h1]
           have hK2:d7 j (vk*gj b)^K =
               d7 j (vk*gj b)^kj'*d7 j (vk*gj b)^(K-kj'):=by
             rw [←bJ,ay h2]
           calc
            z*d7 j ((vk*gj b*qm am)^K)
               = (z*(if m=0 then ce (gm am) else d7 3 (gm am))^km *
                  d7 j ((vk*gj b)^kj')) *
                  d7 j (qm am^(K-km)*(vk*gj b)^(K-kj')*vk^(km*Dm am)):=by
                have j1:d7 j vk^K*d7 j (gj b)^K=(d7 j vk^kj'*d7 j (gj b)^kj')*(d7 j vk^(K-kj')*d7 j (gj b)^(K-kj')):=by
                  rw [←bL,←br (d7 j) vk (gj b),hK2,br (d7 j) vk (gj b),bL,bL]
                have j2:d7 j (qm am)^km=(if m=0 then ce (gm am) else d7 3 (gm am))^km*d7 j vk^(km*Dm am):=by
                  rw [←j8 am,bL,bv,←pow_mul,bC (Dm am) km]
                calc
                 z*d7 j ((vk*gj b*qm am)^K)
                   = z*(d7 j vk^K*d7 j (gj b)^K)*d7 j (qm am)^K:=by
                    simp only [br,bv];ring
                  _ = _ :=by
                    rw [hK1,j1,j2];simp only [br,bv];ring
             _ = _ :=by rw [hp];simp only [br,bB])
       exact⟨2*N,p*gj b^N,by
         have hp':(jj j).symm z*ce ((vk*gj b*vk)^N)=ce p:=hp
         rw [show (vk*gj b)^(2*N)=(vk*gj b*vk)^N*gj b^N by ring,br,←bB,hp',br]⟩
     rcases b1 with rfl | rfl
     · exact w5 0 (Or.inl ⟨rfl,rfl⟩) g0 q3 z2
         (fun a=>by rw [hg0 a];rfl) w0 (fun a=>by simpa using w1 a b)
     · exact w5 3 (Or.inr ⟨rfl,rfl⟩) g3 q8 z3
         (fun a=>by rw [hg3 a,if_neg (fun h:(3:Fin 4)=0=>nomatch h)];rfl) w3
         (fun a=>by simpa [if_neg (fun h:(3:Fin 4)=0=>nomatch h)] using n7 a b)
   obtain⟨N1,r₁,e2⟩:=b1 v0 (Or.inl rfl)
   obtain⟨N2,r₂,k0⟩:=b1 v2 (Or.inr rfl)
   have j0:((jj j).symm z*ce (pj^(N1+N2)))*ce (v0^N1) =
       ce (r₁*pj^N2):=by
     calc
      _ = ((jj j).symm z*ce ((v0*pj)^N1))*ce (pj^N2):=by
           simp only [bL,bJ,br];ring
       _ = _ :=by rw [e2,br]
   have h2':((jj j).symm z*ce (pj^(N1+N2)))*ce (v2^N2) =
       ce (r₂*pj^N1):=by
     calc
      _ = ((jj j).symm z*ce ((v2*pj)^N2))*ce (pj^N1):=by
           simp only [bL,bJ,br];ring
       _ = _ :=by rw [k0,br]
   have j3:IsRelPrime (v0^N1) (v2^N2):=by
     have j4:Prime (v0:cc):=by
       have he:(finSuccEquiv ℂ 2) v0=Polynomial.X:=finSuccEquiv_X_zero (R:=ℂ) (n:=2)
       exact (MulEquiv.prime_iff (finSuccEquiv ℂ 2).toMulEquiv).mp (he.symm▸prime_X)
     have h02:IsRelPrime v0 v2:=j4.irreducible.isRelPrime_iff_not_dvd.mpr
       fun ⟨q,hq⟩=>by
         have :=congrArg (aeval (![0,0,1]:Fin 3->ℂ)) hq
         simp [v0,v2] at this
     exact (h02.pow_left (m:=N1)).pow_right (n:=N2)
   obtain⟨q,hq⟩:=iO (bo N1 cg) j3 j0 h2'
   exact⟨N1+N2,q,hq.symm⟩
 obtain⟨N1,r₁,e2⟩:=w4 u7 (Or.inl rfl)
 obtain⟨N2,r₂,k0⟩:=w4 u7⁻¹ (Or.inr rfl)
 have w8:u7≠0:=by
   dsimp only [u7]
   exact bn (bn
     (bf (by rw [←br,←br,(wj0 z1).val_inv,bw,bw]))
     (bp (bf (by rw [←br,(w0 q2).val_inv,bw]))))
     (bp (q7 0 q2 j z1))
 refine⟨fun b=>u7⁻¹*jj j (jl (q0 b) (wj0 b).val),
   fun b=>bn (bp w8)
     (bf (by rw [←br,←br,(wj0 b).val_inv,bw,bw])),
   ⟨gj,q0,u1,fun b=>⟨kj b,nj b,rfl,by
     rw [pow_succ,br,←bB,u0 b];simp only [gj,br];ring⟩,
     fun b=>⟨?_,?_⟩⟩,fun a b=> ?_⟩
 · obtain⟨⟨p,_,k,rfl⟩,hv⟩:=surj (powers (gj b)) (wj0 b).val
   refine⟨N2+k,r₂*p*nj b^N2,?_⟩
   apply (jj j).symm.injective
   simp only [gj,br,ae]
   have hc:jl (q0 b) (wj0 b).val*ce ((pj*nj b)^k)=ce p:=by
     simpa only [gj,br,jm] using congrArg (jl (q0 b)) hv
   have u2:∀ q,(jj j).symm (d7 j q)=ce q:=fun q=>by
     rw [←jk,ae]
   simp only [u2]
   calc
    (jj j).symm u7⁻¹*jl (q0 b) (wj0 b).val *
           ce ((pj*nj b)^(N2+k))
       = ((jj j).symm u7⁻¹*ce (pj^N2)) *
           (jl (q0 b) (wj0 b).val*ce ((pj*nj b)^k)) *
           ce (nj b^N2):=by simp only [bJ,bL,br];ring
     _ = _ :=by rw [k0,hc,←br,←br]
 · obtain⟨⟨p,_,k,rfl⟩,hv⟩:=surj (powers (gj b)) (wj0 b).inv
   refine⟨N1+k,r₁*p*nj b^N1,?_⟩
   apply (jj j).symm.injective
   have n5:(jj j (jl (q0 b) (wj0 b).val))⁻¹ =
       jj j (jl (q0 b) (wj0 b).inv):=
     bg (by rw [←br,←br,(wj0 b).val_inv,bw,bw])
   rw [bO,bP,n5]
   simp only [gj,br,ae]
   have hc:jl (q0 b) (wj0 b).inv*ce ((pj*nj b)^k)=ce p:=by
     simpa only [gj,br,jm] using congrArg (jl (q0 b)) hv
   have u2:∀ q,(jj j).symm (d7 j q)=ce q:=fun q=>by
     rw [←jk,ae]
   simp only [u2]
   calc
    jl (q0 b) (wj0 b).inv*(jj j).symm u7 *
           ce ((pj*nj b)^(N1+k))
       = ((jj j).symm u7*ce (pj^N1)) *
           (jl (q0 b) (wj0 b).inv*ce ((pj*nj b)^k)) *
           ce (nj b^N1):=by simp only [bJ,bL,br];ring
     _ = _ :=by rw [e2,hc,←br,←br]
 · have ht:=w1 a b
   have hu:=q7 0 a j b
   apply bj (bp hu)
   dsimp only;rw [bl hu,bB,bB u7⁻¹,←bB (jj j _),←ht,bm w8]
lemma jD
   (ι : Fin 4->Type) [∀ i,aI (ι i)] [∀ i,aH (ι i)]
   (d:∀ i,ι i->dY i) (q0:∀ i a,d i a≠0)
   (uFF:∀ i,ι i->∀ j,ι j->cd)
   (g0 : ι 0->cc) (q3:∀ a,g0 a≠0) (w0:∀ a,(Away (g0 a))ˣ)
   (_hw0_ne:∀ a,jl (q3 a) (w0 a).val≠0)
   (σ : ∀ i (a : ι i),gc fx 2 iE (iZ i (d i a)))
   (hσ_chg:∀ i a j b r,uFF i a j b*jc i (d i a) (q0 i a) (σ i a) r =∑ c:Fin 2,h5 i j r c*jc j (d j b) (q0 j b) (σ j b) c)
   (s0:Fin 2->cc)
   (q6:∀ a r,ce (s0 r)=(jl (q3 a) (w0 a).val)⁻¹*jc 0 (d 0 a) (q0 0 a) (σ 0 a) r)
   (j:Fin 4) (hj:j=1∨j=2)
   (wFF : ι j->cd) (u3:∀ b,wFF b≠0)
   (gj : ι j->cc)
   (q7:∃ M₀,(if j=1 then dN else dO)^M₀∈span (range gj))
   (u8:∀ b,∃ kd nj',gj b=(if j=1 then dN else dO)*nj'∧ec j (d j b)*d7 j ((if j=1 then dN else dO)^(kd+1))=d7 j (gj b))
   (q4:∀ b,∃(k:ℕ) (p:cc),(wFF b)⁻¹*d7 j (gj b^k)=d7 j p)
   (w1:∀ a b,uFF 0 a j b=wFF b*(jl (q3 a) (w0 a).val)⁻¹) :
   ∃ sj:Fin 2->cc,
     (∀ r:Fin 2,ce (s0 r) = ∑ c:Fin 2,h5 0 j r c*d7 j (sj c))∧
     (∀(b : ι j) (c:Fin 2),jc j (d j b) (q0 j b) (σ j b) c =wFF b*d7 j (sj c)):=by
 classical
 let s0F:Fin 2->cd:=fun r=>ce (s0 r)
 have hs0:∀ r,ce (s0 r)=s0F r:=fun _=>rfl
 let f:cc:=gU 0 0*s0 0+gU 0 1*s0 1
 let g:cc:=gU 1 0*s0 0+gU 1 1*s0 1
 let q1:Fin 2->cd:=fun c=>∑ r:Fin 2,hO j c r*(if r=0 then ce f else ce g)
 have q8:∀ r:Fin 2,(if r=0 then ce f else ce g) =
     ∑ c:Fin 2,gU.map ce r c*ce (s0 c):=fun r=>by
   fin_cases r <;> simp [f,g]
 have q2:∀(b : ι j) (c:Fin 2),
     (wFF b)⁻¹*jc j (d j b) (q0 j b) (σ j b) c=q1 c:=fun b c=>by
   have h0j:∀ r:Fin 2,ce (s0 r) = ∑ c':Fin 2,h5 0 j r c' *
       ((wFF b)⁻¹*jc j (d j b) (q0 j b) (σ j b) c'):=fun r=>by
     rw [q6 (arbitrary (ι 0)) r]
     have hc:=hσ_chg 0 (arbitrary (ι 0)) j b r
     rw [w1 (arbitrary (ι 0)) b] at hc
     have hwb:=u3 b
     have u9:=congrArg ((wFF b)⁻¹ * ·) hc
     rw [aD] at u9
     refine Eq.trans (by field_simp) (u9.trans (aC rfl fun c' _=>by ring))
   have q9:(hO j*gU.map ce)*h5 0 j=1:=by
     have w2:h5 0 j=gT.map ce*hT j:=rfl
     have hg0:gU.map ce*gT.map ce=1:=hY 0
     rw [w2,Matrix.mul_assoc,←Matrix.mul_assoc (gU.map ce),hg0,Matrix.one_mul,hZ j]
   symm;dsimp only [q1]
   simp_rw [q8,aD]
   rw [sum_comm]
   calc
    (∑ c':Fin 2,∑ r:Fin 2,hO j c r*(gU.map ce r c'*ce (s0 c')))
       = ∑ c':Fin 2,(hO j*gU.map ce) c c'*ce (s0 c'):=by
        refine aC rfl fun c' _=> ?_
        simp only [ak,aE,bB]
     _ = ∑ k:Fin 2,((hO j*gU.map ce)*h5 0 j) c k *
          ((wFF b)⁻¹*jc j (d j b) (q0 j b) (σ j b) k):=by
        simp_rw [h0j,aD];rw [sum_comm]
        refine aC rfl fun k _=> ?_
        simp only [ak,aE,bB]
     _ = _ :=by
        rw [q9,ag]
        fin_cases c <;> simp [one_apply]
 have u0:∀ c:Fin 2,∃ p:cc,d7 j p=q1 c:=fun c=>by
   let pj:cc:=if j=1 then dN else dO
   obtain⟨N1,r1,q5⟩: ∃ N1 r1,(jj j).symm (q1 c)*ce (pj^N1)=ce r1:=by
     obtain⟨N1,r1,q5⟩:=iP 1 pj gj q7
       ((jj j).symm (q1 c)) fun b=>by
        rw [bE,←q2 b c]
        obtain⟨kw,pw,hpw⟩:=q4 b
        obtain⟨ks,rs,hrs⟩:=iV (ec j).toRingHom (d j b)
          (i2 j (q0 j b))
          ((eN j).presheaf.map (eqToHom (i1 j (d j b)).symm).op ((σ j b).1 j c))
        obtain⟨kd,nj',u2,u5⟩:=u8 b
        obtain⟨mr,nr,hnr⟩: ∃ mr nr,ec j rs*d7 j (pj^mr)=d7 j nr:=by
          rcases hj with rfl | rfl
          · let w3:A1:=rs
            obtain⟨⟨nr,_,mr,rfl⟩,hr⟩:=surj (M:=powers dN) (S:=A1) w3
            exact⟨mr,nr,by
             have w4:w3*H cc A1 (dN^mr)=H cc A1 nr:=hr
             have w5:=(br (ec 1) w3 _).symm.trans (congrArg (ec 1) w4)
             have ea:ec 1 (H cc A1 (dN^mr))=d7 1 (dN^mr):=cY dN (d7 1) _ _;have eb:ec 1 (H cc A1 nr)=d7 1 nr:=cY dN (d7 1) _ _;exact (congrArg (_ * ·) ea.symm).trans (w5.trans eb)⟩
          · let w6:A2:=rs
            obtain⟨⟨nr,_,mr,rfl⟩,hr⟩:=surj (M:=powers dO) (S:=A2) w6
            exact⟨mr,nr,by
             have w4:w6*H cc A2 (dO^mr)=H cc A2 nr:=hr
             have w5:=(br (ec 2) w6 _).symm.trans (congrArg (ec 2) w4)
             have ea:ec 2 (H cc A2 (dO^mr))=d7 2 (dO^mr):=cY dO (d7 2) _ _;have eb:ec 2 (H cc A2 nr)=d7 2 nr:=cY dO (d7 2) _ _;exact (congrArg (_ * ·) ea.symm).trans (w5.trans eb)⟩
        refine⟨kw+ks+mr,pw*nr*pj^(ks*(kd+1))*nj'^mr,?_⟩
        apply (jj j).injective
        have w7:=(jj j).apply_symm_apply ((wFF b)⁻¹*jc j (d j b) (q0 j b) (σ j b) c)
        rw [br,w7,show jj j (H cc cd (gj b^(kw+ks+mr)))=d7 j (gj b^(kw+ks+mr)) from jk j _,
          show jj j (H cc cd (pw*nr*pj^(ks*(kd+1))*nj'^mr))=d7 j (pw*nr*pj^(ks*(kd+1))*nj'^mr) from jk j _]
        set sc:=jc j (d j b) (q0 j b) (σ j b) c
        have w8:sc*ec j (d j b)^ks=ec j rs:=by
          rw [←bv];exact hrs
        calc
         (wFF b)⁻¹*sc*d7 j (gj b^(kw+ks+mr))
            = ((wFF b)⁻¹*d7 j (gj b^kw))*(sc*ec j (d j b)^ks) *
              d7 j (pj^mr)*d7 j (pj^(ks*(kd+1))*nj'^mr):=by
             simp only [bJ,br,bv]
             conv_lhs=>arg 2;arg 1;arg 2;rw [←u5]
             conv_lhs=>arg 2;arg 2;rw [u2]
             simp only [bL,br,bv,pow_mul,pj];ring
          _ = _ :=by rw [hpw,w8,bB (d7 j pw),hnr];simp only [br];ring
     rw [bE] at q5;exact⟨N1,r1,q5⟩
   obtain⟨N2,r2,u4⟩: ∃ N2 r2,(jj j).symm (q1 c)*ce (v0^N2)=ce r2:=by
     have u1:∀ p:cc,∃(D:ℕ) (q:cc),
        ce p*d7 j (v0^D)=d7 j q:=fun p=>by
       simpa only [↓reduceIte] using jA j hj 0 v0 (Or.inl ⟨rfl,rfl⟩) p
     obtain⟨Df,qf,w9⟩:=u1 f
     obtain⟨Dg,qg,z0⟩:=u1 g
     have h0:ce v0≠0:=cf cg
     have h1:ce v1≠0:=cf ch
     suffices h:∃ N2 r2,q1 c*d7 j (v0^N2)=d7 j r2 by
       obtain⟨N2,r2,u4⟩:=h
       refine⟨N2,r2,?_⟩
       apply (jj j).injective
       rwa [br,ad,jk,jk]
     rcases hj with rfl | rfl <;> fin_cases c
     · refine⟨Df,-v0*qf,?_⟩
       have u6:q1 0 = -(ce v0)⁻¹*ce f:=by
        dsimp only [q1,hO,g7];rw [ag]
        change -(ce v0)⁻¹*ce f+0*ce g = _;ring
       change q1 0 * _ = _;rw [u6,bB,w9,br,bu,show d7 1 v0=(ce v0)⁻¹ by simp [d7,v0]]
     · refine⟨Df+Dg+1,-(v1+v0*v2)*qf*v0^Dg+qg*v0^Df,?_⟩
       have u7:q1 1=(-ce v1-ce v2*(ce v0)⁻¹)*ce f+ce v0*ce g:=by
        dsimp only [q1,hO,g7];rw [ag];rfl
       change q1 1 * _ = _;rw [u7,bI,
        show (-ce v1-ce v2*(ce v0)⁻¹)*ce f*d7 1 (v0^(Df+Dg+1)) =
          (ce f*d7 1 (v0^Df))*((-ce v1-ce v2*(ce v0)⁻¹)*d7 1 v0) * d7 1 (v0^Dg) by simp only [bJ,pow_one,br];ring,
        show ce v0*ce g*d7 1 (v0^(Df+Dg+1)) =
          (ce g*d7 1 (v0^Dg))*(ce v0*d7 1 v0)*d7 1 (v0^Df) by
          simp only [bJ,pow_one,br];ring,
        w9,z0]
       simp only [bs,br,bu,d7,cn,co,cp];field_simp;ring
     · refine⟨Dg,-v0*qg,?_⟩
       have u6:q1 0 = -(ce v1)⁻¹*ce g:=by
        dsimp only [q1,hO,g9];rw [ag]
        change (0:cd)*ce f + -(ce v1)⁻¹*ce g = _;ring
       change q1 0 * _ = _;rw [u6,bB,z0,br,bu,show d7 2 v0=(ce v1)⁻¹ by simp [d7,v0]]
     · refine⟨Df+Dg+1,-qf*v0^Dg+(v1-v0*v2)*qg*v0^Df,?_⟩
       have u7:q1 1 = -ce v1*ce f+(ce v0-ce v2*(ce v1)⁻¹)*ce g:=by
        dsimp only [q1,hO,g9];rw [ag];rfl
       change q1 1 * _ = _;rw [u7,bI,
        show -ce v1*ce f*d7 2 (v0^(Df+Dg+1)) =
          (ce f*d7 2 (v0^Df))*(-ce v1*d7 2 v0)*d7 2 (v0^Dg) by
          simp only [bJ,pow_one,br];ring,
        show (ce v0-ce v2*(ce v1)⁻¹)*ce g*d7 2 (v0^(Df+Dg+1)) =
          (ce g*d7 2 (v0^Dg))*((ce v0-ce v2*(ce v1)⁻¹)*d7 2 v0) * d7 2 (v0^Df) by simp only [bJ,pow_one,br];ring,
        w9,z0]
       simp only [bs,bt,br,bu,d7,cn,co,cp]
       field_simp
   have z1:IsRelPrime (v0^N2) (pj^N1):=by
     have z2:Prime (v0:cc):=by
       have he:(finSuccEquiv ℂ 2) v0=Polynomial.X:=finSuccEquiv_X_zero (R:=ℂ) (n:=2)
       exact (MulEquiv.prime_iff (finSuccEquiv ℂ 2).toMulEquiv).mp (he.symm▸prime_X)
     have h0p:IsRelPrime v0 pj:=
       z2.irreducible.isRelPrime_iff_not_dvd.mpr fun ⟨q,hq⟩=>by
        have :=congrArg (aeval (![0,0,0]:Fin 3->ℂ)) hq
        rcases hj with rfl | rfl <;> simp [pj,dN,dO,v0,v2] at this
     exact (h0p.pow_left (m:=N2)).pow_right (n:=N1)
   obtain⟨q,hq⟩:=iO (bo N2 cg) z1 u4 q5
   exact⟨q,(jk j q).symm.trans ((congrArg (jj j) hq).trans ((jj j).apply_symm_apply _))⟩
 choose sj z3 using u0
 refine⟨sj,fun r=> ?_,fun b c=> ?_⟩
 · have q9:h5 0 j*(hO j*gU.map ce)=1:=by
     have w2:h5 0 j=hO 0*hT j:=rfl
     rw [w2,←Matrix.mul_assoc,Matrix.mul_assoc (hO 0),hY j,Matrix.mul_one];exact hZ 0
   simp_rw [z3];dsimp only [q1]
   simp_rw [q8]
   calc
    ce (s0 r)
       = ∑ k:Fin 2,(h5 0 j*(hO j*gU.map ce)) r k*ce (s0 k):=by
        rw [q9,ag]
        fin_cases r
        · change ce (s0 0)=(1:cd)*ce (s0 0)+0 * _;ring
        · change ce (s0 1)=(0:cd) * _ + 1*ce (s0 1);ring
     _ = _ :=by
        simp only [ag,ak];ring
 · rw [z3 c,←q2 b c,mul_inv_cancel_left₀ (u3 b)]
lemma jE {L:fy.Modules}
  (s:(tensorModules L iM).val.obj (op ⊤))
  (ι : Fin 4->Type) [∀ i,aI (ι i)] [∀ i,aH (ι i)]
  (d:∀ i,ι i->dY i) (q1:∀ i a,d i a≠0)
  (q7:∀ i,span (range (d i)) = ⊤)
  (τ : ∀ i (a : ι i),gw L (iZ i (d i a)))
  (uFF:∀ i,ι i->∀ j,ι j->cd) (q8:∀ i a j b,uFF i a j b≠0)
  (g0 : ι 0->cc) (q0:∀ a,g0 a≠0) (w0:∀ a,(Away (g0 a))ˣ)
  (u4:∀ a,jl (q0 a) (w0 a).val≠0)
  (w1FF : ι 1->cd) (u5:∀ b,w1FF b≠0) (g1 : ι 1->cc)
  (q4:∃ M₀,(if (1:Fin 4)=1 then dN else dO)^M₀∈span (range g1))
  (u8:∀ b,∃ kd nj',g1 b=(if (1:Fin 4)=1 then dN else dO)*nj'∧ec 1 (d 1 b)*d7 1 ((if (1:Fin 4)=1 then dN else dO)^(kd+1))=d7 1 (g1 b))
  (q9:∀ b,∃ k p,(w1FF b)⁻¹*d7 1 (g1 b^k)=d7 1 p)
  (u0:∀ a b,uFF 0 a 1 b=w1FF b*(jl (q0 a) (w0 a).val)⁻¹)
  (w2FF : ι 2->cd) (u6:∀ b,w2FF b≠0) (g2 : ι 2->cc)
  (q5:∃ M₀,(if (2:Fin 4)=1 then dN else dO)^M₀∈span (range g2))
  (u9:∀ b,∃ kd nj',g2 b=(if (2:Fin 4)=1 then dN else dO)*nj'∧ec 2 (d 2 b)*d7 2 ((if (2:Fin 4)=1 then dN else dO)^(kd+1))=d7 2 (g2 b))
  (u1:∀ b,∃ k p,(w2FF b)⁻¹*d7 2 (g2 b^k)=d7 2 p)
  (u2:∀ a b,uFF 0 a 2 b=w2FF b*(jl (q0 a) (w0 a).val)⁻¹)
  (σ : ∀ i (a : ι i),gc fx 2 iE (iZ i (d i a)))
  (hσ_def:∀ i a,σ i a=gH (V:=iM) (τ i a)
   ((tensorModules L iM).val.map (homOfLE bU).op s))
  (hσ_chg:∀ i a j b r,uFF i a j b*jc i (d i a) (q1 i a) (σ i a) r =∑ c:Fin 2,h5 i j r c*jc j (d j b) (q1 j b) (σ j b) c)
  (s0:Fin 2->cc)
  (q3:∀ a r,ce (s0 r)=(jl (q0 a) (w0 a).val)⁻¹ * jc 0 (d 0 a) (q1 0 a) (σ 0 a) r):s=0:=by
 classical
 have q2:=jD ι d q1 uFF g0 q0 w0 u4 σ hσ_chg s0 q3
 let f:cc:=gU 0 0*s0 0+gU 0 1*s0 1
 let g:cc:=gU 1 0*s0 0+gU 1 1*s0 1
 obtain⟨s1,w3,hσ1⟩:=q2 1 (Or.inl rfl) w1FF u5 g1 q4 u8
  q9 u0
 obtain⟨s2,w4,hσ2⟩:=q2 2 (Or.inr rfl) w2FF u6 g2 q5 u9
  u1 u2
 have u3:∀ r:Fin 2,(if r=0 then ce f else ce g) =
   ∑ c:Fin 2,g6 r c*d7 1 (s1 c):=fun r=>by
  have :(if r=0 then ce f else ce g) = ∑ k:Fin 2,gU.map ce r k*ce (s0 k):=
   by fin_cases r <;> simp [f,g]
  rw [this];simp_rw [w3,aD];rw [sum_comm]
  have u7:gU.map ce*h5 0 1=g6:=by
   change hT 0*(hO 0*g6)=g6
   rw [←Matrix.mul_assoc,hY 0,Matrix.one_mul]
  refine aC rfl fun c _=> ?_
  rw [←u7];simp only [ak,aE,bB]
 have w1:∀ r:Fin 2,(if r=0 then ce f else ce g) =
   ∑ c:Fin 2,g8 r c*d7 2 (s2 c):=fun r=>by
  have :(if r=0 then ce f else ce g) = ∑ k:Fin 2,gU.map ce r k*ce (s0 k):=
   by fin_cases r <;> simp [f,g]
  rw [this];simp_rw [w4,aD];rw [sum_comm]
  have u7:gU.map ce*h5 0 2=g8:=by
   change hT 0*(hO 0*g8)=g8
   rw [←Matrix.mul_assoc,hY 0,Matrix.one_mul]
  refine aC rfl fun c _=> ?_
  rw [←u7];simp only [ak,aE,bB]
 have hf1:ce f = -ce v0*d7 1 (s1 0):=by
  simpa [g6,ag] using u3 0
 have hg1:ce g=(-ce v1-ce v2*(ce v0)⁻¹)*d7 1 (s1 0) +
   (ce v0)⁻¹*d7 1 (s1 1):=by
  simpa [g6,ag] using u3 1
 have hg2:ce g = -ce v1*d7 2 (s2 0):=by
  simpa [g8,ag] using w1 1
 obtain⟨hf0,hg0⟩:=gQ f g (s1 0) (s1 1) (s2 0) (ee 1) hf1 hg2 hg1
 have q6:∀ r:Fin 2,s0 r=0:=fun r=>by
  have w7:=congrFun (congrFun gX r) 0
  have w8:=congrFun (congrFun gX r) 1
  simp only [ak,ag] at w7 w8
  have w5:gT r 0*f+gT r 1*g=s0 r:=by
   have he:gT r 0*f+gT r 1*g =
      (gT r 0*gU 0 0+gT r 1*gU 1 0)*s0 0 +
      (gT r 0*gU 0 1+gT r 1*gU 1 1)*s0 1:=by
     dsimp only [f,g];ring
   rw [he,w7,w8]
   fin_cases r
   · change (1:cc)*s0 0+0*s0 1=s0 0;ring
   · change (0:cc)*s0 0+1*s0 1=s0 1;ring
  rw [←w5,hf0,hg0,bF,bF,bH]
 have hσ0_zero:∀(a : ι 0) (r:Fin 2),jc 0 (d 0 a) (q1 0 a) (σ 0 a) r=0:=by
  intro a r
  have h0:=q3 a r
  rw [q6 r,bx] at h0
  have hwa:(jl (q0 a) (w0 a).val)⁻¹≠0:=bp
   (bf (by rw [←br,(w0 a).val_inv,bw]))
  exact (mul_eq_zero.mp h0.symm).resolve_left hwa
 have hσ_all_zero:∀ i (a : ι i),σ i a=0:=fun i a=>
  jd i (d i a) (q1 i a) (σ i a) fun r=>by
   have hc:=hσ_chg i a 0 (arbitrary (ι 0)) r
   simp only [hσ0_zero (arbitrary (ι 0)),bF,Finset.sum_const_zero] at hc
   exact (mul_eq_zero.mp hc).resolve_left (q8 i a 0 (arbitrary (ι 0)))
 refine section_ext
  (⟨(tensorModules L iM).val.presheaf,(tensorModules L iM).isSheaf⟩: TopCat.Sheaf _ fy) ⊤ s 0
  fun x _=> ?_
 obtain⟨i,y,rfl⟩:=fx.ι_jointly_surjective x
 have w2:∃ a : ι i,y∈(iY i (d i a)).1:=by
  by_contra w6
  have :span (range (d i))≤y.asIdeal:=by
   rw [span_le];rintro _ ⟨a,rfl⟩
   exact Classical.not_not.mp fun h=>w6 ⟨a,h⟩
  rw [q7 i,top_le_iff] at this
  exact y.isPrime.ne_top this
 obtain⟨a,hya⟩:=w2
 have w9:fx.ι i y∈iZ i (d i a):=⟨y,hya,rfl⟩
 rw [←germ_res_apply (tensorModules L iM).val.presheaf (homOfLE (bU:iZ i (d i a)≤⊤)) (fx.ι i y) w9 s, ←germ_res_apply (tensorModules L iM).val.presheaf (homOfLE (bU:iZ i (d i a)≤⊤)) (fx.ι i y) w9 0]
 congr 1
 rw [bx]
 refine gI (V:=iM) (τ i a) ?_
 have hz0:gH (V:=iM) (τ i a) 0=0:=
  (congrArg (iM.val.presheaf.map _)
   (bx ((gG (V:=iM) (τ i a)).app (op (iZ i (d i a)))).hom)).trans
   (bx _)
 exact ((hσ_def i a).symm.trans (hσ_all_zero i a)).trans hz0.symm
lemma jF (L:fy.Modules)
  (hL:IsLocallyFreeOfRank L 1)
  (s:(tensorModules L iM).val.obj (op ⊤)):s=0:=by
 classical
 have w2:=jn L hL
 let ι : Fin 4->Type:=fun i=>(w2 i).choose
 let _ : ∀ i,aI (ι i):=fun i=>(w2 i).choose_spec.choose
 let _ : ∀ i,aH (ι i):=fun i=>(w2 i).choose_spec.choose_spec.choose
 let d:∀ i,ι i->dY i:=fun i=>(w2 i).choose_spec.choose_spec.choose_spec.choose
 have q2:∀ i (a : ι i),d i a≠0:=
  fun i=>(w2 i).choose_spec.choose_spec.choose_spec.choose_spec.1
 have q8:∀ i,span (range (d i)) = ⊤:=
  fun i=>(w2 i).choose_spec.choose_spec.choose_spec.choose_spec.2.1
 let τ : ∀ i (a : ι i),gw L (iZ i (d i a)):=
  fun i=>(w2 i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.choose
 let uX:∀ i (a : ι i) j (b : ι j),
    (fy.presheaf.obj (op (iZ i (d i a)⊓iZ j (d j b))))ˣ:=
  fun i a j b=>((τ i a).restrict bR).b5 ((τ j b).restrict bS)
 let w4:∀ i (a : ι i) j (b : ι j),cd:=
  fun i a j b=>i7 i j (d i a) (q2 i a) (d j b) (q2 j b) (uX i a j b).val
 have q9:∀ i a j b,w4 i a j b≠0:=fun i a j b=>
  bf (by
    change i7 i j (d i a) (q2 i a) (d j b) (q2 j b) (uX i a j b).val * i7 i j (d i a) (q2 i a) (d j b) (q2 j b) (uX i a j b).inv=1
    rw [←br,(uX i a j b).val_inv,bw])
 have q7:∀ i a j b k c,w4 i a k c=w4 i a j b*w4 j b k c:=jy ι d q2 τ
 let g0 : ι 0->cc:=fun a=>(d 0 a).1
 have q1:∀ a,g0 a≠0:=fun a h=>q2 0 a (Subtype.ext h)
 have u0:span (range g0) = ⊤:=by
  rw [eq_top_iff_one]
  let dA : ι 0->A0:=d 0
  have h1:(1:A0)∈span (range dA):=by
    have ht:span (range dA) = ⊤:=q8 0
    rw [ht];exact mem_top
  obtain⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  have n3:(c.sum fun a r=>r.1*g0 a)=1:=by
    simpa only [Finsupp.sum,coe_finsetSum,smul_eq_mul,MulMemClass.coe_mul,OneMemClass.coe_one] using congrArg Subtype.val hc
  rw [←n3];refine sum_mem _ fun a _=>ar _ _ (aq ⟨a,rfl⟩)
 choose u0Loc u3 using jo ι d q2 uX 0 (Or.inl rfl) g0 (fun _=>rfl) q1
 obtain⟨w0,d3⟩:=gL g0 q1 1 (fun _=>one_dvd _)
  ⟨0,by rw [bK,u0];exact mem_top⟩
  (fun hx=>jl hx) (fun hx r=>jm hx r) u0Loc
  (fun a b c=>by rw [u3,u3,u3,←br];exact congrArg (jj 0).symm (q7 0 a 0 b 0 c))
 have z1:∀ a b : ι 0,w4 0 a 0 b =
    jl (q1 b) (w0 b).val*(jl (q1 a) (w0 a).val)⁻¹:=fun a b=>by
  have h:=congrArg (jj 0) ((u3 a b).symm.trans (d3 a b))
  rw [ad] at h
  have hid:∀ z,jj 0 z=z:=fun z=>
    a6 (f:=(jj 0).toRingHom) (g:=RingHom.id cd)
      (a9 (aT cc)
        (a7 fun p=>(jk 0 p).trans (ac (f:=d7 0) (g:=aF ℂ cc cd)
         (aB fun k=>by fin_cases k <;> simp [d7]) p))) z
  rwa [hid] at h
 let g3 : ι 3->cc:=fun b=>(d 3 b).1
 have q4:∀ b,g3 b≠0:=fun b h=>q2 3 b (Subtype.ext h)
 have u4:span (range g3) = ⊤:=by
  rw [eq_top_iff_one]
  let dA : ι 3->A0:=d 3
  have h1:(1:A0)∈span (range dA):=by
    have ht:span (range dA) = ⊤:=q8 3
    rw [ht];exact mem_top
  obtain⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  have n3:(c.sum fun b r=>r.1*g3 b)=1:=by
    simpa only [Finsupp.sum,coe_finsetSum,smul_eq_mul,MulMemClass.coe_mul,OneMemClass.coe_one] using congrArg Subtype.val hc
  rw [←n3];refine sum_mem _ fun b _=>ar _ _ (aq ⟨b,rfl⟩)
 choose u3Loc u5 using jo ι d q2 uX 3 (Or.inr rfl) g3 (fun _=>rfl) q4
 obtain⟨w30,z2⟩:=gL g3 q4 1 (fun _=>one_dvd _)
  ⟨0,by rw [bK,u4];exact mem_top⟩
  (fun hx=>jl hx) (fun hx r=>jm hx r) u3Loc
  (fun a b c=>by rw [u5,u5,u5,←br];exact congrArg (jj 3).symm (q7 3 a 3 b 3 c))
 have w5:∀ a b : ι 3,w4 3 a 3 b =
    jj 3 (jl (q4 b) (w30 b).val) * (jj 3 (jl (q4 a) (w30 a).val))⁻¹:=fun a b=>by
  have h:=congrArg (jj 3) ((u5 a b).symm.trans (z2 a b))
  rwa [ad,br,bA] at h
 let q3 : ι 0:=arbitrary (ι 0)
 let q6 : ι 3:=arbitrary (ι 3)
 let w6:cd:=
  jj 3 (jl (q4 q6) (w30 q6).val) * (jl (q1 q3) (w0 q3).val)⁻¹*(w4 0 q3 3 q6)⁻¹
 have u1:∀(a : ι 0) (b : ι 3),
    w6=jj 3 (jl (q4 b) (w30 b).val) * (jl (q1 a) (w0 a).val)⁻¹*(w4 0 a 3 b)⁻¹:=fun a b=>by
  have b0:=q7 0 q3 0 a 3 b
  have b1:=q7 0 q3 3 q6 3 b
  rw [z1 q3 a] at b0;rw [w5 q6 b] at b1
  have b2:jl (q1 a) (w0 a).val≠0:=bf (by rw [←br,(w0 a).val_inv,bw])
  have m7:jl (q1 q3) (w0 q3).val≠0:=bf (by rw [←br,(w0 q3).val_inv,bw])
  have hwb:jj 3 (jl (q4 b) (w30 b).val)≠0:=bf (by rw [←br,←br,(w30 b).val_inv,bw,bw])
  have hwb0:jj 3 (jl (q4 q6) (w30 q6).val)≠0:=bf (by rw [←br,←br,(w30 q6).val_inv,bw,bw])
  have hu1:=q9 0 a 3 b;have hu0:=q9 0 q3 3 q6
  have b3:=b0.symm.trans b1
  dsimp only [w6]
  apply bj hu1;apply bj hu0
  apply bj b2;apply bj m7
  field_simp at b3 ⊢;linear_combination b3
 let q0:df→+*cd:=(cX v2 (aF ℂ cc cd) (mk0 _ (cf ci))).toRingHom
 have u6:∀ p:cc,q0 (dG (H cc df p))=d7 3 p:=by
  intro p
  let m8:df→ₐ[ℂ] cd:=cX v2 (aF ℂ cc cd)
    (mk0 _ (cf ci))
  refine ac (f:=m8.comp (dG.comp (aF ℂ cc df)))
    (g:=d7 3) (aB fun k=> ?_) p
  change q0 (dG (H cc df (MvPolynomial.X k)))=d7 3 (MvPolynomial.X k)
  have hi:q0 (invSelf (S:=df) v2)=(ce v2)⁻¹:=by
    apply bk (cf ci)
    rw [bl (cf ci),
      show ce v2=q0 (H cc df v2) from (cY v2 (aF ℂ cc cd) _ v2).symm,
      ←br,mul_invSelf v2,bw]
  fin_cases k
  · change q0 (dG (H cc df v0))=d7 3 v0
    rw [dG,cY];simp only [aA,ah,isValue,v0,br,hi,d7];congr 1;exact cY v2 (aF ℂ cc cd) _ v0
  · change q0 (dG (H cc df v1))=d7 3 v1
    rw [dG,cY];simp only [aA,ai,ah,isValue,v1,br,hi,d7];congr 1;exact cY v2 (aF ℂ cc cd) _ v1
  · change q0 (dG (H cc df v2))=d7 3 v2
    rw [dG,cY];simp only [aA,Matrix.cons_val,isValue,v2,hi,d7]
 have u7:∀(z:cd),(z=w6∨z=w6⁻¹) →
    ∃(N:ℕ) (r:cc),z*ce (v2^N)=ce r:=fun z hz=>by
  let _ : aV df cd:=q0.toAlgebra
  let w7 : ι 3->df:=fun b=>dG (H cc df (g3 b))
  have w8:span (range w7) = ⊤:=by
    rw [eq_top_iff_one]
    have h1:(1:cc)∈span (range g3):=u4.symm▸mem_top
    obtain⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp h1
    have n3:=congrArg (fun p=>dG (H cc df p)) hc
    simp only [bw,Finsupp.sum,bz,smul_eq_mul,br] at n3
    rw [←n3];exact sum_mem _ fun b _=>ar _ _ (aq ⟨b,rfl⟩)
  refine gR v2 g0 u0 z fun a=> ?_
  have n4:∃(N1:ℕ) (x:df),z*q0 ((H cc df (g0 a))^N1) =
      q0 x:=by
    refine @gR df _ cd _ q0.toAlgebra (ι 3) _
      (H cc df (g0 a)) w7 w8 z fun b=> ?_
    have q5:∀{y:cd},
        (∃(k:ℕ) (p:cc),y*ce (g0 a^k)=ce p)∨
        (∃(k:ℕ) (p:cc),y*d7 3 (g3 b^k)=d7 3 p)∨
        (∃(k:ℕ) (u:dm),y*q0 ((H cc df (g0 a)*w7 b)^k)=q0 u.1) →
        ∃(k:ℕ) (x:df),y*q0 ((H cc df (g0 a)*w7 b)^k)=q0 x:=by
      rintro y (⟨k,p,hp⟩ | ⟨k,p,hp⟩ | ⟨k,u,hu⟩)
      · refine⟨k,H cc df p*w7 b^k,?_⟩
        rw [bL,br,←bB,show q0 (H cc df (g0 a)^k) =ce (g0 a^k) by rw [←bv];exact cY v2 (aF ℂ cc cd) _ _,hp,br]
        exact congrArg (· * _) (cY v2 (aF ℂ cc cd) _ p).symm
      · refine⟨k,dG (H cc df p)*H cc df (g0 a)^k,?_⟩
        rw [bL,br,bC (q0 (_ ^ k)),←bB,
         show q0 (w7 b^k)=d7 3 (g3 b^k) by
          simp only [w7,←bv,u6],hp,br]
        exact congrArg (· * _) (u6 p).symm
      · exact⟨k,u.1,hu⟩
    have u2:∀{y₁ y₂:cd},
        (∃ k x,y₁*q0 ((H cc df (g0 a)*w7 b)^k)=q0 x) →
        (∃ k x,y₂*q0 ((H cc df (g0 a)*w7 b)^k)=q0 x) →
        ∃ k x,(y₁*y₂)*q0 ((H cc df (g0 a)*w7 b)^k)=q0 x:=by
      rintro y₁ y₂ ⟨k₁,x1,h₁⟩ ⟨k₂,x2,h2⟩
      refine⟨k₁+k₂,x1*x2,?_⟩
      rw [bJ,br]
      calc
       y₁*y₂*(q0 (_ ^ k₁)*q0 (_ ^ k₂))
         = (y₁*q0 (_ ^ k₁))*(y₂*q0 (_ ^ k₂)):=by ring
        _ = q0 (x1*x2):=by rw [h₁,h2,br]
    have k5:∀ v:Away (g0 a),∃(k:ℕ) (p:cc),
        jl (q1 a) v*ce (g0 a^k)=ce p:=fun v=>by
      obtain⟨⟨p,_,k,rfl⟩,hv⟩:=surj (powers (g0 a)) v
      exact⟨k,p,by
            have :=congrArg (jl (q1 a)) hv
            simpa only [br,jm] using this⟩
    have k6:∀ v:Away (g3 b),∃(k:ℕ) (p:cc),
        jj 3 (jl (q4 b) v)*d7 3 (g3 b^k)=d7 3 p:=fun v=>by
      obtain⟨⟨p,_,k,rfl⟩,hv⟩:=surj (powers (g3 b)) v
      refine⟨k,p,?_⟩
      have :=congrArg (fun q=>jj 3 (jl (q4 b) q)) hv
      simpa only [br,jm,jk] using this
    obtain⟨u03,n5⟩:=jb 0 3 (d 0 a) (q2 0 a) (d 3 b) (q2 3 b) (uX 0 a 3 b)
    have n6:∀ v:Away (i4 0 3 (d 0 a) (d 3 b)),∃(k:ℕ) (u:dm),
        IsLocalization.Away.lift (i4 0 3 (d 0 a) (d 3 b))
         (mk0 (e6 0 3 _) (by
          rw [i5]
          exact bn (i2 0 (q2 0 a))
           (i2 3 (q2 3 b)))) v *
         q0 ((H cc df (g0 a)*w7 b)^k)=q0 u.1:=fun v=>by
      let _ : aV (eA 0 3) cd:=(e6 0 3).toRingHom.toAlgebra
      obtain⟨⟨u,_,k,rfl⟩,hv⟩:=surj
        (powers (i4 0 3 (d 0 a) (d 3 b))) v
      refine⟨k,u,?_⟩
      have n7:IsUnit (H (eA 0 3) cd (i4 0 3 (d 0 a) (d 3 b))):=
        mk0 _ (by
         change e6 0 3 (i4 0 3 (d 0 a) (d 3 b))≠0
         rw [i5]
         exact bn (i2 0 (q2 0 a)) (i2 3 (q2 3 b)))
      have hc:=congrArg (IsLocalization.Away.lift (i4 0 3 (d 0 a) (d 3 b)) n7) hv
      rw [br,lift_eq,lift_eq] at hc
      have n8:e6 0 3 (i4 0 3 (d 0 a) (d 3 b)^k) =
         q0 ((H cc df (g0 a)*w7 b)^k):=by
        simp only [w7,bv,i5,br,u6]
        exact congrArg (· ^ k) (congrArg (· * d7 3 (g3 b))
         ((cY v2 (aF ℂ cc cd) _ (g0 a)).symm))
      have n9:e6 0 3 u=q0 u.1:=rfl
      change _ * e6 0 3 (i4 0 3 (d 0 a) (d 3 b)^k)=e6 0 3 u at hc
      rwa [n8,n9] at hc
    have z6:(jl (q1 a) (w0 a).val)⁻¹=jl (q1 a) (w0 a).inv:=bg (by rw [←br,(w0 a).val_inv,bw])
    have z7:(jj 3 (jl (q4 b) (w30 b).val))⁻¹ =
        jj 3 (jl (q4 b) (w30 b).inv):=
      bg (by rw [←br,←br,(w30 b).val_inv,bw,bw])
    let _ : aV (eA 0 3) cd:=(e6 0 3).toRingHom.toAlgebra
    have w9:IsUnit (H (eA 0 3) cd (i4 0 3 (d 0 a) (d 3 b))):=
      mk0 _ (by
        change e6 0 3 (i4 0 3 (d 0 a) (d 3 b))≠0
        rw [i5]
        exact bn (i2 0 (q2 0 a)) (i2 3 (q2 3 b)))
    have k7:(w4 0 a 3 b)⁻¹=IsLocalization.Away.lift (i4 0 3 (d 0 a) (d 3 b))
        w9 u03.inv:=
      bg (by rw [show w4 0 a 3 b = _ from n5.symm,←br,u03.val_inv,bw])
    rcases hz with rfl | rfl
    · rw [u1 a b,z6,k7]
      exact u2 (u2 (q5 (Or.inr (Or.inl (k6 (w30 b).val))))
        (q5 (Or.inl (k5 (w0 a).inv)))) (q5 (Or.inr (Or.inr (n6 u03.inv))))
    · rw [u1 a b,bO,bO,bP,bP,z7,show w4 0 a 3 b = _ from n5.symm]
      exact u2 (q5 (Or.inr (Or.inr (n6 u03.val))))
        (u2 (q5 (Or.inl (k5 (w0 a).val))) (q5 (Or.inr (Or.inl (k6 (w30 b).inv)))))
  obtain⟨N1,x,hx⟩:=n4
  obtain⟨⟨p,_,N2,rfl⟩,hxp⟩:=surj (powers v2) x
  refine⟨N1+N2,p*g0 a^N2*v2^N1,?_⟩
  have hx':q0 x*ce (v2^N2)=ce p:=by
    have hc:=congrArg q0 hxp
    rw [br] at hc
    exact (congrArg (q0 x * ·) (cY v2 (aF ℂ cc cd) _ (v2^N2)).symm).trans
      (hc.trans (cY v2 (aF ℂ cc cd) _ p))
  have hg':q0 (H cc df (g0 a)^N1)=ce (g0 a^N1):=by
    rw [←bv];exact cY v2 (aF ℂ cc cd) _ _
  rw [hg'] at hx
  calc
   z*ce ((v2*g0 a)^(N1+N2))
      = (z*ce (g0 a^N1))*ce (v2^N2)*ce (g0 a^N2*v2^N1):=by
        simp only [bL,bJ,br,bv];ring
    _ = ce (p*g0 a^N2*v2^N1):=by
        rw [hx,hx'];simp only [br];ring
 have z8:w6≠0:=by
  dsimp only [w6]
  refine bn (bn ?_ ?_) (bp (q9 0 q3 3 q6))
  · exact bf (by
      rw [←br,←br,(w30 q6).val_inv,bw,bw])
  · exact bp (bf (by
      rw [←br,(w0 q3).val_inv,bw]))
 obtain⟨c3,n₃,u8⟩: ∃(c3:ℂˣ) (n₃:ℤ),
    w6=H ℂ cd c3.val*(ce v2)^n₃:=by
  obtain⟨N1,p1,m0⟩:=u7 w6 (Or.inl rfl)
  obtain⟨N2,p2,m1⟩:=u7 w6⁻¹ (Or.inr rfl)
  let y1:df:=H cc df p1*(invSelf (S:=df) v2)^N1
  let y2:df:=H cc df p2*(invSelf (S:=df) v2)^N2
  have b4:jl ci y1=w6:=by
    apply bj (bo N1 (cf ci))
    have z0:y1*H cc df (v2^N1)=H cc df p1:=by
      rw [bv];dsimp only [y1]
      rw [bB,←bL,bC _ (H cc df v2),mul_invSelf (S:=df) v2,bM,bD]
    rw [←bv ce,←jm ci (v2^N1),←br,z0,jm,←m0,jm]
  have hy2:jl ci y2=w6⁻¹:=by
    apply bj (bo N2 (cf ci))
    have z0:y2*H cc df (v2^N2)=H cc df p2:=by
      rw [bv];dsimp only [y2]
      rw [bB,←bL,bC _ (H cc df v2),mul_invSelf (S:=df) v2,bM,bD]
    rw [←bv ce,←jm ci (v2^N2),←br,z0,jm,←m1,jm]
  have m9:Injective (jl ci):=fun q₁ q₂ hq=>by
    obtain⟨⟨r1,_,k₁,rfl⟩,h₁⟩:=surj (powers v2) q₁
    obtain⟨⟨r2,_,k₂,rfl⟩,h2⟩:=surj (powers v2) q₂
    have hr:r1*v2^k₂=r2*v2^k₁:=(aQ cc cd) (by
      have c1:=congrArg (jl ci) h₁
      have c2:=congrArg (jl ci) h2
      simp only [br,jm] at c1 c2
      rw [br,br]
      change ce r1*ce (v2^k₂)=ce r2*ce (v2^k₁)
      rw [←c1,←c2,hq];ring)
    refine (map_units df (⟨v2^k₁,k₁,rfl⟩: powers v2)).mul_right_inj.mp ?_
    refine (map_units df (⟨v2^k₂,k₂,rfl⟩: powers v2)).mul_right_inj.mp ?_
    have e1:H cc df (v2^k₂)*(H cc df (v2^k₁)*q₁) =
        H cc df (r1*v2^k₂):=by
      rw [show H cc df (v2^k₂)*(H cc df (v2^k₁)*q₁) =q₁*H cc df (v2^k₁)*H cc df (v2^k₂) by ring,h₁,br]
    have e2:H cc df (v2^k₂)*(H cc df (v2^k₁)*q₂) =
        H cc df (r2*v2^k₁):=by
      rw [show H cc df (v2^k₂)*(H cc df (v2^k₁)*q₂) =q₂*H cc df (v2^k₂)*H cc df (v2^k₁) by ring,h2,br]
    exact e1.trans ((congrArg (H cc df) hr).trans e2.symm)
  have z0:y1*y2=1:=m9 (by rw [br,bw,b4,hy2,bl z8])
  obtain⟨c3,n₃,m2⟩:=gN 2 ⟨y1,y2,z0,bC y2 y1▸z0⟩
    (jl ci) (fun r=>jm ci r)
  exact⟨c3,n₃,b4.symm.trans m2⟩
 have m3:n₃=0:=jx ι d q2 q8 uX
  g0 (fun _=>rfl) q1 w0 (fun a b=>(u3 a b).symm.trans (d3 a b))
  g3 (fun _=>rfl) q4 w30 (fun a b=>(u5 a b).symm.trans (z2 a b))
  w6 u1 c3 n₃ u8
 let w3:∀ b : ι 3,(Away (g3 b))ˣ:=fun b=>Units.map (H ℂ (Away (g3 b))).toMonoidHom (c3⁻¹)*w30 b
 have z9:∀ b : ι 3,jj 3 (jl (q4 b) (w3 b).val) =
    H ℂ cd (c3⁻¹).val*jj 3 (jl (q4 b) (w30 b).val):=fun b=>by
  change jj 3 (jl (q4 b)
    (H cc _ (aM (c3⁻¹).val)*(w30 b).val)) = _
  rw [br,br,jm,jk]
  exact congrArg (· * _) ((d7 3).commutes (c3⁻¹).val)
 have e0:∀(a : ι 0) (b : ι 3),w4 0 a 3 b =
    jj 3 (jl (q4 b) (w3 b).val) * (jl (q1 a) (w0 a).val)⁻¹:=fun a b=>by
  have ht:w6=H ℂ cd c3.val:=by rw [u8,m3,zpow_zero,bD]
  have k8:H ℂ cd (c3⁻¹).val*H ℂ cd c3.val=1:=by
    rw [←br,Units.inv_mul,bw]
  have h:=ht.symm.trans (u1 a b)
  rw [z9 b]
  have hu:=q9 0 a 3 b
  apply bj (bp hu)
  rw [bB (H ℂ cd (c3⁻¹).val),bB (H ℂ cd (c3⁻¹).val), ←h,k8,bl hu]
 have u9:=jC ι d q2 q8 uX q7
  g0 (fun _=>rfl) q1 u0 w0 g3 (fun _=>rfl) q4 u4 w3 e0
 obtain⟨w1FF,k9,⟨g1,_,z3,m4,k0⟩,k1⟩:=u9 1 (Or.inl rfl)
 obtain⟨w2FF,n0,⟨g2,_,z4,m5,k2⟩,k3⟩:=u9 2 (Or.inr rfl)
 let σ : ∀ i (a : ι i),gc fx 2 iE (iZ i (d i a)):=fun i a=>
  gH (V:=iM) (τ i a)
    ((tensorModules L iM).val.map (homOfLE bU).op s)
 have hσ_chg:∀ i (a : ι i) j (b : ι j) (r:Fin 2),
    w4 i a j b*jc i (d i a) (q2 i a) (σ i a) r =∑ c:Fin 2,h5 i j r c*jc j (d j b) (q2 j b) (σ j b) c:=by
  intro i a j b r
  refine je i j (d i a) (q2 i a) (d j b) (q2 j b)
    (σ i a) (σ j b) (uX i a j b).val ?_ r
  let hl:iZ i (d i a)⊓iZ j (d j b)≤ iZ i (d i a):=bR
  let hr:iZ i (d i a)⊓iZ j (d j b)≤ iZ j (d j b):=bS
  let ti:iZ i (d i a)≤(⊤ : fy.Opens):=bU
  let tj:iZ j (d j b)≤(⊤ : fy.Opens):=bU
  let d0:=(tensorModules L iM).val.map (homOfLE ti).op s
  let b6:=(tensorModules L iM).val.map (homOfLE tj).op s
  have hr1:=(gJ (V:=iM) (τ i a) hl d0).symm
  have hr2:=gJ (V:=iM) (τ j b) hr b6
  have hc:∀{A B C:fy.Opens} (f:A⟶B) (g:B⟶C)
      (x:(tensorModules L iM).val.obj (op C)),
      (tensorModules L iM).val.map f.op
        ((tensorModules L iM).val.map g.op x) =
      (tensorModules L iM).val.map (f≫g).op x:=fun f g x=>
    (ConcreteCategory.comp_apply ((tensorModules L iM).val.presheaf.map g.op)
      ((tensorModules L iM).val.presheaf.map f.op) x).symm.trans
      (aa
        ((tensorModules L iM).val.presheaf.map_comp g.op f.op).symm x)
  have k4:(tensorModules L iM).val.map (homOfLE hr).op b6 =
      (tensorModules L iM).val.map (homOfLE hl).op d0:=
    (hc (homOfLE hr) (homOfLE tj) s).trans
      ((congrArg (fun k:iZ i (d i a)⊓iZ j (d j b)⟶⊤=>
        (tensorModules L iM).val.map k.op s) (elim _ _)).trans
        (hc (homOfLE hl) (homOfLE ti) s).symm)
  exact (hr2.trans (congrArg (gH (V:=iM) ((τ j b).restrict hr)) k4)).trans
    ((gK (V:=iM) ((τ i a).restrict hl) ((τ j b).restrict hr)
      ((tensorModules L iM).val.map (homOfLE hl).op d0)).trans
      (congrArg (fun v:iM.val.obj (op (iZ i (d i a)⊓iZ j (d j b)))=>gx (iZ i (d i a)⊓iZ j (d j b)) (uX i a j b).val • v) hr1))
 let m6:Fin 2->cd:=fun r=>
  (jl (q1 q3) (w0 q3).val)⁻¹ * jc 0 (d 0 q3) (q2 0 q3) (σ 0 q3) r
 have w1:∀(a : ι 0) (r:Fin 2),m6 r =
    (jl (q1 a) (w0 a).val)⁻¹ * jc 0 (d 0 a) (q2 0 a) (σ 0 a) r:=fun a r=>by
  have hc:=hσ_chg 0 q3 0 a r
  rw [h6,ag] at hc
  have d1:(1:aW (Fin 2) (Fin 2) cd) r 0*jc 0 (d 0 a) (q2 0 a) (σ 0 a) 0 +
      (1:aW (Fin 2) (Fin 2) cd) r 1*jc 0 (d 0 a) (q2 0 a) (σ 0 a) 1 =
      jc 0 (d 0 a) (q2 0 a) (σ 0 a) r:=by
    fin_cases r <;> simp [one_apply]
  have n1:w4 0 q3 0 a =
      jl (q1 a) (w0 a).val*(jl (q1 q3) (w0 q3).val)⁻¹:=
    z1 q3 a
  rw [d1,n1] at hc
  dsimp only [m6];rw [←hc]
  have b2:jl (q1 a) (w0 a).val≠0:=bf (by rw [←br,(w0 a).val_inv,bw])
  field_simp
 have n2:∀ a,jl (q1 a) (w0 a).val≠0:=fun a=>bf (by rw [←br,(w0 a).val_inv,bw])
 have z5:∀ r:Fin 2,∃ p:cc,ce p=m6 r:=fun r=>
  gS g0 u0 (m6 r) fun a=>by
    obtain⟨⟨pw,_,kw,rfl⟩,hpw⟩:=surj (powers (g0 a)) (w0 a).inv
    have hcw:(jl (q1 a) (w0 a).val)⁻¹*ce (g0 a^kw)=ce pw:=by
      have d2:(jl (q1 a) (w0 a).val)⁻¹=jl (q1 a) (w0 a).inv:=bg (by rw [←br,(w0 a).val_inv,bw])
      have hc:=congrArg (jl (q1 a))
        (hpw:(w0 a).inv*H cc _ (g0 a^kw)=H cc _ pw)
      rw [br,jm,jm] at hc
      rwa [d2]
    obtain⟨ks,rs,hs⟩:=iV (ec 0).toRingHom (d 0 a)
      (i2 0 (q2 0 a))
      ((eN 0).presheaf.map (eqToHom (i1 0 (d 0 a)).symm).op ((σ 0 a).1 0 r))
    have hs':jc 0 (d 0 a) (q2 0 a) (σ 0 a) r*ce (g0 a^ks)=ce rs.1:=hs
    refine⟨kw+ks,pw*rs.1,?_⟩
    change m6 r*ce (g0 a^(kw+ks))=ce (pw*rs.1)
    rw [w1 a r,bJ,br,
      show ((jl (q1 a) (w0 a).val)⁻¹*jc 0 (d 0 a) (q2 0 a) (σ 0 a) r) *
        (ce (g0 a^kw)*ce (g0 a^ks)) =
        ((jl (q1 a) (w0 a).val)⁻¹*ce (g0 a^kw)) * (jc 0 (d 0 a) (q2 0 a) (σ 0 a) r*ce (g0 a^ks)) by ring,
      hcw,hs',←br]
 choose s0 hs0 using z5
 exact jE s ι d q2 q8 τ w4 q9 g0 q1 w0 n2
  w1FF k9 g1 z3 m4 (fun b=>(k0 b).2) k1
  w2FF n0 g2 z4 m5 (fun b=>(k2 b).2) k3
  σ (fun _ _=>rfl) hσ_chg s0 (fun a r=>(hs0 r).trans (w1 a r))
lemma jG:¬(type_of% @OMA.S_mo_330198.main):=by
 intro q0
 have _ : IsProper fX:=f7
 obtain⟨L,hL,s,hs⟩:=q0 fy fX 2 Nat.zero_lt_two iM iN
 exact hs (jF L hL s)
end
end M
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330198.main) := M.jG

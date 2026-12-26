import OMAStatements.S_mo_353949
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Separation.Connected

/-
Proof of regular growth of Iwasawa ranks in Z_p-towers (MathOverflow 353949):
for every prime p, every non-commutative torsion-free pro-p, p-adic Lie group K,
every finitely generated left Lambda(H x K)-module M (with H = Z_p and H_n = p^n Z_p),
and every r in N, if rank_{Lambda(K)}(M_{H_n}) = p^n * r for all sufficiently large n,
then rank_{Lambda(K)}(M_H) = r.
-/

universe u v

namespace MO353949
open OMA.S_mo_353949
noncomputable section
abbrev IA (p:ℕ) [Fact p.Prime] (Γ : Type u) [Group Γ] [TopologicalSpace Γ]:=IwasawaAlg p Γ
abbrev OG (Γ : Type u) [Group Γ] [TopologicalSpace Γ]:=OpenNormalSubgroup Γ
abbrev CP (m:ℕ) (U : Type u) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]:=closedPowSubgroup m U
abbrev IT (p:ℕ) [Fact p.Prime] {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (N₁ N₂ : OG Γ):=iwasawaTransition p N₁ N₂
abbrev ZG:=ZpGroup
abbrev IU (p:ℕ) (U : Type u) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]:=IsUniformProPGroup p U
abbrev IP (p:ℕ) (U : Type u) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]:=IsPowerfulProP p U
abbrev PG (p:ℕ) (Γ : Type u) [Group Γ] [TopologicalSpace Γ]:=IsProPGroup p Γ
abbrev TF (Γ : Type u) [Group Γ]:=IsTorsionFreeGroup Γ
abbrev TS.{w}:=TopologicalSpace.{w}
abbrev TG.{w} (G : Type w) [TS G] [Group G]:=IsTopologicalGroup G
abbrev AG.{w}:=AddCommGroup.{w}
abbrev NZ.{w} (R : Type w) [MonoidWithZero R]:=nonZeroDivisors R
abbrev OL.{w₁, w₂} {R : Type w₁} [Monoid R] (S : Submonoid R) (X : Type w₂) [OreLocalization.OreSet S] [MulAction R X]:=OreLocalization S X
abbrev MA.{w₁, w₂} (k : Type w₁) (G : Type w₂) [Semiring k]:=MonoidAlgebra k G
abbrev MP.{w₁, w₂} (σ : Type w₁) (R : Type w₂) [CommSemiring R]:=MvPolynomial σ R
abbrev Pl.{w} (R : Type w) [Semiring R]:=Polynomial R
abbrev DR.{w}:=DivisionRing.{w}
abbrev FT.{w}:=Fintype.{w}
abbrev Ct.{w₁, w₂} {X : Type w₁} {Y : Type w₂} [TS X] [TS Y]:=@Continuous X Y _ _
abbrev ID.{w} (R : Type w) [Semiring R]:=IsDomain R
abbrev IK.{w} {X : Type w} [TS X]:=@IsCompact X _
abbrev Gp.{w}:=Group.{w}
abbrev Fn.{w}:=Finite.{w}
abbrev Md.{w₁, w₂}:=Module.{w₁, w₂}
abbrev SG.{w} (G : Type w) [Gp G]:=Subgroup G
abbrev SM.{w₁, w₂} (R : Type w₁) (M : Type w₂) [Semiring R] [AddCommMonoid M] [Md R M]:=Submodule R M
abbrev SN.{w} (M : Type w) [MulOneClass M]:=Submonoid M
abbrev FS.{w}:=Finset.{w}
abbrev IN.{w₁, w₂} (R : Type w₁) (M : Type w₂) [Semiring R] [AG M] [Md R M]:=IsNoetherian R M
abbrev ZM:=ZMod
abbrev MF.{w₁, w₂} (R : Type w₁) (M : Type w₂) [Semiring R] [AG M] [Md R M]:=Module.Finite R M
abbrev sS.{w₁, w₂} {R : Type w₁} {M : Type w₂} [Ring R] [AG M] [Md R M] (p : SM R M):=Submodule.Quotient.mk_surjective p
abbrev sE.{w} {α : Type w} {p : α → Prop} {a₁ a₂ : Subtype p} : a₁.1 = a₂.1 → a₁ = a₂:=Subtype.ext
abbrev gN.{w} {G : Type w} [Gp G] (H : SG G):=H.Normal
open Module.Finite (equiv of_surjective)
open Module.Finite (iff_fg)
open IsNoetherian (noetherian)
open nonZeroDivisors (ne_zero)
open Pi (single_eq_of_ne)
open OreLocalization (liftExpand_of liftExpand one_def oreNum oreDenom ore_eq zero_oreDiv' OreSet expand' zero_oreDiv add_oreDiv oreDiv_eq_iff oreDiv_smul_oreDiv oreDiv_mul_oreDiv oreDiv_add_oreDiv expand ind)
open MonoidAlgebra (single mapDomainRingHom induction_linear single_mul_single mapDomain_single mapDomainRingHom_apply single_add)
open QuotientGroup (eq_one_iff leftRel_apply mk_mul mk_pow mk_inv mk' mk_surjective)
open Submodule (mkQ mkQ_surjective span_induction quotientRel_def mem_top finrank_quotient_add_finrank subset_span)
open Submodule.Quotient (mk_eq_zero mk_add)
open Subgroup (closure_induction topologicalClosure le_topologicalClosure normal_top mem_bot relIndex_mul_index mem_sup_left mem_sup_right prod_mono closure_le normal_inf_normal)
open Finset (sum_eq_single range sum_congr sum_insert sum_range_succ sum_add_distrib sum_sub_distrib mul_sum sum_mul smul_sum sum_smul mem_filter sum_ite_eq' sum_eq_zero sum_singleton sum_empty mem_univ mem_range mem_singleton mem_sdiff mem_insert notMem_empty range_zero dvd_sum sum_biUnion filter_singleton sum_filter sum_subset sum_map induction_on univ)
open MvPolynomial (monomial monomial_mul coeff_sum coeff_monomial mem_support_iff notMem_support_iff coeff_add coeff_zero eval₂Hom_monomial X_pow_eq_monomial C_mul_monomial support_monomial)
open Polynomial (coeff_map natDegree coeff_X_pow natDegree_mul eval₂_X eval₂_C)
open Function (Surjective Injective Bijective)
open PadicInt (toZMod norm_le_pow_iff_mem_span_pow norm_eq_zpow_neg_valuation)
open Module (compHom finrank finrank_zero_of_subsingleton finrank_zero_iff finite_def)
open LinearMap (ker mem_ker finrank_range_of_inj)
open LinearEquiv (ofBijective finrank_eq)
open Multiplicative (ofAdd toAdd)
open Submonoid (coe_mul smul_def)
open OneMemClass (coe_one)
open Equiv (apply_symm_apply)
open Quotient (inductionOn' inductionOn₂' inductionOn₃' liftOn')
open ENat (ne_top_iff_exists)
open Nat (card_eq_fintype_card succ_le_of_lt not_lt_zero succ_pos le_succ le_add_right le_add_left mul_div_cancel_left div_add_mod mod_lt)
open Fin (lastCases castSucc snoc_last snoc_castSucc)
open Finsupp (equivFunOnFinite single_eq_same single_apply prod_fintype)
open Nat (succ_le_of_lt not_lt_zero succ_pos le_succ le_add_right le_add_left mul_div_cancel_left div_add_mod mod_lt)
open Ideal (mem_span_singleton)
open Fintype (ofFinite prod_option linearIndependent_iff)
open Filter (eventually_atTop)
def gc (p:ℕ):ℕ:=if p=2 then 2 else 1
lemma lU (p:ℕ) : 0 < gc p:=by
 unfold gc; split_ifs <;> omega
lemma qs (p:ℕ) : p^gc p=if p=2 then 4 else p:=by
 unfold gc; split_ifs with h
 · subst h; norm_num
 · exact pow_one p
def g1 {G:Type u} [Gp G] (m:ℕ) (N:SG G) : SG G:=Subgroup.closure {x:G | ∃ y∈N,x=y^m}
def fW {G:Type u} [Gp G] (M N : SG G) : SG G:=Subgroup.closure {x:G | ∃ y∈M,∃ z∈N,x=y*z*y⁻¹ * z⁻¹}
lemma gg {G:Type u} [Gp G] (m:ℕ) (N:SG G) {y:G} (hy : y∈N) :
  y^m∈g1 m N :=
 Subgroup.subset_closure ⟨y,hy,rfl⟩
lemma jo {G:Type u} [Gp G] (M N : SG G) {y z : G} (hy : y∈M) (hz : z∈N) :
  y*z*y⁻¹ * z⁻¹ ∈ fW M N :=
 Subgroup.subset_closure ⟨y,hy,z,hz,rfl⟩
lemma kE {G:Type u} [Gp G] (M N : SG G) {y z : G}
  (hy : y∈M) (hz : z∈N) :
  z*y*z⁻¹ * y⁻¹ ∈ fW M N:=by
 have h:=inv_mem (jo M N hy hz)
 simpa [mul_assoc] using h
lemma lD {G:Type u} [Gp G] (m:ℕ) (N:SG G) : g1 m N≤N:=(closure_le _).mpr fun _ ⟨_,hy,hx⟩ => hx ▸ N.pow_mem hy m
lemma qu {G:Type u} [Gp G] (m:ℕ) {N₁ N₂ : SG G} (h:N₁ ≤ N₂) :
  g1 m N₁ ≤ g1 m N₂ :=
 Subgroup.closure_mono fun _ ⟨y,hy,hx⟩ => ⟨y,h hy,hx⟩
lemma kw {G:Type u} [Gp G] (a b:ℕ) (N:SG G) :
  g1 (a*b) N≤g1 b (g1 a N) :=
 (closure_le _).mpr fun _ ⟨y,hy,hx⟩ =>
  hx ▸ (pow_mul y a b ▸ gg b (g1 a N) (gg a N hy))
lemma kF {G:Type u} [Gp G] (M:SG G) [hM : M.Normal] (N:SG G) :
  fW M N≤M :=
 (closure_le _).mpr fun _ ⟨y,hy,z,_,hx⟩ => by
  subst hx
  have : y*z*y⁻¹ * z⁻¹ = y*(z*y⁻¹ * z⁻¹):=by group
  rw [this]; exact M.mul_mem hy (hM.conj_mem y⁻¹ (M.inv_mem hy) z)
lemma qo {G:Type u} [Gp G] {M₁ M₂ N₁ N₂ : SG G}
  (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) : fW M₁ N₁ ≤ fW M₂ N₂ :=
 Subgroup.closure_mono fun _ ⟨y,hy,z,hz,hx⟩ => ⟨y,hM hy,z,hN hz,hx⟩
instance powGen_normal {G:Type u} [Gp G] (m:ℕ) (N:SG G) [hN : N.Normal] :
  (g1 m N).Normal:=by
 refine ⟨fun x hx g=>closure_induction (fun _ ⟨y,hy,heq⟩ => ?_)
  (by simp) (fun a b _ _ ha hb=>by simpa [mul_assoc] using mul_mem ha hb)
  (fun a _ ha=>by
   have : g*a⁻¹ * g⁻¹ = (g*a*g⁻¹)⁻¹:=by group
   rw [this]; exact inv_mem ha) hx⟩
 subst heq
 rw [show g*y^m*g⁻¹ = (g*y*g⁻¹)^m from map_pow (MulAut.conj g) y m]
 exact gg m N (hN.conj_mem y hy g)
instance commGen_normal {G:Type u} [Gp G] (M N : SG G)
  [hM : M.Normal] [hN : N.Normal] : (fW M N).Normal:=by
 refine ⟨fun x hx g=>closure_induction (fun _ ⟨y,hy,z,hz,heq⟩ => ?_)
  (by simp) (fun a b _ _ ha hb=>by simpa [mul_assoc] using mul_mem ha hb)
  (fun a _ ha=>by
   have : g*a⁻¹ * g⁻¹ = (g*a*g⁻¹)⁻¹:=by group
   rw [this]; exact inv_mem ha) hx⟩
 subst heq
 have : g*(y*z*y⁻¹ * z⁻¹)*g⁻¹ = (g*y*g⁻¹)*(g*z*g⁻¹)*(g*y*g⁻¹)⁻¹ * (g*z*g⁻¹)⁻¹:=by group
 rw [this]
 exact jo M N (hM.conj_mem y hy g) (hN.conj_mem z hz g)
lemma jD {G H : Type u} [Gp G] [Gp H] (f:G →* H) (m:ℕ) (N:SG G) :
  (g1 m N).map f=g1 m (N.map f):=by
 rw [g1,g1,MonoidHom.map_closure]
 congr 1; ext x; constructor
 · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩; exact ⟨f y,⟨y,hy,rfl⟩,map_pow f y m⟩
 · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩; exact ⟨y^m,⟨y,hy,rfl⟩,map_pow f y m⟩
lemma jO {G H : Type u} [Gp G] [Gp H] (f:G →* H) (M N : SG G) :
  (fW M N).map f=fW (M.map f) (N.map f):=by
 rw [fW,fW,MonoidHom.map_closure]
 congr 1; ext x; constructor
 ·
  rintro ⟨_,⟨y,hy,z,hz,rfl⟩,rfl⟩
  exact ⟨f y,⟨y,hy,rfl⟩,f z,⟨z,hz,rfl⟩,by simp [mul_assoc]⟩
 ·
  rintro ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨y*z*y⁻¹ * z⁻¹,⟨y,hy,z,hz,rfl⟩,by simp [mul_assoc]⟩
lemma gy {G:Type u} [Gp G] (M:SG G) :
  fW M ⊤ = ⊥ ↔ M≤Subgroup.center G:=by
 rw [eq_bot_iff,fW,closure_le]
 constructor
 ·
  intro h m hm
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : m*g*m⁻¹ * g⁻¹ = 1:=h ⟨m,hm,g,trivial,rfl⟩
  calc
   g*m=(m*g*m⁻¹ * g⁻¹)⁻¹ * (m*g):=by group
   _ = m*g:=by rw [hg,inv_one,one_mul]
 ·
  rintro h _ ⟨y,hy,z,_,rfl⟩
  have hz:=(Subgroup.mem_center_iff.mp (h hy) z).symm
  show y*z*y⁻¹ * z⁻¹ = 1
  rw [hz]; group
def f3 (p:ℕ) (G:Type u) [Gp G]:ℕ→SG G
 | 0 => ⊤
 | i+1=>g1 p (f3 p G i) ⊔ fW (f3 p G i) ⊤
instance finPSeries_normal (p:ℕ) (G:Type u) [Gp G] (i:ℕ) :
  (f3 p G i).Normal:=by
 induction i with
 | zero=>dsimp [f3]; infer_instance
 | succ i ih =>
  dsimp [f3]
  infer_instance
lemma lK (p:ℕ) (G:Type u) [Gp G] (i:ℕ) :
  f3 p G (i+1)≤f3 p G i :=
 sup_le (lD p _) (kF _ ⊤)
lemma jY (p:ℕ) (G:Type u) [Gp G] : Antitone (f3 p G):=antitone_nat_of_succ_le (lK p G)
lemma jj (p:ℕ) {G H : Type u} [Gp G] [Gp H]
  (f:G →* H) (hf : Surjective f) (i:ℕ) :
  (f3 p G i).map f=f3 p H i:=by
 induction i with
 | zero =>
  simp [f3,Subgroup.map_top_of_surjective f hf]
 | succ i ih =>
  simp only [f3,Subgroup.map_sup,jD,jO,ih,Subgroup.map_top_of_surjective f hf]
lemma jr {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G]
  [Fn G] (hG : IsPGroup p G) (N:SG G) [hN : N.Normal] (hNne : N ≠ ⊥) :
  N ⊓ Subgroup.center G ≠ ⊥:=by
 let act : MulAction G N :=
  {
   smul:=fun g x=>⟨g*x.1*g⁻¹,hN.conj_mem x.1 x.2 g⟩
   one_smul:=fun x=>sE (by show (1:G)*x.1*1⁻¹ = x.1; group)
   mul_smul:=fun g₁ g₂ x=>sE (by show (g₁ * g₂)*x.1*(g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1*g₂⁻¹)*g₁⁻¹; group) }
 let : MulAction G N:=act
 have hC:=IsPGroup.card_modEq_card_fixedPoints hG N
 obtain ⟨k,hk⟩:=hG.to_subgroup N |>.exists_card_eq
 have hA : 0 < k:=by
  rcases Nat.eq_zero_or_pos k with rfl | hE
  ·
   exfalso; apply hNne
   rw [pow_zero] at hk
   have : Subsingleton N:=Finite.card_le_one_iff_subsingleton.mp (le_of_eq hk)
   rw [eq_bot_iff]; intro x hx
   exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : N) ⟨1,N.one_mem⟩)
  · exact hE
 have hdvdN : p ∣ Nat.card N:=hk ▸ dvd_pow_self p hA.ne'
 have hdvdF : p ∣ Nat.card (MulAction.fixedPoints G N):=(Nat.ModEq.dvd_iff hC.symm dvd_rfl).mpr hdvdN
 have hF : (⟨1,N.one_mem⟩ : N)∈MulAction.fixedPoints G N:=fun g =>
  sE (by show g*1*g⁻¹ = 1; group)
 have hFpos : 0 < Nat.card (MulAction.fixedPoints G N):=@Nat.card_pos _ ⟨⟨⟨1,N.one_mem⟩,hF⟩⟩ _
 have hFge : 2≤Nat.card (MulAction.fixedPoints G N):=le_trans hp.out.two_le (Nat.le_of_dvd hFpos hdvdF)
 obtain ⟨a,b,hab⟩:=(Finite.one_lt_card_iff_nontrivial.mp (by
  omega :
  1 < Nat.card (MulAction.fixedPoints G N))).exists_pair_ne
 obtain ⟨x,hxne⟩ : ∃ x : MulAction.fixedPoints G N,x.1.1≠1:=by
  by_cases ha : a.1.1=1
  · refine ⟨b,fun hb=>hab (sE (sE (ha.trans hb.symm)))⟩
  · exact ⟨a,ha⟩
 intro hB
 apply hxne
 have hD : x.1.1∈N ⊓ Subgroup.center G:=by
  refine ⟨x.1.2,Subgroup.mem_center_iff.mpr fun g => ?_⟩
  have : g*x.1.1*g⁻¹ = x.1.1:=congrArg Subtype.val (x.2 g)
  calc
   g*x.1.1=(g*x.1.1*g⁻¹)*g:=by group
   _ = x.1.1*g:=by rw [this]
 rwa [hB,mem_bot] at hD
lemma lV {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G]
  [Fn G] (hG : IsPGroup p G) (N:SG G) [hN : N.Normal] (hNne : N ≠ ⊥) :
  fW N ⊤ < N:=by
 refine lt_of_le_of_ne (kF N ⊤) ?_
 generalize hc : Nat.card N=c
 induction c using Nat.strong_induction_on generalizing G with
 | h c ih =>
  intro heq
  have hZne:=jr hG N hNne
  set Z:=N ⊓ Subgroup.center G
  have hZnorm : Z.Normal:=inferInstance
  let π:=mk' Z
  have hπ : Surjective π:=QuotientGroup.mk'_surjective Z
  by_cases hZN : N≤Z
  ·
   have hcb : fW N ⊤ = ⊥:=(gy N).mpr (le_trans hZN inf_le_right)
   exact hNne (heq.symm.trans hcb)
  ·
   have hNmap_ne : N.map π ≠ ⊥:=by
    intro hC; apply hZN; intro x hx
    have : π x=1:=by
     have : π x∈N.map π:=⟨x,hx,rfl⟩
     rwa [hC,mem_bot] at this
    exact (eq_one_iff x).mp this
   have hZcard : 1 < Nat.card Z:=by
    rw [Finite.one_lt_card_iff_nontrivial]
    obtain ⟨z,hz,hzne⟩ : ∃ z∈Z,z≠1:=by
     by_contra hall; push Not at hall; apply hZne
     rw [eq_bot_iff]; exact hall
    exact ⟨⟨⟨z,hz⟩,⟨1,Z.one_mem⟩,fun h=>hzne (congrArg Subtype.val h)⟩⟩
   let ZN : SG N:=Z.comap N.subtype
   have hZNcard : Nat.card ZN=Nat.card Z:=Nat.card_congr
     {
      toFun:=fun x=>⟨x.1.1,x.2⟩
      invFun:=fun y=>⟨⟨y.1,y.2.1⟩,y.2⟩
      left_inv:=fun _ => rfl
      right_inv:=fun _ => rfl }
   have hA : Nat.card (N.map π)*Nat.card Z=c:=by
    rw [← hc,← hZNcard]
    have : ZN.Normal:=Subgroup.Normal.comap hZnorm N.subtype
    have hF : (N⧸(π.comp N.subtype).ker) ≃ (N.map π):=(QuotientGroup.quotientKerEquivRange (π.comp N.subtype)).toEquiv.trans
      (Equiv.setCongr (by
       ext y; constructor
       · rintro ⟨x,hx⟩; exact ⟨x.1,x.2,hx⟩
       · rintro ⟨x,hx1,hx2⟩; exact ⟨⟨x,hx1⟩,hx2⟩))
    have hD : (π.comp N.subtype).ker=ZN:=by
     ext x; change π x.1=1↔x.1∈Z; exact eq_one_iff x.1
    have h1 : Nat.card (N.map π)=Nat.card (N⧸(π.comp N.subtype).ker):=(Nat.card_congr hF).symm
    rw [h1,hD,← Subgroup.card_eq_card_quotient_mul_card_subgroup ZN]
   have hlt : Nat.card (N.map π) < c:=by
    have hE : 0 < Nat.card (N.map π):=Nat.card_pos
    nlinarith
   have hB : fW (N.map π) ⊤ = N.map π:=by
    rw [← Subgroup.map_top_of_surjective π hπ,← jO,heq]
   exact ih (Nat.card (N.map π)) hlt (hG.to_quotient Z) (N.map π) hNmap_ne rfl hB
lemma jX {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G]
  (k:ℕ) (hk : Nat.card G=p^k) : f3 p G k = ⊥:=by
 induction k generalizing G with
 | zero =>
  have : Fn G:=Nat.finite_of_card_ne_zero (hk ▸ by simp)
  rw [pow_zero] at hk
  have : Subsingleton G:=Finite.card_le_one_iff_subsingleton.mp (le_of_eq hk)
  exact Subsingleton.elim _ _
 | succ k ih =>
  have : Fn G:=Nat.finite_of_card_ne_zero (hk ▸ pow_ne_zero _ hp.out.ne_zero)
  have hG : IsPGroup p G:=IsPGroup.of_card hk
  have hA : 1 < Nat.card G:=by
   rw [hk]
   calc
    1 < p:=hp.out.one_lt
    _ = p^1:=(pow_one p).symm
    _ ≤ p^(k+1):=Nat.pow_le_pow_right hp.out.pos (succ_pos k)
  have : Nontrivial G:=Finite.one_lt_card_iff_nontrivial.mp hA
  have hZ : Subgroup.center G ≠ ⊥:=(hG.bot_lt_center).ne'
  have hZex : ∃ z : G,z∈Subgroup.center G∧z≠1:=by
   by_contra hall; push Not at hall; apply hZ
   rw [eq_bot_iff]; intro x hx; exact hall x hx
  rcases hZex with ⟨z,hz,hzne⟩
  obtain ⟨m,hm⟩:=hG z
  have hC : 0 < m:=by
   rcases Nat.eq_zero_or_pos m with rfl | hE
   ·
    exfalso; apply hzne
    simpa using hm
   · exact hE
  have hex : ∃ w∈Subgroup.center G,w≠1∧w^p=1:=by
   have hB : z^(p^m)=1:=hm
   have hD : ∀ (t:ℕ) (y:G),y∈Subgroup.center G→y≠1→y^(p^t)=1 → ∃ w∈Subgroup.center G,w≠1∧w^p=1:=by
    intro t; induction t with
    | zero=>intro y _ hne h1; simp at h1; exact absurd h1 hne
    | succ t iht =>
     intro y hy hne hyp
     by_cases h1 : y^(p^t)=1
     · exact iht y hy hne h1
     ·
      exact ⟨y^(p^t),(Subgroup.center G).pow_mem hy _,h1,
       by rwa [← pow_mul,← pow_succ]⟩
   exact hD m z hz hzne hB
  let W : SG G:=Subgroup.zpowers hex.choose
  have hWle : W≤Subgroup.center G:=Subgroup.zpowers_le.mpr hex.choose_spec.1
  have : W.Normal:=⟨fun x hx g=>by
   have hc : g*x*g⁻¹ = x:=by
    rw [Subgroup.mem_center_iff.mp (hWle hx) g]; group
   rwa [hc]⟩
  have hWcard : Nat.card W=p:=by
   rw [Nat.card_zpowers,orderOf_eq_prime hex.choose_spec.2.2 hex.choose_spec.2.1]
  have hQcard : Nat.card (G⧸W)=p^k:=by
   have:=Subgroup.card_eq_card_quotient_mul_card_subgroup W
   rw [hk,hWcard,pow_succ] at this
   exact Nat.eq_of_mul_eq_mul_right hp.out.pos this.symm
  have hQbot:=@ih (G⧸W) _ hQcard
  have hleW : f3 p G k≤W:=by
   intro x hx
   have : mk' W x∈(f3 p G k).map (mk' W):=⟨x,hx,rfl⟩
   rw [jj p _ (QuotientGroup.mk'_surjective W),hQbot,mem_bot] at this
   exact (eq_one_iff x).mp this
  rw [eq_bot_iff]
  change g1 p (f3 p G k) ⊔ fW (f3 p G k) ⊤ ≤ ⊥
  refine sup_le ?_ ?_
  ·
   refine le_trans (qu p hleW) ?_
   rw [g1,closure_le]
   rintro _ ⟨y,hy,rfl⟩
   obtain ⟨n,rfl⟩:=Subgroup.mem_zpowers_iff.mp hy
   change (hex.choose^n)^p=1
   rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hex.choose_spec.2.2,one_zpow]
  ·
   rw [← (gy W).mpr hWle]
   exact qo hleW le_rfl
lemma kx {G:Type u} [Gp G] (a b : G)
  (ha : Commute (b*a*b⁻¹ * a⁻¹) a) (hb : Commute (b*a*b⁻¹ * a⁻¹) b) (n:ℕ) :
  (a*b)^n=(b*a*b⁻¹ * a⁻¹)^(n*(n - 1) / 2)*a^n*b^n:=by
 set c:=b*a*b⁻¹ * a⁻¹
 have hba : b*a=c*(a*b):=by simp [c,mul_assoc]
 have hA : ∀ k:ℕ,b^k*a=c^k*a*b^k:=by
  intro k; induction k with
  | zero=>simp
  | succ k ih =>
   calc
    b^(k+1)*a=b^k*(b*a):=by rw [pow_succ,mul_assoc]
    _ = b^k*(c*(a*b)):=by rw [hba]
    _ = c*(b^k*a)*b:=by
     have hcb : b^k*c=c*b^k:=(hb.pow_right k).symm.eq
     calc
      b^k*(c*(a*b))=(b^k*c)*a*b:=by simp [mul_assoc]
      _ = c*(b^k*a)*b:=by rw [hcb]; simp [mul_assoc]
    _ = c*(c^k*a*b^k)*b:=by rw [ih]
    _ = c^(k+1)*a*b^(k+1):=by rw [pow_succ',pow_succ]; simp [mul_assoc]
 induction n with
 | zero=>simp
 | succ n ih =>
  have hB : (n+1)*n / 2=n*(n - 1) / 2+n:=by
   rcases n with _ | m
   · simp
   ·
    have h1 : ((m+1)*m+(m+1)*2) / 2=(m+1)*m / 2+(m+1):=Nat.add_mul_div_right _ _ (by omega : 0 < 2)
    have h2 : (m+1+1)*(m+1)=(m+1)*m+(m+1)*2:=by ring
    have h3 : m+1 - 1=m:=by omega
    rw [h2,h3,h1]
  calc
   (a*b)^(n+1)=(a*b)^n*(a*b):=pow_succ _ _
   _ = c^(n*(n - 1) / 2)*a^n*(b^n*a)*b:=by rw [ih]; simp [mul_assoc]
   _ = c^(n*(n - 1) / 2)*a^n*(c^n*a*b^n)*b:=by rw [hA n]
   _ = c^(n*(n - 1) / 2)*(a^n*c^n)*a*b^(n+1):=by
    rw [pow_succ]; simp [mul_assoc]
   _ = c^(n*(n - 1) / 2)*(c^n*a^n)*a*b^(n+1):=by
    have hac : a^n*c^n=c^n*a^n:=((ha.symm.pow_left n).pow_right n).eq
    rw [hac]
   _ = c^((n+1)*n / 2)*a^(n+1)*b^(n+1):=by
    rw [hB,pow_add c,pow_succ a n]
    simp [mul_assoc]
def gb (p:ℕ) (G:Type u) [Gp G] (N:SG G) : Prop:=fW N ⊤ ≤ g1 (p^gc p) N
lemma gb.map_surjective {p:ℕ} {G H : Type u} [Gp G] [Gp H]
  {N:SG G} (h:gb p G N) (f:G →* H) (hf : Surjective f) :
  gb p H (N.map f):=by
 unfold gb
 rw [← Subgroup.map_top_of_surjective f hf,← jO,← jD]
 exact Subgroup.map_mono h
lemma gb.powGen {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G] [Fn G]
  (hG : IsPGroup p G) {N:SG G} [hN : N.Normal] (hpot : gb p G N) :
  gb p G (g1 p N):=by
 set M:=g1 p N
 set K:=g1 (p^gc p) M
 let π₀:=mk' K
 have hπ₀ : Surjective π₀:=QuotientGroup.mk'_surjective K
 suffices h0 : fW (M.map π₀) ⊤ = ⊥ by
  intro x hx
  have : π₀ x∈fW (M.map π₀) ⊤:=by
   rw [← Subgroup.map_top_of_surjective π₀ hπ₀,← jO]
   exact ⟨x,hx,rfl⟩
  rw [h0,mem_bot] at this
  exact (eq_one_iff x).mp this
 set G₀:=G⧸K
 have hG₀ : IsPGroup p G₀:=hG.to_quotient K
 set N₀:=N.map π₀
 have : N₀.Normal:=Subgroup.Normal.map hN π₀ hπ₀
 have hM₀ : M.map π₀ = g1 p N₀:=jD π₀ p N
 have hpot₀ : gb p G₀ N₀:=hpot.map_surjective π₀ hπ₀
 have hK₀ : g1 (p^gc p) (M.map π₀) = ⊥:=by
  rw [← jD]
  rw [eq_bot_iff]
  rintro _ ⟨x,hx,rfl⟩
  exact (eq_one_iff x).mpr hx
 set C:=fW (M.map π₀) ⊤
 by_contra hCne
 have : (M.map π₀).Normal:=Subgroup.Normal.map inferInstance π₀ hπ₀
 have hClt : fW C ⊤ < C:=lV hG₀ C hCne
 let π₁:=mk' (fW C ⊤)
 have hπ₁ : Surjective π₁:=QuotientGroup.mk'_surjective (fW C ⊤)
 set Q:=G₀ ⧸ fW C ⊤
 set N₁:=N₀.map π₁
 set M₁:=(M.map π₀).map π₁
 set C₁:=C.map π₁
 have hM₁ : M₁ = g1 p N₁:=(congrArg (Subgroup.map π₁) hM₀).trans (jD π₁ p N₀)
 have hC₁ : C₁ = fW M₁ ⊤:=by
  simp [C₁,C,M₁,jO,Subgroup.map_top_of_surjective π₁ hπ₁]
 have hC₁ne : C₁ ≠ ⊥:=by
  intro hH; apply hClt.not_ge; intro x hx
  have : π₁ x∈C₁:=⟨x,hx,rfl⟩
  rw [hH,mem_bot] at this
  exact (eq_one_iff x).mp this
 have hC₁cent : C₁ ≤ Subgroup.center Q:=by
  rw [← gy,← Subgroup.map_top_of_surjective π₁ hπ₁,← jO]
  rw [eq_bot_iff]; rintro _ ⟨x,hx,rfl⟩
  exact (eq_one_iff x).mpr hx
 have hpot₁ : gb p Q N₁:=hpot₀.map_surjective π₁ hπ₁
 have hM₁exp : ∀ (e:ℕ),e=p^gc p → ∀ m∈M₁,m^e=1:=by
  intro e he; subst he
  rintro _ ⟨m,hm,rfl⟩
  have : m^(p^gc p)∈g1 (p^gc p) (M.map π₀):=gg _ _ hm
  rw [hK₀,mem_bot] at this
  rw [← map_pow,this,map_one]
 apply hC₁ne
 rw [hC₁,gy,hM₁,g1,closure_le]
 rintro _ ⟨n,hn,rfl⟩
 show n^p∈Subgroup.center Q
 rw [Subgroup.mem_center_iff]
 intro g
 by_cases hp2 : p=2
 ·
  subst hp2
  have hJ : (2:ℕ)^gc 2=4:=by simp [gc]
  have hM₁exp4 : ∀ m∈M₁,m^4=1:=hM₁exp 4 hJ.symm
  have hE : fW N₁ ⊤ ≤ g1 2 M₁:=by
   rw [hM₁]
   exact le_trans (by simpa [gb,hJ] using hpot₁) (kw 2 2 N₁)
  set W:=g1 2 M₁
  have hconjM : ∀ m∈M₁,∀ q : Q,q*m^2*q⁻¹ = (q*m*q⁻¹ * m⁻¹)^2*m^2∧(q*m*q⁻¹ * m⁻¹)^4=1:=by
   intro m hm q
   set z:=q*m*q⁻¹ * m⁻¹
   have hzC : z∈C₁:=by
    rw [hC₁]; exact kE M₁ ⊤ hm trivial
   have hzc : Commute z m:=(Subgroup.mem_center_iff.mp (hC₁cent hzC) m).symm
   have hqm : q*m*q⁻¹ = z*m:=by simp [z,mul_assoc]
   have hO : ∀ t:ℕ,q*m^t*q⁻¹ = z^t*m^t:=fun t=>by
    calc
     q*m^t*q⁻¹ = (q*m*q⁻¹)^t:=map_pow (MulAut.conj q) m t
     _ = (z*m)^t:=by rw [hqm]
     _ = z^t*m^t:=hzc.mul_pow t
   refine ⟨hO 2,?_⟩
   have h4:=hO 4
   rw [hM₁exp4 m hm,mul_one,mul_inv_cancel,mul_one] at h4
   exact h4.symm
  have hWgen_comm : ∀ m₁ ∈ M₁,∀ m₂ ∈ M₁,Commute (m₁^2) (m₂^2):=by
   intro m₁ hm₁ m₂ hm₂
   obtain ⟨h2,h4⟩:=hconjM m₁ hm₁ m₂
   set z:=m₂ * m₁ * m₂⁻¹ * m₁⁻¹
   have hzC : z∈C₁:=by rw [hC₁]; exact kE M₁ ⊤ hm₁ trivial
   have hB : ∀ t : Q,Commute z t:=fun t=>(Subgroup.mem_center_iff.mp (hC₁cent hzC) t).symm
   have hS : m₁^2*m₂ * (m₁^2)⁻¹ = z⁻¹^2*m₂:=by
    have hD : m₂ * m₁^2=z^2*m₁^2*m₂:=by
     calc
      m₂ * m₁^2=(m₂ * m₁^2*m₂⁻¹)*m₂:=by group
      _ = z^2*m₁^2*m₂:=by rw [h2]
    have hR : z^2*m₁^2=m₁^2*z^2:=(((hB m₁).pow_left 2).pow_right 2).eq
    rw [hR] at hD
    calc
     m₁^2*m₂ * (m₁^2)⁻¹
      = z⁻¹^2*(m₁^2*z^2*m₂)*(m₁^2)⁻¹:=by
       have hcz : z⁻¹^2*m₁^2=m₁^2*z⁻¹^2:=((hB (m₁^2)).inv_left.pow_left 2).eq
       calc
        m₁^2*m₂ * (m₁^2)⁻¹
         = m₁^2*((z⁻¹ * z)^2*m₂)*(m₁^2)⁻¹:=by simp
        _ = (m₁^2*z⁻¹^2)*z^2*m₂ * (m₁^2)⁻¹:=by
          rw [((Commute.refl z).inv_left).mul_pow]; simp [mul_assoc]
        _ = z⁻¹^2*(m₁^2*z^2*m₂)*(m₁^2)⁻¹:=by rw [← hcz]; simp [mul_assoc]
     _ = z⁻¹^2*(m₂ * m₁^2)*(m₁^2)⁻¹:=by rw [← hD]
     _ = z⁻¹^2*m₂:=by group
   have hsq : m₁^2*m₂^2*(m₁^2)⁻¹ = m₂^2:=by
    calc
     m₁^2*m₂^2*(m₁^2)⁻¹
      = (m₁^2*m₂ * (m₁^2)⁻¹)^2:=map_pow (MulAut.conj (m₁^2)) m₂ 2
     _ = (z⁻¹^2*m₂)^2:=by rw [hS]
     _ = (z⁻¹^2)^2*m₂^2:=(((hB m₂).inv_left).pow_left 2).mul_pow 2
     _ = (z^4)⁻¹ * m₂^2:=by rw [← pow_mul,inv_pow]
     _ = m₂^2:=by rw [h4,inv_one,one_mul]
   change m₁^2*m₂^2=m₂^2*m₁^2
   calc
    m₁^2*m₂^2=(m₁^2*m₂^2*(m₁^2)⁻¹)*m₁^2:=by group
    _ = m₂^2*m₁^2:=by rw [hsq]
  have hWcomm : ∀ a∈W,∀ b∈W,Commute a b:=by
   intro a ha
   refine closure_induction (fun _ ⟨m₁,hm₁,he₁⟩ b hb => ?_)
    (fun b _ => Commute.one_left b)
    (fun x y _ _ hx hy b hb=>(hx b hb).mul_left (hy b hb))
    (fun x _ hx b hb=>(hx b hb).inv_left) ha
   subst he₁
   exact closure_induction (fun _ ⟨m₂,hm₂,he₂⟩ => he₂ ▸ hWgen_comm m₁ hm₁ m₂ hm₂)
    (Commute.one_right _)
    (fun x y _ _ hx hy=>hx.mul_right hy)
    (fun x _ hx=>hx.inv_right) hb
  have hWexp : ∀ w∈W,w^2=1:=by
   intro w hw
   refine closure_induction (fun _ ⟨m,hm,he⟩ => ?_)
    (one_pow 2)
    (fun x y hx hy ihx ihy=>by rw [(hWcomm x hx y hy).mul_pow,ihx,ihy,mul_one])
    (fun x _ ihx=>by rw [inv_pow,ihx,inv_one]) hw
   subst he; rw [← pow_mul]; exact hM₁exp4 m hm
  have hWcent : W≤Subgroup.center Q:=by
   dsimp only [W]; rw [g1,closure_le]
   rintro _ ⟨m,hm,rfl⟩
   show m^2∈Subgroup.center Q
   rw [Subgroup.mem_center_iff]; intro q
   obtain ⟨h2,_⟩:=hconjM m hm q
   have hzW : q*m*q⁻¹ * m⁻¹ ∈ W:=hE (kE N₁ ⊤ (lD 2 N₁ (hM₁ ▸ hm)) trivial)
   rw [hWexp _ hzW,one_mul] at h2
   calc
    q*m^2=(q*m^2*q⁻¹)*q:=by group
    _ = m^2*q:=by rw [h2]
  set u:=n⁻¹ * g*n*g⁻¹
  have huW : u∈W:=by
   have hu' : u=n⁻¹ * g*(n⁻¹)⁻¹ * g⁻¹:=by dsimp [u]; rw [inv_inv]
   rw [hu']; exact hE (jo N₁ ⊤ (N₁.inv_mem hn) trivial)
  have hgn : g*n*g⁻¹ = n*u:=by dsimp [u]; group
  have hI : g*n^2*g⁻¹ = n^2:=by
   calc
    g*n^2*g⁻¹ = (g*n*g⁻¹)^2:=map_pow (MulAut.conj g) n 2
    _ = (n*u)^2:=by rw [hgn]
    _ = n^2*u^2:=(show Commute n u from Subgroup.mem_center_iff.mp (hWcent huW) n).mul_pow 2
    _ = n^2:=by rw [hWexp u huW,mul_one]
  calc
   g*n^2=(g*n^2*g⁻¹)*g:=by group
   _ = n^2*g:=by rw [hI]
 ·
  have hJ : p^gc p=p:=by simp [gc,hp2]
  have hM₁expp : ∀ m∈M₁,m^p=1:=hM₁exp p hJ.symm
  have hF : fW N₁ ⊤ ≤ M₁:=by rw [hM₁]; simpa [gb,hJ] using hpot₁
  set u:=n⁻¹ * g*n*g⁻¹
  have huM : u∈M₁:=by
   have hu' : u=n⁻¹ * g*(n⁻¹)⁻¹ * g⁻¹:=by dsimp [u]; rw [inv_inv]
   rw [hu']; exact hF (jo N₁ ⊤ (N₁.inv_mem hn) trivial)
  set c:=u*n*u⁻¹ * n⁻¹
  have hcC : c∈C₁:=by rw [hC₁]; exact jo M₁ ⊤ huM trivial
  have hA : ∀ t : Q,Commute c t:=fun t=>(Subgroup.mem_center_iff.mp (hC₁cent hcC) t).symm
  have hcp : c^p=1:=by
   have hnu : n*u*n⁻¹ = c⁻¹ * u:=by dsimp [c]; group
   have h1 : n*u^p*n⁻¹ = (c⁻¹)^p*u^p:=by
    calc
     n*u^p*n⁻¹ = (n*u*n⁻¹)^p:=map_pow (MulAut.conj n) u p
     _ = (c⁻¹ * u)^p:=by rw [hnu]
     _ = (c⁻¹)^p*u^p:=((hA u).inv_left).mul_pow p
   rw [hM₁expp u huM,mul_one,mul_one,mul_inv_cancel,inv_pow] at h1
   exact inv_eq_one.mp h1.symm
  have hP : Odd p:=hp.out.odd_of_ne_two hp2
  obtain ⟨t,ht⟩:=hP
  have hL : p*(p - 1) / 2=p*t:=by
   have : p - 1=2*t:=by omega
   rw [this,show p*(2*t)=(p*t)*2 by ring,Nat.mul_div_cancel _ (by omega)]
  have hgn : g*n*g⁻¹ = n*u:=by dsimp [u]; group
  have hQ : g*n^p*g⁻¹ = n^p:=by
   calc
    g*n^p*g⁻¹ = (g*n*g⁻¹)^p:=map_pow (MulAut.conj g) n p
    _ = (n*u)^p:=by rw [hgn]
    _ = c^(p*(p - 1) / 2)*n^p*u^p :=
     kx n u (hA n) (hA u) p
    _ = n^p:=by
     rw [hL,pow_mul,hcp,one_pow,one_mul,hM₁expp u huM,mul_one]
  calc
   g*n^p=(g*n^p*g⁻¹)*g:=by group
   _ = n^p*g:=by rw [hQ]
lemma f9 {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G]
  [Fn G] (hG : IsPGroup p G) (hC : gb p G ⊤) (i:ℕ) :
  gb p G (f3 p G i)∧f3 p G (i+1)=g1 p (f3 p G i):=by
 have hB : ∀ N : SG G,gb p G N→g1 p N ⊔ fW N ⊤ = g1 p N:=by
  intro N hN
  refine sup_eq_left.mpr (le_trans hN ?_)
  have : p^gc p=p*p^(gc p - 1):=by
   conv_lhs=>rw [← Nat.sub_add_cancel (lU p),pow_succ']
  rw [this]
  exact le_trans (kw p (p^(gc p - 1)) N) (lD _ _)
 induction i with
 | zero =>
  exact ⟨hC,hB ⊤ hC⟩
 | succ i ih =>
  have hA : gb p G (f3 p G (i+1)):=by
   rw [ih.2]; exact ih.1.powGen hG
  exact ⟨hA,hB _ hA⟩
lemma j0 {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G] [Fn G]
  (hG : IsPGroup p G) (hE : gb p G ⊤) (j:ℕ) {a b : G}
  (ha : a∈f3 p G 0) (hb : b∈f3 p G j) :
  ((a*b)^p)⁻¹ * (a^p*b^p)∈f3 p G (j+2):=by
 let _:=ha
 let L:=f3 p G (j+2)
 let π:=mk' L
 have hπ : Surjective π:=QuotientGroup.mk'_surjective L
 suffices h : π ((a*b)^p) = π a^p * π b^p by
  refine (eq_one_iff (((a*b)^p)⁻¹ * (a^p*b^p))).mp ?_
  change π (((a*b)^p)⁻¹ * (a^p*b^p))=1
  rw [map_mul,map_inv,h,map_mul,map_pow,map_pow,inv_mul_cancel]
 rw [map_pow,map_mul]
 have hLbot : f3 p (G⧸L) (j+2) = ⊥:=by
  rw [← jj p π hπ]
  rw [eq_bot_iff]; rintro _ ⟨x,hx,rfl⟩; exact (eq_one_iff x).mpr hx
 have hpotQ : gb p (G⧸L) ⊤:=by
  rw [← Subgroup.map_top_of_surjective π hπ]; exact hE.map_surjective π hπ
 have hGQ : IsPGroup p (G⧸L):=hG.to_quotient L
 have hbQ : π b∈f3 p (G⧸L) j:=by
  rw [← jj p π hπ]; exact ⟨b,hb,rfl⟩
 obtain ⟨hpot_j,hsucc_j⟩:=f9 hGQ hpotQ j
 obtain ⟨hpot_j1,hsucc_j1⟩:=f9 hGQ hpotQ (j+1)
 by_cases hp2 : p=2
 ·
  subst hp2
  have hB : fW (f3 2 (G⧸L) j) ⊤ = ⊥:=by
   rw [eq_bot_iff,← hLbot,hsucc_j1,hsucc_j]
   exact le_trans (by simpa [gb,gc] using hpot_j) (kw 2 2 _)
  have hbc : π b∈Subgroup.center (G⧸L):=(gy _).mp hB hbQ
  exact (show Commute (π a) (π b) from Subgroup.mem_center_iff.mp hbc (π a)).mul_pow 2
 ·
  have hC : p^gc p=p:=by simp [gc,hp2]
  set c:=π b * π a*(π b)⁻¹ * (π a)⁻¹
  have hc1 : c∈f3 p (G⧸L) (j+1):=by
   rw [hsucc_j]
   have hle : fW (f3 p (G⧸L) j) ⊤ ≤ g1 p (f3 p (G⧸L) j) :=
    by simpa [gb,hC] using hpot_j
   exact hle (jo _ ⊤ hbQ trivial)
  have hA : f3 p (G⧸L) (j+1)≤Subgroup.center (G⧸L):=by
   rw [← gy,eq_bot_iff,← hLbot,hsucc_j1]
   simpa [gb,hC] using hpot_j1
  have hcc : ∀ t : G⧸L,Commute c t:=fun t=>(Subgroup.mem_center_iff.mp (hA hc1) t).symm
  have hcp : c^p=1:=by
   have : c^p∈f3 p (G⧸L) (j+2):=hsucc_j1 ▸ gg p _ hc1
   rwa [hLbot,mem_bot] at this
  obtain ⟨t,ht⟩:=hp.out.odd_of_ne_two hp2
  have hD : p*(p - 1) / 2=p*t:=by
   have : p - 1=2*t:=by omega
   rw [this,show p*(2*t)=(p*t)*2 by ring,Nat.mul_div_cancel _ (by omega)]
  rw [kx (π a) (π b) (hcc (π a)) (hcc (π b)) p,hD,pow_mul,hcp,one_pow,one_mul]
lemma jf {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G] [Fn G]
  (hG : IsPGroup p G) (hC : gb p G ⊤) (i:ℕ) :
  ∀ y∈f3 p G (i+1),∃ x∈f3 p G i,(x^p)⁻¹ * y∈f3 p G (i+2):=by
 intro y hy
 rw [(f9 hG hC i).2] at hy
 refine closure_induction (fun _ ⟨x,hx,he⟩ => ?_)
  ⟨1,(f3 p G i).one_mem,by simp⟩
  (fun u v _ _ ⟨x₁,hx₁,h₁⟩ ⟨x₂,hx₂,h₂⟩ => ?_)
  (fun u _ ⟨x,hx,h⟩ => ?_) hy
 · subst he; exact ⟨x,hx,by simp⟩
 ·
  refine ⟨x₁ * x₂,mul_mem hx₁ hx₂,?_⟩
  have hm:=j0 hG hC i (Subgroup.mem_top x₁) hx₂
  have hB:=(finPSeries_normal p G (i+2)).conj_mem _ h₁ (x₂^p)⁻¹
  have hA:=mul_mem hm (mul_mem hB h₂)
  convert hA using 1; group
 ·
  refine ⟨x⁻¹,inv_mem hx,?_⟩
  have h1:=inv_mem ((finPSeries_normal p G (i+2)).conj_mem _ h (x^p))
  have h2 : ((x⁻¹)^p)⁻¹ * u⁻¹ = ((x^p)*((x^p)⁻¹ * u)*(x^p)⁻¹)⁻¹:=by
   rw [inv_pow]; group
  rwa [h2]
lemma j8 {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G] [Fn G]
  (hG : IsPGroup p G) (hD : gb p G ⊤) (i:ℕ) (y:G)
  (hy : y∈f3 p G (i+1)) :
  ∃ x∈f3 p G i,x^p=y:=by
 obtain ⟨k,hk⟩:=hG.exists_card_eq
 have hA : ∀ t:ℕ,∃ x∈f3 p G i,(x^p)⁻¹ * y∈f3 p G (i+2+t):=by
  intro t; induction t with
  | zero=>exact jf hG hD i y hy
  | succ t ih =>
   obtain ⟨x,hx,hxt⟩:=ih
   obtain ⟨z,hz,hzt⟩:=jf hG hD (i+1+t) _ (by simpa [show i+1+t+1=i+2+t by omega] using hxt)
   refine ⟨x*z,mul_mem hx (jY p G (by omega) hz),?_⟩
   have hm:=j0 hG hD (i+1+t) (Subgroup.mem_top x) hz
   have hB:=mul_mem (show _ ∈ f3 p G (i+2+(t+1)) by
    simpa [show i+1+t+2=i+2+(t+1) by omega] using hm)
    (by simpa [show i+1+t+2=i+2+(t+1) by omega] using hzt)
   have heq : ((x*z)^p)⁻¹ * y=(((x*z)^p)⁻¹ * (x^p*z^p))*((z^p)⁻¹ * ((x^p)⁻¹ * y)):=by group
   rwa [heq]
 obtain ⟨x,hx,hxk⟩:=hA k
 have hC : f3 p G (i+2+k) = ⊥:=eq_bot_iff.mpr (le_trans (jY p G (by omega))
   (jX k hk).le)
 rw [hC,mem_bot,inv_mul_eq_one] at hxk
 exact ⟨x,hx,hxk⟩
lemma lu {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G] [Fn G]
  (hG : IsPGroup p G) (hB : gb p G ⊤) :
  g1 (p^gc p) (⊤ : SG G)=f3 p G (gc p):=by
 by_cases hp2 : p=2
 ·
  subst hp2
  have hA : gc 2=2:=rfl
  rw [hA,show (2:ℕ)^2=4 by norm_num]
  apply le_antisymm
  ·
   rw [(f9 hG hB 1).2,(f9 hG hB 0).2]
   exact kw 2 2 ⊤
  ·
   intro y hy
   obtain ⟨w,hw,rfl⟩:=j8 hG hB 1 y hy
   obtain ⟨x,_,rfl⟩:=j8 hG hB 0 w hw
   rw [← pow_mul]
   exact gg 4 ⊤ trivial
 ·
  have hA : gc p=1:=if_neg hp2
  rw [hA,pow_one,(f9 hG hB 0).2]
  rfl
lemma lh {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G] [Fn G]
  (hG : IsPGroup p G) (hB : gb p G ⊤) (i:ℕ) :
  ∃ φ : (f3 p G i⧸(f3 p G (i+1)).comap (f3 p G i).subtype) →*
    (f3 p G (i+1)⧸(f3 p G (i+2)).comap (f3 p G (i+1)).subtype),
   Surjective φ ∧
   ∀ x : f3 p G i,φ (QuotientGroup.mk x)=QuotientGroup.mk ⟨x.1^p,(f9 hG hB i).2 ▸ gg p _ x.2⟩:=by
 let Pi:=f3 p G i
 let Pi1:=f3 p G (i+1)
 let Pi2:=f3 p G (i+2)
 let Ki : SG Pi:=Pi1.comap Pi.subtype
 let Ki1 : SG Pi1:=Pi2.comap Pi1.subtype
 have : Ki.Normal:=Subgroup.Normal.comap inferInstance Pi.subtype
 have : Ki1.Normal:=Subgroup.Normal.comap inferInstance Pi1.subtype
 have hA : ∀ x : Pi,x.1^p∈Pi1:=fun x=>by
  dsimp [Pi1]; rw [(f9 hG hB i).2]; exact gg p _ x.2
 let ψ : Pi →* (Pi1⧸Ki1) :=
  {
   toFun:=fun x=>QuotientGroup.mk ⟨x.1^p,hA x⟩
   map_one':=by
    apply (eq_one_iff _).mpr
    show (1:G)^p∈Pi2; simp
   map_mul':=fun x y=>by
    symm; rw [← mk_mul,QuotientGroup.eq]
    show (x.1^p*y.1^p)⁻¹ * (x.1*y.1)^p∈Pi2
    have h:=inv_mem (j0 hG hB i (Subgroup.mem_top x.1) y.2)
    convert h using 1; group }
 have hC : Ki ≤ ψ.ker:=by
  intro x hx
  rw [MonoidHom.mem_ker]
  apply (eq_one_iff _).mpr
  show x.1^p∈Pi2
  dsimp [Pi2]; rw [(f9 hG hB (i+1)).2]; exact gg p _ hx
 refine ⟨QuotientGroup.lift Ki ψ hC,?_,fun _ => rfl⟩
 intro q; refine inductionOn' q fun y => ?_
 obtain ⟨x,hx,hxy⟩:=jf hG hB i y.1 y.2
 refine ⟨QuotientGroup.mk ⟨x,hx⟩,QuotientGroup.eq.mpr hxy⟩
def f1 {G:Type u} [Monoid G] {d:ℕ} (g:Fin d→G) (a:Fin d→ℕ) : G:=((List.finRange d).map (fun j=>g j^a j)).prod
lemma jU {G:Type u} [Monoid G] {d:ℕ} (g:Fin d→G) :
  f1 g (fun _ => 0)=1:=by
 unfold f1
 have : (List.finRange d).map (fun j=>g j^(0:ℕ))=(List.finRange d).map (fun _ => (1:G)):=by simp
 rw [this]
 induction (List.finRange d) with
 | nil=>rfl
 | cons _ _ ih=>rw [List.map_cons,List.prod_cons,one_mul,ih]
lemma fN {G H : Type u} [Monoid G] [Monoid H] (f:G →* H) {d:ℕ}
  (g:Fin d→G) (a:Fin d→ℕ) :
  f (f1 g a)=f1 (f ∘ g) a:=by
 unfold f1
 rw [map_list_prod,List.map_map]
 congr 1; ext j; simp
lemma l8 {G:Type u} [Monoid G] {d:ℕ} (g:Fin d→G)
  (a b:Fin d→ℕ) (hc : ∀ i j:Fin d,Commute (g i^b i) (g j)) :
  f1 g a*f1 g b=f1 g (fun j=>a j+b j):=by
 unfold f1
 have hA : ∀ l : List (Fin d),(l.map fun j=>g j^a j).prod*(l.map fun j=>g j^b j).prod=(l.map fun j=>g j^(a j+b j)).prod:=by
  intro l; induction l with
  | nil=>simp
  | cons i l ih =>
   simp only [List.map_cons,List.prod_cons]
   have hcl : Commute (g i^b i) ((l.map fun j=>g j^a j).prod):=Commute.list_prod_right _ _ fun x hx=>by
     obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
     exact (hc i j).pow_right (a j)
   calc
    g i^a i*(l.map fun j=>g j^a j).prod*(g i^b i*(l.map fun j=>g j^b j).prod)
     = g i^a i*((l.map fun j=>g j^a j).prod*g i^b i)*(l.map fun j=>g j^b j).prod:=by simp [mul_assoc]
    _ = g i^a i*(g i^b i*(l.map fun j=>g j^a j).prod) *
       (l.map fun j=>g j^b j).prod:=by rw [hcl.symm.eq]
    _ = (g i^a i*g i^b i) *
       ((l.map fun j=>g j^a j).prod*(l.map fun j=>g j^b j).prod):=by
      simp [mul_assoc]
    _ = g i^(a i+b i)*(l.map fun j=>g j^(a j+b j)).prod:=by
      rw [← pow_add,ih]
 exact hA (List.finRange d)
lemma kY {p:ℕ} [hp:Fact p.Prime] {G:Type u} [Gp G] [Fn G]
  (hG : IsPGroup p G) (hL : gb p G ⊤) {d:ℕ} (g:Fin d→G)
  (hK : ∀ x : G,∃ e:Fin d→ℕ,(∀ j,e j < p)∧(f1 g e)⁻¹ * x∈f3 p G 1) :
  ∀ (k:ℕ) (x:G),∃ a:Fin d→ℕ,(∀ j,a j < p^k)∧(f1 g a)⁻¹ * x∈f3 p G k:=by
 have hC : ∀ (k:ℕ) (y:G),y∈f3 p G k → ∃ e:Fin d→ℕ,(∀ j,e j < p)∧(f1 g (fun j=>p^k*e j))⁻¹ * y∈f3 p G (k+1):=by
  intro k; induction k with
  | zero =>
   intro y _
   obtain ⟨e,he,hy⟩:=hK y
   exact ⟨e,he,by simpa using hy⟩
  | succ k ih =>
   intro y hy
   obtain ⟨w,hw,rfl⟩:=j8 hG hL k y hy
   obtain ⟨e,he,hwe⟩:=ih w hw
   refine ⟨e,he,?_⟩
   let π:=mk' (f3 p G (k+2))
   refine (eq_one_iff _).mp ?_
   show π ((f1 g (fun j=>p^(k+1)*e j))⁻¹ * w^p)=1
   rw [map_mul,map_inv,inv_mul_eq_one]
   have h1 : ∀ z∈f3 p G k,∀ z'∈f3 p G k,π ((z*z')^p) = π (z^p) * π (z'^p):=by
    intro z hz z' hz'
    have:=j0 hG hL k (Subgroup.mem_top z) hz'
    have hq : π (((z*z')^p)⁻¹ * (z^p*z'^p))=1:=(eq_one_iff _).mpr this
    rw [map_mul,map_inv,inv_mul_eq_one,map_mul] at hq
    exact hq
   have hA : ∀ l : List (Fin d),(l.map fun j=>g j^(p^k*e j)).prod∈f3 p G k:=by
    intro l; induction l with
    | nil=>simp
    | cons i l ihl =>
     simp only [List.map_cons,List.prod_cons]
     refine mul_mem ?_ ihl
     rw [pow_mul]
     have hH : ∀ m:ℕ,g i^(p^m)∈f3 p G m:=fun m=>by
      induction m with
      | zero=>simp [f3]
      | succ m ihm =>
       rw [pow_succ,pow_mul,(f9 hG hL m).2]
       exact gg p _ ihm
     exact (f3 p G k).pow_mem (hH k) (e i)
   have hJ : ∀ l : List (Fin d),π (((l.map fun j=>g j^(p^k*e j)).prod)^p) = π ((l.map fun j=>g j^(p^(k+1)*e j)).prod):=by
    intro l; induction l with
    | nil=>simp
    | cons i l ihl =>
     simp only [List.map_cons,List.prod_cons]
     have him : g i^(p^k*e i)∈f3 p G k:=by
      simpa using hA [i]
     rw [h1 _ him _ (hA l),ihl,map_mul]
     congr 2
     rw [← pow_mul,show p^k*e i*p=p^(k+1)*e i by rw [pow_succ]; ring]
   have hB : π (((f1 g (fun j=>p^k*e j))⁻¹ * w)^p)=1:=by
    apply (eq_one_iff _).mpr
    rw [(f9 hG hL (k+1)).2]
    exact gg p _ hwe
   have hE : π (w^p) = π ((f1 g (fun j=>p^k*e j))^p):=by
    have h1w:=h1 (f1 g (fun j=>p^k*e j)) (hA (List.finRange d))
     ((f1 g (fun j=>p^k*e j))⁻¹ * w)
     (jY p G (le_succ k) hwe)
    have hD : f1 g (fun j=>p^k*e j)*((f1 g (fun j=>p^k*e j))⁻¹ * w)=w:=by group
    have hw1 : π (w^p) = π ((f1 g (fun j=>p^k*e j))^p) * π (((f1 g (fun j=>p^k*e j))⁻¹ * w)^p):=by
     rw [← h1w,hD]
    rw [hB,mul_one] at hw1; exact hw1
   rw [hE]
   exact (hJ (List.finRange d)).symm
 intro k; induction k with
 | zero =>
  intro x
  exact ⟨fun _ => 0,fun _ => by simp,by simp [f3]⟩
 | succ k ih =>
  intro x
  obtain ⟨a,ha,hax⟩:=ih x
  obtain ⟨e,he,hex⟩:=hC k _ hax
  refine ⟨fun j=>a j+p^k*e j,fun j => ?_,?_⟩
  ·
   have h1 : e j+1≤p:=he j
   calc
    a j+p^k*e j < p^k+p^k*e j:=Nat.add_lt_add_right (ha j) _
    _ = p^k*(e j+1):=by ring
    _ ≤ p^k*p:=Nat.mul_le_mul_left _ h1
    _ = p^(k+1):=(pow_succ p k).symm
  ·
   let π:=mk' (f3 p G (k+1))
   rw [← eq_one_iff]; change π _ = 1; rw [map_mul,map_inv,inv_mul_eq_one]
   have hH : ∀ (i:Fin d) (m:ℕ),g i^(p^m)∈f3 p G m:=fun i m=>by
    induction m with
    | zero=>simp [f3]
    | succ m ihm =>
     rw [pow_succ,pow_mul,(f9 hG hL m).2]
     exact gg p _ ihm
   have hF : ∀ i j:Fin d,Commute ((π ∘ g) i^(p^k*e i)) ((π ∘ g) j):=by
    intro i j
    have hM : g i^(p^k*e i)∈f3 p G k:=by
     rw [pow_mul]; exact (f3 p G k).pow_mem (hH i k) (e i)
    have hI : g i^(p^k*e i)*g j*(g i^(p^k*e i))⁻¹ * (g j)⁻¹ ∈ f3 p G (k+1):=mem_sup_right (jo _ ⊤ hM trivial)
    have hq : π (g i^(p^k*e i)*g j*(g i^(p^k*e i))⁻¹ * (g j)⁻¹)=1:=(eq_one_iff _).mpr hI
    simp only [Function.comp_apply,Commute,SemiconjBy]
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_pow] at hq
    calc
     π (g i)^(p^k*e i) * π (g j)
      = (π (g i)^(p^k*e i) * π (g j)*(π (g i)^(p^k*e i))⁻¹ * (π (g j))⁻¹)*(π (g j) * π (g i)^(p^k*e i)):=by group
     _ = π (g j) * π (g i)^(p^k*e i):=by rw [hq,one_mul]
   have hq : π ((f1 g (fun j=>p^k*e j))⁻¹ * ((f1 g a)⁻¹ * x))=1:=(eq_one_iff _).mpr hex
   rw [map_mul,map_inv,inv_mul_eq_one] at hq
   rw [fN,← l8 (π ∘ g) a (fun j=>p^k*e j) hF,← fN,← fN,hq,← map_mul]; congr 1; group
lemma l2 {p:ℕ} [hp:Fact p.Prime] {A:Type u} [CommGroup A] [Fn A]
  (hD : ∀ a : A,a^p=1) :
  ∃ (d:ℕ) (g:Fin d→A),Nat.card A=p^d ∧ ∀ a : A,∃ e:Fin d→ℕ,(∀ j,e j < p)∧f1 g e=a:=by
 let addA:=Additive A
 have hA : ∀ x : addA,(p:ℕ)•x=0:=fun x=>by
  change Additive.ofMul ((Additive.toMul x)^p)=0
  rw [hD,ofMul_one]
 let modA : Md (ZM p) addA :=
  {
   smul:=fun r x=>r.val•x
   one_smul:=fun x=>by
    change (1:ZM p).val•x=x
    have : Fact (1 < p):=⟨hp.out.one_lt⟩
    rw [ZMod.val_one p,one_nsmul]
   mul_smul:=fun r s x=>by
    change (r*s).val•x=r.val•(s.val•x)
    rw [ZMod.val_mul]
    have h1 : (r.val*s.val)•x=((r.val*s.val) % p)•x:=by
     have hd:=(div_add_mod (r.val*s.val) p).symm
     have hC : (p*(r.val*s.val / p))•x=0:=by
      rw [mul_comm,mul_nsmul,hA]
     calc
      (r.val*s.val)•x=(p*(r.val*s.val / p)+r.val*s.val % p)•x:=congrArg (· • x) hd
      _ = ((r.val*s.val) % p)•x:=by rw [add_nsmul,hC,zero_add]
    rw [← h1,mul_comm,mul_nsmul]
   smul_zero:=fun r=>nsmul_zero r.val
   smul_add:=fun r x y=>nsmul_add x y r.val
   add_smul:=fun r s x=>by
    change (r+s).val•x=r.val•x+s.val•x
    rw [ZMod.val_add]
    have h1 : (r.val+s.val)•x=((r.val+s.val) % p)•x:=by
     have hd:=(div_add_mod (r.val+s.val) p).symm
     have hC : (p*((r.val+s.val) / p))•x=0:=by
      rw [mul_comm,mul_nsmul,hA]
     calc
      (r.val+s.val)•x=(p*((r.val+s.val) / p)+(r.val+s.val) % p)•x:=congrArg (· • x) hd
      _ = ((r.val+s.val) % p)•x:=by rw [add_nsmul,hC,zero_add]
    rw [← h1,add_nsmul]
   zero_smul:=fun x=>by change (0:ZM p).val•x=0; simp }
 let _:=modA
 have : Fn addA:=‹Fn A›
 have : MF (ZM p) addA:=Module.Finite.of_finite
 set d:=finrank (ZM p) addA
 let b : Module.Basis (Fin d) (ZM p) addA:=Module.finBasis (ZM p) addA
 refine ⟨d,fun j=>Additive.toMul (b j),?_,?_⟩
 ·
  have hcard : Nat.card A=Nat.card (Fin d→ZM p):=Nat.card_congr (Additive.ofMul.trans b.equivFun.toEquiv)
  rw [hcard,Nat.card_fun,Nat.card_zmod,Nat.card_fin]
 ·
  intro a
  let c:=b.repr (Additive.ofMul a)
  refine ⟨fun j=>(c j).val,fun j=>(c j).val_lt,?_⟩
  have hE : ∑ j:Fin d,(c j).val•b j=Additive.ofMul a:=b.sum_repr _
  have hB : ∀ l : List (Fin d),(l.map fun j=>Additive.toMul (b j)^(c j).val).prod=Additive.toMul ((l.map fun j=>(c j).val•b j).sum):=fun l=>by
   induction l with
   | nil=>simp
   | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih]
    rfl
  unfold f1
  rw [hB,← Fin.sum_univ_def,hE,toMul_ofMul]
lemma lL {X:Type u} [TS X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] (x:X) {V:Set X} (hVopen : IsOpen V) (hxV : x∈V) :
  ∃ C : Set X,IsClopen C∧x∈C∧C ⊆ V:=by
 let S : Set (Set X):={C:Set X | IsClopen C∧x∈C}
 have hSinter : ⋂₀ S={x}:=by
  have hcc : connectedComponent x={x}:=by
   ext y; simp only [Set.mem_singleton_iff]; constructor
   ·
    intro hy
    exact TotallyDisconnectedSpace.isTotallyDisconnected_univ (connectedComponent x)
     (Set.subset_univ _) isPreconnected_connectedComponent hy mem_connectedComponent
   · rintro rfl; exact mem_connectedComponent
  rw [← hcc,connectedComponent_eq_iInter_isClopen x]
  ext y; simp [S]
 have hB : (⋂ C : S,C.1 ∩ Vᶜ) = ∅:=by
  ext y; simp only [Set.mem_iInter,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_empty_iff_false,iff_false,not_forall]
  by_cases hy : y∈V
  · exact ⟨⟨Set.univ,isClopen_univ,Set.mem_univ x⟩,fun h=>h.2 hy⟩
  ·
   have hyx : y≠x:=fun h=>hy (h ▸ hxV)
   have : y ∉ ⋂₀ S:=by rw [hSinter]; exact hyx
   rw [Set.mem_sInter] at this; push Not at this
   obtain ⟨C,hC,hyC⟩:=this
   exact ⟨⟨C,hC⟩,fun h=>hyC h.1⟩
 have hA : ∀ i : S,IsClosed (i.1 ∩ Vᶜ):=fun i=>i.2.1.isClosed.inter hVopen.isClosed_compl
 have : Nonempty S:=⟨⟨Set.univ,isClopen_univ,Set.mem_univ x⟩⟩
 obtain ⟨F,hF⟩:=IsCompact.elim_finite_subfamily_closed isCompact_univ (fun i : S=>i.1 ∩ Vᶜ)
  hA (by rw [hB,Set.inter_empty])
 let C₀ : Set X:=⋂ i∈F,(i:S).1
 refine ⟨C₀,isClopen_biInter_finset fun i _ => i.2.1,Set.mem_iInter₂.mpr fun i _ => i.2.2,?_⟩
 intro y hy
 by_contra hyV
 have : y∈Set.univ ∩ ⋂ i∈F,((i:S).1 ∩ Vᶜ):=⟨Set.mem_univ y,Set.mem_iInter₂.mpr fun i hi=>⟨Set.mem_iInter₂.mp hy i hi,hyV⟩⟩
 rw [hF] at this; exact this
lemma g5 {Γ : Type u} [Gp Γ] [TS Γ]
  [TG Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
  {V:Set Γ} (hVopen : IsOpen V) (h1V : (1 : Γ)∈V) :
  ∃ N : OG Γ,(N.1 : Set Γ) ⊆ V:=by
 obtain ⟨C,hCclopen,h1C,hCV⟩:=lL (1 : Γ) hVopen h1V
 let Hset : Set Γ:={g : Γ | ∀ c∈C,c*g∈C}
 have h1H : (1 : Γ)∈Hset:=fun c hc=>by simpa using hc
 have hHsub : Hset ⊆ C:=fun g hg=>by simpa using hg 1 h1C
 have hHopen : IsOpen Hset:=by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  have hD : ∀ c : C,∃ (Uc Wc : Set Γ),IsOpen Uc∧IsOpen Wc∧c.1∈Uc∧g∈Wc ∧ ∀ u∈Uc,∀ w∈Wc,u*w∈C:=by
   intro c
   have hC : IsOpen ((fun p : Γ × Γ => p.1*p.2) ⁻¹' C):=hCclopen.isOpen.preimage continuous_mul
   obtain ⟨Uc,Wc,hUo,hWo,hcU,hgW,hB⟩:=isOpen_prod_iff.mp hC c.1 g (hg c.1 c.2)
   exact ⟨Uc,Wc,hUo,hWo,hcU,hgW,fun u hu w hw=>hB (Set.mk_mem_prod hu hw)⟩
  choose Uc Wc hUo hWo hcU hgW hB using hD
  obtain ⟨F,hF⟩:=hCclopen.isClosed.isCompact.elim_finite_subcover Uc hUo
   (fun c hc=>Set.mem_iUnion.mpr ⟨⟨c,hc⟩,hcU ⟨c,hc⟩⟩)
  refine ⟨⋂ i∈F,Wc i,?_,isOpen_biInter_finset fun i _ => hWo i,Set.mem_iInter₂.mpr fun i _ => hgW i⟩
  intro w hw c hc
  obtain ⟨i,hiF,hci⟩:=Set.mem_iUnion₂.mp (hF hc)
  exact hB i c hci w (Set.mem_iInter₂.mp hw i hiF)
 let H : SG Γ :=
  {
   carrier:=Hset ∩ (Inv.inv ⁻¹' Hset)
   one_mem':=⟨h1H,by simpa using h1H⟩
   mul_mem':=fun {a b} ha hb =>
    ⟨fun c hc=>by
     simpa [mul_assoc] using hb.1 (c*a) (ha.1 c hc),
     fun c hc=>by
      show c*(a*b)⁻¹ ∈ C
      rw [mul_inv_rev,← mul_assoc]
      exact ha.2 _ (hb.2 c hc)⟩
   inv_mem':=fun ha=>⟨ha.2,by simpa using ha.1⟩ }
 have hHo : IsOpen (H:Set Γ):=hHopen.inter (hHopen.preimage continuous_inv)
 have hHC : (H:Set Γ) ⊆ C:=fun g hg=>hHsub hg.1
 obtain ⟨F,hF⟩:=isCompact_univ.elim_finite_subcover (fun x : Γ => (fun y=>y*x) ⁻¹' H)
  (fun x=>hHo.preimage (continuous_id.mul continuous_const))
  (fun x _ => Set.mem_iUnion.mpr ⟨x⁻¹,by show x*x⁻¹ ∈ H; simp⟩)
 let N : SG Γ:=⨅ x : Γ,Subgroup.map (MulAut.conj x).toMonoidHom H
 have hNnorm : N.Normal:=⟨fun n hn g=>by
  simp only [N,Subgroup.mem_iInf] at hn ⊢
  intro x
  obtain ⟨h,hh,hxh⟩:=hn (g⁻¹ * x)
  refine ⟨h,hh,?_⟩
  have : x*h*x⁻¹ = g*((g⁻¹ * x)*h*(g⁻¹ * x)⁻¹)*g⁻¹:=by group
  change x*h*x⁻¹ = g*n*g⁻¹
  rw [this,show (g⁻¹ * x)*h*(g⁻¹ * x)⁻¹ = n from hxh]⟩
 have hNeq : (N:Set Γ) = ⋂ x∈F,((fun y=>x⁻¹ * y*x) ⁻¹' (H:Set Γ)):=by
  ext n; simp only [SetLike.mem_coe,N,Subgroup.mem_iInf,Set.mem_iInter,Set.mem_preimage]
  constructor
  ·
   intro hn x _
   obtain ⟨h,hh,hxh⟩:=hn x
   have : x⁻¹ * n*x=h:=by
    change x*h*x⁻¹ = n at hxh; rw [← hxh]; group
   rwa [this]
  ·
   intro hn x
   obtain ⟨y,hyF,hxy⟩:=Set.mem_iUnion₂.mp (hF (Set.mem_univ x⁻¹))
   have hA : x⁻¹ * y∈H:=hxy
   have hy : y⁻¹ * n*y∈H:=hn y hyF
   have hx : x⁻¹ * n*x∈H:=by
    have h1:=H.mul_mem hA (H.mul_mem hy (H.inv_mem hA))
    convert h1 using 1; group
   refine ⟨x⁻¹ * n*x,hx,?_⟩
   change x*(x⁻¹ * n*x)*x⁻¹ = n
   group
 have hNo : IsOpen (N:Set Γ):=by
  rw [hNeq]
  exact isOpen_biInter_finset fun x _ =>
   hHo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
 have hNsub : (N:Set Γ) ⊆ V:=fun n hn=>by
  obtain ⟨h,hh,h1h⟩:=Subgroup.mem_iInf.mp hn 1
  have : h=n:=by simpa using h1h
  exact hCV (hHC (this ▸ hh))
 exact ⟨⟨N,hNnorm,hNo⟩,hNsub⟩
lemma fC {p:ℕ} {Γ : Type u} [Gp Γ] [TS Γ]
  [TG Γ] (hΓ : PG p Γ) (S:SG Γ) (x : Γ) :
  x∈S.topologicalClosure ↔ ∀ N : OG Γ,QuotientGroup.mk x∈S.map (mk' N.1):=by
 obtain ⟨hB,ht2,htd,_⟩:=hΓ
 constructor
 ·
  intro hx N
  let W : Set Γ:=(fun y=>y*x⁻¹) ⁻¹' (N.1 : Set Γ)
  have hC : IsOpen W:=N.2.2.preimage (continuous_id.mul continuous_const)
  have hA : x∈W:=by show x*x⁻¹ ∈ N.1; simp
  obtain ⟨s,hs1,hsS⟩:=mem_closure_iff.mp hx W hC hA
  have hn : s*x⁻¹ ∈ N.1:=hs1
  have hD : s=(s*x⁻¹)*x:=by group
  set n:=s*x⁻¹
  refine ⟨s,hsS,?_⟩
  symm; apply QuotientGroup.eq.mpr
  rw [hD]
  have : x⁻¹ * (n*x)=x⁻¹ * n*(x⁻¹)⁻¹:=by group
  rw [this]; exact N.2.1.conj_mem n hn x⁻¹
 ·
  intro h
  change x∈closure (S:Set Γ); rw [mem_closure_iff]
  intro U hUo hxU
  have hV : IsOpen ((fun y=>x*y) ⁻¹' U):=hUo.preimage (continuous_const.mul continuous_id)
  obtain ⟨N,hN⟩:=g5 hV (by simpa using hxU)
  obtain ⟨s,hsS,hsx⟩:=h N
  have : x⁻¹ * s∈N.1:=QuotientGroup.eq.mp hsx.symm
  refine ⟨s,?_,hsS⟩
  have hsU : x*(x⁻¹ * s)∈U:=hN this
  convert hsU using 1; group
lemma kM {p:ℕ} {Γ : Type u} [Gp Γ] [TS Γ]
  [TG Γ] (hΓ : PG p Γ) {x : Γ}
  (h : ∀ N : OG Γ,x∈N.1) : x=1:=by
 have:=hΓ.2.1
 have hA : x∈(⊥ : SG Γ).topologicalClosure:=by
  rw [fC hΓ]
  intro N; simp [(eq_one_iff x).mpr (h N)]
 have hcl : IsClosed ((⊥ : SG Γ) : Set Γ):=by
  convert isClosed_singleton (x:=(1 : Γ))
  ext y; simp
 simpa [topologicalClosure,hcl.closure_eq] using hA
lemma go {Γ : Type u} [Gp Γ] [TS Γ] [TG Γ]
  (H:SG Γ) (hH : IsOpen (H:Set Γ)) : IsClosed (H:Set Γ) :=
 by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y=>y*x⁻¹) ⁻¹' (H:Set Γ),?_,hH.preimage (continuous_id.mul continuous_const),
   by show x*x⁻¹ ∈ H; simp⟩
  intro y hy hyH
  apply hx
  have : x=(y*x⁻¹)⁻¹ * y:=by group
  rw [this]; exact H.mul_mem (H.inv_mem hy) hyH
lemma f2 {p:ℕ} [hp:Fact p.Prime] {Γ : Type u} [Gp Γ]
  [TS Γ] (hΓ : PG p Γ) (N:OG Γ) :
  Fn (Γ ⧸ N.1):=by
 obtain ⟨k,hk⟩:=hΓ.2.2.2 N.1 N.2.1 N.2.2
 exact Nat.finite_of_card_ne_zero (hk ▸ pow_ne_zero k hp.out.ne_zero)
lemma gh {p:ℕ} {Γ : Type u} [Gp Γ] [TS Γ]
  (hΓ : PG p Γ) (N:OG Γ) : IsPGroup p (Γ ⧸ N.1):=by
 obtain ⟨k,hk⟩:=hΓ.2.2.2 N.1 N.2.1 N.2.2
 exact IsPGroup.of_card hk
lemma f8 (p:ℕ) (U:Type u) [Gp U] [TS U]
  [TG U] (i:ℕ) :
  lowerPSeries p U (i+1)=(g1 p (lowerPSeries p U i) ⊔ fW (lowerPSeries p U i) ⊤).topologicalClosure:=by
 simp only [lowerPSeries,g1,fW,Subgroup.closure_union]
 congr 3; ext x; simp
instance lowerPSeries_normal (p:ℕ) (U:Type u) [Gp U] [TS U]
  [TG U] (i:ℕ) : (lowerPSeries p U i).Normal:=by
 induction i with
 | zero=>dsimp [lowerPSeries]; infer_instance
 | succ i ih =>
  rw [f8]
  exact Subgroup.is_normal_topologicalClosure _
lemma jP (p:ℕ) (U:Type u) [Gp U] [TS U]
  [TG U] (i:ℕ) : lowerPSeries p U (i+1)≤lowerPSeries p U i:=by
 induction i with
 | zero=>simp [lowerPSeries]
 | succ i _ =>
  rw [f8]
  have hcl : IsClosed (lowerPSeries p U (i+1) : Set U):=by
   rw [f8]; exact Subgroup.isClosed_topologicalClosure _
  exact (Subgroup.topologicalClosure_minimal _
   (sup_le (lD p _) (kF _ ⊤)) hcl)
lemma fQ (p:ℕ) (U:Type u) [Gp U] [TS U]
  [TG U] : Antitone (lowerPSeries p U) :=
 antitone_nat_of_succ_le (jP p U)
lemma gD (p:ℕ) {U V : Type u} [Gp U] [TS U]
  [TG U] [Gp V] [TS V] [TG V]
  (f:U →* V) (hf : Ct f) (i:ℕ) :
  lowerPSeries p U i≤(lowerPSeries p V i).comap f:=by
 induction i with
 | zero=>simp [lowerPSeries]
 | succ i ih =>
  rw [f8]
  have hcl : IsClosed (((lowerPSeries p V (i+1)).comap f) : Set U):=by
   have hV : IsClosed (lowerPSeries p V (i+1) : Set V):=by
    rw [f8]; exact Subgroup.isClosed_topologicalClosure _
   exact hV.preimage hf
  refine Subgroup.topologicalClosure_minimal _ ?_ hcl
  rw [f8]
  intro x hx
  show f x∈(g1 p (lowerPSeries p V i) ⊔ fW (lowerPSeries p V i) ⊤).topologicalClosure
  apply le_topologicalClosure
  have hfx : f x∈(g1 p (lowerPSeries p U i) ⊔ fW (lowerPSeries p U i) ⊤).map f:=⟨x,hx,rfl⟩
  rw [Subgroup.map_sup] at hfx
  have hA : (g1 p (lowerPSeries p U i)).map f ⊔ (fW (lowerPSeries p U i) ⊤).map f≤g1 p (lowerPSeries p V i) ⊔ fW (lowerPSeries p V i) ⊤:=sup_le (by
   rintro _ ⟨w,hw,rfl⟩
   exact mem_sup_left (closure_induction
    (fun _ ⟨y,hy,he⟩ => by subst he; rw [map_pow]; exact gg p _ (ih hy))
    (by simp) (fun _ _ _ _ ha hb=>by rw [map_mul]; exact mul_mem ha hb)
    (fun _ _ ha=>by rw [map_inv]; exact inv_mem ha) hw)) (by
   rintro _ ⟨w,hw,rfl⟩
   exact mem_sup_right (closure_induction
    (fun _ ⟨y,hy,z,_,he⟩ => by
     subst he; simp only [map_mul,map_inv]; exact jo _ ⊤ (ih hy) trivial)
    (by simp) (fun _ _ _ _ ha hb=>by rw [map_mul]; exact mul_mem ha hb)
    (fun _ _ ha=>by rw [map_inv]; exact inv_mem ha) hw))
  exact hA hfx
lemma gM {Γ : Type u} [Gp Γ] [TS Γ]
  [TG Γ] (S:SG Γ) (N:OG Γ) :
  S.topologicalClosure.map (mk' N.1)=S.map (mk' N.1):=by
 let π:=mk' N.1
 apply le_antisymm
 ·
  rw [Subgroup.map_le_iff_le_comap]
  have hA : IsOpen (((S.map π).comap π) : Set Γ):=by
   rw [isOpen_iff_forall_mem_open]
   intro g hg
   refine ⟨(fun y=>y*g⁻¹) ⁻¹' (N.1 : Set Γ),?_,N.2.2.preimage (continuous_id.mul continuous_const),by show g*g⁻¹ ∈ N.1; simp⟩
   intro y hy
   have hgy : g⁻¹ * y∈N.1:=by
    have he : g⁻¹ * y=g⁻¹ * (y*g⁻¹)*(g⁻¹)⁻¹:=by group
    rw [he]; exact N.2.1.conj_mem (y*g⁻¹) hy g⁻¹
   have hπ : π y = π g:=(QuotientGroup.eq.mpr hgy).symm
   change π y∈S.map π; rwa [hπ]
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.le_comap_map π S)
   (go _ hA)
 · exact Subgroup.map_mono (le_topologicalClosure S)
lemma g9 (p:ℕ) {U:Type u} [Gp U] [TS U]
  [TG U] (N:OG U) (i:ℕ) :
  (lowerPSeries p U i).map (mk' N.1)=f3 p (U⧸N.1) i:=by
 let π:=mk' N.1
 have hπ : Surjective π:=QuotientGroup.mk'_surjective N.1
 induction i with
 | zero=>exact Subgroup.map_top_of_surjective π hπ
 | succ i ih =>
  rw [f8,gM,Subgroup.map_sup,jD,jO,ih,Subgroup.map_top_of_surjective π hπ,f3]
lemma gV {p:ℕ} {U:Type u} [Gp U] [TS U]
  [TG U] (hU : PG p U) (i:ℕ) (x:U) :
  x∈lowerPSeries p U i ↔ ∀ N : OG U,QuotientGroup.mk x∈f3 p (U⧸N.1) i:=by
 rcases i with _ | i
 · simp [lowerPSeries,f3]
 ·
  rw [f8,fC hU]
  refine forall_congr' fun N => ?_
  rw [← gM,← f8,g9]
lemma kh (m:ℕ) {U:Type u} [Gp U] [TS U]
  [TG U] (N:OG U) :
  (CP m U).map (mk' N.1)=g1 m (⊤ : SG (U⧸N.1)):=by
 have heq : CP m U=(g1 m (⊤ : SG U)).topologicalClosure:=by
  simp [closedPowSubgroup,g1]
 rw [heq,gM,jD,Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N.1)]
lemma gu {p:ℕ} {U:Type u} [Gp U] [TS U]
  [TG U] (hA : IP p U) (N:OG U) :
  gb p (U⧸N.1) ⊤:=by
 rw [gb,fW,closure_le]
 rintro _ ⟨q₁,_,q₂,_,rfl⟩
 refine inductionOn₂' q₁ q₂ fun x y => ?_
 rw [qs,← kh]
 exact ⟨x*y*x⁻¹ * y⁻¹,hA x y,by simp [mul_assoc]⟩
lemma gW {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (hU : PG p U)
  (hA : IP p U) :
  CP (if p=2 then 4 else p) U=lowerPSeries p U (gc p):=by
 ext x
 have heq : CP (if p=2 then 4 else p) U=(g1 (p^gc p) (⊤ : SG U)).topologicalClosure:=by
  simp [closedPowSubgroup,g1,qs]
 rw [heq,fC hU,gV hU]
 refine forall_congr' fun N => ?_
 have:=f2 hU N
 rw [jD,Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N.1),lu (gh hU N) (gu hA N)]
lemma fw {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (hU : PG p U) (N:OG U) :
  ∃ k:ℕ,lowerPSeries p U k≤N.1:=by
 obtain ⟨k,hk⟩:=hU.2.2.2 N.1 N.2.1 N.2.2
 refine ⟨k,fun x hx => ?_⟩
 have hA : mk' N.1 x∈(lowerPSeries p U k).map (mk' N.1):=⟨x,hx,rfl⟩
 rw [g9,jX k hk,mem_bot] at hA
 exact (eq_one_iff x).mp hA
def f5 {p:ℕ} {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) (k:ℕ) : OG U :=
 ⟨lowerPSeries p U k,inferInstance,(hU.2.2.2 k).1⟩
lemma gp {p:ℕ} {U:Type u} [Gp U] [TS U]
  [TG U] (N:OG U) {j:ℕ} (hN : N.1≤lowerPSeries p U j) :
  (f3 p (U⧸N.1) j).comap (mk' N.1)=lowerPSeries p U j:=by
 rw [← g9 p N j]
 ext x; simp only [Subgroup.mem_comap,Subgroup.mem_map]
 constructor
 ·
  rintro ⟨y,hy,hyx⟩
  have : y⁻¹ * x∈N.1:=QuotientGroup.eq.mp hyx
  have hA:=(lowerPSeries p U j).mul_mem hy (hN this)
  simpa using hA
 · intro hx; exact ⟨x,hx,rfl⟩
lemma kg {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U]
  (hpro : PG p U) (hfg : IsTopologicallyFG U) (h2 : IP p U)
  (htf : TF U) (hN : ∀ i:ℕ,IsOpen (lowerPSeries p U i : Set U)) :
  IU p U:=by
 refine ⟨hpro,hfg,h2,fun i=>⟨hN i,?_⟩⟩
 let ON:ℕ→OG U:=fun k=>⟨lowerPSeries p U k,inferInstance,hN k⟩
 have hZ : ∀ k:ℕ,Fn (U⧸lowerPSeries p U k):=fun k =>
  f2 hpro (ON k)
 have hX : ∀ k:ℕ,0 < Nat.card (U⧸lowerPSeries p U k):=fun k=>by
  have:=hZ k; exact Nat.card_pos
 let idx:ℕ→ℕ:=fun k =>
  Nat.card (lowerPSeries p U k ⧸
   (lowerPSeries p U (k+1)).comap (lowerPSeries p U k).subtype)
 have hW : ∀ k:ℕ,Nat.card (U⧸lowerPSeries p U (k+1))=Nat.card (U⧸lowerPSeries p U k)*idx k:=by
  intro k
  have:=hZ (k+1); have:=hZ k
  have hle : lowerPSeries p U (k+1)≤lowerPSeries p U k:=jP p U k
  have h1:=relIndex_mul_index hle
  have h6 : (lowerPSeries p U k).index=Nat.card (U⧸lowerPSeries p U k):=rfl
  have hQ : (lowerPSeries p U (k+1)).index=Nat.card (U⧸lowerPSeries p U (k+1)):=rfl
  have hT : (lowerPSeries p U (k+1)).relIndex (lowerPSeries p U k)=idx k:=rfl
  rw [hT,h6,hQ] at h1
  linarith
 have hO : idx 0=Nat.card (U⧸lowerPSeries p U 1):=by
  have h:=hW 0
  have h0 : Nat.card (U⧸lowerPSeries p U 0)=1:=by
   have : Subsingleton (U⧸lowerPSeries p U 0):=⟨fun a b=>inductionOn₂' a b fun x y =>
     QuotientGroup.eq.mpr (by simp [lowerPSeries])⟩
   exact Nat.card_unique
  rw [h0,one_mul] at h; exact h.symm
 suffices hconst : ∀ k:ℕ,idx (k+1)=idx k by
  rw [hW i,← hO]
  congr 1
  induction i with
  | zero=>rfl
  | succ k ih=>exact (hconst k).trans ih
 intro k
 let N:=ON (k+2)
 have:=f2 hpro N
 have hQN:=gh hpro N
 have hpowN:=gu h2 N
 obtain ⟨φ,hφsurj,hφap⟩:=lh hQN hpowN k
 let π:=mk' N.1
 have hA : ∀ j:ℕ,j+1≤k+2→idx j=Nat.card (f3 p (U⧸N.1) j ⧸
    (f3 p (U⧸N.1) (j+1)).comap (f3 p (U⧸N.1) j).subtype):=by
  intro j hj
  let Pj:=f3 p (U⧸N.1) j
  let Pj1:=f3 p (U⧸N.1) (j+1)
  let Kj : SG (lowerPSeries p U j):=(lowerPSeries p U (j+1)).comap (lowerPSeries p U j).subtype
  let Qj : SG Pj:=Pj1.comap Pj.subtype
  have : Kj.Normal:=Subgroup.Normal.comap inferInstance _
  have : Qj.Normal:=Subgroup.Normal.comap inferInstance _
  have hH:=gp N (fQ p U (by omega : j≤k+2))
  have hC:=gp N (fQ p U hj)
  let f : lowerPSeries p U j →* (Pj⧸Qj) :=
   {
    toFun:=fun x=>QuotientGroup.mk ⟨π x.1,by
     have : x.1∈Pj.comap π:=by rw [hH]; exact x.2
     exact this⟩
    map_one':=(eq_one_iff _).mpr (by show π 1∈Pj1; rw [map_one]; exact Pj1.one_mem)
    map_mul':=fun _ _ => rfl }
  have hE : Surjective f:=by
   intro q; refine inductionOn' q fun y => ?_
   obtain ⟨x,hx⟩:=mk_surjective y.1
   have hx' : π x=y.1:=hx
   have hxU : x∈lowerPSeries p U j:=by rw [← hH]; show π x∈Pj; rw [hx']; exact y.2
   refine ⟨⟨x,hxU⟩,?_⟩; apply QuotientGroup.eq.mpr
   show (π x)⁻¹ * y.1∈Pj1; rw [hx',inv_mul_cancel]; exact Pj1.one_mem
  have hI : f.ker=Kj:=by
   ext x
   change QuotientGroup.mk (s:=Qj) ⟨π x.1,_⟩ = 1↔x.1∈lowerPSeries p U (j+1)
   rw [eq_one_iff,← hC]; rfl
  have hU:=QuotientGroup.quotientKerEquivOfSurjective f hE
  change Nat.card (lowerPSeries p U j⧸Kj) = _
  rw [← hI]
  exact Nat.card_congr hU.toEquiv
 have hle : idx (k+1) ≤ idx k:=by
  rw [hA (k+1) le_rfl,hA k (by omega)]
  exact Nat.card_le_card_of_surjective φ hφsurj
 by_contra hne
 have hlt : idx (k+1) < idx k:=lt_of_le_of_ne hle hne
 have hF : ¬ Injective φ:=by
  intro h4
  rw [hA (k+1) le_rfl,hA k (by omega)] at hlt
  exact hlt.ne (Nat.card_congr (Equiv.ofBijective φ ⟨h4,hφsurj⟩)).symm
 obtain ⟨y₀,hy₀k,hy₀nk1,hy₀p⟩ :
   ∃ y₀ : U,y₀ ∈ lowerPSeries p U k∧y₀ ∉ lowerPSeries p U (k+1)∧y₀^p∈lowerPSeries p U (k+2):=by
  have hK : ∃ q,φ q=1∧q≠1:=by
   by_contra hall; push Not at hall; apply hF
   intro a b hab
   have : φ (a⁻¹ * b)=1:=by rw [map_mul,map_inv,hab,inv_mul_cancel]
   exact inv_mul_eq_one.mp (hall _ this)
  obtain ⟨q,hq1,hqne⟩:=hK
  obtain ⟨z,rfl⟩:=mk_surjective q
  obtain ⟨y₀,hy₀eq⟩:=mk_surjective z.1
  have hJ:=gp N (fQ p U (by omega : k≤k+2))
  have hG:=gp N (fQ p U (by omega : k+1≤k+2))
  have hB:=gp N (le_refl _)
  have hy₀eq' : π y₀ = z.1:=hy₀eq
  have hy₀k : y₀ ∈ lowerPSeries p U k:=by
   rw [← hJ]; show π y₀ ∈ f3 p (U⧸N.1) k; rw [hy₀eq']; exact z.2
  have hy₀nk1 : y₀ ∉ lowerPSeries p U (k+1):=by
   intro h3; apply hqne; apply (eq_one_iff _).mpr
   show z.1∈f3 p (U⧸N.1) (k+1); rw [← hy₀eq']; rw [← hG] at h3; exact h3
  have hy₀p : y₀^p∈lowerPSeries p U (k+2):=by
   rw [← hB]; show π (y₀^p)∈f3 p (U⧸N.1) (k+2); rw [map_pow,hy₀eq']
   rw [hφap] at hq1
   have hq1':=(eq_one_iff _).mp hq1
   exact hq1'
  exact ⟨y₀,hy₀k,hy₀nk1,hy₀p⟩
 have h5 : ∀ t:ℕ,∃ y : U,y∈lowerPSeries p U k∧y ∉ lowerPSeries p U (k+1)∧y^p∈lowerPSeries p U (k+2+t):=by
  intro t; induction t with
  | zero=>exact ⟨y₀,hy₀k,hy₀nk1,hy₀p⟩
  | succ t ih =>
   obtain ⟨y,hyk,hynk1,hyp⟩:=ih
   let M:=ON (k+3+t)
   have:=f2 hpro M
   have hQM:=gh hpro M
   have hpowM:=gu h2 M
   have hypM : mk' M.1 (y^p)⁻¹ ∈ f3 p (U⧸M.1) (k+2+t):=by
    rw [← g9]; exact ⟨(y^p)⁻¹,inv_mem hyp,rfl⟩
   have hypM' : (mk' M.1 y^p)⁻¹ ∈ f3 p (U⧸M.1) (k+1+t+1):=by
    rw [← map_pow,← map_inv,show k+1+t+1=k+2+t by omega]; exact hypM
   obtain ⟨zq,hzq,hzqp⟩:=jf hQM hpowM (k+1+t) _ hypM'
   obtain ⟨z,rfl⟩:=mk_surjective zq
   have hM : z∈lowerPSeries p U (k+1+t):=by
    rw [← gp M (fQ p U (by omega))]; exact hzq
   have hV : z∈lowerPSeries p U (k+1):=fQ p U (by omega) hM
   refine ⟨y*z,mul_mem hyk (fQ p U (by omega) hV),
    fun h3=>hynk1 (by simpa using mul_mem h3 (inv_mem hV)),?_⟩
   rw [← gp M (by
    show lowerPSeries p U (k+3+t)≤lowerPSeries p U (k+2+(t+1))
    exact le_of_eq (by congr 1; omega))]
   change mk' M.1 ((y*z)^p)∈f3 p (U⧸M.1) (k+2+(t+1))
   have hm:=j0 hQM hpowM (k+1+t)
    (Subgroup.mem_top (mk' M.1 y)) hzq
   have hD : k+1+t+2=k+2+(t+1):=by omega
   rw [hD] at hm hzqp
   set qy : U⧸M.1:=mk' M.1 y
   set qz : U⧸M.1:=mk' M.1 z
   have hm' : ((qy*qz)^p)⁻¹ * (qy^p*qz^p)∈f3 p (U⧸M.1) (k+2+(t+1)):=hm
   have hz' : (qz^p)⁻¹ * (qy^p)⁻¹ ∈ f3 p (U⧸M.1) (k+2+(t+1)):=hzqp
   have hP:=inv_mem hz'
   have hL:=mul_mem hP (inv_mem hm')
   have heq : (qy*qz)^p=((qz^p)⁻¹ * (qy^p)⁻¹)⁻¹ * (((qy*qz)^p)⁻¹ * (qy^p*qz^p))⁻¹:=by group
   change (qy*qz)^p ∈ _
   rwa [heq]
 have:=hpro.1
 let F:ℕ→Set U:=fun t =>
  (lowerPSeries p U k : Set U) ∩ (lowerPSeries p U (k+1) : Set U)ᶜ ∩
   ((fun y : U=>y^p) ⁻¹' (lowerPSeries p U (k+2+t) : Set U))
 have hFcl : ∀ t:ℕ,IsClosed (F t):=fun t =>
  ((go _ (hN k)).inter (hN (k+1)).isClosed_compl).inter
   ((go _ (hN (k+2+t))).preimage (continuous_pow p))
 have hFinter : (⋂ t:ℕ,F t).Nonempty:=by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨S,hS⟩:=isCompact_univ.elim_finite_subfamily_closed F hFcl
   (by rw [hemp,Set.inter_empty])
  let T:=S.sup id
  obtain ⟨y,hyk,hynk1,hyp⟩:=h5 T
  have hy : y∈Set.univ ∩ ⋂ t∈S,F t:=⟨Set.mem_univ y,Set.mem_iInter₂.mpr fun t ht =>
    ⟨⟨hyk,hynk1⟩,fQ p U
     (by have : t≤T:=Finset.le_sup (f:=id) ht; omega) hyp⟩⟩
  rw [hS] at hy; exact hy
 obtain ⟨y,hy⟩:=hFinter
 have hY : y≠1:=by
  intro h1
  have:=(Set.mem_iInter.mp hy 0).1.2
  exact this (h1 ▸ (lowerPSeries p U (k+1)).one_mem)
 have hR : y^p=1:=by
  apply kM hpro
  intro N
  obtain ⟨m,hm⟩:=fw hpro N
  exact hm (fQ p U (by omega) (Set.mem_iInter.mp hy m).2)
 exact htf y hY p hp.out.pos hR
lemma lv {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (hU : IU p U) :
  ∃ (d:ℕ) (u:Fin d→U),(∀ k:ℕ,Nat.card (U⧸lowerPSeries p U k)=p^(d*k))∧(∀ k:ℕ,Bijective (fun a:Fin d→Fin (p^k) =>
    QuotientGroup.mk (s:=lowerPSeries p U k) (f1 u (fun j=>(a j).1)))) ∧
   (Subgroup.closure (Set.range u)).topologicalClosure = ⊤:=by
 let U1:=f5 hU 1
 have : Fn (U⧸lowerPSeries p U 1):=f2 hU.1 U1
 let abQ : CommGroup (U⧸lowerPSeries p U 1) :=
  {
   (inferInstance : Gp (U⧸lowerPSeries p U 1)) with
   mul_comm:=fun a b=>inductionOn₂' a b fun x y=>by
    apply QuotientGroup.eq.mpr
    have : (x*y)⁻¹ * (y*x)=y⁻¹ * x⁻¹ * (y⁻¹)⁻¹ * (x⁻¹)⁻¹:=by group
    rw [this,f8]
    exact le_topologicalClosure _ (mem_sup_right (jo ⊤ ⊤ trivial trivial)) }
 have hF : ∀ q : U⧸lowerPSeries p U 1,q^p=1:=fun q=>inductionOn' q fun x=>by
  apply (eq_one_iff _).mpr
  show x^p∈lowerPSeries p U 1
  rw [f8]
  exact le_topologicalClosure _ (mem_sup_left (gg p ⊤ trivial))
 obtain ⟨d,g,hcard1,hC⟩:=@l2 p hp (U⧸lowerPSeries p U 1) abQ _ hF
 choose u hu using fun j:Fin d=>mk_surjective (g j)
 have hB : ∀ k:ℕ,Nat.card (U⧸lowerPSeries p U k)=p^(d*k):=by
  intro k; induction k with
  | zero =>
   have : Subsingleton (U⧸lowerPSeries p U 0):=⟨fun a b=>inductionOn₂' a b fun x y =>
     QuotientGroup.eq.mpr (by simp [lowerPSeries])⟩
   simp [Nat.card_unique]
  | succ k ih =>
   rw [(hU.2.2.2 k).2,ih,hcard1,← pow_add,show d*k+d=d*(k+1) by ring]
 have hbij : ∀ k:ℕ,Bijective (fun a:Fin d→Fin (p^k) =>
   QuotientGroup.mk (s:=lowerPSeries p U k) (f1 u (fun j=>(a j).1))):=by
  intro k
  let Uk:=f5 hU k
  have : Fn (U⧸lowerPSeries p U k):=f2 hU.1 Uk
  let F : (Fin d→Fin (p^k))→(U⧸lowerPSeries p U k):=fun a =>
   QuotientGroup.mk (f1 u (fun j=>(a j).1))
  have hD : Surjective F:=by
   rcases k with _ | k
   ·
    intro q; refine ⟨fun _ => ⟨0,by simp⟩,?_⟩
    refine inductionOn' q fun x=>QuotientGroup.eq.mpr (by simp [lowerPSeries])
   ·
    have hgenQ : ∀ q : U⧸Uk.1,∃ e:Fin d→ℕ,(∀ j,e j < p)∧(f1 (mk' Uk.1 ∘ u) e)⁻¹ * q∈f3 p (U⧸Uk.1) 1:=by
     intro q; refine inductionOn' q fun x => ?_
     obtain ⟨e,he,hex⟩:=hC (QuotientGroup.mk x)
     refine ⟨e,he,?_⟩
     rw [← g9]
     refine ⟨(f1 u e)⁻¹ * x,?_,by
      simp only [map_mul,map_inv,fN]; rfl⟩
     apply QuotientGroup.eq.mp
     have hG : QuotientGroup.mk (s:=lowerPSeries p U 1) (f1 u e)=f1 g e:=(fN (mk' (lowerPSeries p U 1)) u e).trans
        (by congr 1; ext j; exact hu j)
     exact hG.trans hex
    intro q
    have : Fn (U⧸Uk.1):=‹Fn (U⧸lowerPSeries p U (k+1))›
    obtain ⟨a,ha,haq⟩:=kY (gh hU.1 Uk)
     (gu hU.2.2.1 Uk) (mk' Uk.1 ∘ u) hgenQ (k+1) q
    have hE : f3 p (U⧸Uk.1) (k+1) = ⊥:=by
     rw [← g9,eq_bot_iff]
     rintro _ ⟨y,hy,rfl⟩; exact (eq_one_iff y).mpr hy
    rw [hE,mem_bot] at haq
    have haq' : f1 (mk' Uk.1 ∘ u) a=q:=inv_mul_eq_one.mp haq
    refine ⟨fun j=>⟨a j,ha j⟩,?_⟩
    exact (fN (mk' Uk.1) u a).trans haq'
  have hA : Nat.card (Fin d→Fin (p^k))=Nat.card (U⧸lowerPSeries p U k):=by
   rw [hB,Nat.card_fun,Nat.card_fin,Nat.card_fin,← pow_mul,mul_comm]
  let _ : FT (Fin d→Fin (p^k)):=ofFinite _
  let _ : FT (U⧸lowerPSeries p U k):=ofFinite _
  rw [card_eq_fintype_card,card_eq_fintype_card] at hA
  exact (Fintype.bijective_iff_surjective_and_card F).mpr ⟨hD,hA⟩
 refine ⟨d,u,hB,hbij,?_⟩
 rw [eq_top_iff]
 intro x _
 rw [fC hU.1]
 intro N
 obtain ⟨k,hk⟩:=fw hU.1 N
 obtain ⟨a,ha⟩:=(hbij k).2 (QuotientGroup.mk x)
 refine ⟨f1 u (fun j=>(a j).1),?_,?_⟩
 ·
  unfold f1
  refine Subgroup.list_prod_mem _ fun y hy => ?_
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hy
  exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _
 · exact QuotientGroup.eq.mpr (hk (QuotientGroup.eq.mp ha))
lemma kG {U:Type u} [Gp U] [TS U]
  [TG U] [Fact (Nat.Prime 2)] (_hU : IU 2 U)
  {d:ℕ} (u:Fin d→U)
  (hbij : ∀ k:ℕ,Bijective (fun a:Fin d→Fin (2^k) =>
   QuotientGroup.mk (s:=lowerPSeries 2 U k) (f1 u (fun j=>(a j).1))))
  (w:U) (hw : w∈lowerPSeries 2 U 1) :
  ∃ e:Fin d→ℕ,(∀ j,e j < 2)∧(f1 u (fun j=>2*e j))⁻¹ * w∈lowerPSeries 2 U 2:=by
 obtain ⟨a,ha⟩:=(hbij 2).2 (QuotientGroup.mk w)
 have ha1 : QuotientGroup.mk (s:=lowerPSeries 2 U 1) (f1 u (fun j=>(a j).1))=QuotientGroup.mk (s:=lowerPSeries 2 U 1) (f1 u (fun j=>(a j).1 % 2)):=by
  let π:=mk' (lowerPSeries 2 U 1)
  have hsq : ∀ j:Fin d,π (u j)^2=1:=fun j=>by
   rw [← map_pow]; apply (eq_one_iff _).mpr
   show u j^2∈lowerPSeries 2 U 1
   rw [f8]
   exact le_topologicalClosure _ (mem_sup_left (gg 2 ⊤ trivial))
  change π (f1 u _) = π (f1 u _)
  rw [fN,fN]
  unfold f1; congr 2; ext j
  have hD : (a j).1=2*((a j).1 / 2)+(a j).1 % 2:=(div_add_mod (a j).1 2).symm
  show π (u j)^(a j).1 = π (u j)^((a j).1 % 2)
  conv_lhs=>rw [hD,pow_add,pow_mul,hsq j,one_pow,one_mul]
 have hw1 : QuotientGroup.mk (s:=lowerPSeries 2 U 1) (f1 u (fun j=>(a j).1))=1:=(eq_one_iff _).mpr
   (by
    have h:=jP 2 U 1 (QuotientGroup.eq.mp ha.symm)
    simpa using mul_mem hw h)
 rw [ha1] at hw1
 have hA : QuotientGroup.mk (s:=lowerPSeries 2 U 1)
   (f1 u (fun _ => (0:Fin (2^1)).1))=1:=by
  simp [jU]
 have hC:=(hbij 1).1 (a₁:=fun j=>⟨(a j).1 % 2,by omega⟩)
  (a₂:=fun _ => ⟨0,by omega⟩) (hw1.trans hA.symm)
 have hB : ∀ j:Fin d,(a j).1=2*((a j).1 / 2):=fun j=>by
  have : (a j).1 % 2=0:=congrArg Fin.val (congrFun hC j)
  omega
 refine ⟨fun j=>(a j).1 / 2,fun j=>Nat.div_lt_of_lt_mul (a j).2,?_⟩
 have heq : (fun j=>2*((a j).1 / 2))=(fun j=>(a j).1):=funext fun j=>(hB j).symm
 rw [heq]
 exact QuotientGroup.eq.mp ha
section ZpUniform
variable (p:ℕ) [hp:Fact p.Prime]
instance instIsTopologicalGroupZpGroup : TG (ZG p) where
 continuous_mul:=by
  rw [continuous_induced_rng]
  exact (continuous_induced_dom.comp continuous_fst).add
   (continuous_induced_dom.comp continuous_snd)
 continuous_inv:=by
  rw [continuous_induced_rng]
  exact continuous_induced_dom.neg
instance instIsTopologicalGroupULiftZp : TG (ULift.{u} (ZG p)) where
 continuous_mul:=by
  rw [continuous_induced_rng]
  exact (continuous_uliftDown.comp continuous_fst).mul
   (continuous_uliftDown.comp continuous_snd)
 continuous_inv:=by
  rw [continuous_induced_rng]
  exact continuous_uliftDown.inv
def ki : ULift.{u} (ZG p) ≃ₜ ℤ_[p] where
 toFun x:=toAdd x.down
 invFun z:=ULift.up (ofAdd z)
 left_inv _:=rfl
 right_inv _:=rfl
 continuous_toFun:=continuous_induced_dom.comp continuous_uliftDown
 continuous_invFun:=continuous_uliftUp.comp (continuous_induced_rng.mpr continuous_id)
lemma fY (n:ℕ) (x:ULift.{u} (ZG p)) :
  x∈zpLayerULift.{u} p n↔x.down.toAdd∈Ideal.span {(p:ℤ_[p])^n}:=by
 simp only [zpLayerULift,zpLayer,Subgroup.mem_comap,MonoidHom.coe_mk,OneHom.coe_mk,mem_span_singleton,dvd_iff_exists_eq_mul_right]
 rfl
lemma gC (n:ℕ) : IsOpen (zpLayerULift.{u} p n : Set (ULift.{u} (ZG p))):=by
 have heq : (zpLayerULift.{u} p n : Set (ULift.{u} (ZG p)))=(ki.{u} p) ⁻¹' {z:ℤ_[p] | ‖z‖ < (p:ℝ)^(-(n:ℤ)+1)}:=by
  ext x
  change x∈zpLayerULift.{u} p n ↔ ‖x.down.toAdd‖ < (p:ℝ)^(-(n:ℤ)+1)
  rw [fY]
  rw [← norm_le_pow_iff_mem_span_pow]
  constructor
  ·
   intro h
   refine lt_of_le_of_lt h ?_
   exact zpow_lt_zpow_right₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  ·
   intro h
   by_cases hx : x.down.toAdd=0
   · simp [hx]
   ·
    rw [norm_eq_zpow_neg_valuation hx] at h ⊢
    have hlt : -(x.down.toAdd.valuation : ℤ) < -(n:ℤ)+1:=(zpow_lt_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)).mp h
    exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
 rw [heq]
 exact (isOpen_lt continuous_norm continuous_const).preimage (ki.{u} p).continuous
def fJ (n:ℕ) :
  (ULift.{u} (ZG p)⧸zpLayerULift.{u} p n) ≃* Multiplicative (ZM (p^n)):=by
 let φ : ULift.{u} (ZG p) →* Multiplicative (ZM (p^n)) :=
  {
   toFun:=fun x=>ofAdd (PadicInt.toZModPow n x.down.toAdd)
   map_one':=by
    change ofAdd (PadicInt.toZModPow n 0)=1
    rw [map_zero]; rfl
   map_mul':=fun x y=>by
    change ofAdd (PadicInt.toZModPow n (x.down.toAdd+y.down.toAdd)) = _
    rw [map_add,ofAdd_add] }
 have hA : Surjective φ:=fun y =>
  ⟨ULift.up (ofAdd ((y.toAdd.val:ℕ):ℤ_[p])),by
   change ofAdd (PadicInt.toZModPow n ((y.toAdd.val:ℕ):ℤ_[p]))=y
   rw [map_natCast,ZMod.natCast_zmod_val,ofAdd_toAdd]⟩
 have hB : φ.ker=zpLayerULift.{u} p n:=by
  ext x
  rw [MonoidHom.mem_ker,fY,← PadicInt.ker_toZModPow n,RingHom.mem_ker]
  rfl
 exact (QuotientGroup.quotientMulEquivOfEq hB.symm).trans
  (QuotientGroup.quotientKerEquivOfSurjective φ hA)
lemma gz (n:ℕ) :
  Nat.card (ULift.{u} (ZG p)⧸zpLayerULift.{u} p n)=p^n:=by
 rw [Nat.card_congr (fJ.{u} p n).toEquiv]
 change Nat.card (ZM (p^n))=p^n
 exact Nat.card_zmod (p^n)
lemma gv (n:ℕ) :
  lowerPSeries p (ULift.{u} (ZG p)) n=zpLayerULift.{u} p n:=by
 induction n with
 | zero =>
  ext x; simp [lowerPSeries,fY]
 | succ n ih =>
  rw [f8,ih]
  apply le_antisymm
  ·
   refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_)
    (go _ (gC.{u} p (n+1)))
   ·
    rw [g1,closure_le]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩:=hy
    refine ⟨z,?_⟩
    change p•y.down.toAdd=(p:ℤ_[p])^(n+1)*z
    have hzy : y.down.toAdd=(p:ℤ_[p])^n*z:=hz
    rw [nsmul_eq_mul,hzy,pow_succ']; ring
   ·
    rw [fW,closure_le]
    rintro _ ⟨y,_,z,_,rfl⟩
    have : y*z*y⁻¹ * z⁻¹ = 1:=ULift.ext _ _ (by
      change y.down*z.down*y.down⁻¹ * z.down⁻¹ = 1
      rw [mul_comm y.down z.down]; group)
    rw [this]; exact Subgroup.one_mem _
  ·
   intro x hx
   obtain ⟨z,hz⟩:=hx
   have hy : ULift.up (ofAdd ((p:ℤ_[p])^n*z))∈zpLayerULift.{u} p n:=⟨z,rfl⟩
   have hA : (ULift.up (ofAdd ((p:ℤ_[p])^n*z)) :
     ULift.{u} (ZG p))^p=x:=by
    apply ULift.ext; apply toAdd.injective
    change p•((p:ℤ_[p])^n*z)=x.down.toAdd
    have hzx : x.down.toAdd=(p:ℤ_[p])^(n+1)*z:=hz
    rw [nsmul_eq_mul,hzx,pow_succ']; ring
   rw [← hA]
   exact le_topologicalClosure _ (mem_sup_left (gg p _ hy))
def ji : ULift.{u} (ZG p):=ULift.up (ofAdd 1)
lemma gn : PG p (ULift.{u} (ZG p)):=by
 have hE:=(ki.{u} p).symm
 have hB : CompactSpace (ULift.{u} (ZG p)):=hE.compactSpace
 have ht2 : T2Space (ULift.{u} (ZG p)):=hE.t2Space
 have htd : TotallyDisconnectedSpace (ULift.{u} (ZG p)):=⟨fun s _ hs a ha b hb=>by
  by_contra hab
  have hne : a.down.toAdd - b.down.toAdd≠0:=fun h =>
   hab (ULift.ext _ _ (toAdd.injective (sub_eq_zero.mp h)))
  let m:ℕ:=(a.down.toAdd - b.down.toAdd).valuation+1
  let Uset : Set (ULift.{u} (ZG p)):=(fun y=>y*b⁻¹) ⁻¹' (zpLayerULift.{u} p m : Set _)
  have hUo : IsOpen Uset:=(gC.{u} p m).preimage (continuous_id.mul continuous_const)
  have hUc : IsClosed Uset:=(go _ (gC.{u} p m)).preimage
   (continuous_id.mul continuous_const)
  have hbU : b∈Uset:=by show b*b⁻¹ ∈ zpLayerULift.{u} p m; simp
  have haU : a ∉ Uset:=by
   intro hD
   have hsp : a.down.toAdd - b.down.toAdd∈Ideal.span {(p:ℤ_[p])^m}:=by
    simpa [sub_eq_add_neg] using (fY.{u} p m (a*b⁻¹)).mp hD
   rw [← norm_le_pow_iff_mem_span_pow,norm_eq_zpow_neg_valuation hne] at hsp
   have:=(zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)).mp hsp
   omega
  obtain ⟨x,_,hxU,hxnU⟩:=hs Uset Usetᶜ hUo hUc.isOpen_compl
   (fun y _ => em (y∈Uset)) ⟨b,hb,hbU⟩ ⟨a,ha,haU⟩
  exact hxnU hxU⟩
 refine ⟨hB,ht2,htd,fun N hN hNo => ?_⟩
 have:=hN
 have hA : IsOpen ((ki.{u} p).symm ⁻¹' (N:Set _)):=hNo.preimage (ki.{u} p).symm.continuous
 obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hA 0 (by
  show ULift.up (ofAdd 0)∈N; exact N.one_mem)
 obtain ⟨m,hm⟩ : ∃ m:ℕ,(p:ℝ)^(-(m:ℤ)) < ε:=by
  have hp1 : (1:ℝ) < p:=by exact_mod_cast hp.out.one_lt
  obtain ⟨m,hm⟩:=exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  exact ⟨m,by rwa [zpow_neg,zpow_natCast,← inv_pow]⟩
 have hle : zpLayerULift.{u} p m≤N:=by
  intro x hx
  rw [fY,← norm_le_pow_iff_mem_span_pow] at hx
  have hD : x.down.toAdd∈Metric.ball (0:ℤ_[p]) ε:=by
   rw [Metric.mem_ball,dist_zero_right]; exact lt_of_le_of_lt hx hm
  exact hball hD
 have hC : Surjective
   (QuotientGroup.map (zpLayerULift.{u} p m) N (MonoidHom.id _) hle):=by
  intro q; obtain ⟨x,rfl⟩:=mk_surjective q
  exact ⟨QuotientGroup.mk x,rfl⟩
 have hP : IsPGroup p (ULift.{u} (ZG p)⧸zpLayerULift.{u} p m):=IsPGroup.of_card (gz.{u} p m)
 have : Fn (ULift.{u} (ZG p)⧸zpLayerULift.{u} p m):=Nat.finite_of_card_ne_zero (by rw [gz]; exact pow_ne_zero m hp.out.ne_zero)
 have : Fn (ULift.{u} (ZG p)⧸N):=Finite.of_surjective _ hC
 exact (hP.of_surjective _ hC).exists_card_eq
lemma jd : IU p (ULift.{u} (ZG p)):=by
 refine ⟨gn.{u} p,?_,?_,fun i => ?_⟩
 ·
  refine ⟨{ji.{u} p},?_⟩
  rw [eq_top_iff]; intro x _
  rw [fC (gn.{u} p)]
  intro N
  obtain ⟨k,hk⟩:=fw (gn.{u} p) N
  rw [gv] at hk
  let m:ℕ:=(PadicInt.toZModPow k x.down.toAdd).val
  refine ⟨(ji.{u} p)^m,Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) m,?_⟩
  apply QuotientGroup.eq.mpr; apply hk
  rw [fY,← PadicInt.ker_toZModPow k,RingHom.mem_ker]
  change PadicInt.toZModPow k (-(m•(1:ℤ_[p]))+x.down.toAdd)=0
  simp [m]
 ·
  intro x y
  have : x*y*x⁻¹ * y⁻¹ = 1:=ULift.ext _ _ (by
    change x.down*y.down*x.down⁻¹ * y.down⁻¹ = 1
    rw [mul_comm x.down y.down]; group)
  rw [this]; exact Subgroup.one_mem _
 ·
  rw [gv,gv,gv]
  exact ⟨gC.{u} p i,by
   rw [gz,gz,gz,pow_succ,pow_one]⟩
lemma kb {p:ℕ} {A B : Type u} [Gp A] [TS A]
  [TG A] [Gp B] [TS B] [TG B]
  (hA : PG p A) (hB : PG p B) (W:OG (A×B)) :
  ∃ (NA : OG A) (NB : OG B),NA.1.prod NB.1≤W.1:=by
 have:=hA.1; have:=hA.2.1; have:=hA.2.2.1
 have:=hB.1; have:=hB.2.1; have:=hB.2.2.1
 obtain ⟨UA,UB,hUA,hUB,h1A,h1B,hC⟩:=isOpen_prod_iff.mp W.2.2 1 1 W.1.one_mem
 obtain ⟨NA,hNA⟩:=g5 hUA h1A
 obtain ⟨NB,hNB⟩:=g5 hUB h1B
 exact ⟨NA,NB,fun ⟨a,b⟩ ⟨ha,hb⟩ => hC ⟨hNA ha,hNB hb⟩⟩
lemma jV {p:ℕ} [hp:Fact p.Prime] {A B : Type u} [Gp A] [TS A]
  [TG A] [Gp B] [TS B] [TG B]
  (hA : PG p A) (hB : PG p B) : PG p (A×B):=by
 have:=hA.1; have:=hA.2.1; have:=hA.2.2.1
 have:=hB.1; have:=hB.2.1; have:=hB.2.2.1
 refine ⟨inferInstance,inferInstance,inferInstance,fun W hWn hWo => ?_⟩
 have:=hWn
 obtain ⟨NA,NB,hle⟩:=kb hA hB ⟨W,hWn,hWo⟩
 obtain ⟨kA,hkA⟩:=hA.2.2.2 NA.1 NA.2.1 NA.2.2
 obtain ⟨kB,hkB⟩:=hB.2.2.2 NB.1 NB.2.1 NB.2.2
 have : (NA.1.prod NB.1).Normal:=⟨fun ⟨a,b⟩ ⟨ha,hb⟩ ⟨x,y⟩ => ⟨NA.2.1.conj_mem a ha x,NB.2.1.conj_mem b hb y⟩⟩
 let φ : A×B →* (A⧸NA.1)×(B⧸NB.1):=(mk' NA.1).prodMap (mk' NB.1)
 have hsurjφ : Surjective φ:=fun ⟨qa,qb⟩ => by
  obtain ⟨a,rfl⟩:=mk_surjective qa
  obtain ⟨b,rfl⟩:=mk_surjective qb
  exact ⟨(a,b),rfl⟩
 have hkerφ : φ.ker=NA.1.prod NB.1:=by
  ext ⟨a,b⟩; simp [φ,Prod.ext_iff,eq_one_iff,Subgroup.mem_prod]
 have hcardP : Nat.card ((A×B)⧸NA.1.prod NB.1)=p^(kA+kB):=by
  rw [← hkerφ,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurjφ).toEquiv,Nat.card_prod,hkA,hkB,pow_add]
 have : Fn ((A×B)⧸NA.1.prod NB.1):=Nat.finite_of_card_ne_zero (hcardP ▸ pow_ne_zero _ hp.out.ne_zero)
 have hsurjW : Surjective
   (QuotientGroup.map (NA.1.prod NB.1) W (MonoidHom.id _) hle):=fun q=>by
  obtain ⟨x,rfl⟩:=mk_surjective q
  exact ⟨QuotientGroup.mk x,rfl⟩
 have : Fn ((A×B)⧸W):=Finite.of_surjective _ hsurjW
 exact ((IsPGroup.of_card hcardP).of_surjective _ hsurjW).exists_card_eq
lemma jk {p:ℕ} {A B : Type u} [Gp A] [TS A]
  [TG A] [Gp B] [TS B] [TG B]
  (_hA : ∀ i,IsOpen (lowerPSeries p A i : Set A))
  (_hB : ∀ i,IsOpen (lowerPSeries p B i : Set B)) (i:ℕ) :
  lowerPSeries p (A×B) i=(lowerPSeries p A i).prod (lowerPSeries p B i):=by
 induction i with
 | zero=>ext ⟨a,b⟩; simp [lowerPSeries]
 | succ i _ =>
  apply le_antisymm
  ·
   intro x hx
   exact ⟨gD p (MonoidHom.fst A B) continuous_fst (i+1) hx,gD p (MonoidHom.snd A B) continuous_snd (i+1) hx⟩
  ·
   rintro ⟨a,b⟩ ⟨ha,hb⟩
   have hA : (a,(1:B))∈lowerPSeries p (A×B) (i+1):=gD p (MonoidHom.inl A B) (continuous_id.prodMk continuous_const)
     (i+1) ha
   have hB : ((1:A),b)∈lowerPSeries p (A×B) (i+1):=gD p (MonoidHom.inr A B) (continuous_const.prodMk continuous_id)
     (i+1) hb
   simpa using (lowerPSeries p (A×B) (i+1)).mul_mem hA hB
lemma kc {p:ℕ} [hp:Fact p.Prime] {A B : Type u} [Gp A]
  [TS A] [TG A] [Gp B] [TS B]
  [TG B] (hA : IU p A) (hB : IU p B) :
  IU p (A×B):=by
 have hcard : ∀ i,Nat.card ((A×B)⧸lowerPSeries p (A×B) i)=Nat.card (A⧸lowerPSeries p A i)*Nat.card (B⧸lowerPSeries p B i):=by
  intro i
  rw [jk (fun k=>(hA.2.2.2 k).1) (fun k=>(hB.2.2.2 k).1) i]
  let φ : A×B →* (A⧸lowerPSeries p A i)×(B⧸lowerPSeries p B i):=(mk' _).prodMap (mk' _)
  have hC : Surjective φ:=fun ⟨qa,qb⟩ => by
   obtain ⟨a,rfl⟩:=mk_surjective qa
   obtain ⟨b,rfl⟩:=mk_surjective qb
   exact ⟨(a,b),rfl⟩
  have hD : φ.ker=(lowerPSeries p A i).prod (lowerPSeries p B i):=by
   ext ⟨a,b⟩; simp [φ,Prod.ext_iff,eq_one_iff,Subgroup.mem_prod]
  have : ((lowerPSeries p A i).prod (lowerPSeries p B i)).Normal:=⟨fun ⟨a,b⟩ ⟨ha,hb⟩ ⟨x,y⟩ =>
    ⟨(lowerPSeries_normal p A i).conj_mem a ha x,(lowerPSeries_normal p B i).conj_mem b hb y⟩⟩
  exact (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hD.symm |>.trans
   (QuotientGroup.quotientKerEquivOfSurjective φ hC)).toEquiv).trans (Nat.card_prod _ _)
 refine ⟨jV hA.1 hB.1,?_,?_,fun i => ?_⟩
 ·
  classical
  obtain ⟨SA,hSA⟩:=hA.2.1
  obtain ⟨SB,hSB⟩:=hB.2.1
  refine ⟨SA.image (fun a=>(a,(1:B))) ∪ SB.image (fun b=>((1:A),b)),?_⟩
  rw [eq_top_iff]; rintro ⟨a,b⟩ _
  set L:=(Subgroup.closure
   ((SA.image (fun a=>(a,(1:B))) ∪ SB.image (fun b=>((1:A),b)) : FS (A×B)) :
    Set (A×B))).topologicalClosure
  have hLcl : IsClosed (L:Set (A×B)):=Subgroup.isClosed_topologicalClosure _
  have haL : (a,(1:B))∈L:=by
   have hE : Subgroup.closure (SA : Set A)≤L.comap (MonoidHom.inl A B):=by
    rw [closure_le]; intro x hx
    exact le_topologicalClosure _ (Subgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))))
   have:=Subgroup.topologicalClosure_minimal _ hE
    (hLcl.preimage (continuous_id.prodMk continuous_const))
   rw [hSA] at this; exact this trivial
  have hbL : ((1:A),b)∈L:=by
   have hE : Subgroup.closure (SB : Set B)≤L.comap (MonoidHom.inr A B):=by
    rw [closure_le]; intro y hy
    exact le_topologicalClosure _ (Subgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))))
   have:=Subgroup.topologicalClosure_minimal _ hE
    (hLcl.preimage (continuous_const.prodMk continuous_id))
   rw [hSB] at this; exact this trivial
  simpa using L.mul_mem haL hbL
 ·
  rintro ⟨a₁,b₁⟩ ⟨a₂,b₂⟩
  have hsubA : CP (if p=2 then 4 else p) A≤(CP (if p=2 then 4 else p) (A×B)).comap (MonoidHom.inl A B):=Subgroup.topologicalClosure_minimal _
    ((closure_le _).mpr fun _ ⟨y,hy⟩ => hy ▸
      le_topologicalClosure _ (Subgroup.subset_closure ⟨(y,1),Prod.ext rfl (one_pow _).symm⟩))
    ((Subgroup.isClosed_topologicalClosure _).preimage
      (continuous_id.prodMk continuous_const))
  have hsubB : CP (if p=2 then 4 else p) B≤(CP (if p=2 then 4 else p) (A×B)).comap (MonoidHom.inr A B):=Subgroup.topologicalClosure_minimal _
    ((closure_le _).mpr fun _ ⟨y,hy⟩ => hy ▸
      le_topologicalClosure _ (Subgroup.subset_closure ⟨(1,y),Prod.ext (one_pow _).symm rfl⟩))
    ((Subgroup.isClosed_topologicalClosure _).preimage
      (continuous_const.prodMk continuous_id))
  have ha : (a₁ * a₂ * a₁⁻¹ * a₂⁻¹,(1:B))∈CP (if p=2 then 4 else p) (A×B):=hsubA (hA.2.2.1 a₁ a₂)
  have hb : ((1:A),b₁ * b₂ * b₁⁻¹ * b₂⁻¹)∈CP (if p=2 then 4 else p) (A×B):=hsubB (hB.2.2.1 b₁ b₂)
  simpa using (CP (if p=2 then 4 else p) (A×B)).mul_mem ha hb
 ·
  refine ⟨?_,?_⟩
  ·
   rw [jk (fun k=>(hA.2.2.2 k).1) (fun k=>(hB.2.2.2 k).1) i]
   exact (hA.2.2.2 i).1.prod (hB.2.2.2 i).1
  · rw [hcard (i+1),hcard i,hcard 1,(hA.2.2.2 i).2,(hB.2.2.2 i).2]; ring
lemma jt {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (hbij : ∀ k:ℕ,Bijective (fun a:Fin d→Fin (p^k) =>
   QuotientGroup.mk (s:=lowerPSeries p U k) (f1 u (fun j=>(a j).1)))) :
  let uHU:Fin (d+1)→ULift.{u} (ZG p)×U:=Fin.snoc (fun j=>(1,u j)) (ji.{u} p,1)
  (∀ k:ℕ,Bijective (fun a:Fin (d+1)→Fin (p^k) =>
   QuotientGroup.mk (s:=lowerPSeries p (ULift.{u} (ZG p)×U) k)
    (f1 uHU (fun j=>(a j).1)))):=by
 intro uHU k
 have hA : ∀ a:Fin (d+1)→ℕ,f1 uHU a=((ji.{u} p)^a (Fin.last d),f1 u (a ∘ castSucc)):=by
  intro a
  unfold f1
  rw [List.finRange_succ_last,List.map_append,List.prod_append,List.map_map]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,uHU,snoc_last]
  have hF : ((List.finRange d).map (fun j:Fin d=>uHU j.castSucc^a j.castSucc)).prod=(1,((List.finRange d).map (fun j:Fin d=>u j^a j.castSucc)).prod):=by
   have : (List.finRange d).map (fun j:Fin d=>uHU j.castSucc^a j.castSucc)=(List.finRange d).map (fun j:Fin d=>((1:ULift.{u} (ZG p)),u j^a j.castSucc)):=by
    refine List.map_congr_left fun j _ => ?_
    have hj : uHU j.castSucc=((1:ULift.{u} (ZG p)),u j):=@Fin.snoc_castSucc d (fun _ => ULift.{u} (ZG p)×U) _ _ j
    rw [hj,Prod.pow_def,one_pow]
   rw [this]
   induction (List.finRange d) with
   | nil=>rfl
   | cons i l ih=>simp [ih]
  have hB : ((List.finRange d).map
    ((fun j:Fin (d+1)=>uHU j^a j) ∘ castSucc)).prod = _:=hF
  rw [hB]; exact Prod.ext (by simp) (by simp)
 have hH:=jd.{u} p
 have hG:=jk (fun i=>(hH.2.2.2 i).1) (fun i=>(hU.2.2.2 i).1) k
 have hHbij : Bijective (fun c:Fin (p^k) =>
   QuotientGroup.mk (s:=lowerPSeries p (ULift.{u} (ZG p)) k)
    ((ji.{u} p)^c.1)):=by
  have hE : Surjective (fun c:Fin (p^k) =>
    QuotientGroup.mk (s:=lowerPSeries p (ULift.{u} (ZG p)) k)
     ((ji.{u} p)^c.1)):=by
   intro q; obtain ⟨x,rfl⟩:=mk_surjective q
   let c : ZM (p^k):=PadicInt.toZModPow k x.down.toAdd
   have : NeZero (p^k):=⟨pow_ne_zero k hp.out.ne_zero⟩
   refine ⟨⟨c.val,c.val_lt⟩,?_⟩
   apply QuotientGroup.eq.mpr
   rw [gv,fY,← PadicInt.ker_toZModPow k,RingHom.mem_ker]
   change PadicInt.toZModPow k (-(c.val•(1:ℤ_[p]))+x.down.toAdd)=0
   simp [c]
  have : Fn (ULift.{u} (ZG p)⧸lowerPSeries p (ULift.{u} (ZG p)) k):=f2 hH.1 (f5 hH k)
  let _ : FT (ULift.{u} (ZG p)⧸lowerPSeries p (ULift.{u} (ZG p)) k):=ofFinite _
  have hcard : Fintype.card (Fin (p^k))=Fintype.card (ULift.{u} (ZG p)⧸lowerPSeries p (ULift.{u} (ZG p)) k):=by
   rw [← card_eq_fintype_card,← card_eq_fintype_card,Nat.card_fin,gv,gz]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hE,hcard⟩
 constructor
 ·
  intro a₁ a₂ h
  have hq:=QuotientGroup.eq.mp h
  rw [hG,hA,hA] at hq
  obtain ⟨h1,h2⟩:=hq
  have hD : a₁ (Fin.last d)=a₂ (Fin.last d):=hHbij.1 (QuotientGroup.eq.mpr h1)
  have hC : (fun j:Fin d=>a₁ j.castSucc)=(fun j:Fin d=>a₂ j.castSucc):=(hbij k).1 (QuotientGroup.eq.mpr h2)
  funext j; exact lastCases hD (fun i=>congrFun hC i) j
 ·
  intro q; obtain ⟨⟨x,y⟩,rfl⟩:=mk_surjective q
  obtain ⟨c,hc⟩:=hHbij.2 (QuotientGroup.mk x)
  obtain ⟨b,hb⟩:=(hbij k).2 (QuotientGroup.mk y)
  refine ⟨Fin.snoc b c,?_⟩
  apply QuotientGroup.eq.mpr
  rw [hG,hA]
  simp only [snoc_last]
  have hbc : (fun j:Fin d=>((@Fin.snoc d (fun _ => Fin (p^k)) b c) j.castSucc).1) =
    fun j=>(b j).1:=by
   ext j; simp [snoc_castSucc]
  refine ⟨QuotientGroup.eq.mp hc,?_⟩
  change ((f1 u (fun j=>((@Fin.snoc d (fun _ => Fin (p^k)) b c) j.castSucc).1))⁻¹ * y) ∈ _
  rw [hbc]; exact QuotientGroup.eq.mp hb
end ZpUniform
section IwasawaGeneral
variable (p:ℕ) [hp:Fact p.Prime]
def f6 {Γ : Type u} [Gp Γ] [TS Γ] (g : Γ) : IA p Γ:=⟨fun _ => single (QuotientGroup.mk g) 1,fun N₁ N₂ h =>
  (mapDomain_single :
   IT p N₁ N₂ h (single (QuotientGroup.mk g) 1) = _).trans rfl⟩
lemma qF {Γ : Type u} [Gp Γ] [TS Γ] (g : Γ)
 (N:OG Γ) :
 (f6 p g).1 N=single (QuotientGroup.mk g) 1:=rfl
lemma kd {Γ : Type u} [Gp Γ] [TS Γ] :
  f6 p (1 : Γ)=1 :=
 sE (funext fun _ => rfl)
lemma gT {Γ : Type u} [Gp Γ] [TS Γ] (g₁ g₂ : Γ) :
  f6 p (g₁ * g₂)=f6 p g₁ * f6 p g₂ :=
 sE (funext fun N=>by
  change single (QuotientGroup.mk (s:=N.1) (g₁ * g₂)) (1:ℤ_[p])=single (QuotientGroup.mk (s:=N.1) g₁) (1:ℤ_[p])*single (QuotientGroup.mk (s:=N.1) g₂) (1:ℤ_[p])
  rw [single_mul_single,one_mul,mk_mul])
lemma ke {Γ : Type u} [Gp Γ] [TS Γ] (g : Γ) (n:ℕ) :
  f6 p (g^n)=f6 p g^n:=by
 induction n with
 | zero=>simp [kd]
 | succ n ih=>rw [pow_succ,gT,ih,pow_succ]
lemma lG {Γ : Type u} [Gp Γ] [TS Γ] (g : Γ) :
  f6 p g⁻¹ * f6 p g=1:=by
 rw [← gT,inv_mul_cancel,kd]
lemma l3 {Γ : Type u} [Gp Γ] [TS Γ] (g : Γ) :
  f6 p g*f6 p g⁻¹ = 1:=by
 rw [← gT,mul_inv_cancel,kd]
def ky {Γ : Type u} [Gp Γ] [TS Γ] :
  Γ →* IA p Γ where
 toFun:=f6 p
 map_one':=kd p
 map_mul':=gT p
lemma ju {Γ₁ Γ₂ : Type u} [Gp Γ₁] [TS Γ₁]
  [Gp Γ₂] [TS Γ₂] (φ : Γ₁ →* Γ₂) (hφ : Ct φ) (g : Γ₁) :
  iwasawaMap p φ hφ (f6 p g)=f6 p (φ g) :=
 sE (funext fun _ => mapDomain_single)
def fa (Γ : Type u) [Gp Γ] [TS Γ] :
  ℤ_[p] →+* IA p Γ where
 toFun z:=⟨fun _ => single 1 z,fun N₁ N₂ h =>
  (mapDomain_single :
   IT p N₁ N₂ h (single 1 z) = _).trans
    (by simp)⟩
 map_one':=sE (funext fun _ => rfl)
 map_mul' z₁ z₂:=sE (funext fun N=>by
  change single (1 : Γ ⧸ N.1) (z₁ * z₂)=single (1 : Γ ⧸ N.1) z₁ * single (1 : Γ ⧸ N.1) z₂
  rw [single_mul_single,one_mul])
 map_zero':=sE (funext fun N=>by
  change single (1 : Γ ⧸ N.1) (0:ℤ_[p])=0; simp)
 map_add' z₁ z₂:=sE (funext fun N=>by
  change single (1 : Γ ⧸ N.1) (z₁ + z₂)=single (1 : Γ ⧸ N.1) z₁ + single (1 : Γ ⧸ N.1) z₂
  rw [single_add])
lemma gk {Γ : Type u} [Gp Γ] [TS Γ]
  (z:ℤ_[p]) (x:IA p Γ) :
  fa p Γ z*x=x*fa p Γ z :=
 sE (funext fun N=>by
  change single 1 z*x.1 N=x.1 N*single 1 z
  refine induction_linear (x.1 N) (by simp)
   (fun _ _ h₁ h₂ => by rw [mul_add,add_mul,h₁,h₂]) fun g c => ?_
  rw [single_mul_single,single_mul_single,one_mul,mul_one,mul_comm z c])
noncomputable instance instAlgebraZpIwasawa {Γ : Type u} [Gp Γ] [TS Γ] :
  Algebra ℤ_[p] (IA p Γ) :=
 RingHom.toAlgebra' (fa p Γ) (gk p)
lemma fS {Γ : Type u} [Gp Γ] [TS Γ]
 (z:ℤ_[p]) (x:IA p Γ) :
 z•x=fa p Γ z*x:=rfl
lemma gd {Γ : Type u} [Gp Γ] [TS Γ]
  (z:ℤ_[p]) (x:IA p Γ) (N:OG Γ) :
  (z•x).1 N=z•x.1 N:=by
 change single 1 z*x.1 N=z•x.1 N
 refine induction_linear (x.1 N) (by simp)
  (fun _ _ h₁ h₂ => by rw [mul_add,smul_add,h₁,h₂]) fun g c => ?_
 rw [single_mul_single,one_mul,MonoidAlgebra.smul_single,smul_eq_mul]
lemma kj {Γ₁ Γ₂ : Type u} [Gp Γ₁] [TS Γ₁]
  [Gp Γ₂] [TS Γ₂] (φ : Γ₁ →* Γ₂) (hφ : Ct φ) (z:ℤ_[p]) :
  iwasawaMap p φ hφ (fa p Γ₁ z)=fa p Γ₂ z :=
 sE (funext fun _ => mapDomain_single.trans
  (congrArg (fun g=>single g z) (map_one _)))
lemma qx {Γ₁ Γ₂ : Type u} [Gp Γ₁] [TS Γ₁]
  [Gp Γ₂] [TS Γ₂] (φ : Γ₁ →* Γ₂) (hφ : Ct φ)
  (z:ℤ_[p]) (x:IA p Γ₁) :
  iwasawaMap p φ hφ (z•x)=z•iwasawaMap p φ hφ x:=by
 rw [fS,map_mul,kj,← fS]
lemma jZ {Γ : Type u} [Gp Γ] [TS Γ] (n:ℕ) :
  fa p Γ (n:ℤ_[p])=(n:IA p Γ) :=
 map_natCast (fa p Γ) n
def gx {R S : Type*} {G:Type u} [Semiring R] [Semiring S] [Monoid G]
  (φ : R →+* S) : MA R G →+* MA S G :=
 MonoidAlgebra.liftNCRingHom (MonoidAlgebra.singleOneRingHom.comp φ) (MonoidAlgebra.of S G)
  fun r g=>by
   change single (1:G) (φ r)*single g (1:S)=single g (1:S)*single (1:G) (φ r)
   simp [single_mul_single]
lemma j9 {R S : Type*} {G:Type u} [Semiring R] [Semiring S] [Monoid G]
  (φ : R →+* S) (g:G) (r:R) :
  gx φ (single g r)=single g (φ r):=by
 simp [gx]
lemma jg {R S : Type*} {G:Type u} [Semiring R] [Semiring S] [Monoid G]
  (φ : R →+* S) (a:MA R G) (g:G) :
  (gx φ a).coeff g = φ (a.coeff g):=by
 classical
 refine induction_linear a (by simp)
  (fun _ _ h₁ h₂ => by simp [map_add,h₁,h₂]) fun g' r => ?_
 rw [j9,MonoidAlgebra.coeff_single,MonoidAlgebra.coeff_single]
 simp only [single_apply]
 split_ifs <;> simp
def gP (R:Type*) (G:Type u) [Semiring R] [Fn G] :
  MA R G ≃ (G→R) :=
 MonoidAlgebra.coeffAddEquiv.toEquiv.trans equivFunOnFinite
lemma kH {R:Type*} {G:Type u} [Semiring R] [Fn G]
 (f:G→R) (g:G) : ((gP R G).symm f).coeff g=f g:=rfl
lemma gU {ι R : Type*} {G:Type u} [Semiring R]
  (S:FS ι) (f : ι → MA R G) (g:G) :
  (∑ i∈S,f i).coeff g = ∑ i∈S,(f i).coeff g:=by
 classical
 induction S using induction_on with
 | empty=>simp
 | insert i S hnot _ => simp [sum_insert hnot]
lemma g6 {Γ : Type u} [Gp Γ] [TS Γ]
  (z:ℤ_[p]) (x:IA p Γ) (N:OG Γ) (q : Γ ⧸ N.1) :
  (((z•x).1) N).coeff q=z*(x.1 N).coeff q:=by
 rw [gd]; simp
lemma fx {Γ : Type u} [Gp Γ] [TS Γ]
  (N₁ N₂ : OG Γ) (h:N₁.1≤N₂.1) [FT (Γ ⧸ N₁.1)]
  [DecidableEq (Γ ⧸ N₂.1)] (a:MA ℤ_[p] (Γ ⧸ N₁.1)) (q₂ : Γ ⧸ N₂.1) :
  (IT p N₁ N₂ h a).coeff q₂ = ∑ q₁ : Γ ⧸ N₁.1 with QuotientGroup.map N₁.1 N₂.1 (MonoidHom.id Γ) h q₁ = q₂,a.coeff q₁:=by
 refine induction_linear a (by simp)
  (fun _ _ h₁ h₂ => by simp [map_add,h₁,h₂,sum_add_distrib]) fun g c => ?_
 have hs : IT p N₁ N₂ h (single g c)=single (QuotientGroup.map N₁.1 N₂.1 (MonoidHom.id Γ) h g) c:=mapDomain_single
 rw [hs,MonoidAlgebra.coeff_single,MonoidAlgebra.coeff_single]
 simp only [single_apply]
 by_cases hgq : QuotientGroup.map N₁.1 N₂.1 (MonoidHom.id Γ) h g=q₂
 ·
  rw [if_pos hgq]; symm
  refine (sum_eq_single g (fun q₁ _ hne=>by simp [hne.symm])
   fun hnot=>absurd (mem_filter.mpr ⟨mem_univ g,hgq⟩) hnot).trans (by simp)
 ·
  rw [if_neg hgq]; symm
  refine sum_eq_zero fun q₁ hq₁ => ?_
  have hne : g≠q₁:=by rintro rfl; exact hgq (mem_filter.mp hq₁).2
  simp [hne]
lemma gq {G:Type u} [Gp G] (A B : MA ℤ_[p] G) (a b:ℕ)
  (hA : ∀ q,(p:ℤ_[p])^a ∣ A.coeff q) (hB : ∀ q,(p:ℤ_[p])^b ∣ B.coeff q)
  (q:G) : (p:ℤ_[p])^(a+b) ∣ (A*B).coeff q:=by
 classical
 rw [MonoidAlgebra.coeff_mul]
 refine dvd_sum fun g₁ _ => dvd_sum fun g₂ _ => ?_
 dsimp only
 split_ifs
 · rw [pow_add]; exact mul_dvd_mul (hA g₁) (hB g₂)
 · exact dvd_zero _
lemma kZ {Γ : Type u} [Gp Γ] [TS Γ]
  (r:ℕ) (x:IA p Γ)
  (hdvd : ∀ (N:OG Γ) (q : Γ ⧸ N.1),(p:ℤ_[p])^r ∣ (x.1 N).coeff q) :
  ∃! y : IA p Γ,((p:ℤ_[p])^r)•y=x:=by
 have hB : (p:ℤ_[p])^r≠0:=pow_ne_zero r (by exact_mod_cast hp.out.ne_zero)
 have hC : ∀ (N:OG Γ),∃ b : MA ℤ_[p] (Γ ⧸ N.1),((p:ℤ_[p])^r)•b=x.1 N:=fun N=>by
  classical
  choose c hc using hdvd N
  let bf : (Γ ⧸ N.1) →₀ ℤ_[p]:=Finsupp.onFinset (x.1 N).coeff.support c fun q hq=>by
   by_contra hnot
   have hxq : (x.1 N).coeff q≠0:=by
    rw [hc q]; exact mul_ne_zero hB hq
   exact hnot (Finsupp.mem_support_iff.mpr hxq)
  refine ⟨MonoidAlgebra.coeffAddEquiv.symm bf,MonoidAlgebra.ext (Finsupp.ext fun q => ?_)⟩
  change (p:ℤ_[p])^r*c q=(x.1 N).coeff q
  exact (hc q).symm
 choose b hb using hC
 have hA : ∀ (N₁ N₂ : OG Γ) (h:N₁.1≤N₂.1),IT p N₁ N₂ h (b N₁)=b N₂:=fun N₁ N₂ h=>by
  refine MonoidAlgebra.ext (Finsupp.ext fun q=>mul_left_cancel₀ hB ?_)
  have hsm : ∀ a : MA ℤ_[p] (Γ ⧸ N₁.1),IT p N₁ N₂ h (((p:ℤ_[p])^r)•a)=((p:ℤ_[p])^r)•IT p N₁ N₂ h a:=fun a =>
   induction_linear a (by simp)
    (fun _ _ h₁ h₂ => by rw [smul_add,map_add,h₁,h₂,map_add,smul_add]) fun g c=>by
     simp [MonoidAlgebra.smul_single,iwasawaTransition,mapDomain_single]
  have h1 : (p:ℤ_[p])^r*(IT p N₁ N₂ h (b N₁)).coeff q=(IT p N₁ N₂ h (((p:ℤ_[p])^r)•b N₁)).coeff q:=by
   rw [hsm]; rfl
  rw [h1,hb N₁,x.2 N₁ N₂ h,← hb N₂]; rfl
 refine ⟨⟨b,hA⟩,sE (funext fun N=>(gd p _ ⟨b,hA⟩ N).trans (hb N)),
  fun y hy=>sE (funext fun N=>MonoidAlgebra.ext (Finsupp.ext fun q => ?_))⟩
 apply mul_left_cancel₀ hB
 have hyN:=congrArg (fun f : IA p Γ => (f.1 N).coeff q) hy
 rw [gd] at hyN
 exact hyN.trans (congrArg (fun f : MA ℤ_[p] (Γ ⧸ N.1)=>f.coeff q) (hb N).symm)
lemma k3 {Γ : Type u} [Gp Γ] [TS Γ]
  {r:ℕ} {x y : IA p Γ}
  (h:((p:ℤ_[p])^r)•x=((p:ℤ_[p])^r)•y) : x=y:=by
 have hA : (p:ℤ_[p])^r≠0:=pow_ne_zero r (by exact_mod_cast hp.out.ne_zero)
 refine sE (funext fun N=>MonoidAlgebra.ext (Finsupp.ext fun q =>
  mul_left_cancel₀ hA ?_))
 have hN:=congrArg (fun f : IA p Γ => (f.1 N).coeff q) h
 rw [gd,gd] at hN; exact hN
lemma fZ {Γ : Type u} [Gp Γ] [TS Γ]
  (x:IA p Γ)
  (h : ∀ (r:ℕ) (N:OG Γ) (q : Γ ⧸ N.1),(p:ℤ_[p])^r ∣ (x.1 N).coeff q) :
  x=0:=by
 refine sE (funext fun N=>MonoidAlgebra.ext (Finsupp.ext fun q => ?_))
 change (x.1 N).coeff q=0
 by_contra hne
 have hd:=h (((x.1 N).coeff q).valuation+1) N q
 have hA : (x.1 N).coeff q∈Ideal.span {(p:ℤ_[p])^(((x.1 N).coeff q).valuation+1)}:=mem_span_singleton.mpr hd
 rw [← norm_le_pow_iff_mem_span_pow,norm_eq_zpow_neg_valuation hne] at hA
 have:=(zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)).mp hA
 omega
def fR {Γ : Type u} [Gp Γ] [TS Γ]
  (a:ℕ→IA p Γ) : Prop :=
 ∀ (N:OG Γ) (r:ℕ),∃ M:ℕ,∀ m:ℕ,M≤m → ∀ q : Γ ⧸ N.1,(p:ℤ_[p])^r ∣ ((a m).1 N).coeff q
lemma jq {f:ℕ→ℤ_[p]}
  (hf : ∀ r:ℕ,∃ M:ℕ,∀ m:ℕ,M≤m→(p:ℤ_[p])^r ∣ f m) :
  ∃ z:ℤ_[p],Filter.Tendsto (fun M:ℕ => ∑ m∈range M,f m) Filter.atTop (nhds z):=by
 apply cauchySeq_tendsto_of_complete
 rw [Metric.cauchySeq_iff]
 intro ε hε
 have hp1 : (1:ℝ) < p:=by exact_mod_cast hp.out.one_lt
 obtain ⟨r,hr⟩:=exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
 have hpr : (p:ℝ)^(-(r:ℤ)) < ε:=by rwa [zpow_neg,zpow_natCast,← inv_pow]
 obtain ⟨M,hM⟩:=hf r
 refine ⟨M,fun m₁ hm₁ m₂ hm₂ => ?_⟩
 have hdvd : ∀ a b:ℕ,M≤a→a≤b→(p:ℤ_[p])^r ∣ (∑ m∈range b,f m) - (∑ m∈range a,f m):=by
  intro a b ha hab
  rw [show (∑ m∈range b,f m) - (∑ m∈range a,f m) = ∑ m∈Finset.Ico a b,f m from (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (Finset.sum_range_add_sum_Ico f hab))).symm]
  exact dvd_sum fun m hm=>hM m (le_trans ha (Finset.mem_Ico.mp hm).1)
 rw [dist_eq_norm]
 have hd : (p:ℤ_[p])^r ∣ (∑ m∈range m₁,f m) - (∑ m∈range m₂,f m):=by
  rcases le_total m₂ m₁ with h | h
  · exact hdvd m₂ m₁ hm₂ h
  · rw [← neg_sub]; exact (hdvd m₁ m₂ hm₁ h).neg_right
 exact lt_of_le_of_lt
  ((norm_le_pow_iff_mem_span_pow _ r).mpr (mem_span_singleton.mpr hd)) hpr
def g3 {Γ : Type u} [Gp Γ] [TS Γ]
  (hΓ : PG p Γ) (a:ℕ→IA p Γ) (ha : fR p a) :
  IA p Γ :=
 let hB : ∀ (N:OG Γ) (q : Γ ⧸ N.1),∃ z:ℤ_[p],Filter.Tendsto (fun M:ℕ => ∑ m∈range M,((a m).1 N).coeff q)
    Filter.atTop (nhds z) :=
  fun N q=>jq p fun r =>
   let ⟨M,hM⟩:=ha N r; ⟨M,fun m hm=>hM m hm q⟩
 let F : ∀ N : OG Γ,MA ℤ_[p] (Γ ⧸ N.1):=fun N =>
  letI : Fn (Γ ⧸ N.1):=f2 hΓ N
  (gP ℤ_[p] (Γ ⧸ N.1)).symm fun q=>(hB N q).choose
 ⟨F,fun N₁ N₂ h=>by
  classical
  have : Fn (Γ ⧸ N₁.1):=f2 hΓ N₁
  have : Fn (Γ ⧸ N₂.1):=f2 hΓ N₂
  let _ : FT (Γ ⧸ N₁.1):=ofFinite _
  refine MonoidAlgebra.ext (Finsupp.ext fun q₂ => ?_)
  rw [fx p N₁ N₂ h (F N₁) q₂]
  have htL : Filter.Tendsto
    (fun M:ℕ => ∑ q₁ : Γ ⧸ N₁.1 with
     QuotientGroup.map N₁.1 N₂.1 (MonoidHom.id Γ) h q₁ = q₂,
     ∑ m∈range M,((a m).1 N₁).coeff q₁)
    Filter.atTop
    (nhds (∑ q₁ : Γ ⧸ N₁.1 with
     QuotientGroup.map N₁.1 N₂.1 (MonoidHom.id Γ) h q₁ = q₂,(hB N₁ q₁).choose)) :=
   tendsto_finsetSum _ fun q₁ _ => (hB N₁ q₁).choose_spec
  have hA : (fun M:ℕ => ∑ q₁ : Γ ⧸ N₁.1 with
     QuotientGroup.map N₁.1 N₂.1 (MonoidHom.id Γ) h q₁ = q₂,
     ∑ m∈range M,((a m).1 N₁).coeff q₁) =
    (fun M:ℕ => ∑ m∈range M,((a m).1 N₂).coeff q₂):=by
   ext M; rw [Finset.sum_comm]
   refine sum_congr rfl fun m _ => by
    have hc:=fx p N₁ N₂ h ((a m).1 N₁) q₂
    have h2:=congrArg (fun f : MA ℤ_[p] (Γ ⧸ N₂.1)=>f.coeff q₂) ((a m).2 N₁ N₂ h)
    exact hc.symm.trans h2
  rw [hA] at htL
  exact tendsto_nhds_unique htL (hB N₂ q₂).choose_spec⟩
lemma jv {Γ : Type u} [Gp Γ] [TS Γ]
  (a:ℕ→IA p Γ) (N:OG Γ) (q : Γ ⧸ N.1) (M:ℕ) :
  ((∑ m∈range M,a m).1 N).coeff q = ∑ m∈range M,((a m).1 N).coeff q:=by
 induction M with
 | zero=>rfl
 | succ M ih =>
  rw [sum_range_succ,sum_range_succ]
  exact congrArg (· + ((a M).1 N).coeff q) ih
lemma g2 {Γ : Type u} [Gp Γ] [TS Γ]
  (hΓ : PG p Γ) (a:ℕ→IA p Γ) (ha : fR p a)
  (N:OG Γ) (q : Γ ⧸ N.1) :
  Filter.Tendsto (fun M:ℕ=>((∑ m∈range M,a m).1 N).coeff q)
   Filter.atTop (nhds (((g3 p hΓ a ha).1 N).coeff q)):=by
 have : Fn (Γ ⧸ N.1):=f2 hΓ N
 simp_rw [jv]
 exact Classical.choose_spec (jq p
  (f:=fun m=>((a m).1 N).coeff q) fun r =>
   let ⟨M,hM⟩:=ha N r; ⟨M,fun m hm=>hM m hm q⟩)
lemma gi {Γ : Type u} [Gp Γ] [TS Γ]
  (hΓ : PG p Γ) (a:ℕ→IA p Γ) (ha : fR p a)
  (N:OG Γ) (r M₀:ℕ)
  (hM₀ : ∀ m:ℕ,M₀ ≤ m → ∀ q : Γ ⧸ N.1,(p:ℤ_[p])^r ∣ ((a m).1 N).coeff q)
  (q : Γ ⧸ N.1) :
  (p:ℤ_[p])^r ∣ (((g3 p hΓ a ha - ∑ m∈range M₀,a m).1 N).coeff q):=by
 rw [← mem_span_singleton,← norm_le_pow_iff_mem_span_pow]
 have ht : Filter.Tendsto (fun M:ℕ=>((∑ m∈range M,a m).1 N).coeff q -
   ((∑ m∈range M₀,a m).1 N).coeff q) Filter.atTop
   (nhds (((g3 p hΓ a ha).1 N).coeff q -
    ((∑ m∈range M₀,a m).1 N).coeff q)) :=
  (g2 p hΓ a ha N q).sub tendsto_const_nhds
 refine (isClosed_le continuous_norm continuous_const).mem_of_tendsto ht
  (eventually_atTop.mpr ⟨M₀,fun M hM => ?_⟩)
 change ‖((∑ m∈range M,a m).1 N).coeff q -
  ((∑ m∈range M₀,a m).1 N).coeff q‖ ≤ _
 rw [norm_le_pow_iff_mem_span_pow,mem_span_singleton,jv,jv,
  show (∑ m∈range M,((a m).1 N).coeff q) -
    (∑ m∈range M₀,((a m).1 N).coeff q) =
   ∑ m∈Finset.Ico M₀ M,((a m).1 N).coeff q from
   (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (Finset.sum_range_add_sum_Ico _ hM))).symm]
 exact dvd_sum fun m hm=>hM₀ m (Finset.mem_Ico.mp hm).1 q
lemma gI {Γ : Type u} [Gp Γ] [TS Γ]
   (hΓ : PG p Γ) (a:ℕ→IA p Γ) (ha : fR p a)
   (x:IA p Γ) :
   g3 p hΓ a ha=x ↔ ∀ (N:OG Γ) (q : Γ ⧸ N.1),Filter.Tendsto (fun M:ℕ=>((∑ m∈range M,a m).1 N).coeff q)
       Filter.atTop (nhds ((x.1 N).coeff q)) :=
 ⟨by
  rintro rfl; exact g2 p hΓ a ha,
  fun hx=>sE (funext fun N=>MonoidAlgebra.ext (Finsupp.ext fun q =>
    tendsto_nhds_unique (g2 p hΓ a ha N q) (hx N q)))⟩
lemma jL {Γ : Type u} [Gp Γ] [TS Γ]
  {a:ℕ→IA p Γ} (ha : fR p a) (y:IA p Γ) :
  fR p (fun m=>a m*y):=fun N r=>by
 obtain ⟨M,hM⟩:=ha N r
 exact ⟨M,fun m hm q=>by
  simpa using gq p ((a m).1 N) (y.1 N) r 0 (hM m hm) (fun _ => by simp) q⟩
lemma l9 {Γ : Type u} [Gp Γ] [TS Γ]
  (hΓ : PG p Γ) (a:ℕ→IA p Γ) (ha : fR p a)
  (y:IA p Γ) :
  g3 p hΓ (fun m=>a m*y) (jL p ha y)=g3 p hΓ a ha*y:=by
 classical
 rw [gI]
 intro N q
 have : Fn (Γ ⧸ N.1):=f2 hΓ N
 let _ : FT (Γ ⧸ N.1):=ofFinite _
 have hD : ∀ z : IA p Γ,((z*y).1 N).coeff q = ∑ g : Γ ⧸ N.1,(z.1 N).coeff g*(y.1 N).coeff (g⁻¹ * q):=fun z=>by
  change (z.1 N*y.1 N).coeff q = _
  have hA : ∀ (A B : MA ℤ_[p] (Γ ⧸ N.1)),(A*B).coeff q = ∑ g : Γ ⧸ N.1,A.coeff g*B.coeff (g⁻¹ * q):=fun A B=>by
   rw [MonoidAlgebra.coeff_mul,Finsupp.sum_fintype _ _ (fun _ => by
    simp [Finsupp.sum])]
   refine sum_congr rfl fun g _ => ?_
   rw [Finsupp.sum_fintype _ _ (fun _ => by split_ifs <;> simp)]
   have hC : ∀ g₂ : Γ ⧸ N.1,g*g₂ = q↔g₂ = g⁻¹ * q:=fun g₂ =>
    ⟨fun h=>by rw [← h]; group,fun h=>by rw [h]; group⟩
   rw [sum_eq_single (g⁻¹ * q)]
   · rw [if_pos ((hC _).mpr rfl)]
   · intro g₂ _ hne; rw [if_neg (mt (hC g₂).mp hne)]
   · intro hnot; exact absurd (mem_univ _) hnot
  exact hA (z.1 N) (y.1 N)
 have hB : ∀ M,((∑ m∈range M,a m*y).1 N).coeff q = ∑ g : Γ ⧸ N.1,((∑ m∈range M,a m).1 N).coeff g*(y.1 N).coeff (g⁻¹ * q) :=
  fun M=>by rw [← sum_mul,hD]
 simp_rw [hB,hD]
 exact tendsto_finsetSum _ fun g _ =>
  (g2 p hΓ a ha N g).mul tendsto_const_nhds
lemma qj {Γ : Type u} [Gp Γ] [TS Γ]
  (a:ℕ→IA p Γ) :
  fR p (fun m=>((p:ℤ_[p])^m)•a m):=fun N r =>
 ⟨r,fun m hm q=>by
  rw [gd]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p:ℤ_[p]) hm) _⟩
end IwasawaGeneral
section LazardUniform
variable (p:ℕ) [hp:Fact p.Prime]
def g7 {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) (k:ℕ) :
  IA p U →+* MA ℤ_[p] (U⧸lowerPSeries p U k) where
 toFun x:=x.1 (f5 hU k)
 map_one':=rfl
 map_mul' _ _:=rfl
 map_zero':=rfl
 map_add' _ _:=rfl
def fI {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) (k:ℕ) :
  IA p U →+* MA (ZM p) (U⧸lowerPSeries p U k) :=
 (gx (toZMod (p:=p))).comp (g7 p hU k)
lemma fr (z:ℤ_[p]) :
  toZMod z=0↔(p:ℤ_[p]) ∣ z:=by
 have h1 : toZMod z=0↔z∈Ideal.span {(p:ℤ_[p])^1}:=by
  rw [← norm_le_pow_iff_mem_span_pow,← RingHom.mem_ker,PadicInt.ker_toZMod]
  rw [show z∈IsLocalRing.maximalIdeal ℤ_[p] ↔ ‖z‖ < 1 from PadicInt.mem_nonunits]
  have hp1 : (1:ℝ) < (p:ℝ):=by exact_mod_cast hp.out.one_lt
  constructor
  ·
   intro h
   by_cases hz : z=0
   · simp [hz]
   ·
    rw [norm_eq_zpow_neg_valuation hz] at h ⊢
    have hv : 0 < z.valuation:=by
     by_contra h0
     have hv0 : z.valuation=0:=by omega
     simp [hv0] at h
    have hle : -(z.valuation : ℤ) ≤ -(1:ℕ):=by omega
    exact zpow_le_zpow_right₀ hp1.le hle
  ·
   intro h
   refine lt_of_le_of_lt h ?_
   simpa using inv_lt_one_of_one_lt₀ hp1
 simpa [mem_span_singleton] using h1
lemma gE {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) (k:ℕ) (x:IA p U) :
  fI p hU k x=0 ↔ ∀ q,(p:ℤ_[p]) ∣ (g7 p hU k x).coeff q:=by
 constructor
 ·
  intro h q
  rw [← fr,← jg]
  exact congrArg (fun f : MA (ZM p) _ => f.coeff q) h
 ·
  intro h; refine MonoidAlgebra.ext (Finsupp.ext fun q => ?_)
  change (gx toZMod (g7 p hU k x)).coeff q=0
  rw [jg,fr]; exact h q
lemma jM {U:Type u} [Gp U] [TS U]
  [TG U] (hU : IU p U) (r:ℕ) (x:IA p U)
  (h : ∀ k q,(p:ℤ_[p])^r ∣ (g7 p hU k x).coeff q)
  (N:OG U) (q:U⧸N.1) :
  (p:ℤ_[p])^r ∣ (x.1 N).coeff q:=by
 obtain ⟨k,hk⟩:=fw hU.1 N
 classical
 have : Fn (U⧸(f5 hU k).1):=f2 hU.1 (f5 hU k)
 let _ : FT (U⧸(f5 hU k).1):=ofFinite _
 rw [← x.2 (f5 hU k) N hk,fx p (f5 hU k) N hk]
 exact dvd_sum fun q₁ _ => h k q₁
def fl {U:Type u} [Gp U] [TS U] {d:ℕ}
  (u:Fin d→U) (j:Fin d) : IA p U :=
 f6 p (u j) - 1
def fG {U:Type u} [Gp U] [TS U] {d:ℕ}
  (u:Fin d→U) (α:Fin d→ℕ) : IA p U :=
 f1 (fl p u) α
lemma ql {U:Type u} [Gp U] [TS U] {d:ℕ} (u:Fin d→U) :
  fG p u (fun _ => 0)=1 :=
 jU _
lemma ja {A:Type u} [Ring A] [CharP A p] (x:A) (k:ℕ) :
  (x - 1)^(p^k)=x^(p^k) - 1:=by
 have hB : ∀ y : A,(y - 1)^p=y^p - 1:=fun y=>by
  have hc : Commute y (-1 : A):=(Commute.one_right y).neg_right
  rw [sub_eq_add_neg,hc.add_pow]
  rw [sum_range_succ]
  have hC : ∑ m∈range p,y^m*(-1 : A)^(p - m)*(p.choose m : A)=(-1 : A)^p:=by
   rcases p with _ | p'
   · exact absurd rfl hp.out.ne_zero
   ·
    rw [Finset.sum_range_succ']
    have hA : ∑ i∈range p',y^(i+1)*(-1 : A)^(p'+1 - (i+1))*((p'+1).choose (i+1) : A)=0:=sum_eq_zero fun i hi=>by
      have hdvd : p'+1 ∣ (p'+1).choose (i+1):=hp.out.dvd_choose_self (Nat.succ_ne_zero i)
        (Nat.succ_lt_succ (mem_range.mp hi))
      rw [(CharP.cast_eq_zero_iff A (p'+1) _).mpr hdvd,mul_zero]
    rw [hA,zero_add]; simp
  rw [hC,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one,add_comm]
  by_cases hp2 : p=2
  ·
   subst hp2
   have h2 : (2:A)=0:=by simpa using (CharP.cast_eq_zero A 2)
   have hD : (-1 : A)=1:=by
    calc
     (-1 : A) = -1+(1+1):=by rw [show (1:A)+1=2 by norm_num,h2,add_zero]
     _ = 1:=by abel
   rw [show (-1 : A)^2=1 by simp,sub_eq_add_neg,hD]
  ·
   obtain ⟨t,ht⟩:=hp.out.odd_of_ne_two hp2
   have : (-1 : A)^p = -1:=Odd.neg_one_pow ⟨t,ht⟩
   rw [this,sub_eq_add_neg]
 induction k with
 | zero=>simp
 | succ k ih=>rw [pow_succ,pow_mul,ih,hB,← pow_mul,← pow_succ]
lemma la {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U) (j:Fin d) (k:ℕ) :
  fI p hU k (fl p u j^(p^k))=0:=by
 have : CharP (MA (ZM p) (U⧸lowerPSeries p U k)) p:=by
  constructor; intro n
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  ·
   intro h
   have:=congrArg (fun f : MA (ZM p) _ => f.coeff 1) h
   simpa using this
  ·
   intro h
   change single 1 (n:ZM p)=0
   simp [h]
 rw [map_pow,fl,map_sub,map_one,ja p,← map_pow,← ke p (u j) (p^k)]
 have hA : (u j)^(p^k)∈lowerPSeries p U k:=by
  rw [gV hU.1]
  intro N
  have : Fn (U⧸N.1):=f2 hU.1 N
  have hQ:=gh hU.1 N
  have hC:=gu hU.2.2.1 N
  have hB : ∀ m:ℕ,QuotientGroup.mk (s:=N.1) ((u j)^(p^m))∈f3 p (U⧸N.1) m:=fun m=>by
   induction m with
   | zero=>simp [f3]
   | succ m ihm =>
    have hmp : (mk' N.1) ((u j)^(p^(m+1)))=((mk' N.1) ((u j)^(p^m)))^p:=by
     rw [pow_succ,pow_mul,map_pow]
    change (mk' N.1) ((u j)^(p^(m+1))) ∈ _
    rw [hmp,(f9 hQ hC m).2]
    exact gg p _ ihm
  exact hB k
 have h1 : g7 p hU k (f6 p ((u j)^(p^k)))=1:=by
  have hq1 : (QuotientGroup.mk ((u j)^(p^k)) : U⧸lowerPSeries p U k)=1:=(eq_one_iff _).mpr hA
  change single (QuotientGroup.mk ((u j)^(p^k)) : U⧸lowerPSeries p U k)
   (1:ℤ_[p])=1
  rw [hq1]; rfl
 have h2 : fI p hU k (f6 p ((u j)^(p^k)))=1:=by
  change gx toZMod (g7 p hU k (f6 p ((u j)^(p^k))))=1
  rw [h1,map_one]
 rw [h2,sub_self]
lemma j1 {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U) (k r:ℕ) (α:Fin d→ℕ)
  (hα : ∃ j:Fin d,r*p^k ≤ α j) :
  ∀ q,(p:ℤ_[p])^r ∣ (g7 p hU k (fG p u α)).coeff q:=by
 rcases r with _ | r
 · intro q; simp
 ·
  obtain ⟨j₀,hj₀⟩:=hα
  have h1:=(gE p hU k (fl p u j₀^(p^k))).mp
   (la p hU u j₀ k)
  have hC : ∀ (A B : MA ℤ_[p] (U⧸lowerPSeries p U k)) (a b:ℕ),(∀ q,(p:ℤ_[p])^a ∣ A.coeff q)→(∀ q,(p:ℤ_[p])^b ∣ B.coeff q) → ∀ q,(p:ℤ_[p])^(a+b) ∣ (A*B).coeff q:=by
   classical
   intro A B a b hA hB q
   rw [MonoidAlgebra.coeff_mul]
   refine dvd_sum fun g₁ _ => dvd_sum fun g₂ _ => ?_
   dsimp only
   split_ifs
   · rw [pow_add]; exact mul_dvd_mul (hA g₁) (hB g₂)
   · exact dvd_zero _
  have _:=hC
  have hD : ∀ m:ℕ,∀ q,(p:ℤ_[p])^m ∣ (g7 p hU k (fl p u j₀^(m*p^k))).coeff q:=fun m=>by
   induction m with
   | zero=>intro q; simp
   | succ m ih =>
    intro q
    have hpm : g7 p hU k (fl p u j₀^((m+1)*p^k))=g7 p hU k (fl p u j₀^(m*p^k))*g7 p hU k (fl p u j₀^(p^k)):=by
     rw [← map_mul,← pow_add,Nat.succ_mul]
    rw [hpm]
    exact gq p _ _ m 1 ih (fun q'=>by simpa using h1 q') q
  have hE : ∀ q,(p:ℤ_[p])^(r+1) ∣ (g7 p hU k (fl p u j₀^α j₀)).coeff q:=by
   intro q
   have hpm : g7 p hU k (fl p u j₀^α j₀)=g7 p hU k (fl p u j₀^((r+1)*p^k))*g7 p hU k (fl p u j₀^(α j₀ - (r+1)*p^k)):=by
    rw [← map_mul,← pow_add,Nat.add_sub_of_le hj₀]
   rw [hpm]
   simpa using gq p _ _ (r+1) 0 (hD (r+1)) (fun _ => by simp) q
  have hbm : g7 p hU k (fG p u α)=f1 (fun j=>g7 p hU k (fl p u j)) α:=fN (g7 p hU k).toMonoidHom (fl p u) α
  rw [hbm]
  intro q; unfold f1
  have hF : ∀ l : List (Fin d),j₀ ∈ l → ∀ q,(p:ℤ_[p])^(r+1) ∣ ((l.map fun j=>(g7 p hU k (fl p u j))^α j).prod).coeff q:=fun l=>by
   induction l with
   | nil=>intro h; cases h
   | cons i l ih =>
    intro hl; simp only [List.map_cons,List.prod_cons]; rw [← map_pow]
    rcases List.mem_cons.mp hl with rfl | hmeml
    · exact fun q=>by simpa using gq p _ _ (r+1) 0 hE (fun _ => by simp) q
    · exact fun q=>by simpa using gq p _ _ 0 (r+1) (fun _ => by simp) (ih hmeml) q
  exact hF (List.finRange d) (List.mem_finRange j₀) q
def jG {U:Type u} [Gp U] [TS U]
  [TG U] (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (hbij : ∀ k:ℕ,Bijective (fun a:Fin d→Fin (p^k) =>
   QuotientGroup.mk (s:=lowerPSeries p U k) (f1 u (fun j=>(a j).1))))
  (k:ℕ) :
  ((Fin d→Fin (p^k))→ZM p) ≃ₗ[ZM p]
   MA (ZM p) (U⧸lowerPSeries p U k):=by
 let φ : ((Fin d→Fin (p^k))→ZM p) →ₗ[ZM p]
   MA (ZM p) (U⧸lowerPSeries p U k) :=
  {
   toFun:=fun c => ∑ a:Fin d→Fin (p^k),c a•fI p hU k (fG p u (fun j=>(a j).1))
   map_add':=fun c₁ c₂ => by simp [add_smul,sum_add_distrib]
   map_smul':=fun r c=>by simp [smul_sum,smul_smul] }
 have hG : Surjective φ:=by
  let B:Fin d→MA (ZM p) (U⧸lowerPSeries p U k) :=
   fun j=>fI p hU k (fl p u j)
  let S:=LinearMap.range φ
  have hBmem : ∀ a:Fin d→Fin (p^k),f1 B (fun j=>(a j).1)∈S:=fun a=>by
   classical
   refine ⟨Pi.single a 1,?_⟩
   simp only [φ,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,if_true,fG]
   exact fN (fI p hU k).toMonoidHom (fl p u) (fun j=>(a j).1)
  have hF : ∀ (l:List (Fin d)) (hnd : l.Nodup) (a:Fin d→Fin (p^k)),(l.map fun j=>(B j+1)^(a j).1).prod∈Submodule.span (ZM p)
     {y | ∃ e:Fin d→Fin (p^k),
      y=(l.map fun j=>B j^(e j).1).prod}:=by
   intro l; induction l with
   | nil =>
    intro _ a
    exact subset_span ⟨a,by simp⟩
   | cons i l ih =>
    intro hnd a
    obtain ⟨hI,hndl⟩:=List.nodup_cons.mp hnd
    simp only [List.map_cons,List.prod_cons]
    have hH : (B i+1)^(a i).1 = ∑ t∈range ((a i).1+1),B i^t*1^((a i).1 - t)*(Nat.choose (a i).1 t : MA (ZM p) _):=(Commute.one_right (B i)).add_pow (a i).1
    rw [hH,sum_mul]
    refine Submodule.sum_mem _ fun t ht => ?_
    have hJ : t < p^k:=lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp ht)) (a i).2
    simp only [one_pow,mul_one]
    have hE : ∀ y : MA (ZM p) (U⧸lowerPSeries p U k),y*(Nat.choose (a i).1 t : MA (ZM p) (U⧸lowerPSeries p U k))=((Nat.choose (a i).1 t : ZM p))•y:=fun y=>by
     rw [← Nat.cast_comm,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul (ZM p)]
    have h1 : B i^t*(Nat.choose (a i).1 t : MA (ZM p) _)*(l.map fun j=>(B j+1)^(a j).1).prod=((Nat.choose (a i).1 t : ZM p)) •
       (B i^t*(l.map fun j=>(B j+1)^(a j).1).prod):=by
     rw [hE,smul_mul_assoc]
    rw [h1]
    refine Submodule.smul_mem _ _ ?_
    refine span_induction (fun _ ⟨e,he⟩ => ?_)
     (by simp) (fun _ _ _ _ hx hy=>by rw [mul_add]; exact add_mem hx hy)
     (fun r _ _ hx=>by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx) (ih hndl a)
    classical
    subst he
    let e':Fin d→Fin (p^k):=Function.update e i ⟨t,hJ⟩
    refine subset_span ⟨e',?_⟩
    simp only [e',Function.update_self]
    congr 2
    refine List.map_congr_left fun j hj => ?_
    rw [Function.update_of_ne (fun h : j=i=>hI (h ▸ hj))]
  have hB : ∀ q : U⧸lowerPSeries p U k,single q (1:ZM p)∈S:=by
   intro q
   obtain ⟨a,rfl⟩:=(hbij k).2 q
   have heq : single
     (QuotientGroup.mk (s:=lowerPSeries p U k) (f1 u (fun j=>(a j).1)))
     (1:ZM p)=((List.finRange d).map fun j=>(B j+1)^(a j).1).prod:=by
    have h1 : single
      (QuotientGroup.mk (s:=lowerPSeries p U k) (f1 u (fun j=>(a j).1)))
      (1:ZM p)=fI p hU k (f6 p (f1 u (fun j=>(a j).1))) :=
     by
      exact ((j9 toZMod
       (QuotientGroup.mk (f1 u (fun j=>(a j).1)) : U⧸lowerPSeries p U k)
       (1:ℤ_[p])).trans (by rw [map_one])).symm
    have h2 : f6 p (f1 u (fun j=>(a j).1))=f1 (f6 p ∘ u) (fun j=>(a j).1):=fN (ky p) u _
    have h3 : fI p hU k (f1 (f6 p ∘ u) (fun j=>(a j).1))=f1 (fun j=>fI p hU k (f6 p (u j))) (fun j=>(a j).1):=fN (fI p hU k).toMonoidHom (f6 p ∘ u) (fun j=>(a j).1)
    change _ = (fI p hU k (f6 p (f1 u (fun j=>(a j).1)))) at h1
    rw [h1,h2,h3]; unfold f1; congr 1
    refine List.map_congr_left fun j _ => ?_
    change fI p hU k (f6 p (u j))^(a j).1=(B j+1)^(a j).1
    congr 1; simp [B,fl]
   rw [heq]
   refine (Submodule.span_le.mpr ?_) (hF (List.finRange d) (List.nodup_finRange d) a)
   rintro _ ⟨e,rfl⟩; exact hBmem e
  intro y; change y∈S
  refine induction_linear y S.zero_mem (fun _ _ h₁ h₂ => S.add_mem h₁ h₂) fun q r => ?_
  have : single q r=r•single q (1:ZM p):=by
   rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  rw [this]; exact S.smul_mem r (hB q)
 have : Fn (U⧸lowerPSeries p U k):=f2 hU.1 (f5 hU k)
 let _ : FT (U⧸lowerPSeries p U k):=ofFinite _
 have hA : Nat.card ((Fin d→Fin (p^k))→ZM p)=Nat.card (MA (ZM p) (U⧸lowerPSeries p U k)):=by
  have hC : (Fin d→Fin (p^k)) ≃ (U⧸lowerPSeries p U k):=Equiv.ofBijective _ (hbij k)
  have hD:=gP (ZM p) (U⧸lowerPSeries p U k)
  exact Nat.card_congr ((Equiv.arrowCongr hC (Equiv.refl (ZM p))).trans hD.symm)
 have : Fn (MA (ZM p) (U⧸lowerPSeries p U k)):=Finite.of_equiv _ (gP (ZM p) (U⧸lowerPSeries p U k)).symm
 let _ : FT ((Fin d→Fin (p^k))→ZM p):=ofFinite _
 let _ : FT (MA (ZM p) (U⧸lowerPSeries p U k)):=ofFinite _
 simp only [card_eq_fintype_card] at hA
 exact ofBijective φ
  ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hG,hA⟩)
def fF (d M:ℕ) : FS (Fin d→ℕ):=(univ : FS (Fin d→Fin M)).map
  ⟨fun a j=>(a j).1,fun _ _ h=>funext fun j=>Fin.ext (congrFun h j)⟩
lemma g0 {d M:ℕ} {α:Fin d→ℕ} :
  α ∈ fF d M ↔ ∀ j:Fin d,α j < M:=by
 simp only [fF,Finset.mem_map,mem_univ,true_and]
 exact ⟨by rintro ⟨a,rfl⟩ j; exact (a j).2,fun h=>⟨fun j=>⟨α j,h j⟩,rfl⟩⟩
def jB (d m:ℕ) : FS (Fin d→ℕ):=by
 classical
 exact fF d (m+1) \ fF d m
lemma k8 {d m:ℕ} {α:Fin d→ℕ} :
  α ∈ jB d m↔(∀ j,α j < m+1) ∧ ¬ (∀ j,α j < m):=by
 classical
 simp [jB,mem_sdiff,g0]
def fc (d m:ℕ) : FS (Fin d→ℕ) :=
 match d,m with
 | 0,0=>{fun j=>Fin.elim0 j}
 | 0,_ + 1 => ∅
 | d+1,m=>jB (d+1) m
lemma j7 (d:ℕ) {m₁ m₂:ℕ} (hne : m₁ ≠ m₂) :
  Disjoint (fc d m₁) (fc d m₂):=by
 rw [Finset.disjoint_left]
 intro α h₁ h₂
 rcases d with _ | d
 ·
  rcases m₁ with _ | m₁ <;> rcases m₂ with _ | m₂
  · exact hne rfl
  · simp [fc] at h₂
  · simp [fc] at h₁
  · simp [fc] at h₁
 ·
  simp only [fc,k8] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h₂.2 fun j=>lt_of_lt_of_le (h₁.1 j) hlt
  · exact h₁.2 fun j=>lt_of_lt_of_le (h₂.1 j) hlt
lemma jE (d M:ℕ) (hM : 0 < M) :
  (range M).biUnion (fc d)=fF d M:=by
 classical
 rcases d with _ | d
 ·
  ext α; simp only [Finset.mem_biUnion,mem_range,g0]
  refine ⟨fun _ j=>Fin.elim0 j,fun _ => ⟨0,hM,?_⟩⟩
  simp only [fc,mem_singleton]; funext j; exact Fin.elim0 j
 ·
  induction M with
  | zero=>omega
  | succ M ih =>
   rcases Nat.eq_zero_or_pos M with rfl | hA
   ·
    rw [show (range 1).biUnion (fc (d+1))=fc (d+1) 0 by simp]
    ext α; change α ∈ jB (d+1) 0 ↔ α ∈ fF (d+1) 1
    rw [k8,g0]
    exact ⟨fun h=>h.1,fun h=>⟨h,fun h0=>not_lt_zero _ (h0 0)⟩⟩
   ·
    rw [Finset.range_add_one,Finset.biUnion_insert,ih hA]
    ext α; simp only [Finset.mem_union,fc,k8,g0]
    exact ⟨fun h=>h.elim And.left fun h' j=>lt_trans (h' j) (Nat.lt_succ_self M),
     fun h=>if hM' : ∀ j,α j < M then Or.inr hM' else Or.inl ⟨h,hM'⟩⟩
lemma k4 {d m:ℕ} {α:Fin d→ℕ} (hα : α ∈ fc d m) (hm : 0 < m) :
  ∃ j:Fin d,m ≤ α j:=by
 rcases d with _ | d
 ·
  rcases m with _ | m; · omega
  · simp [fc] at hα
 ·
  simp only [fc,k8] at hα
  push Not at hα
  exact hα.2
lemma lr {d:ℕ} (α:Fin d→ℕ) :
  ∃! m:ℕ,α ∈ fc d m:=by
 let M:=(univ.sup α)+1
 have hA : α ∈ fF d M:=g0.mpr fun j=>Nat.lt_succ_of_le (Finset.le_sup (f:=α) (mem_univ j))
 rw [← jE d M (succ_pos _),Finset.mem_biUnion] at hA
 obtain ⟨m,_,hm⟩:=hA
 exact ⟨m,hm,fun m' hm'=>by_contra fun hne =>
  Finset.disjoint_left.mp (j7 d (Ne.symm hne)) hm hm'⟩
lemma fi {U:Type u} [Gp U] [TS U]
  [TG U] (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (c:(Fin d→ℕ)→ℤ_[p]) :
  fR p (fun m => ∑ α ∈ fc d m,c α • fG p u α):=by
 intro N r
 obtain ⟨k,hk⟩:=fw hU.1 N
 classical
 have : Fn (U⧸(f5 hU k).1):=f2 hU.1 (f5 hU k)
 let _ : FT (U⧸(f5 hU k).1):=ofFinite _
 refine ⟨r*p^k+1,fun m hm q => ?_⟩
 have hsc:=congrArg (fun f : MA ℤ_[p] (U⧸N.1)=>f.coeff q)
  ((∑ α ∈ fc d m,c α • fG p u α).2 (f5 hU k) N hk)
 rw [← hsc,fx p (f5 hU k) N hk]
 refine dvd_sum fun q₁ _ => ?_
 have hps : (g7 p hU k (∑ α ∈ fc d m,c α • fG p u α)).coeff q₁ = ∑ α ∈ fc d m,(g7 p hU k (c α • fG p u α)).coeff q₁:=by
  rw [map_sum]; exact gU _ _ q₁
 change (p:ℤ_[p])^r ∣ (g7 p hU k (∑ α ∈ fc d m,c α • fG p u α)).coeff q₁
 rw [hps]
 refine dvd_sum fun α hα => ?_
 obtain ⟨j,hj⟩:=k4 hα (by omega)
 have hsm : (g7 p hU k (c α • fG p u α)).coeff q₁ = c α * (g7 p hU k (fG p u α)).coeff q₁:=by
  change ((c α • fG p u α).1 (f5 hU k)).coeff q₁ = _
  rw [gd]; rfl
 rw [hsm]
 exact dvd_mul_of_dvd_right (j1 p hU u k r α ⟨j,by omega⟩ q₁) _
def fq {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (c:(Fin d→ℕ)→ℤ_[p]) : IA p U :=
 g3 p hU.1 (fun m => ∑ α ∈ fc d m,c α • fG p u α)
  (fi p hU u c)
lemma q9 {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U) :
  fq p hU u 0=0:=by
 unfold fq; rw [gI]; intro N q; simp
lemma l4 {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (c₁ c₂ : (Fin d→ℕ)→ℤ_[p]) :
  fq p hU u (c₁ + c₂)=fq p hU u c₁ + fq p hU u c₂:=by
 unfold fq; rw [gI]; intro N q
 have hA : ∀ M,((∑ m∈range M,∑ α ∈ fc d m,(c₁ α + c₂ α)•fG p u α).1 N).coeff q=((∑ m∈range M,∑ α ∈ fc d m,c₁ α • fG p u α).1 N).coeff q+((∑ m∈range M,∑ α ∈ fc d m,c₂ α • fG p u α).1 N).coeff q:=fun M=>by
  simp_rw [add_smul,sum_add_distrib]; rfl
 change Filter.Tendsto (fun M=>((∑ m∈range M,∑ α ∈ fc d m,(c₁ α + c₂ α)•fG p u α).1 N).coeff q) _ _
 simp_rw [hA]
 exact (g2 p hU.1 _ (fi p hU u c₁) N q).add
  (g2 p hU.1 _ (fi p hU u c₂) N q)
lemma lw {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (z:ℤ_[p]) (c:(Fin d→ℕ)→ℤ_[p]) :
  fq p hU u (z•c)=z•fq p hU u c:=by
 unfold fq; rw [gI]; intro N q
 have hA : ∀ M,((∑ m∈range M,∑ α ∈ fc d m,(z*c α)•fG p u α).1 N).coeff q=z*((∑ m∈range M,∑ α ∈ fc d m,c α • fG p u α).1 N).coeff q:=fun M=>by
  simp_rw [← smul_smul,← smul_sum]
  rw [gd]; rfl
 change Filter.Tendsto (fun M=>((∑ m∈range M,∑ α ∈ fc d m,(z*c α)•fG p u α).1 N).coeff q) _ _
 simp_rw [hA]
 rw [gd]
 exact tendsto_const_nhds.mul
  (g2 p hU.1 _ (fi p hU u c) N q)
lemma lb {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (α₀:Fin d→ℕ) (z:ℤ_[p]) [DecidableEq (Fin d→ℕ)] :
  fq p hU u (fun α => if α = α₀ then z else 0)=z•fG p u α₀:=by
 classical
 unfold fq; rw [gI]; intro N q
 obtain ⟨m₀,hm₀,_⟩:=lr α₀
 refine tendsto_atTop_of_eventually_const (i₀:=m₀ + 1) fun M hM => ?_
 have hB : ∑ m∈range M,∑ α ∈ fc d m,(if α = α₀ then z else (0:ℤ_[p]))•fG p u α = z•fG p u α₀:=by
  rw [← sum_biUnion (fun m₁ _ m₂ _ hne=>j7 d hne)]
  have hA : α₀ ∈ (range M).biUnion (fc d):=Finset.mem_biUnion.mpr ⟨m₀,mem_range.mpr hM,hm₀⟩
  rw [sum_eq_single α₀]
  · rw [if_pos rfl]
  · intro α _ hne; rw [if_neg hne,zero_smul]
  · intro hnot; exact absurd hA hnot
 exact congrArg (fun w : IA p U=>(w.1 N).coeff q) hB
lemma lZ {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (S:FS (Fin d→ℕ)) (c:(Fin d→ℕ)→ℤ_[p]) [DecidableEq (Fin d→ℕ)] :
  fq p hU u (fun α => if α ∈ S then c α else 0) = ∑ α ∈ S,c α • fG p u α:=by
 induction S using induction_on with
 | empty=>exact q9 p hU u
 | insert α₀ S hnot ih =>
  have hfn : (fun α => if α ∈ insert α₀ S then c α else 0)=(fun α => if α = α₀ then c α₀ else 0)+(fun α => if α ∈ S then c α else 0):=by
   ext α; by_cases h : α = α₀
   · subst h; simp [hnot]
   · simp [h]
  have h1:=l4 p hU u (fun α => if α = α₀ then c α₀ else 0)
   (fun α => if α ∈ S then c α else 0)
  have hfn' : fq p hU u (fun α => if α ∈ insert α₀ S then c α else 0)=fq p hU u ((fun α => if α = α₀ then c α₀ else 0)+(fun α => if α ∈ S then c α else 0)):=congrArg (fq p hU u) hfn
  have hs1:=lb p hU u α₀ (c α₀)
  exact hfn'.trans (h1.trans ((congrArg₂ (· + ·) hs1 ih).trans (sum_insert hnot).symm))
lemma k0 {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (c:(Fin d→ℕ)→ℤ_[p]) (k:ℕ) :
  fI p hU k (fq p hU u c) = ∑ a:Fin d→Fin (p^k),toZMod (c (fun j=>(a j).1)) •
     fI p hU k (fG p u (fun j=>(a j).1)):=by
 have hpk : 0 < p^k:=pow_pos hp.out.pos k
 have hA : fI p hU k
   (fq p hU u c - ∑ m∈range (p^k),∑ α ∈ fc d m,c α • fG p u α)=0:=by
  rw [gE]
  intro q
  have htd:=gi p hU.1 _ (fi p hU u c)
   (f5 hU k) 1 (p^k) (fun m hm q₁ => by
    have hps : (g7 p hU k (∑ α ∈ fc d m,c α • fG p u α)).coeff q₁ = ∑ α ∈ fc d m,(g7 p hU k (c α • fG p u α)).coeff q₁:=by
     rw [map_sum]; exact gU _ _ q₁
    change (p:ℤ_[p])^1 ∣ (g7 p hU k (∑ α ∈ fc d m,c α • fG p u α)).coeff q₁
    rw [hps]
    refine dvd_sum fun α hα => ?_
    obtain ⟨j,hj⟩:=k4 hα (lt_of_lt_of_le hpk hm)
    change (p:ℤ_[p])^1 ∣ ((c α • fG p u α).1 (f5 hU k)).coeff q₁
    rw [gd]
    exact dvd_mul_of_dvd_right
     (j1 p hU u k 1 α ⟨j,by simpa using le_trans hm hj⟩ q₁) _) q
  rw [pow_one] at htd; exact htd
 rw [map_sub,sub_eq_zero] at hA
 rw [hA,← sum_biUnion (fun _ _ _ _ hne=>j7 d hne),jE d (p^k) hpk,map_sum]
 simp only [fF,sum_map]
 refine sum_congr rfl fun a _ => ?_
 refine MonoidAlgebra.ext (Finsupp.ext fun q => ?_)
 simp only [fI,RingHom.comp_apply,jg]
 change toZMod (((c (fun j=>(a j).1)•fG p u _).1 (f5 hU k)).coeff q)=toZMod (c (fun j=>(a j).1)) * _
 rw [gd]
 change toZMod (c (fun j=>(a j).1)*(g7 p hU k (fG p u _)).coeff q) = _
 rw [map_mul,← jg]; rfl
def jC {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) {d:ℕ} (u:Fin d→U)
  (hbij : ∀ k:ℕ,Bijective (fun a:Fin d→Fin (p^k) =>
   QuotientGroup.mk (s:=lowerPSeries p U k) (f1 u (fun j=>(a j).1)))) :
  ((Fin d→ℕ)→ℤ_[p]) ≃ₗ[ℤ_[p]] IA p U:=by
 let Φ : ((Fin d→ℕ)→ℤ_[p]) →ₗ[ℤ_[p]] IA p U :=
  {
   toFun:=fq p hU u
   map_add':=l4 p hU u
   map_smul':=lw p hU u }
 have hY : Injective Φ:=by
  intro c₁ c₂ h
  have h0 : Φ (c₁ - c₂)=0:=by rw [map_sub,h,sub_self]
  suffices hall : ∀ c,Φ c=0→c=0 by exact sub_eq_zero.mp (hall _ h0)
  intro c hc
  by_contra hcne
  have hex : ∃ r:ℕ,∃ α:Fin d→ℕ,c α ≠ 0∧(c α).valuation=r:=by
   have : ∃ α,c α ≠ 0:=by
    by_contra hall; push Not at hall; exact hcne (funext hall)
   obtain ⟨α,hα⟩:=this
   exact ⟨(c α).valuation,α,hα,rfl⟩
  classical
  let r₀:=Nat.find hex
  obtain ⟨α₀,hα₀ne,hα₀v⟩:=Nat.find_spec hex
  have hdvd : ∀ α,∃ c':ℤ_[p],c α = (p:ℤ_[p])^r₀ * c':=fun α => by
   by_cases hα : c α = 0
   · exact ⟨0,by simp [hα]⟩
   ·
    have hge : r₀ ≤ (c α).valuation:=Nat.find_min' hex ⟨α,hα,rfl⟩
    rw [PadicInt.unitCoeff_spec hα,show (c α).valuation=r₀ + ((c α).valuation - r₀) by
      omega,
      pow_add]
    exact ⟨(PadicInt.unitCoeff hα:ℤ_[p])*(p:ℤ_[p])^((c α).valuation - r₀),by ring⟩
  choose c' hc' using hdvd
  have h3 : c=((p:ℤ_[p])^r₀)•c':=funext hc'
  rw [h3,map_smul] at hc
  have hT : Φ c'=0:=k3 p (r:=r₀) (hc.trans (smul_zero ((p:ℤ_[p])^r₀)).symm)
  let k:=univ.sup α₀ + 1
  have hlt : ∀ j:Fin d,α₀ j < p^k:=fun j =>
   lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f:=α₀) (mem_univ j)))
    (Nat.lt_pow_self hp.out.one_lt).le
  have hZ:=congrArg (fI p hU k) hT
  rw [map_zero] at hZ
  change fI p hU k (fq p hU u c')=0 at hZ
  rw [k0] at hZ
  let hS:=jG p hU u hbij k
  have hN : (fun a:Fin d→Fin (p^k)=>toZMod (c' (fun j=>(a j).1)))=0:=hS.injective (hZ.trans (map_zero hS).symm)
  have hα₀mod : toZMod (c' α₀)=0:=congrFun hN (fun j=>⟨α₀ j,hlt j⟩)
  obtain ⟨w,hw⟩:=(fr p (c' α₀)).mp hα₀mod
  have hcα₀ : c α₀ = (p:ℤ_[p])^(r₀ + 1)*w:=by rw [hc' α₀,hw,pow_succ]; ring
  have hW : c α₀ ∈ Ideal.span {(p:ℤ_[p])^(r₀ + 1)}:=mem_span_singleton.mpr ⟨w,hcα₀⟩
  rw [← norm_le_pow_iff_mem_span_pow,norm_eq_zpow_neg_valuation hα₀ne] at hW
  have:=(zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)).mp hW
  omega
 have hC : ∀ x : IA p U,∃ (c₀ : (Fin d→ℕ)→ℤ_[p]) (x' : IA p U),x = Φ c₀ + (p:ℤ_[p])•x':=by
  intro x
  let e : ∀ k:ℕ,(Fin d→Fin (p^k))→ZM p :=
   fun k=>(jG p hU u hbij k).symm (fI p hU k x)
  have hG : ∀ k:ℕ,∑ a:Fin d→Fin (p^k),e k a•fI p hU k (fG p u (fun j=>(a j).1))=fI p hU k x:=fun k =>
   (jG p hU u hbij k).apply_symm_apply (fI p hU k x)
  have hB : ∀ {k₁ k₂:ℕ} (hk : k₁ ≤ k₂) (a:Fin d→Fin (p^k₁)),e k₂ (fun j=>⟨(a j).1,lt_of_lt_of_le (a j).2
      (Nat.pow_le_pow_right hp.out.pos hk)⟩)=e k₁ a:=by
   intro k₁ k₂ hk
   let hle : lowerPSeries p U k₂ ≤ lowerPSeries p U k₁:=fQ p U hk
   let trMod : MA (ZM p) (U⧸lowerPSeries p U k₂) →+*
      MA (ZM p) (U⧸lowerPSeries p U k₁) :=
    mapDomainRingHom (ZM p)
      (QuotientGroup.map _ _ (MonoidHom.id U) hle)
   have hD : ∀ y : IA p U,trMod (fI p hU k₂ y)=fI p hU k₁ y:=fun y=>by
    have hyc : y.1 (f5 hU k₁)=IT p (f5 hU k₂) (f5 hU k₁) hle
        (y.1 (f5 hU k₂)):=(y.2 _ _ hle).symm
    change trMod (gx toZMod (y.1 (f5 hU k₂)))=gx toZMod (y.1 (f5 hU k₁))
    rw [hyc]
    have hQ : ∀ z : MA ℤ_[p] (U⧸lowerPSeries p U k₂),trMod (gx toZMod z)=gx toZMod
         (mapDomainRingHom ℤ_[p]
          (QuotientGroup.map (lowerPSeries p U k₂) (lowerPSeries p U k₁)
           (MonoidHom.id U) hle) z):=fun z =>
      induction_linear z (by simp)
       (fun a b h₁ h₂ => by rw [map_add,map_add,h₁,h₂,map_add,map_add]) fun g r=>by
       simp [trMod,j9,mapDomain_single]
    exact hQ (y.1 (f5 hU k₂))
   have hR:=congrArg trMod (hG k₂)
   rw [hD x,map_sum] at hR
   have hsm : ∀ (r:ZM p) (z:MA (ZM p) (U⧸lowerPSeries p U k₂)),trMod (r•z)=r•trMod z:=fun r z =>
    induction_linear z (by simp)
      (fun _ _ h₁ h₂ => by simp [smul_add,h₁,h₂]) fun g s=>by
      simp [trMod,MonoidAlgebra.smul_single,mapDomain_single]
   simp_rw [hsm,hD] at hR
   classical
   let emb : (Fin d→Fin (p^k₁)) ↪ (Fin d→Fin (p^k₂)):=⟨fun a j=>⟨(a j).1,lt_of_lt_of_le (a j).2 (Nat.pow_le_pow_right hp.out.pos hk)⟩,
     fun a₁ a₂ h=>funext fun j=>Fin.ext (by simpa using congrArg Fin.val (congrFun h j))⟩
   have hI : ∑ a₂:Fin d→Fin (p^k₂),e k₂ a₂ • fI p hU k₁ (fG p u (fun j=>(a₂ j).1)) = ∑ a₁:Fin d→Fin (p^k₁),e k₂ (emb a₁)•fI p hU k₁ (fG p u (fun j=>(a₁ j).1)):=by
    have hV : ∑ a₁:Fin d→Fin (p^k₁),e k₂ (emb a₁)•fI p hU k₁ (fG p u (fun j=>(a₁ j).1)) = ∑ a₂ ∈ univ.map emb,e k₂ a₂ • fI p hU k₁ (fG p u (fun j=>(a₂ j).1)):=(sum_map univ emb
       (fun a₂ => e k₂ a₂ • fI p hU k₁ (fG p u (fun j=>(a₂ j).1)))).symm
    rw [hV]
    symm; refine sum_subset (Finset.subset_univ _) fun a₂ _ hnot => ?_
    have hge : ∃ j,p^k₁ ≤ (a₂ j).1:=by
      by_contra hall; push Not at hall; apply hnot
      exact Finset.mem_map.mpr ⟨fun j=>⟨(a₂ j).1,hall j⟩,mem_univ _,rfl⟩
    have hO : fI p hU k₁ (fG p u (fun j=>(a₂ j).1))=0:=(gE p hU k₁ _).mpr fun q=>by
       simpa using j1 p hU u k₁ 1 _ (by simpa using hge) q
    rw [hO,smul_zero]
   rw [hI,← hG k₁] at hR
   have hJ:=(jG p hU u hbij k₁).injective hR
   exact fun a=>congrFun hJ a
  let kOf : (Fin d→ℕ)→ℕ:=fun α => univ.sup α + 1
  have hkOf : ∀ (α:Fin d→ℕ) (j:Fin d),α j < p^kOf α:=fun α j =>
   lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f:=α) (mem_univ j)))
    (Nat.lt_pow_self hp.out.one_lt).le
  let c₀ : (Fin d→ℕ)→ℤ_[p]:=fun α =>
   ((e (kOf α) (fun j=>⟨α j,hkOf α j⟩)).val:ℤ_[p])
  have hA : ∀ k:ℕ,fI p hU k (x - Φ c₀)=0:=fun k=>by
   rw [map_sub,sub_eq_zero]
   change fI p hU k x=fI p hU k (fq p hU u c₀)
   rw [k0,← hG k]
   refine sum_congr rfl fun a _ => ?_
   congr 1
   let α:Fin d→ℕ:=fun j=>(a j).1
   let K:=max k (kOf α)
   have h1:=hB (le_max_left k (kOf α)) a
   have h2:=hB (le_max_right k (kOf α)) (fun j=>⟨α j,hkOf α j⟩)
   have heq : e (kOf α) (fun j=>⟨α j,hkOf α j⟩)=e k a:=h2.symm.trans h1
   change e k a=toZMod (((e (kOf α) (fun j=>⟨α j,hkOf α j⟩)).val:ℕ):ℤ_[p])
   rw [heq,map_natCast,ZMod.natCast_zmod_val]
  obtain ⟨x',hx',_⟩:=kZ p 1 (x - Φ c₀) fun N q =>
   jM p hU 1 (x - Φ c₀)
    (fun k q₁ => by simpa using (gE p hU k _).mp (hA k) q₁) N q
  exact ⟨c₀,x',by rw [pow_one] at hx'; rw [hx',add_sub_cancel]⟩
 choose cStep xStep hStep using hC
 have hL : Surjective Φ:=fun x=>by
  let xSeq:ℕ→IA p U:=fun m=>Nat.rec x (fun _ y=>xStep y) m
  let cSeq:ℕ→(Fin d→ℕ)→ℤ_[p]:=fun m=>cStep (xSeq m)
  have hX : ∀ M:ℕ,x = ∑ m∈range M,((p:ℤ_[p])^m) • Φ (cSeq m)+((p:ℤ_[p])^M)•xSeq M:=fun M=>by
   induction M with
   | zero=>simp [xSeq]
   | succ M ih =>
    rw [sum_range_succ,ih]
    have hs : xSeq M = Φ (cSeq M)+(p:ℤ_[p])•xSeq (M+1):=hStep (xSeq M)
    conv_lhs=>rw [hs]
    rw [smul_add,smul_smul,← pow_succ,add_assoc]
  have hP : ∀ α:Fin d→ℕ,∃ z:ℤ_[p],Filter.Tendsto (fun M => ∑ m∈range M,(p:ℤ_[p])^m*cSeq m α)
      Filter.atTop (nhds z):=fun α =>
   jq p fun r =>
    ⟨r,fun m hm=>dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _⟩
  choose c hc using hP
  have hH : ∀ (r:ℕ) (α:Fin d→ℕ),∃ w:ℤ_[p],c α - ∑ m∈range r,(p:ℤ_[p])^m*cSeq m α = (p:ℤ_[p])^r*w:=fun r α => by
   suffices hd : (p:ℤ_[p])^r ∣ c α - ∑ m∈range r,(p:ℤ_[p])^m*cSeq m α from hd
   rw [← mem_span_singleton,← norm_le_pow_iff_mem_span_pow]
   refine (isClosed_le continuous_norm continuous_const).mem_of_tendsto
    ((hc α).sub tendsto_const_nhds) (eventually_atTop.mpr ⟨r,fun M hM => ?_⟩)
   change ‖(∑ m∈range M,_) - (∑ m∈range r,_)‖ ≤ _
   rw [norm_le_pow_iff_mem_span_pow,mem_span_singleton,
    show (∑ m∈range M,(p:ℤ_[p])^m*cSeq m α) -
       (∑ m∈range r,(p:ℤ_[p])^m*cSeq m α) =
      ∑ m∈Finset.Ico r M,(p:ℤ_[p])^m*cSeq m α from
      (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (Finset.sum_range_add_sum_Ico _ hM))).symm]
   exact dvd_sum fun m hm =>
    dvd_mul_of_dvd_left (pow_dvd_pow _ (Finset.mem_Ico.mp hm).1) _
  refine ⟨c,?_⟩
  symm; rw [← sub_eq_zero]
  apply fZ p
  intro r N q
  choose w hw using hH r
  have hE : Φ c = ∑ m∈range r,((p:ℤ_[p])^m) • Φ (cSeq m)+((p:ℤ_[p])^r) • Φ w:=by
   have hF : ∑ m∈range r,((p:ℤ_[p])^m) • Φ (cSeq m) = Φ (∑ m∈range r,((p:ℤ_[p])^m)•cSeq m):=by
    rw [map_sum]; exact sum_congr rfl fun m _ => (map_smul Φ _ _).symm
   rw [hF,← map_smul,← map_add]; congr 1
   ext α; simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   calc
    c α = (c α - ∑ m∈range r,(p:ℤ_[p])^m*cSeq m α) + ∑ m∈range r,(p:ℤ_[p])^m*cSeq m α:=by ring
    _ = ∑ m∈range r,(p:ℤ_[p])^m*cSeq m α + (p:ℤ_[p])^r*w α:=by
        rw [hw α]; ring
  have hK : x - Φ c=((p:ℤ_[p])^r)•(xSeq r - Φ w):=by
   rw [hE,hX r,smul_sub]; abel
  rw [hK,gd]
  exact dvd_mul_of_dvd_left dvd_rfl _
 exact ofBijective Φ ⟨hY,hL⟩
def fj (z:ℤ_[p]):ℕ∞ :=
 let _ : Decidable (z=0):=Classical.dec _
 if z=0 then ⊤ else (z.valuation:ℕ∞)
lemma fH : fj p 0 = ⊤:=by
 simp [fj]
lemma f7 {z:ℤ_[p]} (hz : z≠0) :
  fj p z=(z.valuation:ℕ∞):=by
 simp [fj,hz]
lemma fd (q:ℕ) (z:ℤ_[p]) :
  (q:ℕ∞)≤fj p z↔(p:ℤ_[p])^q ∣ z:=by
 by_cases hz : z=0
 · simp [hz,fH]
 ·
  rw [f7 p hz,Nat.cast_le,← mem_span_singleton,← norm_le_pow_iff_mem_span_pow,norm_eq_zpow_neg_valuation hz,zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)]
  omega
lemma lE (z₁ z₂:ℤ_[p]) :
  min (fj p z₁) (fj p z₂)≤fj p (z₁ + z₂):=by
 rcases eq_or_ne z₁ 0 with rfl | h₁
 · simp [fH]
 rcases eq_or_ne z₂ 0 with rfl | h₂
 · simp [fH]
 let q:=min z₁.valuation z₂.valuation
 have hA : min (fj p z₁) (fj p z₂)=(q:ℕ∞):=by
  rw [f7 p h₁,f7 p h₂]; dsimp [q]; norm_cast
 rw [hA,fd]
 exact dvd_add
  ((fd p q z₁).mp (by simp [f7 p h₁,q]))
  ((fd p q z₂).mp (by simp [f7 p h₂,q]))
lemma q0 (z:ℤ_[p]) : fj p (-z)=fj p z:=by
 by_cases hz : z=0
 · simp [hz]
 ·
  have hnz : -z≠0:=neg_ne_zero.mpr hz
  rw [f7 p hnz,f7 p hz]
  have hn : ‖-z‖ = ‖z‖:=norm_neg z
  rw [norm_eq_zpow_neg_valuation hnz,norm_eq_zpow_neg_valuation hz] at hn
  have:=zpow_right_injective₀ (a:=(p:ℝ)) (by exact_mod_cast hp.out.pos)
   (by exact_mod_cast hp.out.ne_one) hn
  congr 1; omega
lemma gJ (z₁ z₂:ℤ_[p]) :
  fj p (z₁ * z₂)=fj p z₁ + fj p z₂:=by
 by_cases h₁ : z₁ = 0
 · simp [h₁,fH]
 by_cases h₂ : z₂ = 0
 · simp [h₂,fH]
 rw [f7 p (mul_ne_zero h₁ h₂),f7 p h₁,f7 p h₂,← Nat.cast_add]
 congr 1
 have hn:=norm_mul z₁ z₂
 rw [norm_eq_zpow_neg_valuation (mul_ne_zero h₁ h₂),norm_eq_zpow_neg_valuation h₁,norm_eq_zpow_neg_valuation h₂,← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)] at hn
 have hA:=zpow_right_injective₀ (a:=(p:ℝ)) (by exact_mod_cast hp.out.pos)
  (by exact_mod_cast hp.out.ne_one) hn
 omega
lemma lx : fj p (p:ℤ_[p])=1:=by
 have hA : (p:ℤ_[p])≠0:=by exact_mod_cast hp.out.ne_zero
 rw [f7 p hA]
 have hn : ‖(p:ℤ_[p])‖ = (p:ℝ)^(-1 : ℤ):=by simp [PadicInt.norm_p]
 rw [norm_eq_zpow_neg_valuation hA] at hn
 have hB:=zpow_right_injective₀ (a:=(p:ℝ)) (by exact_mod_cast hp.out.pos)
  (by exact_mod_cast hp.out.ne_one) hn
 have : (p:ℤ_[p]).valuation=1:=by omega
 simp [this]
lemma lc : fj p 1=0:=by
 rw [f7 p one_ne_zero]
 have hn : ‖(1:ℤ_[p])‖ = (p:ℝ)^(0:ℤ):=by simp
 rw [norm_eq_zpow_neg_valuation one_ne_zero] at hn
 have hA:=zpow_right_injective₀ (a:=(p:ℝ)) (by exact_mod_cast hp.out.pos)
  (by exact_mod_cast hp.out.ne_one) hn
 have : (1:ℤ_[p]).valuation=0:=by omega
 simp [this]
structure f0 (U:Type u) [Gp U] [TS U] [TG U] where
 hU : IU p U
 d:ℕ
 u:Fin d→U
 hcard : ∀ k:ℕ,Nat.card (U⧸lowerPSeries p U k)=p^(d*k)
 hbij : ∀ k:ℕ,Bijective (fun a:Fin d→Fin (p^k) =>
  QuotientGroup.mk (s:=lowerPSeries p U k) (f1 u (fun j=>(a j).1)))
 hdense : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤
def f0.qZ {U:Type u} [Gp U] [TS U]
  [TG U] (hU : IU p U) : f0 p U :=
 let h:=lv hU
 let d:=h.choose
 let u:=h.choose_spec.choose
 let hs:=h.choose_spec.choose_spec
 ⟨hU,d,u,hs.1,hs.2.1,hs.2.2⟩
def f0.coeff {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (x:IA p U) :
  (Fin B.d→ℕ)→ℤ_[p] :=
 (jC p B.hU B.u B.hbij).symm x
lemma f0.qL {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (c:(Fin B.d→ℕ)→ℤ_[p]) :
  B.coeff (fq p B.hU B.u c)=c :=
 (jC p B.hU B.u B.hbij).symm_apply_apply c
lemma f0.qO {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x:IA p U) :
  fq p B.hU B.u (B.coeff x)=x :=
 (jC p B.hU B.u B.hbij).apply_symm_apply x
lemma f0.qP {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (z:ℤ_[p]) (α₀:Fin B.d→ℕ) [DecidableEq (Fin B.d→ℕ)] :
  B.coeff (z•fG p B.u α₀)=fun α => if α = α₀ then z else 0:=by
 rw [← lb p B.hU B.u α₀ z,B.qL]
def f0.val {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (x:IA p U) :
  ℕ∞ :=
 ⨅ α:Fin B.d→ℕ,(3*fj p (B.coeff x α)+((∑ j:Fin B.d,α j:ℕ):ℕ∞))
lemma f0.qW {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ)
  (x:IA p U) :
  (m:ℕ∞)≤B.val x ↔ ∀ α:Fin B.d→ℕ,(m:ℕ∞)≤3*fj p (B.coeff x α)+((∑ j,α j:ℕ):ℕ∞) :=
 le_iInf_iff
lemma f0.qT {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (x:IA p U) :
  B.val x = ⊤ ↔ x=0:=by
 simp only [f0.val,iInf_eq_top]
 constructor
 ·
  intro h
  apply (jC p B.hU B.u B.hbij).symm.injective
  rw [map_zero]; ext α
  have hα:=h α
  by_contra hne
  have hne' : B.coeff x α ≠ 0:=hne
  rw [f7 p hne'] at hα
  exact ENat.natCast_ne_top _ (by exact_mod_cast hα)
 ·
  rintro rfl; intro α
  change 3*fj p (((jC p B.hU B.u B.hbij).symm 0) α) + _ = ⊤
  simp [fH]
lemma f0.qX {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x y : IA p U) : min (B.val x) (B.val y)≤B.val (x+y):=by
 refine le_iInf fun α => ?_
 have hc : B.coeff (x+y) α = B.coeff x α + B.coeff y α:=by simp [f0.coeff]
 rw [hc]
 have hpv:=lE p (B.coeff x α) (B.coeff y α)
 rcases le_total (fj p (B.coeff x α)) (fj p (B.coeff y α)) with h | h
 ·
  rw [min_eq_left h] at hpv
  exact le_trans (inf_le_left.trans (iInf_le _ α)) (add_le_add (mul_le_mul' le_rfl hpv) le_rfl)
 ·
  rw [min_eq_right h] at hpv
  exact le_trans (inf_le_right.trans (iInf_le _ α)) (add_le_add (mul_le_mul' le_rfl hpv) le_rfl)
lemma f0.v7 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (x:IA p U) :
  B.val (-x)=B.val x:=by
 simp only [f0.val,f0.coeff,map_neg,Pi.neg_apply,q0]
lemma f0.v3 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (z:ℤ_[p]) (x:IA p U) :
  B.val (z•x)=3*fj p z+B.val x:=by
 by_cases hz : z=0
 · simp [hz,fH,(B.qT 0).mpr rfl]
 by_cases hx : x=0
 · simp [hx,(B.qT 0).mpr rfl]
 have hzv : 3*fj p z=((3*z.valuation:ℕ):ℕ∞):=by
  rw [f7 p hz]; push_cast; rfl
 apply le_antisymm
 ·
  obtain ⟨m,hm'⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hx)
  have hm : B.val x=m:=hm'.symm
  rw [hm,hzv,← Nat.cast_add]
  by_contra hlt; push Not at hlt
  have hge : ((3*z.valuation+m+1:ℕ):ℕ∞)≤B.val (z•x):=(by cases hb : B.val (z•x) with | top=>exact le_top | coe t=>rw [hb] at hlt; exact_mod_cast succ_le_of_lt (WithTop.coe_lt_coe.mp hlt))
  have hge' : ((m+1:ℕ):ℕ∞)≤B.val x:=by
   refine le_iInf fun α => ?_
   have hα:=le_trans hge (iInf_le _ α)
   have hc : B.coeff (z•x) α = z*B.coeff x α:=by simp [f0.coeff]
   rw [hc,gJ,mul_add,hzv,add_assoc] at hα
   by_cases hc0 : B.coeff x α = 0
   · simp [hc0,fH]
   ·
    rw [f7 p hc0] at hα ⊢
    norm_cast at hα ⊢; omega
  rw [hm,Nat.cast_le] at hge'; omega
 ·
  refine le_iInf fun α => ?_
  have hc : B.coeff (z•x) α = z*B.coeff x α:=by simp [f0.coeff]
  rw [hc,gJ,mul_add,add_assoc]
  exact add_le_add le_rfl (iInf_le _ α)
lemma f0.v4 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (α:Fin B.d→ℕ) :
  B.val (fG p B.u α)=((∑ j,α j:ℕ):ℕ∞):=by
 classical
 have hc : B.coeff (fG p B.u α)=fun β => if β = α then (1:ℤ_[p]) else 0:=by
  simpa only [one_smul] using B.qP 1 α
 unfold f0.val; rw [hc]
 apply le_antisymm
 ·
  refine le_trans (iInf_le _ α) ?_
  simp [lc]
 ·
  refine le_iInf fun β => ?_
  by_cases h : β = α <;> simp [h,lc,fH]
lemma f0.val_one {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) :
  B.val 1=0:=by
 rw [← ql p B.u,B.v4]; simp
lemma f0.v5 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (j:Fin B.d) :
  B.val (fl p B.u j)=1:=by
 classical
 have heq : fl p B.u j=fG p B.u (Pi.single j 1):=by
  unfold fG f1
  have hA : j∈List.finRange B.d:=List.mem_finRange j
  have hB : ∀ l : List (Fin B.d),l.Nodup→(l.map fun i=>fl p B.u i^(Pi.single j 1:Fin B.d→ℕ) i).prod =
     if j∈l then fl p B.u j else 1:=fun l=>by
   induction l with
   | nil=>simp
   | cons i l ih =>
    intro hnd; obtain ⟨hC,hndl⟩:=List.nodup_cons.mp hnd
    simp only [List.map_cons,List.prod_cons,ih hndl,List.mem_cons]
    by_cases hij : i=j
    · subst hij; simp [hC]
    · simp [Ne.symm hij]
  rw [hB (List.finRange B.d) (List.nodup_finRange B.d),if_pos hA]
 rw [heq,B.v4]; norm_cast; simp
lemma f0.ve {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) :
  B.val (p:IA p U)=3:=by
 have heq : (p:IA p U)=(p:ℤ_[p])•(1:IA p U):=by
  rw [fS,mul_one,← jZ]
 rw [heq,B.v3,lx,B.val_one]; norm_num
lemma f0.qK {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (r:ℕ)
  (x:IA p U) (h : ∀ k q,(p:ℤ_[p])^r ∣ (g7 p B.hU k x).coeff q) :
  ∀ α,(p:ℤ_[p])^r ∣ B.coeff x α:=by
 obtain ⟨y,hy,_⟩:=kZ p r x (jM p B.hU r x h)
 intro α
 rw [← hy]
 change (p:ℤ_[p])^r ∣ (((jC p B.hU B.u B.hbij).symm (((p:ℤ_[p])^r)•y)) α)
 rw [map_smul]; exact dvd_mul_right ((p:ℤ_[p])^r) _
lemma f0.qJ {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (r k:ℕ)
  (x:IA p U) (h : ∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU (k+r^2) x).coeff q)
  (α:Fin B.d→ℕ) (hα : ∀ j,α j < p^k) :
  (p:ℤ_[p])^r ∣ B.coeff x α:=by
 induction r generalizing x with
 | zero=>simp
 | succ r ih =>
  let K:=k+(r+1)^2
  let K':=k+r^2
  have hKdiff : r+1≤K - K':=by
   have : K=K'+(2*r+1):=by dsimp [K,K']; ring
   omega
  have hKlt : K'≤K:=by dsimp [K,K']; nlinarith
  have hA : (r+1)*p^K'≤p^K:=by
   have h1 : r+1≤p^(K - K'):=le_trans hKdiff (Nat.lt_pow_self hp.out.one_lt).le
   calc
    (r+1)*p^K'≤p^(K - K')*p^K':=Nat.mul_le_mul_right _ h1
    _ = p^(K - K'+K'):=(pow_add p _ _).symm
    _ = p^K:=by rw [Nat.sub_add_cancel hKlt]
  have h1 : fI p B.hU K x=0:=(gE p B.hU K x).mpr fun q =>
    dvd_trans (dvd_pow_self (p:ℤ_[p]) (Nat.succ_ne_zero r)) (h q)
  have hcx : x=fq p B.hU B.u (B.coeff x):=(B.qO x).symm
  rw [hcx,k0] at h1
  have hC:=(jG p B.hU B.u B.hbij K).injective (h1.trans (map_zero _).symm)
  classical
  let S:=fF B.d (p^K)
  have hE : ∀ β,∃ c₁:ℤ_[p],(if β ∈ S then B.coeff x β else 0)=(p:ℤ_[p])*c₁:=fun β => by
   by_cases hβ : β ∈ S
   ·
    rw [if_pos hβ]
    exact (fr p _).mp
     (congrFun hC (fun j=>⟨β j,g0.mp hβ j⟩))
   · rw [if_neg hβ]; exact ⟨0,by simp⟩
  choose c₁ hc₁ using hE
  let x₁:=fq p B.hU B.u c₁
  let c₂ : (Fin B.d→ℕ)→ℤ_[p]:=fun β => if β ∈ S then 0 else B.coeff x β
  have hB : x=(p:ℤ_[p])•x₁ + fq p B.hU B.u c₂:=by
   conv_lhs=>rw [hcx]
   rw [← lw,← l4]
   congr 1; ext β
   simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← hc₁ β,c₂]
   split_ifs <;> simp
  have hc₂_dvd : ∀ q,(p:ℤ_[p])^(r+1) ∣ (g7 p B.hU K' (fq p B.hU B.u c₂)).coeff q:=fun q=>by
   have ht:=gi p B.hU.1 _ (fi p B.hU B.u c₂)
    (f5 B.hU K') (r+1) 0 (fun m _ q₁ => by
     have hps : (g7 p B.hU K' (∑ β ∈ fc B.d m,c₂ β • fG p B.u β)).coeff q₁ = ∑ β ∈ fc B.d m,(g7 p B.hU K' (c₂ β • fG p B.u β)).coeff q₁:=by
      rw [map_sum]; exact gU _ _ q₁
     change (p:ℤ_[p])^(r+1) ∣ (g7 p B.hU K' (∑ β ∈ fc B.d m,c₂ β • fG p B.u β)).coeff q₁
     rw [hps]
     refine dvd_sum fun β hβ => ?_
     by_cases hβS : β ∈ S
     ·
      have hc0 : c₂ β = 0:=if_pos hβS
      rw [hc0,zero_smul,map_zero]; exact dvd_zero _
     ·
      have hge : ∃ j,p^K ≤ β j:=by
       rw [g0] at hβS; push Not at hβS; exact hβS
      obtain ⟨j,hj⟩:=hge
      change (p:ℤ_[p])^(r+1) ∣ ((c₂ β • fG p B.u β).1 (f5 B.hU K')).coeff q₁
      rw [gd]
      exact dvd_mul_of_dvd_right
       (j1 p B.hU B.u K' (r+1) β ⟨j,le_trans hA hj⟩ q₁) _) q
   change (p:ℤ_[p])^(r+1) ∣ ((g3 p B.hU.1 _ _ - ∑ m∈range 0,_).1 (f5 B.hU K')).coeff q at ht
   rw [Finset.sum_range_zero,sub_zero] at ht; exact ht
  have hx_K' : ∀ q,(p:ℤ_[p])^(r+1) ∣ (g7 p B.hU K' x).coeff q:=fun q=>by
   have hle : lowerPSeries p U K≤lowerPSeries p U K':=fQ p U hKlt
   have : Fn (U⧸(f5 B.hU K).1):=f2 B.hU.1 (f5 B.hU K)
   let _ : FT (U⧸(f5 B.hU K).1):=ofFinite _
   let _ : DecidableEq (U⧸(f5 B.hU K').1):=Classical.decEq _
   have hxc:=congrArg (fun f : MA ℤ_[p] (U⧸lowerPSeries p U K')=>f.coeff q)
    (x.2 (f5 B.hU K) (f5 B.hU K') hle)
   have hD:=fx p (f5 B.hU K) (f5 B.hU K') hle
    (x.1 (f5 B.hU K)) q
   change (p:ℤ_[p])^(r+1) ∣ (x.1 (f5 B.hU K')).coeff q
   exact hxc ▸ hD ▸ dvd_sum fun q₁ _ => h q₁
  have hx₁_K' : ∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU K' x₁).coeff q:=fun q=>by
   have hd : (p:ℤ_[p])^(r+1) ∣ (g7 p B.hU K' ((p:ℤ_[p])•x₁)).coeff q:=by
    have : (p:ℤ_[p])•x₁ = x - fq p B.hU B.u c₂:=eq_sub_of_add_eq hB.symm
    rw [this,map_sub]; exact dvd_sub (hx_K' q) (hc₂_dvd q)
   rw [pow_succ'] at hd
   change (p:ℤ_[p])*(p:ℤ_[p])^r ∣ (((p:ℤ_[p])•x₁).1 (f5 B.hU K')).coeff q at hd
   rw [gd] at hd
   exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero : (p:ℤ_[p])≠0)).mp hd
  have hαS : α ∈ S:=g0.mpr fun j =>
   lt_of_lt_of_le (hα j) (Nat.pow_le_pow_right hp.out.pos (by dsimp [K]; nlinarith))
  have hcα : B.coeff x α = (p:ℤ_[p])*c₁ α:=by simpa [hαS] using hc₁ α
  have hc₁eq : c₁ = B.coeff x₁:=(B.qL c₁).symm
  rw [hcα,hc₁eq,pow_succ']
  exact mul_dvd_mul_left (p:ℤ_[p]) (ih x₁ hx₁_K')
lemma f0.qI {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ)
  (x:IA p U)
  (h : ∀ k r:ℕ,∃ y : IA p U,(m:ℕ∞)≤B.val y ∧ ∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU k (x - y)).coeff q) :
  (m:ℕ∞)≤B.val x:=by
 rw [B.qW]
 intro α
 by_cases hB : m ≤ ∑ j,α j
 · exact le_trans (by exact_mod_cast hB) le_add_self
 ·
  push Not at hB
  let q:=(m - ∑ j,α j+2) / 3
  have hq3 : m≤3*q + ∑ j,α j:=by omega
  suffices hdvd : (p:ℤ_[p])^q ∣ B.coeff x α by
   have hv : (q:ℕ∞)≤fj p (B.coeff x α):=(fd p q _).mpr hdvd
   calc
    (m:ℕ∞)≤((3*q + ∑ j,α j:ℕ):ℕ∞):=by exact_mod_cast hq3
    _ = 3*(q:ℕ∞)+((∑ j,α j:ℕ):ℕ∞):=by push_cast; rfl
    _ ≤ 3*fj p (B.coeff x α)+((∑ j,α j:ℕ):ℕ∞) :=
     add_le_add (mul_le_mul' le_rfl hv) le_rfl
  let k:=univ.sup α + 1
  have hαk : ∀ j,α j < p^k:=fun j =>
   lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f:=α) (mem_univ j)))
    (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨y,hy,hxy⟩:=h (k+q^2) q
  have hA : (p:ℤ_[p])^q ∣ B.coeff x α - B.coeff y α:=by
   have : B.coeff (x - y) α = B.coeff x α - B.coeff y α:=by simp [f0.coeff]
   rw [← this]; exact B.qJ q k (x - y) hxy α hαk
  have hyα : (p:ℤ_[p])^q ∣ B.coeff y α:=by
   rw [← fd]
   have h1:=(B.qW m y).mp hy α
   by_cases hy0 : B.coeff y α = 0
   · simp [hy0,fH]
   ·
    rw [f7 p hy0] at h1 ⊢
    norm_cast at h1 ⊢; omega
  simpa using dvd_add hA hyα
def fB {U:Type u} [Gp U] [TS U] {d:ℕ}
  (u:Fin d→U) (w:List (Fin d)) : IA p U :=
 (w.map (fl p u)).prod
def lW {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (m:ℕ) : AddSubgroup (IA p U) :=
 AddSubgroup.closure {x | ∃ (z:ℤ_[p]) (q:ℕ) (w:List (Fin B.d)),m≤3*q+w.length∧x=(z*(p:ℤ_[p])^q)•fB p B.u w}
def fh {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (m:ℕ) : AddSubgroup (IA p U) where
 carrier:={x | ∀ k r:ℕ,∃ y∈lW B m,∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU k (x - y)).coeff q}
 zero_mem' _ _:=⟨0,(lW B m).zero_mem,fun _ => by simp⟩
 add_mem' {x₁ x₂} h₁ h₂ k r:=by
  obtain ⟨y₁,hy₁,hd₁⟩:=h₁ k r
  obtain ⟨y₂,hy₂,hd₂⟩:=h₂ k r
  refine ⟨y₁ + y₂,add_mem hy₁ hy₂,fun q => ?_⟩
  rw [show x₁ + x₂ - (y₁ + y₂)=(x₁ - y₁)+(x₂ - y₂) by abel,map_add]
  exact dvd_add (hd₁ q) (hd₂ q)
 neg_mem' {x} hx k r:=by
  obtain ⟨y,hy,hd⟩:=hx k r
  refine ⟨-y,neg_mem hy,fun q => ?_⟩
  rw [show -x - -y = -(x - y) by abel,map_neg]
  exact (hd q).neg_right
lemma fL {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) {m:ℕ} {x:IA p U}
  (hx : x∈lW B m) : x∈fh B m :=
 fun _ _ => ⟨x,hx,fun _ => by simp⟩
lemma gr {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) {m₁ m₂:ℕ} (h:m₁ ≤ m₂) :
  fh B m₂ ≤ fh B m₁:=fun _ hx k r=>by
 obtain ⟨y,hy,hd⟩:=hx k r
 refine ⟨y,AddSubgroup.closure_mono ?_ hy,hd⟩
 rintro _ ⟨z,q,w,hmw,rfl⟩; exact ⟨z,q,w,le_trans h hmw,rfl⟩
lemma ly {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (m:ℕ) (x:IA p U)
  (h : ∀ k r:ℕ,∃ y∈fh B m,∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU k (x - y)).coeff q) :
  x∈fh B m:=fun k r=>by
 obtain ⟨y,hy,hxy⟩:=h k r
 obtain ⟨z,hz,hyz⟩:=hy k r
 refine ⟨z,hz,fun q => ?_⟩
 rw [show x - z=(x - y)+(y - z) by abel,map_add]
 exact dvd_add (hxy q) (hyz q)
lemma fz {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) {m₁ m₂:ℕ} {x₁ x₂ : IA p U}
  (h₁ : x₁ ∈ fh B m₁) (h₂ : x₂ ∈ fh B m₂) :
  x₁ * x₂ ∈ fh B (m₁ + m₂):=by
 intro k r
 obtain ⟨y₁,hy₁,hd₁⟩:=h₁ k r
 obtain ⟨y₂,hy₂,hd₂⟩:=h₂ k r
 refine ⟨y₁ * y₂,?_,fun q => ?_⟩
 ·
  refine AddSubgroup.closure_induction
   (fun _ ⟨z₁,q₁,w₁,hm₁,he₁⟩ => ?_)
   (by simp) (fun a b _ _ ha hb=>by rw [add_mul]; exact add_mem ha hb)
   (fun a _ ha=>by rw [neg_mul]; exact neg_mem ha) hy₁
  subst he₁
  refine AddSubgroup.closure_induction
   (fun _ ⟨z₂,q₂,w₂,hm₂,he₂⟩ => ?_)
   (by simp) (fun a b _ _ ha hb=>by rw [mul_add]; exact add_mem ha hb)
   (fun a _ ha=>by rw [mul_neg]; exact neg_mem ha) hy₂
  subst he₂
  refine AddSubgroup.subset_closure ⟨z₁ * z₂,q₁ + q₂,w₁ ++ w₂,by rw [List.length_append]; omega,?_⟩
  have hsm : ((z₁ * (p:ℤ_[p])^q₁)•fB p B.u w₁)*((z₂ * (p:ℤ_[p])^q₂)•fB p B.u w₂)=((z₁ * z₂)*(p:ℤ_[p])^(q₁ + q₂))•(fB p B.u (w₁ ++ w₂)):=by
   simp only [fS]
   rw [← mul_assoc,mul_assoc (fa p U _) (fB p B.u w₁),← gk p _ (fB p B.u w₁),← mul_assoc,← map_mul,
    show (z₁ * (p:ℤ_[p])^q₁)*(z₂ * (p:ℤ_[p])^q₂)=(z₁ * z₂)*(p:ℤ_[p])^(q₁ + q₂) by rw [pow_add]; ring,
    mul_assoc]
   congr 1; simp [fB]
  exact hsm
 ·
  have hB : ∀ (A C : MA ℤ_[p] (U⧸lowerPSeries p U k)),((∀ q',(p:ℤ_[p])^r ∣ A.coeff q') ∨ (∀ q',(p:ℤ_[p])^r ∣ C.coeff q')) → ∀ q',(p:ℤ_[p])^r ∣ (A*C).coeff q':=by
   classical
   intro A C hor q'
   rw [MonoidAlgebra.coeff_mul]
   refine dvd_sum fun g₁ _ => dvd_sum fun g₂ _ => ?_
   dsimp only
   split_ifs
   ·
    exact hor.elim (fun hA=>dvd_mul_of_dvd_left (hA g₁) _)
     (fun hC=>dvd_mul_of_dvd_right (hC g₂) _)
   · exact dvd_zero _
  rw [show x₁ * x₂ - y₁ * y₂ = (x₁ - y₁)*x₂ + y₁ * (x₂ - y₂) by
   noncomm_ring,
   map_add,map_mul,map_mul]
  exact dvd_add (hB _ _ (Or.inl hd₁) q) (hB _ _ (Or.inr hd₂) q)
lemma li {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (z:ℤ_[p]) {m:ℕ} {x:IA p U}
  (hx : x∈fh B m) : z•x∈fh B m:=by
 have hz : fa p U z∈fh B 0:=fL B (AddSubgroup.subset_closure
   ⟨z,0,[],by simp,by simp [fB,fS]⟩)
 simpa [fS] using fz B hz hx
lemma qD {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) :
  (p:IA p U)∈fh B 3 :=
 fL B (AddSubgroup.subset_closure
  ⟨1,1,[],by simp,by rw [one_mul,pow_one,fB,List.map_nil,List.prod_nil,fS,mul_one,jZ]⟩)
lemma lj {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) {n:ℕ} (h:p ∣ n) :
  (n:IA p U)∈fh B 3:=by
 obtain ⟨t,rfl⟩:=h
 rw [Nat.cast_mul]
 have ht : (t:IA p U)∈fh B 0:=fL B (AddSubgroup.subset_closure
   ⟨t,0,[],by simp,by rw [pow_zero,mul_one,fB,List.map_nil,List.prod_nil,fS,mul_one,jZ]⟩)
 simpa using fz B (qD B) ht
lemma gQ {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (j:Fin B.d) :
  fl p B.u j∈fh B 1 :=
 fL B (AddSubgroup.subset_closure ⟨1,0,[j],by simp,by simp [fB]⟩)
lemma qp {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (α:Fin B.d→ℕ) :
  fG p B.u α ∈ fh B (∑ j,α j):=by
 have hsum_eq : ∑ j:Fin B.d,α j=((List.finRange B.d).map α).sum:=Fin.sum_univ_def α
 unfold fG f1; rw [hsum_eq]
 have hA : ∀ l : List (Fin B.d),(l.map fun j=>fl p B.u j^α j).prod∈fh B (l.map α).sum:=fun l=>by
  induction l with
  | nil =>
   exact fL B (AddSubgroup.subset_closure ⟨1,0,[],by simp,by simp [fB]⟩)
  | cons i l ih =>
   simp only [List.map_cons,List.prod_cons,List.sum_cons]
   have hB : ∀ n:ℕ,fl p B.u i^n∈fh B n:=fun n=>by
    induction n with
    | zero =>
     exact fL B
      (AddSubgroup.subset_closure ⟨1,0,[],by simp,by simp [fB]⟩)
    | succ n ihn=>rw [pow_succ]; exact fz B ihn (gQ B i)
   exact fz B (hB (α i)) ih
 exact hA (List.finRange B.d)
lemma lM {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (m:ℕ) {x:IA p U}
  (hx : (m:ℕ∞)≤B.val x) : x∈fh B m:=by
 have hA : ∀ α:Fin B.d→ℕ,B.coeff x α • fG p B.u α ∈ fh B m:=fun α => by
  have hα:=(B.qW m x).mp hx α
  by_cases hc : B.coeff x α = 0
  · simp [hc]
  ·
   rw [f7 p hc] at hα
   have hmn : m≤3*(B.coeff x α).valuation + ∑ j,α j:=by exact_mod_cast hα
   rw [PadicInt.unitCoeff_spec hc]
   have hq : ((p:ℤ_[p])^(B.coeff x α).valuation)•(1:IA p U)∈fh B (3*(B.coeff x α).valuation):=fL B (AddSubgroup.subset_closure
     ⟨1,(B.coeff x α).valuation,[],by simp,by simp [fB]⟩)
   have hB:=li B (PadicInt.unitCoeff hc:ℤ_[p])
    (fz B hq (qp B α))
   have heq : (PadicInt.unitCoeff hc:ℤ_[p]) •
     ((((p:ℤ_[p])^(B.coeff x α).valuation)•(1:IA p U))*fG p B.u α) =
     ((PadicInt.unitCoeff hc:ℤ_[p])*(p:ℤ_[p])^(B.coeff x α).valuation) •
      fG p B.u α:=by
    simp [fS,mul_assoc,map_mul]
   rw [heq] at hB
   exact gr B hmn hB
 apply ly
 intro k r
 have hcx : x=fq p B.hU B.u (B.coeff x):=(B.qO x).symm
 obtain ⟨M,hM⟩:=fi p B.hU B.u (B.coeff x) (f5 B.hU k) r
 refine ⟨∑ t∈range M,∑ α ∈ fc B.d t,B.coeff x α • fG p B.u α,sum_mem fun t _ => sum_mem fun α _ => hA α,fun q => ?_⟩
 have ht:=gi p B.hU.1 _
  (fi p B.hU B.u (B.coeff x)) (f5 B.hU k) r M hM q
 have hC:=congrArg (fun w : IA p U =>
  ((w - ∑ t∈range M,∑ α ∈ fc B.d t,B.coeff x α • fG p B.u α).1
   (f5 B.hU k)).coeff q) hcx
 exact hC.symm ▸ ht
lemma jF {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (m:ℕ) :
  ∃ H : SG U,H.Normal∧IsClosed (H:Set U) ∧ ∀ g : U,g∈H↔f6 p g - 1∈fh B m:=by
 have h1 : (1:IA p U)∈fh B 0:=fL B (AddSubgroup.subset_closure ⟨1,0,[],by simp,by simp [fB]⟩)
 have hB : ∀ (g:U) {x:IA p U},x∈fh B m→f6 p g*x∈fh B m:=by
  intro g x hx k r
  obtain ⟨a,ha⟩:=(B.hbij k).2 (QuotientGroup.mk g)
  have hua : f1 (f6 p ∘ B.u) (fun j=>(a j).1)∈fh B 0:=by
   unfold f1
   have : ∀ l : List (Fin B.d),(l.map fun j=>(f6 p (B.u j))^(a j).1).prod∈fh B 0:=fun l=>by
    induction l with
    | nil=>exact h1
    | cons i l ih =>
     simp only [List.map_cons,List.prod_cons]
     have hgi : f6 p (B.u i)∈fh B 0:=by
      rw [show f6 p (B.u i)=fl p B.u i+1 by simp [fl]]
      exact add_mem (gr B (Nat.zero_le 1) (gQ B i)) h1
     have hF : ∀ n,f6 p (B.u i)^n∈fh B 0:=fun n=>by
      induction n with
      | zero=>exact h1
      | succ n ihn=>rw [pow_succ]; simpa using fz B ihn hgi
     simpa using fz B (hF _) ih
   exact this (List.finRange B.d)
  have hC : f1 (f6 p ∘ B.u) (fun j=>(a j).1)*x∈fh B m:=by
   simpa using fz B hua hx
  obtain ⟨y,hy,hdy⟩:=hC k r
  refine ⟨y,hy,fun q => ?_⟩
  have hE : g7 p B.hU k (f6 p g)=g7 p B.hU k (f1 (f6 p ∘ B.u) (fun j=>(a j).1)):=by
   have hog : f6 p (f1 B.u (fun j=>(a j).1))=f1 (f6 p ∘ B.u) (fun j=>(a j).1):=fN (ky p) B.u _
   rw [← hog]
   change single (QuotientGroup.mk (s:=lowerPSeries p U k) g) 1=single (QuotientGroup.mk (s:=lowerPSeries p U k) (f1 B.u _)) 1
   exact congrArg (fun t=>single t (1:ℤ_[p])) ha.symm
  have : g7 p B.hU k (f6 p g*x - y)=g7 p B.hU k (f1 (f6 p ∘ B.u) (fun j=>(a j).1)*x - y):=by
   rw [map_sub,map_sub,map_mul,map_mul,hE]
  rw [this]; exact hdy q
 have hA : ∀ (g:U) {x:IA p U},x∈fh B m→x*f6 p g∈fh B m:=by
  intro g x hx k r
  obtain ⟨a,ha⟩:=(B.hbij k).2 (QuotientGroup.mk g)
  have hua : f1 (f6 p ∘ B.u) (fun j=>(a j).1)∈fh B 0:=by
   unfold f1
   have : ∀ l : List (Fin B.d),(l.map fun j=>(f6 p (B.u j))^(a j).1).prod∈fh B 0:=fun l=>by
    induction l with
    | nil=>exact h1
    | cons i l ih =>
     simp only [List.map_cons,List.prod_cons]
     have hgi : f6 p (B.u i)∈fh B 0:=by
      rw [show f6 p (B.u i)=fl p B.u i+1 by simp [fl]]
      exact add_mem (gr B (Nat.zero_le 1) (gQ B i)) h1
     have hF : ∀ n,f6 p (B.u i)^n∈fh B 0:=fun n=>by
      induction n with
      | zero=>exact h1
      | succ n ihn=>rw [pow_succ]; simpa using fz B ihn hgi
     simpa using fz B (hF _) ih
   exact this (List.finRange B.d)
  have hC : x*f1 (f6 p ∘ B.u) (fun j=>(a j).1)∈fh B m:=by
   simpa using fz B hx hua
  obtain ⟨y,hy,hdy⟩:=hC k r
  refine ⟨y,hy,fun q => ?_⟩
  have hE : g7 p B.hU k (f6 p g)=g7 p B.hU k (f1 (f6 p ∘ B.u) (fun j=>(a j).1)):=by
   have hog : f6 p (f1 B.u (fun j=>(a j).1))=f1 (f6 p ∘ B.u) (fun j=>(a j).1):=fN (ky p) B.u _
   rw [← hog]
   change single (QuotientGroup.mk (s:=lowerPSeries p U k) g) 1=single (QuotientGroup.mk (s:=lowerPSeries p U k) (f1 B.u _)) 1
   exact congrArg (fun t=>single t (1:ℤ_[p])) ha.symm
  have : g7 p B.hU k (x*f6 p g - y)=g7 p B.hU k (x*f1 (f6 p ∘ B.u) (fun j=>(a j).1) - y):=by
   rw [map_sub,map_sub,map_mul,map_mul,hE]
  rw [this]; exact hdy q
 let H : SG U :=
  {
   carrier:={g:U | f6 p g - 1∈fh B m}
   one_mem':=by simp [kd]
   mul_mem':=fun {g₁ g₂} h₁' h₂'=>by
    show f6 p (g₁ * g₂) - 1∈fh B m
    rw [gT,show f6 p g₁ * f6 p g₂ - 1=f6 p g₁ * (f6 p g₂ - 1)+(f6 p g₁ - 1) by noncomm_ring]
    exact add_mem (hB g₁ h₂') h₁'
   inv_mem':=fun {g} hg=>by
    show f6 p g⁻¹ - 1∈fh B m
    have : f6 p g⁻¹ - 1 = -(f6 p g⁻¹ * (f6 p g - 1)):=by
     rw [mul_sub,lG,mul_one,neg_sub]
    rw [this]; exact neg_mem (hB g⁻¹ hg) }
 have hD : H.Normal:=⟨fun x hx g=>by
  show f6 p (g*x*g⁻¹) - 1∈fh B m
  have : f6 p (g*x*g⁻¹) - 1=f6 p g*(f6 p x - 1)*f6 p g⁻¹:=by
   rw [gT,gT,mul_sub,mul_one,sub_mul,l3]
  rw [this]; exact hA g⁻¹ (hB g hx)⟩
 have hcl : IsClosed (H:Set U):=by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro g hg
  have : ∃ k r:ℕ,∀ y∈lW B m,¬ (∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU k (f6 p g - 1 - y)).coeff q):=by
   by_contra hall; push Not at hall; exact hg hall
  obtain ⟨k,r,hkr⟩:=this
  refine ⟨(fun x=>x*g⁻¹) ⁻¹' (lowerPSeries p U k : Set U),?_,(B.hU.2.2.2 k).1.preimage (continuous_id.mul continuous_const),
   by show g*g⁻¹ ∈ lowerPSeries p U k; simp⟩
  intro x hx hxH
  obtain ⟨y,hy,hdy⟩:=hxH k r
  apply hkr y hy
  have hgx : g7 p B.hU k (f6 p x)=g7 p B.hU k (f6 p g):=by
   change single (QuotientGroup.mk x) 1=single (QuotientGroup.mk g) 1
   have hq : QuotientGroup.mk (s:=lowerPSeries p U k) x=QuotientGroup.mk g:=by
    symm; apply QuotientGroup.eq.mpr
    have : g⁻¹ * x=g⁻¹ * (x*g⁻¹)*(g⁻¹)⁻¹:=by group
    rw [this]; exact (lowerPSeries_normal p U k).conj_mem _ hx g⁻¹
   exact congrArg (fun t=>single t (1:ℤ_[p])) hq
  have : g7 p B.hU k (f6 p g - 1 - y)=g7 p B.hU k (f6 p x - 1 - y):=by
   simp [map_sub,hgx]
  rw [this]; exact hdy
 exact ⟨H,hD,hcl,fun _ => Iff.rfl⟩
lemma jc {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) : (1:IA p U)∈fh B 0 :=
 fL B (AddSubgroup.subset_closure ⟨1,0,[],by simp,by simp [fB]⟩)
lemma ga {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (g:U) :
  f6 p g - 1∈fh B 1:=by
 obtain ⟨H,_,hcl,hA⟩:=jF B 1
 rw [← hA]
 have hB : Subgroup.closure (Set.range B.u)≤H:=(closure_le _).mpr (by rintro _ ⟨j,rfl⟩; exact (hA _).mpr (gQ B j))
 have:=Subgroup.topologicalClosure_minimal _ hB hcl
 rw [B.hdense] at this; exact this trivial
lemma lH {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (g:U) :
  f6 p g∈fh B 0:=by
 rw [show f6 p g=(f6 p g - 1)+1 by abel]
 exact add_mem (gr B (Nat.zero_le 1) (ga B g)) (jc B)
lemma jh {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) {m:ℕ} (_hm : 1≤m) {g:U}
  (hg : f6 p g - 1∈fh B m) :
  f6 p (g^p) - 1∈fh B (min (p*m) (3+m)):=by
 set y:=f6 p g - 1
 have hC : ∀ t:ℕ,y^t∈fh B (t*m):=fun t=>by
  induction t with
  | zero=>simpa using jc B
  | succ t ih=>rw [pow_succ,Nat.succ_mul]; exact fz B ih hg
 have hB : f6 p (g^p) - 1=y^p + ∑ t∈Finset.Ico 1 p,(p.choose t : IA p U)*y^t:=by
  rw [ke,show f6 p g=y+1 by
   simp [y],(Commute.one_right y).add_pow,
   sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one]
  have h0 : (0:ℕ)∈range p:=mem_range.mpr hp.out.pos
  rw [← Finset.add_sum_erase _ _ h0]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  have her : (range p).erase 0=Finset.Ico 1 p:=by
   ext t; simp only [Finset.mem_erase,mem_range,Finset.mem_Ico]; omega
  rw [her]
  have hA : ∀ t,y^t*(p.choose t : IA p U)=(p.choose t : IA p U)*y^t :=
   fun t=>(Nat.cast_comm _ _).symm
  simp_rw [hA]; abel
 rw [hB]
 refine add_mem (gr B (min_le_left _ _) (hC p)) (sum_mem fun t ht => ?_)
 obtain ⟨ht1,htp⟩:=Finset.mem_Ico.mp ht
 have hdvd : p ∣ p.choose t:=hp.out.dvd_choose_self (by omega) htp
 exact gr B (le_trans (min_le_right _ _) (by nlinarith))
  (fz B (lj B hdvd) (hC t))
lemma jl {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) {w:U}
  (hw : w∈lowerPSeries p U 1) : f6 p w - 1∈fh B 2:=by
 have heq : lowerPSeries p U 1=CP p U:=by
  ext x
  have hc : CP p U=(g1 p (⊤ : SG U)).topologicalClosure:=by
   simp [closedPowSubgroup,g1]
  rw [gV B.hU.1,hc,fC B.hU.1]
  refine forall_congr' fun N => ?_
  have : Fn (U⧸N.1):=f2 B.hU.1 N
  rw [jD,Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N.1),(f9 (gh B.hU.1 N)
    (gu B.hU.2.2.1 N) 0).2]
  rfl
 rw [heq] at hw
 obtain ⟨H,_,hcl,hA⟩:=jF B 2
 rw [← hA]
 refine Subgroup.topologicalClosure_minimal _ ((closure_le _).mpr ?_) hcl hw
 rintro _ ⟨g,rfl⟩
 refine (hA _).mpr ?_
 have h2 : 2≤min (p*1) (3+1):=by have:=hp.out.two_le; omega
 exact gr B h2 (jh B le_rfl (ga B g))
lemma jQ {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) {w:U}
  (hw : w∈lowerPSeries p U (gc p)) : f6 p w - 1∈fh B (2+gc p):=by
 rw [← gW B.hU.1 B.hU.2.2.1] at hw
 obtain ⟨H,_,hcl,hA⟩:=jF B (2+gc p)
 rw [← hA]
 refine Subgroup.topologicalClosure_minimal _ ((closure_le _).mpr ?_) hcl hw
 rintro _ ⟨g,rfl⟩
 refine (hA _).mpr ?_
 by_cases hp2 : p=2
 ·
  subst hp2
  have hg2 : f6 2 (g^2) - 1∈fh B 2:=gr B (by omega) (jh B le_rfl (ga B g))
  have hg4 : f6 2 (g^4) - 1∈fh B 4:=by
   rw [show (4:ℕ)=2*2 by rfl,pow_mul]
   exact gr B (by omega) (jh B (by omega) hg2)
  exact hg4
 ·
  have hp3 : 3≤p:=by have:=hp.out.two_le; omega
  have hgp:=jh B le_rfl (ga B g)
  simp only [if_neg hp2,gc]
  exact gr B (by omega) hgp
lemma l0 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (i j:Fin B.d) :
  fl p B.u i*fl p B.u j - fl p B.u j*fl p B.u i∈fh B (2+gc p):=by
 let w : U:=(B.u i)⁻¹ * (B.u j)⁻¹ * B.u i*B.u j
 have hw : w∈lowerPSeries p U (gc p):=by
  rw [← gW B.hU.1 B.hU.2.2.1]
  have : w=(B.u i)⁻¹ * (B.u j)⁻¹ * ((B.u i)⁻¹)⁻¹ * ((B.u j)⁻¹)⁻¹:=by dsimp [w]; group
  rw [this]; exact B.hU.2.2.1 _ _
 have hid : fl p B.u i*fl p B.u j - fl p B.u j*fl p B.u i=f6 p (B.u j)*f6 p (B.u i)*(f6 p w - 1):=by
  have hgw : f6 p (B.u j)*f6 p (B.u i)*f6 p w=f6 p (B.u i)*f6 p (B.u j):=by
   rw [← gT,← gT,← gT]; exact congrArg (f6 p) (by change B.u j*B.u i*((B.u i)⁻¹ * (B.u j)⁻¹ * B.u i*B.u j)=B.u i*B.u j; group)
  calc
   fl p B.u i*fl p B.u j - fl p B.u j*fl p B.u i
    = f6 p (B.u i)*f6 p (B.u j) - f6 p (B.u j)*f6 p (B.u i):=by
     simp only [fl]; noncomm_ring
   _ = f6 p (B.u j)*f6 p (B.u i)*(f6 p w - 1):=by
     rw [mul_sub,hgw,mul_one]
 rw [hid]
 simpa using fz B (fz B (lH B _) (lH B _))
  (jQ B hw)
def gA {d:ℕ} (w:List (Fin d)) (j:Fin d):ℕ:=w.count j
lemma l5 {d:ℕ} (w:List (Fin d)) : ∑ j:Fin d,gA w j=w.length:=by
 induction w with
 | nil=>simp [gA]
 | cons i w ih =>
  have : ∀ j:Fin d,gA (i :: w) j=gA w j+if i=j then 1 else 0:=fun j=>by
   change List.count j (i :: w)=List.count j w+if i=j then 1 else 0
   rw [List.count_cons]; by_cases h : i=j <;> simp [h]
  simp [this,sum_add_distrib,ih]
lemma q4 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (i:Fin B.d) (α:Fin B.d→ℕ) :
  fl p B.u i*fG p B.u α -
   fG p B.u (fun j => α j+if j=i then 1 else 0) ∈
   fh B (∑ j,α j+1+gc p):=by
 have hB : ∀ (j:Fin B.d) (n:ℕ),fl p B.u i*fl p B.u j^n - fl p B.u j^n*fl p B.u i∈fh B (n+1+gc p):=fun j n=>by
  induction n with
  | zero=>simp
  | succ n ih =>
   have hid : fl p B.u i*fl p B.u j^(n+1) -
      fl p B.u j^(n+1)*fl p B.u i =
     (fl p B.u i*fl p B.u j^n - fl p B.u j^n*fl p B.u i)*fl p B.u j +
     fl p B.u j^n*(fl p B.u i*fl p B.u j - fl p B.u j*fl p B.u i):=by
    rw [pow_succ]; noncomm_ring
   rw [hid]
   have hE : ∀ t,fl p B.u j^t∈fh B t:=fun t=>by
    induction t with
    | zero=>exact jc B
    | succ t iht=>rw [pow_succ]; exact fz B iht (gQ B j)
   refine add_mem ?_ ?_
   ·
    simpa [show n+1+gc p+1=n+1+1+gc p by omega] using
     fz B ih (gQ B j)
   ·
    simpa [show n+(2+gc p)=n+1+1+gc p by omega] using
     fz B (hE n) (l0 B i j)
 have hD : ∀ l : List (Fin B.d),l.Nodup→i∈l→fl p B.u i*(l.map fun j=>fl p B.u j^α j).prod -
    (l.map fun j=>fl p B.u j^(α j+if j=i then 1 else 0)).prod ∈
    fh B ((l.map α).sum+1+gc p):=fun l=>by
  induction l with
  | nil=>intro _ h; cases h
  | cons j l ih =>
   intro hnd hil
   obtain ⟨hjnl,hndl⟩:=List.nodup_cons.mp hnd
   simp only [List.map_cons,List.prod_cons,List.sum_cons]
   rcases List.mem_cons.mp hil with hij | himl
   ·
    subst hij; simp only [if_true,pow_succ']
    have hC : (l.map fun k=>fl p B.u k^(α k+if k=i then 1 else 0))=(l.map fun k=>fl p B.u k^α k):=List.map_congr_left fun k hk=>by simp [show k≠i from fun h=>hjnl (h ▸ hk)]
    rw [hC,mul_assoc,sub_self]; exact zero_mem _
   ·
    rw [if_neg (show j≠i from fun h=>hjnl (h.symm ▸ himl))]
    have hA : (l.map fun k=>fl p B.u k^α k).prod∈fh B (l.map α).sum:=by
     clear ih hnd hil hjnl hndl himl
     induction l with
     | nil=>exact jc B
     | cons k l ihl =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      have hp' : ∀ t,fl p B.u k^t∈fh B t:=fun t=>by
       induction t with
       | zero=>exact jc B
       | succ t iht=>rw [pow_succ]; exact fz B iht (gQ B k)
      exact fz B (hp' (α k)) ihl
    have hjp : ∀ t,fl p B.u j^t∈fh B t:=fun t=>by
     induction t with
     | zero=>exact jc B
     | succ t iht=>rw [pow_succ]; exact fz B iht (gQ B j)
    have hid : fl p B.u i*(fl p B.u j^α j*(l.map fun k=>fl p B.u k^α k).prod) -
      fl p B.u j^α j*(l.map fun k=>fl p B.u k^(α k+if k=i then 1 else 0)).prod =
      (fl p B.u i*fl p B.u j^α j - fl p B.u j^α j*fl p B.u i)*(l.map fun k=>fl p B.u k^α k).prod +
      fl p B.u j^α j*(fl p B.u i*(l.map fun k=>fl p B.u k^α k).prod -
        (l.map fun k=>fl p B.u k^(α k+if k=i then 1 else 0)).prod):=by
     noncomm_ring
    change fl p B.u i*(fl p B.u j^α j*(l.map fun k=>fl p B.u k^α k).prod) -
      fl p B.u j^α j*(l.map fun k=>fl p B.u k^(α k+if k=i then 1 else 0)).prod ∈ _
    rw [hid]
    refine add_mem ?_ ?_
    ·
     simpa [show α j+1+gc p+(l.map α).sum = α j+(l.map α).sum+1+gc p by omega] using
      fz B (hB j (α j)) hA
    ·
     simpa [show α j+((l.map α).sum+1+gc p) = α j+(l.map α).sum+1+gc p by omega] using
      fz B (hjp (α j)) (ih hndl himl)
 have hsum_eq : ∑ j:Fin B.d,α j=((List.finRange B.d).map α).sum:=Fin.sum_univ_def α
 unfold fG f1; rw [hsum_eq]
 exact hD (List.finRange B.d) (List.nodup_finRange B.d) (List.mem_finRange i)
lemma lz {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (w:List (Fin B.d)) :
  fB p B.u w - fG p B.u (gA w)∈fh B (w.length+gc p):=by
 induction w with
 | nil =>
  have : gA ([] : List (Fin B.d))=fun _ => 0:=rfl
  simp [fB,this,ql]
 | cons i w ih =>
  have hA : gA (i :: w)=fun j=>gA w j+if j=i then 1 else 0:=by
   ext j; change List.count j (i :: w)=List.count j w+if j=i then 1 else 0
   rw [List.count_cons]; by_cases h : i=j; · subst h; simp
   · have h' : j≠i:=Ne.symm h; simp [h,h']
  simp only [fB,List.map_cons,List.prod_cons,List.length_cons,hA]
  have hid : fl p B.u i*(w.map (fl p B.u)).prod -
    fG p B.u (fun j=>gA w j+if j=i then 1 else 0) =
    fl p B.u i*(fB p B.u w - fG p B.u (gA w)) +
    (fl p B.u i*fG p B.u (gA w) -
     fG p B.u (fun j=>gA w j+if j=i then 1 else 0)):=by
   simp only [fB]; noncomm_ring
  rw [hid]
  refine add_mem ?_ ?_
  ·
   simpa [show 1+(w.length+gc p)=w.length+1+gc p by omega] using
    fz B (gQ B i) ih
  ·
   have:=q4 B i (gA w)
   rwa [l5] at this
lemma kN {G:Type u} [Gp G] (n:ℕ) (hcard : Nat.card G=p^n) :
  let aug : MA (ZM p) G →+* ZM p:=MonoidAlgebra.liftNCRingHom (RingHom.id (ZM p))
    { toFun:=fun _ => 1,map_one':=rfl,map_mul':=fun _ _ => (mul_one 1).symm }
    (fun _ _ => Commute.all _ _)
  ∀ l : List (MA (ZM p) G),(∀ a∈l,aug a=0)→l.length=p^n→l.prod=0:=by
 have : CharP (ZM p) p:=inferInstance
 induction n generalizing G with
 | zero =>
  intro aug l hl hlen
  have : Fn G:=Nat.finite_of_card_ne_zero (hcard ▸ by simp)
  rw [pow_zero] at hcard hlen
  have : Subsingleton G:=Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  obtain ⟨a,rfl⟩:=List.length_eq_one_iff.mp hlen
  have ha0 : aug a=0:=hl a (by simp)
  simp only [List.prod_cons,List.prod_nil,mul_one]
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  have hg1 : g=1:=Subsingleton.elim g 1
  subst hg1
  have hW : aug a=a.coeff 1:=induction_linear a (by simp)
    (fun _ _ h₁ h₂ => by simp [map_add,h₁,h₂]) fun x r=>by
     rw [show x=1 from Subsingleton.elim x 1]; simp [aug]
  exact hW.symm.trans ha0
 | succ n ih =>
  intro aug l hl hlen
  have : Fn G:=Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.out.ne_zero)
  have hG : IsPGroup p G:=IsPGroup.of_card hcard
  have : Nontrivial G:=Finite.one_lt_card_iff_nontrivial.mp (by
   rw [hcard]; exact lt_of_lt_of_le hp.out.one_lt
    (Nat.le_self_pow (Nat.succ_ne_zero n) p))
  have hZne : Subgroup.center G ≠ ⊥:=hG.bot_lt_center.ne'
  have hZex : ∃ z : G,z∈Subgroup.center G∧z≠1:=by
   by_contra hall; push Not at hall; apply hZne; rw [eq_bot_iff]; exact hall
  obtain ⟨z₀,hz₀,hz₀ne⟩:=hZex
  obtain ⟨m,hm⟩:=hG z₀
  have hex : ∃ w∈Subgroup.center G,w≠1∧w^p=1:=by
   have hS : ∀ (t:ℕ) (y:G),y∈Subgroup.center G→y≠1→y^(p^t)=1 → ∃ w∈Subgroup.center G,w≠1∧w^p=1:=fun t=>by
    induction t with
    | zero=>intro y _ hne h1; simp at h1; exact absurd h1 hne
    | succ t iht =>
     intro y hy hne hyp
     by_cases h1 : y^(p^t)=1
     · exact iht y hy hne h1
     ·
      exact ⟨y^(p^t),(Subgroup.center G).pow_mem hy _,h1,
       by rwa [← pow_mul,← pow_succ]⟩
   exact hS m z₀ hz₀ hz₀ne hm
  obtain ⟨w,hwC,hwne,hwp⟩:=hex
  let W : SG G:=Subgroup.zpowers w
  have hWle : W≤Subgroup.center G:=Subgroup.zpowers_le.mpr hwC
  have : W.Normal:=⟨fun x hx g=>by
   have hc : g*x*g⁻¹ = x:=by rw [Subgroup.mem_center_iff.mp (hWle hx) g]; group
   rwa [hc]⟩
  have hWcard : Nat.card W=p:=by
   rw [Nat.card_zpowers,orderOf_eq_prime hwp hwne]
  have hQcard : Nat.card (G⧸W)=p^n:=by
   have:=Subgroup.card_eq_card_quotient_mul_card_subgroup W
   rw [hcard,hWcard,pow_succ] at this
   exact Nat.eq_of_mul_eq_mul_right hp.out.pos this.symm
  let π : MA (ZM p) G →+* MA (ZM p) (G⧸W):=mapDomainRingHom (ZM p) (mk' W)
  let zw : MA (ZM p) G:=single w 1 - 1
  have hB : ∀ x : MA (ZM p) G,zw*x=x*zw:=fun x=>by
   refine induction_linear x (by simp)
    (fun _ _ h₁ h₂ => by rw [mul_add,add_mul,h₁,h₂]) fun g r => ?_
   simp only [zw,sub_mul,mul_sub,one_mul,mul_one,single_mul_single,Subgroup.mem_center_iff.mp hwC g]
  have hE : zw^p=0:=by
   have : CharP (MA (ZM p) G) p:=by
    constructor; intro t; rw [← ZMod.natCast_eq_zero_iff]
    exact ⟨fun h=>by
     simpa using congrArg (fun f : MA (ZM p) G=>f.coeff 1) h,
     fun h=>by change single 1 (t:ZM p)=0; simp [h]⟩
   have h1:=ja p (single w (1:ZM p)) 1
   have hsp : (single w (1:ZM p))^p=1:=by
    rw [MonoidAlgebra.single_pow,hwp,one_pow]; rfl
   simp only [pow_one] at h1; rw [hsp,sub_self] at h1
   simpa [zw] using h1
  have hQ : ∀ x : MA (ZM p) G,π x=0 → ∃ y,x=zw*y:=fun x hπx=>by
   classical
   choose sec hsec using mk_surjective (s:=W)
   have hD : ∀ g : G,∃ t:ℕ,g=w^t*sec (QuotientGroup.mk g):=fun g=>by
    have hT : (sec (QuotientGroup.mk g))⁻¹ * g∈W:=QuotientGroup.eq.mp (hsec (QuotientGroup.mk g))
    obtain ⟨z,hz⟩:=Subgroup.mem_zpowers_iff.mp hT
    have hR : (w^(z % (p:ℤ)).toNat)=w^z:=by
     have hpz : (0:ℤ) < p:=by exact_mod_cast hp.out.pos
     have hnn : 0≤z % (p:ℤ):=Int.emod_nonneg z hpz.ne'
     rw [← zpow_natCast,Int.toNat_of_nonneg hnn]
     conv_rhs=>rw [← Int.mul_ediv_add_emod z p,zpow_add,zpow_mul,zpow_natCast,hwp,one_zpow,one_mul]
    refine ⟨(z % (p:ℤ)).toNat,?_⟩
    have hN : w^((z % (p:ℤ)).toNat)*sec (QuotientGroup.mk g)=sec (QuotientGroup.mk g)*w^((z % (p:ℤ)).toNat):=(Subgroup.mem_center_iff.mp (hWle (pow_mem (Subgroup.mem_zpowers w) _)) _).symm
    calc
     g=sec (QuotientGroup.mk g)*((sec (QuotientGroup.mk g))⁻¹ * g):=by group
     _ = sec (QuotientGroup.mk g)*w^z:=by rw [← hz]
     _ = sec (QuotientGroup.mk g)*w^((z % (p:ℤ)).toNat):=by rw [hR]
     _ = w^((z % (p:ℤ)).toNat)*sec (QuotientGroup.mk g):=hN.symm
   choose tOf htOf using hD
   have hwt : ∀ t:ℕ,∃ u : MA (ZM p) G,single (w^t) (1:ZM p) - 1=zw*u:=fun t=>by
    induction t with
    | zero=>exact ⟨0,by rw [pow_zero,mul_zero]; exact sub_self 1⟩
    | succ t iht =>
     obtain ⟨u,hu⟩:=iht
     refine ⟨single w 1*u+1,?_⟩
     have : single (w^(t+1)) (1:ZM p) - 1=single w 1*(single (w^t) 1 - 1)+zw:=by
      rw [pow_succ',mul_sub,single_mul_single,one_mul,mul_one]
      simp [zw]
     rw [this,hu,mul_add,mul_one,← mul_assoc (single w (1:ZM p)) zw u,← hB (single w (1:ZM p)),mul_assoc]
   have hM : ∃ y,x - ∑ g∈x.coeff.support,single (sec (QuotientGroup.mk g)) (x.coeff g)=zw*y:=by
    have hU : x = ∑ g∈x.coeff.support,single g (x.coeff g):=MonoidAlgebra.ext (Finsupp.ext fun g=>by
      rw [gU]
      simp only [MonoidAlgebra.coeff_single,single_apply]
      rw [sum_ite_eq' x.coeff.support g (fun a=>x.coeff a)]
      split_ifs with h
      · rfl
      · exact Finsupp.notMem_support_iff.mp h)
    have hH : x - ∑ g∈x.coeff.support,single (sec (QuotientGroup.mk g)) (x.coeff g)=(∑ g∈x.coeff.support,single g (x.coeff g)) -
      ∑ g∈x.coeff.support,single (sec (QuotientGroup.mk g)) (x.coeff g):=by
     exact congrArg (· - _) hU
    rw [hH]
    rw [← sum_sub_distrib]
    choose uOf huOf using hwt
    refine ⟨∑ g∈x.coeff.support,uOf (tOf g)*single (sec (QuotientGroup.mk g)) (x.coeff g),?_⟩
    rw [mul_sum]; refine sum_congr rfl fun g _ => ?_
    rw [← mul_assoc,← huOf (tOf g),sub_mul,one_mul,single_mul_single,one_mul,← htOf g]
   obtain ⟨y,hy⟩:=hM
   have hO : ∑ g∈x.coeff.support,single (sec (QuotientGroup.mk g)) (x.coeff g)=0:=by
    have hC : Injective sec:=fun q₁ q₂ h=>by
     rw [← hsec q₁,← hsec q₂,h]
    refine MonoidAlgebra.ext (Finsupp.ext fun g₀ => ?_)
    by_cases hg₀ : ∃ q,sec q=g₀
    ·
     obtain ⟨q,rfl⟩:=hg₀
     rw [gU]
     simp only [MonoidAlgebra.coeff_single,single_apply]
     have hP : ∀ g,sec (QuotientGroup.mk g)=sec q↔QuotientGroup.mk g=q :=
      fun g=>⟨fun h=>hC h,congrArg sec⟩
     simp_rw [hP]
     have hπq : (π x).coeff q = ∑ g∈x.coeff.support,if QuotientGroup.mk g=q then x.coeff g else 0:=by
      change (Finsupp.mapDomain (mk' W) x.coeff) q = _
      rw [Finsupp.mapDomain,Finsupp.sum,Finsupp.finsetSum_apply]
      simp [single_apply]
     rw [← hπq,hπx]; rfl
    ·
     rw [gU]
     simp only [MonoidAlgebra.coeff_single,single_apply]
     exact sum_eq_zero fun g _ => if_neg fun h=>hg₀ ⟨_,h⟩
   rw [hO,sub_zero] at hy; exact ⟨y,hy⟩
  have hJ : ∀ b : List (MA (ZM p) G),(∀ a∈b,aug a=0)→b.length=p^n → ∃ y,b.prod=zw*y:=fun b hb hbl=>by
   apply hQ
   rw [map_list_prod]
   refine ih hQcard (b.map π) (fun _ ha => ?_) (by simp [hbl])
   obtain ⟨a,ha',rfl⟩:=List.mem_map.mp ha
   have hK : ∀ x,(MonoidAlgebra.liftNCRingHom (RingHom.id (ZM p))
     {
      toFun:=fun _ : G⧸W=>(1:ZM p),map_one':=rfl,
      map_mul':=fun _ _ => (mul_one 1).symm } (fun _ _ => Commute.all _ _)) (π x)=aug x:=fun x =>
    induction_linear x (by simp)
     (fun _ _ h₁ h₂ => by simp [map_add,h₁,h₂]) fun g r=>by
     simp [π,aug,mapDomain_single]
   rw [hK]; exact hb a ha'
  have hF : ∀ (t:ℕ) (L:List (MA (ZM p) G)),(∀ a∈L,aug a=0)→L.length=p^n*t → ∃ y,L.prod=zw^t*y:=fun t=>by
   induction t with
   | zero=>intro L _ _; exact ⟨L.prod,by simp⟩
   | succ t iht =>
    intro L hL hLl
    have hI:=(List.take_append_drop (p^n) L).symm
    have hV : p^n≤L.length :=
     by nlinarith [pow_pos hp.out.pos n]
    obtain ⟨y₁,hy₁⟩:=hJ (L.take (p^n)) (fun a ha=>hL a (List.mem_of_mem_take ha))
     (by rw [List.length_take,Nat.min_eq_left hV])
    obtain ⟨y₂,hy₂⟩:=iht (L.drop (p^n)) (fun a ha=>hL a (List.mem_of_mem_drop ha))
     (by simp [hLl,Nat.mul_succ])
    refine ⟨y₁ * y₂,?_⟩
    have hA : ∀ s x,x*zw^s=zw^s*x:=fun s x=>by
     induction s with
     | zero=>simp
     | succ s ihs=>rw [pow_succ',← mul_assoc,← hB x,mul_assoc,ihs,← mul_assoc]
    have hpr : L.prod=(L.take (p^n)).prod*(L.drop (p^n)).prod:=by
     rw [← List.prod_append,List.take_append_drop]
    rw [hpr,hy₁,hy₂]
    calc
     (zw*y₁)*(zw^t*y₂)
      = zw*((y₁ * zw^t)*y₂):=by simp only [mul_assoc]
     _ = zw*((zw^t*y₁)*y₂):=by rw [← hA t y₁]
     _ = zw^(t+1)*(y₁ * y₂):=by rw [pow_succ']; simp only [mul_assoc]
  obtain ⟨y,hy⟩:=hF p l hl (by rwa [← pow_succ])
  rw [hy,hE,zero_mul]
lemma kr {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (k r:ℕ) {x:IA p U}
  (hx : x∈fh B (3*r+r*p^(B.d*k))) :
  ∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU k x).coeff q:=by
 obtain ⟨y,hy,hxy⟩:=hx k r
 suffices hy_dvd : ∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU k y).coeff q by
  intro q
  rw [show x=(x - y)+y by abel,map_add]
  exact dvd_add (hxy q) (hy_dvd q)
 refine AddSubgroup.closure_induction (fun _ ⟨z,s,w,hmsw,he⟩ => ?_)
  (fun _ => by simp)
  (fun a b _ _ ha hb q=>by rw [map_add]; exact dvd_add (ha q) (hb q))
  (fun a _ ha q=>by rw [map_neg]; exact (ha q).neg_right) hy
 subst he
 by_cases hsr : r≤s
 ·
  intro q
  change (p:ℤ_[p])^r ∣ (((z*(p:ℤ_[p])^s)•fB p B.u w).1 (f5 B.hU k)).coeff q
  rw [g6 p (z*(p:ℤ_[p])^s) (fB p B.u w) (f5 B.hU k) q]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hsr) _) _
 ·
  have hwl : r*p^(B.d*k)≤w.length:=by omega
  have hA : ∀ v : List (Fin B.d),v.length=p^(B.d*k) → ∀ q,(p:ℤ_[p]) ∣ (g7 p B.hU k (fB p B.u v)).coeff q:=fun v hvl=>by
   rw [← gE]
   simp only [fB,map_list_prod,List.map_map]
   refine kN p (B.d*k) (B.hcard k) _ (fun a ha => ?_) (by simp [hvl])
   obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
   change MonoidAlgebra.liftNCRingHom (RingHom.id (ZM p)) ⟨⟨fun _ => 1,rfl⟩,fun _ _ => (one_mul 1).symm⟩ (fun _ _ => Commute.one_right _) (fI p B.hU k (f6 p (B.u j) - 1))=0
   rw [map_sub,map_one,map_sub,map_one]
   have hgs : fI p B.hU k (f6 p (B.u j))=single (QuotientGroup.mk (B.u j)) 1:=(j9 toZMod (QuotientGroup.mk (B.u j) : U⧸lowerPSeries p U k) (1:ℤ_[p])).trans (by rw [map_one])
   rw [hgs]; simp
  have hB : ∀ (t:ℕ) (v:List (Fin B.d)),t*p^(B.d*k)≤v.length → ∀ q,(p:ℤ_[p])^t ∣ (g7 p B.hU k (fB p B.u v)).coeff q:=fun t=>by
   induction t with
   | zero=>intro _ _ _; simp
   | succ t iht =>
    intro v hvl
    have hsp : fB p B.u v=fB p B.u (v.take (p^(B.d*k)))*fB p B.u (v.drop (p^(B.d*k))):=by
     conv_lhs=>rw [← List.take_append_drop (p^(B.d*k)) v]
     simp [fB]
    rw [hsp,map_mul]
    have hd1:=hA (v.take (p^(B.d*k))) (by rw [List.length_take]; exact Nat.min_eq_left (by rw [Nat.succ_mul] at hvl; omega))
    have hdt:=iht _ (by rw [List.length_drop]; rw [Nat.succ_mul] at hvl; exact Nat.le_sub_of_add_le hvl)
    intro q
    classical
    rw [MonoidAlgebra.coeff_mul,pow_succ']
    refine dvd_sum fun g₁ _ => dvd_sum fun g₂ _ => ?_
    dsimp only
    split_ifs
    · exact mul_dvd_mul (hd1 g₁) (hdt g₂)
    · exact dvd_zero _
  intro q
  change (p:ℤ_[p])^r ∣ (((z*(p:ℤ_[p])^s)•fB p B.u w).1 (f5 B.hU k)).coeff q
  rw [g6 p (z*(p:ℤ_[p])^s) (fB p B.u w) (f5 B.hU k) q]
  exact dvd_mul_of_dvd_right (hB r w hwl q) _
lemma fk {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (m:ℕ) (x:IA p U) :
  x∈fh B m↔(m:ℕ∞)≤B.val x:=by
 refine ⟨fun hx => ?_,lM B m⟩
 have hA : ∀ n:ℕ,∀ x'∈fh B n,∀ k r:ℕ,∃ (y:IA p U) (z:IA p U),(n:ℕ∞)≤B.val y∧z∈fh B (n+1) ∧ ∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU k (x' - y - z)).coeff q:=by
  intro n x' hx' k r
  obtain ⟨u',hu',hxu'⟩:=hx' k r
  suffices hsp : ∃ (y z : IA p U),(n:ℕ∞)≤B.val y∧z∈fh B (n+1)∧u'=y+z by
   obtain ⟨y,z,hy,hz,rfl⟩:=hsp
   exact ⟨y,z,hy,hz,fun q=>by
    rw [show x' - y - z=x' - (y+z) by abel]; exact hxu' q⟩
  refine AddSubgroup.closure_induction (fun _ ⟨c,s,w,hnsw,he⟩ => ?_)
   ⟨0,0,by simp [(B.qT _).mpr rfl],zero_mem _,by simp⟩
   (fun a b _ _ ⟨ya,za,hya,hza,ha⟩ ⟨yb,zb,hyb,hzb,hb⟩ =>
    ⟨ya+yb,za+zb,le_trans (le_min hya hyb) (B.qX _ _),add_mem hza hzb,by rw [ha,hb]; abel⟩)
   (fun a _ ⟨ya,za,hya,hza,ha⟩ =>
    ⟨-ya,-za,by rwa [B.v7],neg_mem hza,by rw [ha]; abel⟩) hu'
  subst he
  let y:=(c*(p:ℤ_[p])^s)•fG p B.u (gA w)
  let z:=(c*(p:ℤ_[p])^s)•(fB p B.u w - fG p B.u (gA w))
  refine ⟨y,z,?_,?_,by simp [y,z,smul_sub]⟩
  ·
   dsimp only [y]
   rw [B.v3,B.v4,l5,gJ]
   have hps : (s:ℕ∞)≤fj p (c*(p:ℤ_[p])^s):=(fd p s _).mpr (dvd_mul_left _ _)
   rw [← gJ]
   calc
    (n:ℕ∞)≤((3*s+w.length:ℕ):ℕ∞):=by exact_mod_cast hnsw
    _ = 3*(s:ℕ∞)+(w.length:ℕ∞):=by push_cast; rfl
    _ ≤ 3*fj p (c*(p:ℤ_[p])^s)+(w.length:ℕ∞) :=
     add_le_add (mul_le_mul' le_rfl hps) le_rfl
  ·
   dsimp only [z]
   have hq : ((p:ℤ_[p])^s)•(1:IA p U)∈fh B (3*s):=fL B (AddSubgroup.subset_closure ⟨1,s,[],by simp,by simp [fB]⟩)
   have hC:=lz B w
   have hB:=li B c (fz B hq hC)
   have heq : c•((((p:ℤ_[p])^s)•(1:IA p U))*(fB p B.u w - fG p B.u (gA w)))=(c*(p:ℤ_[p])^s)•(fB p B.u w - fG p B.u (gA w)):=by
    simp [fS,mul_assoc,map_mul]
   rw [heq] at hB
   have:=lU p
   exact gr B (by omega) hB
 have hD : ∀ (t:ℕ) (x' : IA p U),x'∈fh B m → ∀ k r:ℕ,∃ (y z : IA p U),(m:ℕ∞)≤B.val y∧z∈fh B (m+t) ∧ ∀ q,(p:ℤ_[p])^r ∣ (g7 p B.hU k (x' - y - z)).coeff q:=fun t=>by
  induction t with
  | zero =>
   intro x' hx' _ _
   exact ⟨0,x',by simp [(B.qT _).mpr rfl],hx',fun _ => by simp⟩
  | succ t ih =>
   intro x' hx' k r
   obtain ⟨y₁,z₁,hy₁,hz₁,hd₁⟩:=ih x' hx' k r
   obtain ⟨y₂,z₂,hy₂,hz₂,hd₂⟩:=hA (m+t) z₁ hz₁ k r
   refine ⟨y₁ + y₂,z₂,le_trans (le_min hy₁ (le_trans (by exact_mod_cast le_add_right m t) hy₂))
     (B.qX _ _),
    hz₂,fun q => ?_⟩
   rw [show x' - (y₁ + y₂) - z₂ = (x' - y₁ - z₁)+(z₁ - y₂ - z₂) by abel,map_add]
   exact dvd_add (hd₁ q) (hd₂ q)
 apply B.qI
 intro k r
 let T:=3*r+r*p^(B.d*k)
 obtain ⟨y,z,hy,hz,hxyz⟩:=hD T x hx k r
 refine ⟨y,hy,fun q => ?_⟩
 have hzd:=kr B k r (gr B (le_add_left T m) hz) q
 rw [show x - y=(x - y - z)+z by abel,map_add]
 exact dvd_add (hxyz q) hzd
lemma f0.qY {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x y : IA p U) : B.val x+B.val y≤B.val (x*y):=by
 by_cases hx : x=0
 · simp [hx,(B.qT _).mpr rfl]
 by_cases hy : y=0
 · simp [hy,(B.qT _).mpr rfl]
 obtain ⟨m,hm'⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hx)
 obtain ⟨n,hn'⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hy)
 have hm:=hm'.symm; have hn:=hn'.symm
 rw [hm,hn,← Nat.cast_add,← fk]
 exact fz B ((fk B m x).mpr (le_of_eq hm.symm))
  ((fk B n y).mpr (le_of_eq hn.symm))
lemma lN {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (w₁ w₂ : List (Fin B.d)) :
  fB p B.u w₁ * fB p B.u w₂ - fB p B.u w₂ * fB p B.u w₁ ∈ fh B (w₁.length+w₂.length+gc p):=by
 induction w₁ generalizing w₂ with
 | nil=>simp [fB]
 | cons i w₁ ih₁ =>
   have hi : ∀ v : List (Fin B.d),fl p B.u i*fB p B.u v - fB p B.u v*fl p B.u i∈fh B (1+v.length+gc p):=fun v=>by
    induction v with
    | nil=>simp [fB]
    | cons j v ihv =>
     simp only [fB,List.map_cons,List.prod_cons,List.length_cons]
     have hid : fl p B.u i*(fl p B.u j*(v.map (fl p B.u)).prod) -
       fl p B.u j*(v.map (fl p B.u)).prod*fl p B.u i =
       (fl p B.u i*fl p B.u j - fl p B.u j*fl p B.u i)*fB p B.u v +
       fl p B.u j*(fl p B.u i*fB p B.u v - fB p B.u v*fl p B.u i):=by
      simp only [fB]; noncomm_ring
     rw [hid]
     have hbv : fB p B.u v∈fh B v.length:=fL B (AddSubgroup.subset_closure ⟨1,0,v,by simp,by simp⟩)
     refine add_mem ?_ ?_
     ·
      simpa [show 2+gc p+v.length=1+(v.length+1)+gc p by omega] using
       fz B (l0 B i j) hbv
     ·
      simpa [show 1+(1+v.length+gc p)=1+(v.length+1)+gc p by omega] using
       fz B (gQ B j) ihv
   simp only [fB,List.map_cons,List.prod_cons,List.length_cons]
   have hid : fl p B.u i*(w₁.map (fl p B.u)).prod*(w₂.map (fl p B.u)).prod -
     (w₂.map (fl p B.u)).prod*(fl p B.u i*(w₁.map (fl p B.u)).prod) =
     fl p B.u i*(fB p B.u w₁ * fB p B.u w₂ - fB p B.u w₂ * fB p B.u w₁) +
     (fl p B.u i*fB p B.u w₂ - fB p B.u w₂ * fl p B.u i)*fB p B.u w₁:=by
    simp only [fB]; noncomm_ring
   rw [hid]
   have hbw₁ : fB p B.u w₁ ∈ fh B w₁.length:=fL B (AddSubgroup.subset_closure ⟨1,0,w₁,by simp,by simp⟩)
   refine add_mem ?_ ?_
   ·
    simpa [show 1+(w₁.length+w₂.length+gc p)=w₁.length+1+w₂.length+gc p by omega] using
     fz B (gQ B i) (ih₁ w₂)
   ·
    simpa [show 1+w₂.length+gc p+w₁.length=w₁.length+1+w₂.length+gc p by omega] using
     fz B (hi w₂) hbw₁
lemma f0.qV {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x y : IA p U) :
  B.val x+B.val y+(gc p:ℕ∞)≤B.val (x*y - y*x):=by
 have hB:=lN B
 by_cases hx : x=0
 · simp [hx,(B.qT _).mpr rfl]
 by_cases hy : y=0
 · simp [hy,(B.qT _).mpr rfl]
 obtain ⟨m,hm'⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hx)
 obtain ⟨n,hn'⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hy)
 have hm:=hm'.symm; have hn:=hn'.symm
 rw [hm,hn,← Nat.cast_add,← Nat.cast_add,← fk]
 have hxm : x∈fh B m:=(fk B m x).mpr (le_of_eq hm.symm)
 have hyn : y∈fh B n:=(fk B n y).mpr (le_of_eq hn.symm)
 apply ly
 intro k r
 obtain ⟨x',hx',hdx⟩:=hxm k r
 obtain ⟨y',hy',hdy⟩:=hyn k r
 refine ⟨x'*y' - y'*x',?_,fun q => ?_⟩
 ·
  have hsp : x'*y' - y'*x'∈fh B (m+n+gc p):=by
   refine AddSubgroup.closure_induction (fun _ ⟨z₁,q₁,w₁,hm₁,he₁⟩ => ?_)
    (by simp)
    (fun a b _ _ ha hb=>by
     rw [show (a+b)*y' - y'*(a+b)=(a*y' - y'*a)+(b*y' - y'*b) by
      noncomm_ring]; exact add_mem ha hb)
    (fun a _ ha=>by
     rw [show (-a)*y' - y'*(-a) = -(a*y' - y'*a) by noncomm_ring]
     exact neg_mem ha) hx'
   subst he₁
   set t₁:=(z₁ * (p:ℤ_[p])^q₁)•fB p B.u w₁
   refine AddSubgroup.closure_induction (fun _ ⟨z₂,q₂,w₂,hm₂,he₂⟩ => ?_)
    (by simp)
    (fun a b _ _ ha hb=>by
     have : t₁ * (a+b) - (a+b)*t₁ = (t₁ * a - a*t₁)+(t₁ * b - b*t₁):=by
      rw [mul_add,add_mul]; abel
     rw [this]; exact add_mem ha hb)
    (fun a _ ha=>by
     have : t₁ * (-a) - (-a)*t₁ = -(t₁ * a - a*t₁):=by
      rw [mul_neg,neg_mul]; abel
     rw [this]; exact neg_mem ha) hy'
   subst he₂
   have hD : ((z₁ * (p:ℤ_[p])^q₁)•fB p B.u w₁)*((z₂ * (p:ℤ_[p])^q₂)•fB p B.u w₂) -
     ((z₂ * (p:ℤ_[p])^q₂)•fB p B.u w₂)*((z₁ * (p:ℤ_[p])^q₁)•fB p B.u w₁) =
     (z₁ * z₂)•((((p:ℤ_[p])^(q₁ + q₂))•(1:IA p U))*(fB p B.u w₁ * fB p B.u w₂ - fB p B.u w₂ * fB p B.u w₁)):=by
    simp only [fS,mul_one]
    have hc1:=gk p (z₂ * (p:ℤ_[p])^q₂) (fB p B.u w₁)
    have hc2:=gk p (z₁ * (p:ℤ_[p])^q₁) (fB p B.u w₂)
    have hm1 : (z₁ * (p:ℤ_[p])^q₁)*(z₂ * (p:ℤ_[p])^q₂)=(z₁ * z₂)*(p:ℤ_[p])^(q₁ + q₂):=by rw [pow_add]; ring
    have hm2 : (z₂ * (p:ℤ_[p])^q₂)*(z₁ * (p:ℤ_[p])^q₁)=(z₁ * z₂)*(p:ℤ_[p])^(q₁ + q₂):=by rw [pow_add]; ring
    have hL1 : fa p U (z₁ * (p:ℤ_[p])^q₁)*fB p B.u w₁ * (fa p U (z₂ * (p:ℤ_[p])^q₂)*fB p B.u w₂)=fa p U (z₁ * z₂)*(fa p U ((p:ℤ_[p])^(q₁ + q₂))*(fB p B.u w₁ * fB p B.u w₂)):=by
     calc
      _ = (fa p U (z₁ * (p:ℤ_[p])^q₁) *
        (fB p B.u w₁ * fa p U (z₂ * (p:ℤ_[p])^q₂))) *
        fB p B.u w₂:=by simp only [mul_assoc]
      _ = (fa p U (z₁ * (p:ℤ_[p])^q₁) *
        fa p U (z₂ * (p:ℤ_[p])^q₂)) *
        (fB p B.u w₁ * fB p B.u w₂):=by rw [← hc1]; simp only [mul_assoc]
      _ = _:=by rw [← map_mul,hm1,map_mul,mul_assoc]
    have hL2 : fa p U (z₂ * (p:ℤ_[p])^q₂)*fB p B.u w₂ * (fa p U (z₁ * (p:ℤ_[p])^q₁)*fB p B.u w₁)=fa p U (z₁ * z₂)*(fa p U ((p:ℤ_[p])^(q₁ + q₂))*(fB p B.u w₂ * fB p B.u w₁)):=by
     calc
      _ = (fa p U (z₂ * (p:ℤ_[p])^q₂) *
        (fB p B.u w₂ * fa p U (z₁ * (p:ℤ_[p])^q₁))) *
        fB p B.u w₁:=by simp only [mul_assoc]
      _ = (fa p U (z₂ * (p:ℤ_[p])^q₂) *
        fa p U (z₁ * (p:ℤ_[p])^q₁)) *
        (fB p B.u w₂ * fB p B.u w₁):=by rw [← hc2]; simp only [mul_assoc]
      _ = _:=by rw [← map_mul,hm2,map_mul,mul_assoc]
    rw [hL1,hL2,← mul_sub,← mul_sub]
   rw [hD]
   have hq : ((p:ℤ_[p])^(q₁ + q₂))•(1:IA p U)∈fh B (3*(q₁ + q₂)):=fL B (AddSubgroup.subset_closure ⟨1,q₁ + q₂,[],by simp,by simp [fB]⟩)
   exact gr B (by omega)
    (li B (z₁ * z₂) (fz B hq (hB w₁ w₂)))
  exact hsp
 ·
  have hE : ∀ (A C : MA ℤ_[p] (U⧸lowerPSeries p U k)),((∀ q',(p:ℤ_[p])^r ∣ A.coeff q') ∨ (∀ q',(p:ℤ_[p])^r ∣ C.coeff q')) → ∀ q',(p:ℤ_[p])^r ∣ (A*C).coeff q':=by
   classical
   intro A C hor q'
   rw [MonoidAlgebra.coeff_mul]
   refine dvd_sum fun g₁ _ => dvd_sum fun g₂ _ => ?_
   dsimp only
   split_ifs
   ·
    exact hor.elim (fun hA=>dvd_mul_of_dvd_left (hA g₁) _)
     (fun hC=>dvd_mul_of_dvd_right (hC g₂) _)
   · exact dvd_zero _
  rw [show (x*y - y*x) - (x'*y' - y'*x')=((x - x')*y+x'*(y - y')) - ((y - y')*x+y'*(x - x')) by noncomm_ring,map_sub,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
  exact dvd_sub
   (dvd_add (hE _ _ (Or.inl hdx) q) (hE _ _ (Or.inr hdy) q))
   (dvd_add (hE _ _ (Or.inl hdy) q) (hE _ _ (Or.inr hdx) q))
def jb (q:ℕ) (z:ℤ_[p]):ℤ_[p] :=
 let _ : Decidable ((p:ℤ_[p])^q ∣ z):=Classical.dec _
 if h : (p:ℤ_[p])^q ∣ z then h.choose else 0
lemma jw {q:ℕ} {z:ℤ_[p]} (h:(p:ℤ_[p])^q ∣ z) :
  (p:ℤ_[p])^q*jb p q z=z:=by
 simp only [jb,dif_pos h]; exact h.choose_spec.symm
lemma q5 {q:ℕ} {z₁ z₂:ℤ_[p]}
  (h₁ : (p:ℤ_[p])^q ∣ z₁) (h₂ : (p:ℤ_[p])^q ∣ z₂) :
  jb p q (z₁ + z₂)=jb p q z₁ + jb p q z₂:=by
 apply mul_left_cancel₀ (pow_ne_zero q (by exact_mod_cast hp.out.ne_zero : (p:ℤ_[p])≠0))
 rw [jw p (dvd_add h₁ h₂),mul_add,jw p h₁,jw p h₂]
lemma js (q:ℕ) (z:ℤ_[p]) :
  jb p q ((p:ℤ_[p])^q*z)=z:=by
 apply mul_left_cancel₀ (pow_ne_zero q (by exact_mod_cast hp.out.ne_zero : (p:ℤ_[p])≠0))
 exact jw p (dvd_mul_right _ _)
def ks {d:ℕ} (q:ℕ) (α:Fin d→ℕ) : Option (Fin d) →₀ ℕ:=equivFunOnFinite.symm (fun o=>Option.casesOn o q α)
lemma qG {d:ℕ} : ks (d:=d) 0 (fun _ => 0)=0:=by
 ext o; cases o <;> rfl
lemma qA {d:ℕ} (q₁ q₂:ℕ) (α₁ α₂:Fin d→ℕ) :
  ks (q₁ + q₂) (α₁ + α₂)=ks q₁ α₁ + ks q₂ α₂:=by
 ext o; cases o <;> rfl
lemma qB {d:ℕ} {q₁ q₂:ℕ} {α₁ α₂:Fin d→ℕ}
  (h:ks q₁ α₁ = ks q₂ α₂) : q₁ = q₂ ∧ α₁ = α₂ :=
 ⟨Finsupp.ext_iff.mp h none,funext fun j=>Finsupp.ext_iff.mp h (some j)⟩
def f0.sym {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ)
  (x:IA p U) : MP (Option (Fin B.d)) (ZM p) :=
 ∑ α ∈ fF B.d (m+1),
  if ∑ j,α j≤m∧3 ∣ (m - ∑ j,α j) then
   monomial (ks ((m - ∑ j,α j) / 3) α)
    (toZMod (jb p ((m - ∑ j,α j) / 3) (B.coeff x α)))
  else 0
lemma f0.v6 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ) :
  B.sym m 0=0:=by
 unfold f0.sym
 refine sum_eq_zero fun α _ => ?_
 split_ifs
 ·
  have hc : B.coeff 0 α = 0:=by simp [f0.coeff]
  have hd : jb p ((m - ∑ j,α j) / 3) 0=0:=by
   simpa using js p ((m - ∑ j,α j) / 3) 0
  simp [hc,hd]
 · rfl
lemma f0.v8 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ)
  {x y : IA p U} (_hx : (m:ℕ∞)≤B.val x) (hy : (m:ℕ∞)≤B.val y) :
  B.sym m (x+y)=B.sym m x+B.sym m y:=by
 unfold f0.sym
 rw [← sum_add_distrib]
 refine sum_congr rfl fun α _ => ?_
 split_ifs with h
 ·
  set q:=(m - ∑ j,α j) / 3
  have hmq : 3*q + ∑ j,α j=m:=by omega
  have hdvd : ∀ w : IA p U,(m:ℕ∞)≤B.val w→(p:ℤ_[p])^q ∣ B.coeff w α:=by
   intro w hw
   rw [← fd]
   have h1:=(B.qW m w).mp hw α
   by_cases h0 : B.coeff w α = 0
   · simp [h0,fH]
   · rw [f7 p h0] at h1 ⊢; norm_cast at h1 ⊢; omega
  have hc : B.coeff (x+y) α = B.coeff x α + B.coeff y α:=by simp [f0.coeff]
  rw [hc,q5 p (hdvd x (by assumption)) (hdvd y (by assumption)),map_add,map_add]
 · simp
lemma f0.qQ {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ)
  {x:IA p U} (hx : (m:ℕ∞)≤B.val x) :
  B.sym m x=0↔((m+1:ℕ):ℕ∞)≤B.val x:=by
 have hA : ∀ (α:Fin B.d→ℕ),∑ j,α j≤m→3 ∣ (m - ∑ j,α j)→MvPolynomial.coeff (ks ((m - ∑ j,α j) / 3) α) (B.sym m x)=toZMod (jb p ((m - ∑ j,α j) / 3) (B.coeff x α)):=by
  classical
  intro α hle hdvd
  have hαbox : α ∈ fF B.d (m+1):=g0.mpr fun j =>
   Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_univ j)) hle)
  unfold f0.sym
  rw [coeff_sum,sum_eq_single α]
  · simp [hle,hdvd]
  ·
   intro β _ hβα
   split_ifs
   · rw [coeff_monomial,if_neg (fun he=>hβα (qB he).2)]
   · simp
  · intro hnot; exact absurd hαbox hnot
 constructor
 ·
  intro h0
  rw [B.qW]
  intro α
  have hα:=(B.qW m x).mp hx α
  by_cases hc : B.coeff x α = 0
  · simp [hc,fH]
  ·
   rw [f7 p hc] at hα ⊢
   have hmn : m≤3*(B.coeff x α).valuation + ∑ j,α j:=by exact_mod_cast hα
   by_cases heq : m=3*(B.coeff x α).valuation + ∑ j,α j
   ·
    exfalso
    have hle : ∑ j,α j≤m:=by omega
    have hdvd : 3 ∣ (m - ∑ j,α j):=⟨(B.coeff x α).valuation,by omega⟩
    have hq : (m - ∑ j,α j) / 3=(B.coeff x α).valuation:=by omega
    have hcs:=hA α hle hdvd
    rw [h0,coeff_zero,hq] at hcs
    obtain ⟨w,hw⟩:=(fr p _).mp hcs.symm
    have hd : (p:ℤ_[p])^(B.coeff x α).valuation ∣ B.coeff x α:=(fd p _ _).mp (by simp [f7 p hc])
    have hB:=jw p hd
    rw [hw,← mul_assoc,← pow_succ] at hB
    have h1:=(fd p ((B.coeff x α).valuation+1) _).mpr ⟨w,hB.symm⟩
    rw [f7 p hc,Nat.cast_le] at h1; omega
   · exact_mod_cast (by omega : m+1≤3*(B.coeff x α).valuation + ∑ j,α j)
 ·
  intro hx1
  unfold f0.sym
  refine sum_eq_zero fun α _ => ?_
  split_ifs with h
  ·
   set q:=(m - ∑ j,α j) / 3
   have hq1 : (p:ℤ_[p])^(q+1) ∣ B.coeff x α:=by
    rw [← fd]
    have h1:=(B.qW (m+1) x).mp hx1 α
    by_cases hc : B.coeff x α = 0
    · simp [hc,fH]
    · rw [f7 p hc] at h1 ⊢; norm_cast at h1 ⊢; omega
   obtain ⟨w,hw⟩:=hq1
   rw [hw,pow_succ,mul_assoc,js]
   have hz0 : toZMod ((p:ℤ_[p])*w)=0:=(fr p _).mpr (dvd_mul_right _ _)
   simp [hz0]
  · rfl
lemma f0.v9 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ)
  {x:IA p U} (hx : (m:ℕ∞)≤B.val x) :
  B.sym m (-x) = -B.sym m x:=by
 apply add_left_cancel (a:=B.sym m x)
 rw [← B.v8 m hx (by rwa [B.v7]),add_neg_cancel,B.v6,add_neg_cancel]
lemma f0.v0 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ)
  {x y : IA p U} (_hx : (m:ℕ∞)≤B.val x) (hy : (m:ℕ∞)≤B.val y)
  (hxy : ((m+1:ℕ):ℕ∞)≤B.val (x - y)) :
  B.sym m x=B.sym m y:=by
 have h1 : (m:ℕ∞)≤B.val (x - y):=le_trans (by exact_mod_cast le_succ m) hxy
 have h0 : B.sym m (x - y)=0:=(B.qQ m h1).mpr hxy
 rw [show x=(x - y)+y by abel,B.v8 m h1 hy,h0,zero_add]
lemma f0.qU {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (z:ℤ_[p]) (q:ℕ) (α:Fin B.d→ℕ) :
  B.sym (3*q + ∑ j,α j) ((z*(p:ℤ_[p])^q)•fG p B.u α)=monomial (ks q α) (toZMod z):=by
 classical
 set m:=3*q + ∑ j,α j
 have hc : B.coeff ((z*(p:ℤ_[p])^q)•fG p B.u α) =
   fun β => if β = α then z*(p:ℤ_[p])^q else 0 :=
  B.qP _ α
 have hαbox : α ∈ fF B.d (m+1):=g0.mpr fun j =>
  Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
   (mem_univ j)) (by omega))
 unfold f0.sym
 rw [sum_eq_single α]
 ·
  have hA : ∑ j,α j≤m∧3 ∣ (m - ∑ j,α j):=⟨by omega,⟨q,by omega⟩⟩
  have hcα : B.coeff ((z*(p:ℤ_[p])^q)•fG p B.u α) α = z*(p:ℤ_[p])^q:=by
   simpa using congrFun hc α
  rw [if_pos hA,show (m - ∑ j,α j) / 3=q by
   omega,hcα,mul_comm z,
   js]
 ·
  intro β _ hβα
  split_ifs
  ·
   have hcβ : B.coeff ((z*(p:ℤ_[p])^q)•fG p B.u α) β = 0:=by
    simpa [hβα] using congrFun hc β
   rw [hcβ]
   have hd : jb p ((m - ∑ j,β j) / 3) 0=0:=by
    simpa using js p ((m - ∑ j,β j) / 3) 0
   simp [hd]
  · rfl
 · intro hnot; exact absurd hαbox hnot
lemma f0.va {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) {m n:ℕ}
  {x y : IA p U} (hx : (m:ℕ∞)≤B.val x) (hy : (n:ℕ∞)≤B.val y) :
  B.sym (m+n) (x*y)=B.sym m x*B.sym n y:=by
 classical
 have hH : ∀ (t:ℕ) (w:IA p U),(t:ℕ∞)≤B.val w →
   let w₀:=∑ α ∈ fF B.d (t+1),B.coeff w α • fG p B.u α
   (t:ℕ∞)≤B.val w₀ ∧ ((t+1:ℕ):ℕ∞)≤B.val (w - w₀):=by
  intro t w hw w₀
  have hw₀ : w₀ = fq p B.hU B.u
    (fun α => if α ∈ fF B.d (t+1) then B.coeff w α else 0) :=
   (lZ p B.hU B.u _ _).symm
  have hcw₀ : B.coeff w₀ = fun α => if α ∈ fF B.d (t+1) then B.coeff w α else 0:=by
   rw [hw₀]; exact B.qL _
  refine ⟨(B.qW t w₀).mpr fun α => ?_,(B.qW (t+1) (w - w₀)).mpr fun α => ?_⟩
  ·
   rw [congrFun hcw₀ α]; split_ifs
   · exact (B.qW t w).mp hw α
   · simp [fH]
  ·
   have hcd : B.coeff (w - w₀) α = B.coeff w α - B.coeff w₀ α:=by simp [f0.coeff]
   rw [hcd,congrFun hcw₀ α]; split_ifs with hP
   · simp [fH]
   ·
    rw [sub_zero]
    rw [g0] at hP; push Not at hP
    obtain ⟨j,hj⟩:=hP
    have hK : t+1 ≤ ∑ i,α i:=le_trans hj (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))
    exact le_trans (by exact_mod_cast hK) le_add_self
 have hJ : ∀ (α β:Fin B.d→ℕ) (c₁ c₂:ℤ_[p]),(m:ℕ∞)≤3*fj p c₁ + ((∑ j,α j:ℕ):ℕ∞)→(n:ℕ∞)≤3*fj p c₂ + ((∑ j,β j:ℕ):ℕ∞)→B.sym (m+n) ((c₁ • fG p B.u α)*(c₂ • fG p B.u β))=B.sym m (c₁ • fG p B.u α)*B.sym n (c₂ • fG p B.u β):=by
  intro α β c₁ c₂ h₁ h₂
  by_cases hc₁ : c₁ = 0
  · simp [hc₁,B.v6]
  by_cases hc₂ : c₂ = 0
  · simp [hc₂,B.v6]
  rw [f7 p hc₁] at h₁
  rw [f7 p hc₂] at h₂
  have hm1 : m≤3*c₁.valuation + ∑ j,α j:=by exact_mod_cast h₁
  have hn1 : n≤3*c₂.valuation + ∑ j,β j:=by exact_mod_cast h₂
  have hv1 : B.val (c₁ • fG p B.u α)=((3*c₁.valuation + ∑ j,α j:ℕ):ℕ∞):=by
   rw [B.v3,B.v4,f7 p hc₁]; push_cast; rfl
  have hv2 : B.val (c₂ • fG p B.u β)=((3*c₂.valuation + ∑ j,β j:ℕ):ℕ∞):=by
   rw [B.v3,B.v4,f7 p hc₂]; push_cast; rfl
  by_cases hstrict : m < 3*c₁.valuation + ∑ j,α j ∨ n < 3*c₂.valuation + ∑ j,β j
  ·
   have hE : ((m+n+1:ℕ):ℕ∞)≤B.val ((c₁ • fG p B.u α)*(c₂ • fG p B.u β)):=le_trans (by rw [hv1,hv2]; exact_mod_cast (by omega : m+n+1 ≤ _))
     (B.qY _ _)
   rw [(B.qQ (m+n) (le_trans (by exact_mod_cast le_succ _) hE)).mpr
    hE]
   rcases hstrict with hlt | hlt
   ·
    rw [(B.qQ m (by rw [hv1]; exact_mod_cast hm1)).mpr
     (by rw [hv1]; exact_mod_cast hlt),zero_mul]
   ·
    rw [(B.qQ n (by rw [hv2]; exact_mod_cast hn1)).mpr
     (by rw [hv2]; exact_mod_cast hlt),mul_zero]
  ·
   have hO : m=3*c₁.valuation + ∑ j,α j:=by omega
   have hN : n=3*c₂.valuation + ∑ j,β j:=by omega
   let wOf : (Fin B.d→ℕ)→List (Fin B.d):=fun γ =>
    (List.finRange B.d).flatMap fun j=>List.replicate (γ j) j
   have hbWord_eq : ∀ γ,fB p B.u (wOf γ)=fG p B.u γ:=fun γ => by
    unfold fB wOf fG f1
    induction (List.finRange B.d) with
    | nil=>rfl
    | cons j l ih=>simp [List.map_replicate,List.prod_replicate,ih]
   have hA : gA (wOf α ++ wOf β) = α + β:=by
    ext j
    have hcj : ∀ γ,(wOf γ).count j = γ j:=fun γ => by
     dsimp [wOf]
     have : ∀ l : List (Fin B.d),l.Nodup→(l.flatMap fun i=>List.replicate (γ i) i).count j =
        if j∈l then γ j else 0:=fun l=>by
      induction l with
      | nil=>simp
      | cons i l ih =>
       intro hnd; obtain ⟨hM,hndl⟩:=List.nodup_cons.mp hnd
       simp only [List.flatMap_cons,List.count_append,ih hndl,List.mem_cons]
       by_cases hij : j=i
       · subst hij; simp [hM]
       · simp [hij,List.count_replicate,Ne.symm hij]
     rw [this (List.finRange B.d) (List.nodup_finRange B.d),if_pos (List.mem_finRange j)]
    simp [gA,List.count_append,hcj]
   have hF : (wOf α ++ wOf β).length = ∑ j,α j + ∑ j,β j:=by
    rw [← l5,hA]; simp [sum_add_distrib]
   have hB : ((∑ j,α j + ∑ j,β j+1:ℕ):ℕ∞)≤B.val (fG p B.u α * fG p B.u β - fG p B.u (α + β)):=by
    rw [← fk,← hbWord_eq α,← hbWord_eq β,
     show fB p B.u (wOf α)*fB p B.u (wOf β)=fB p B.u (wOf α ++ wOf β) by
      simp [fB],← hA]
    have:=lU p
    exact gr B (by omega) (lz B (wOf α ++ wOf β))
   have hG : (c₁ • fG p B.u α)*(c₂ • fG p B.u β)=(c₁ * c₂)•(fG p B.u α * fG p B.u β):=by
    simp only [fS]
    rw [← mul_assoc,mul_assoc (fa p U c₁) (fG p B.u α),← gk p c₂ (fG p B.u α),← mul_assoc,← map_mul,mul_assoc]
   set u₁:=(PadicInt.unitCoeff hc₁:ℤ_[p])
   set u₂:=(PadicInt.unitCoeff hc₂:ℤ_[p])
   set q₁:=c₁.valuation
   set q₂:=c₂.valuation
   have hQ : c₁ = u₁ * (p:ℤ_[p])^q₁:=PadicInt.unitCoeff_spec hc₁
   have hL : c₂ = u₂ * (p:ℤ_[p])^q₂:=PadicInt.unitCoeff_spec hc₂
   have hR : c₁ * c₂ = (u₁ * u₂)*(p:ℤ_[p])^(q₁ + q₂):=by
    rw [hQ,hL,pow_add]; ring
   have hI : B.sym (m+n) ((c₁ • fG p B.u α)*(c₂ • fG p B.u β))=B.sym (m+n) ((c₁ * c₂)•fG p B.u (α + β)):=by
    rw [hG]
    refine B.v0 (m+n) ?_ ?_ ?_
    ·
     exact le_trans (by rw [hv1,hv2]; exact_mod_cast le_of_eq (by omega : m+n = _))
      (hG ▸ B.qY _ _)
    ·
     rw [B.v3,B.v4,gJ,f7 p hc₁,f7 p hc₂]
     simp only [Pi.add_apply,sum_add_distrib]
     exact_mod_cast le_of_eq (by omega : m+n=3*(q₁ + q₂)+(∑ j,α j + ∑ j,β j))
    ·
     rw [← smul_sub,B.v3,gJ,f7 p hc₁,f7 p hc₂]
     calc
      ((m+n+1:ℕ):ℕ∞)
       = 3*((q₁:ℕ∞)+(q₂:ℕ∞))+((∑ j,α j + ∑ j,β j+1:ℕ):ℕ∞):=by
        exact_mod_cast (by omega : m+n+1=3*(q₁ + q₂)+(∑ j,α j + ∑ j,β j+1))
      _ ≤ _:=add_le_add le_rfl hB
   rw [hI,hR,
    show m+n=3*(q₁ + q₂) + ∑ j,(α + β) j by
     simp [Pi.add_apply,sum_add_distrib]; omega,
    B.qU,hQ,hL,hO,hN,B.qU,B.qU,
    monomial_mul,qA,map_mul]
 obtain ⟨hx₀,hdx⟩:=hH m x hx
 obtain ⟨hy₀,hdy⟩:=hH n y hy
 set x₀:=∑ α ∈ fF B.d (m+1),B.coeff x α • fG p B.u α
 set y₀:=∑ β ∈ fF B.d (n+1),B.coeff y β • fG p B.u β
 have hC : B.sym (m+n) (x*y)=B.sym (m+n) (x₀ * y₀):=by
  refine B.v0 (m+n)
   (le_trans (by push_cast; exact add_le_add hx hy)
    (B.qY x y))
   (le_trans (by simpa using add_le_add hx₀ hy₀) (B.qY x₀ y₀)) ?_
  rw [show x*y - x₀ * y₀ = (x - x₀)*y+x₀ * (y - y₀) by noncomm_ring]
  refine le_trans (le_min ?_ ?_) (B.qX _ _)
  · exact le_trans (by simpa [add_right_comm] using add_le_add hdx hy) (B.qY _ _)
  · exact le_trans (by simpa [add_assoc] using add_le_add hx₀ hdy) (B.qY _ _)
 rw [hC,B.v0 m hx hx₀ hdx,B.v0 n hy hy₀ hdy]
 have hD : ∀ (t:ℕ) (S:FS (Fin B.d→ℕ)) (f:(Fin B.d→ℕ)→IA p U),(∀ α ∈ S,(t:ℕ∞)≤B.val (f α))→B.sym t (∑ α ∈ S,f α) = ∑ α ∈ S,B.sym t (f α):=by
  intro t S f hf
  induction S using induction_on with
  | empty=>simp [B.v6]
  | insert a S hnot ih =>
   have hS : (t:ℕ∞)≤B.val (∑ α ∈ S,f α):=by
    clear hnot ih
    have hS' : ∀ c∈S,(t:ℕ∞)≤B.val (f c):=fun c hc=>hf c (Finset.mem_insert_of_mem hc)
    clear hf
    induction S using induction_on with
    | empty=>simp [(B.qT _).mpr rfl]
    | insert b S' hnot' ih' =>
     rw [sum_insert hnot']
     exact le_trans (le_min (hS' b (by simp))
      (ih' fun c hc=>hS' c (Finset.mem_insert_of_mem hc))) (B.qX _ _)
   rw [sum_insert hnot,B.v8 t (hf a (by simp)) hS,ih (fun c hc=>hf c (Finset.mem_insert_of_mem hc)),sum_insert hnot]
 have hfx : ∀ α,(m:ℕ∞)≤B.val (B.coeff x α • fG p B.u α):=fun α => by
  rw [B.v3,B.v4]; exact (B.qW m x).mp hx α
 have hfy : ∀ β,(n:ℕ∞)≤B.val (B.coeff y β • fG p B.u β):=fun β => by
  rw [B.v3,B.v4]; exact (B.qW n y).mp hy β
 dsimp only [x₀,y₀]
 rw [sum_mul,hD (m+n) _ _ fun α _ => by
  rw [mul_sum]
  clear hD
  induction (fF B.d (n+1)) using induction_on with
  | empty=>simp [(B.qT _).mpr rfl]
  | insert b S hnot ih =>
   rw [sum_insert hnot]
   exact le_trans (le_min (le_trans (by simpa using add_le_add (hfx α) (hfy b))
    (B.qY _ _)) ih) (B.qX _ _)]
 rw [hD m _ _ fun α _ => hfx α,hD n _ _ fun β _ => hfy β,sum_mul]
 refine sum_congr rfl fun α _ => ?_
 rw [mul_sum,mul_sum,hD (m+n) _ _ fun β _ =>
  le_trans (by simpa using add_le_add (hfx α) (hfy β)) (B.qY _ _)]
 exact sum_congr rfl fun β _ =>
  hJ α β _ _ ((B.qW m x).mp hx α) ((B.qW n y).mp hy β)
lemma f0.val_mul {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x y : IA p U) : B.val (x*y)=B.val x+B.val y:=by
 by_cases hx : x=0
 · simp [hx,(B.qT _).mpr rfl]
 by_cases hy : y=0
 · simp [hy,(B.qT _).mpr rfl]
 obtain ⟨m,hm⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hx)
 obtain ⟨n,hn⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hy)
 have hxm : (m:ℕ∞)≤B.val x:=le_of_eq hm
 have hyn : (n:ℕ∞)≤B.val y:=le_of_eq hn
 have hsx : B.sym m x≠0:=fun h0=>by
  have:=(B.qQ m hxm).mp h0; rw [← hm,Nat.cast_le] at this; omega
 have hsy : B.sym n y≠0:=fun h0=>by
  have:=(B.qQ n hyn).mp h0; rw [← hn,Nat.cast_le] at this; omega
 have hA : B.sym (m+n) (x*y)≠0:=by
  rw [B.va hxm hyn]; exact mul_ne_zero hsx hsy
 have hge : ((m+n:ℕ):ℕ∞)≤B.val (x*y):=by
  simpa [← hm,← hn] using B.qY x y
 have hB : ¬ ((m+n+1:ℕ):ℕ∞)≤B.val (x*y) :=
  fun h1=>hA ((B.qQ (m+n) hge).mpr h1)
 rw [← hm,← hn,← Nat.cast_add]
 apply le_antisymm _ hge
 by_contra hlt; push Not at hlt
 exact hB ((by cases hb : B.val (x*y) with | top=>exact le_top | coe t=>rw [hb] at hlt; exact_mod_cast succ_le_of_lt (WithTop.coe_lt_coe.mp hlt)))
lemma gY {U:Type u} [Gp U] [TS U] [TG U]
  (hU : IU p U) : ID (IA p U):=by
 let B:=f0.qZ p hU
 have : Nontrivial (IA p U):=⟨⟨1,0,fun h=>by
   have:=congrArg B.val h
   rw [B.val_one,(B.qT _).mpr rfl] at this
   exact ENat.natCast_ne_top 0 this⟩⟩
 suffices h : NoZeroDivisors (IA p U) from @NoZeroDivisors.to_isDomain _ _ _ h
 refine ⟨fun {x y} hxy => ?_⟩
 by_contra hnot; push Not at hnot
 obtain ⟨hx,hy⟩:=hnot
 have hv:=congrArg B.val hxy
 rw [B.val_mul,(B.qT _).mpr rfl] at hv
 obtain ⟨m,hm⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hx)
 obtain ⟨n,hn⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hy)
 rw [← hm,← hn,← Nat.cast_add] at hv
 exact ENat.natCast_ne_top (m+n) hv
def kK {d:ℕ} (e:Option (Fin d) →₀ ℕ):ℕ:=3*e none + ∑ j:Fin d,e (some j)
lemma q1 {d:ℕ} (e₁ e₂ : Option (Fin d) →₀ ℕ) :
  kK (e₁ + e₂)=kK e₁ + kK e₂:=by
 simp only [kK,Finsupp.add_apply,sum_add_distrib]; ring
lemma qq {d:ℕ} (q:ℕ) (α:Fin d→ℕ) :
 kK (ks q α)=3*q + ∑ j,α j:=rfl
def fK {d:ℕ} (m:ℕ)
  (f:MP (Option (Fin d)) (ZM p)) :
  MP (Option (Fin d)) (ZM p):=by
 classical
 exact ∑ e∈f.support with kK e=m,monomial e (MvPolynomial.coeff e f)
lemma kS {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U] [TS U]
  [TG U] (B:f0 p U) (m:ℕ) (x:IA p U) :
  fK p m (B.sym m x)=B.sym m x:=by
 classical
 have hA : ∀ e∈(B.sym m x).support,kK e=m:=fun e he=>by
  rw [mem_support_iff] at he
  unfold f0.sym at he
  rw [coeff_sum] at he
  obtain ⟨α,_,hα⟩:=Finset.exists_ne_zero_of_sum_ne_zero he
  split_ifs at hα with hc
  ·
   rw [coeff_monomial] at hα
   split_ifs at hα with heq
   · subst heq; rw [qq]; omega
   · exact absurd rfl hα
  · simp at hα
 unfold fK
 rw [Finset.filter_true_of_mem hA]
 ext e
 rw [coeff_sum]
 simp only [coeff_monomial]
 rw [sum_ite_eq']
 split_ifs with h
 · rfl
 · exact (notMem_support_iff.mp h).symm
lemma lO {d:ℕ} (k ms:ℕ) (hk : ms≤k)
  (g f : MP (Option (Fin d)) (ZM p))
  (hf : ∀ e∈f.support,kK e=ms) :
  fK p k (g*f)=fK p (k - ms) g*f:=by
 classical
 have hA : ∀ (h:MP (Option (Fin d)) (ZM p)),h = ∑ e∈h.support,monomial e (MvPolynomial.coeff e h):=fun h=>by
  ext e; rw [coeff_sum]; simp only [coeff_monomial,sum_ite_eq']
  split_ifs with hm; · rfl
  · exact notMem_support_iff.mp hm
 have hD : ∀ (m:ℕ) (a b : MP (Option (Fin d)) (ZM p)),fK p m (a+b)=fK p m a+fK p m b:=fun m a b=>by
  ext e; simp only [fK,coeff_add,coeff_sum,coeff_monomial,sum_ite_eq',mem_filter,mem_support_iff]
  by_cases hw : kK e=m
  ·
   simp only [hw,and_true]
   by_cases ha : MvPolynomial.coeff e a=0 <;>
    by_cases hb : MvPolynomial.coeff e b=0 <;>
    by_cases hab : MvPolynomial.coeff e a+MvPolynomial.coeff e b=0 <;>
    simp [ha,hb,hab]
  · simp [hw]
 have hC : ∀ {ι : Type} (m:ℕ) (S:FS ι)
   (F : ι → MP (Option (Fin d)) (ZM p)),
   fK p m (∑ i∈S,F i) = ∑ i∈S,fK p m (F i):=fun m S F=>by
  induction S using induction_on with
  | empty=>simp [fK]
  | insert i S hnot ih=>rw [sum_insert hnot,hD,ih,sum_insert hnot]
 have hE : ∀ (m:ℕ) (e:Option (Fin d) →₀ ℕ) (r:ZM p),fK p m (monomial e r) =
    if kK e=m then monomial e r else 0:=fun m e r=>by
  by_cases hr : r=0
  · simp [hr,fK]
  ·
   unfold fK
   rw [support_monomial,if_neg hr]
   by_cases hw : kK e=m
   ·
    rw [filter_singleton,if_pos hw,sum_singleton,coeff_monomial,if_pos rfl,if_pos hw]
   · rw [filter_singleton,if_neg hw,sum_empty,if_neg hw]
 have hF : g*f = ∑ i∈g.support,monomial i (MvPolynomial.coeff i g) * ∑ j∈f.support,monomial j (MvPolynomial.coeff j f):=by
  conv_lhs=>rw [hA g,hA f]
  rw [sum_mul]
 have hB : fK p k (g*f) = ∑ i∈g.support,fK p k (monomial i (MvPolynomial.coeff i g)*f):=by
  have : g*f = ∑ i∈g.support,monomial i (MvPolynomial.coeff i g)*f:=by
   conv_lhs=>rw [hA g]
   rw [sum_mul]
  rw [this]; exact @hC (Option (Fin d) →₀ ℕ) k g.support (fun i=>monomial i (MvPolynomial.coeff i g)*f)
 rw [hB]
 conv_rhs=>rw [fK,sum_filter,sum_mul]
 refine sum_congr rfl fun e₁ _ => ?_
 have hfs : monomial e₁ (MvPolynomial.coeff e₁ g)*f = ∑ e₂ ∈ f.support,monomial e₁ (MvPolynomial.coeff e₁ g)*monomial e₂ (MvPolynomial.coeff e₂ f):=by
  conv_lhs=>rw [hA f]
  rw [mul_sum]
 conv_lhs=>rw [hfs]
 rw [@hC (Option (Fin d) →₀ ℕ) k f.support (fun e₂ => monomial e₁ (MvPolynomial.coeff e₁ g)*monomial e₂ (MvPolynomial.coeff e₂ f))]
 split_ifs with hw₁
 ·
  conv_rhs=>rw [hA f,mul_sum]
  refine sum_congr rfl fun e₂ he₂ => ?_
  rw [monomial_mul,hE,if_pos (by rw [q1,hw₁,hf e₂ he₂]; omega)]
 ·
  rw [zero_mul]
  refine sum_eq_zero fun e₂ he₂ => ?_
  rw [monomial_mul,hE,if_neg (by
   rw [q1,hf e₂ he₂]; intro h; apply hw₁; omega)]
lemma f0.qR {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (m:ℕ)
  (g:MP (Option (Fin B.d)) (ZM p))
  (hg : ∀ e∈g.support,kK e=m) :
  ∃ a : IA p U,(m:ℕ∞)≤B.val a∧B.sym m a=g:=by
 classical
 let term : (Option (Fin B.d) →₀ ℕ)→IA p U:=fun e =>
  (((MvPolynomial.coeff e g).val:ℤ_[p])*(p:ℤ_[p])^(e none)) •
   fG p B.u (fun j=>e (some j))
 refine ⟨∑ e∈g.support,term e,?_,?_⟩
 ·
  have hB : ∀ e∈g.support,(m:ℕ∞)≤B.val (term e):=fun e he=>by
   dsimp only [term]
   rw [B.v3,B.v4,gJ]
   have h1 : ((e none:ℕ):ℕ∞)≤fj p ((MvPolynomial.coeff e g).val:ℤ_[p])+fj p ((p:ℤ_[p])^(e none)):=by
    rw [← gJ,fd]; exact dvd_mul_left _ _
   have hwt : 3*e none + ∑ j,e (some j)=m:=hg e he
   calc
    (m:ℕ∞)=3*((e none:ℕ):ℕ∞)+((∑ j,e (some j):ℕ):ℕ∞):=by
      exact_mod_cast hwt.symm
    _ ≤ _:=add_le_add (mul_le_mul' le_rfl h1) le_rfl
  have hD : ∀ S : FS (Option (Fin B.d) →₀ ℕ),(∀ e∈S,(m:ℕ∞)≤B.val (term e))→(m:ℕ∞)≤B.val (∑ e∈S,term e):=fun S =>
   induction_on S (fun _ => by simp [(B.qT _).mpr rfl])
    fun e S hnot ih hS=>by
     rw [sum_insert hnot]
     exact le_trans (le_min_iff.mpr ⟨hS e (by simp),ih fun e' he'=>hS e' (Finset.mem_insert_of_mem he')⟩) (B.qX _ _)
  exact hD g.support hB
 ·
  have hA : ∀ e∈g.support,(m:ℕ∞)≤B.val (term e)∧B.sym m (term e)=monomial e (MvPolynomial.coeff e g):=fun e he=>by
   have hwt : m=3*e none + ∑ j,e (some j):=(hg e he).symm
   have hC : ks (e none) (fun j=>e (some j))=e:=by ext o; cases o <;> rfl
   refine ⟨?_,?_⟩
   ·
    dsimp only [term]; rw [B.v3,B.v4]
    have h1 : ((e none:ℕ):ℕ∞)≤fj p (((MvPolynomial.coeff e g).val:ℤ_[p])*(p:ℤ_[p])^e none):=(fd p _ _).mpr (dvd_mul_left _ _)
    calc
     (m:ℕ∞)=3*((e none:ℕ):ℕ∞)+((∑ j,e (some j):ℕ):ℕ∞):=by
       exact_mod_cast hwt
     _ ≤ _:=add_le_add (mul_le_mul' le_rfl h1) le_rfl
   ·
    dsimp only [term]; conv_lhs=>rw [hwt]
    rw [B.qU,hC,map_natCast,ZMod.natCast_zmod_val]
  have hE : ∀ S : FS (Option (Fin B.d) →₀ ℕ),S ⊆ g.support→(m:ℕ∞)≤B.val (∑ e∈S,term e)∧B.sym m (∑ e∈S,term e) = ∑ e∈S,monomial e (MvPolynomial.coeff e g):=fun S=>by
   induction S using induction_on with
   | empty=>intro _; exact ⟨by simp [(B.qT _).mpr rfl],by simp [B.v6]⟩
   | insert e S hnot ih =>
    intro hF
    obtain ⟨hvS,hsS⟩:=ih (le_trans (Finset.subset_insert e S) hF)
    obtain ⟨hve,hse⟩:=hA e (hF (by simp))
    refine ⟨by
     rw [sum_insert hnot]; exact le_trans (le_min hve hvS) (B.qX _ _),
     by rw [sum_insert hnot,B.v8 m hve hvS,hse,hsS,sum_insert hnot]⟩
  rw [(hE g.support (Finset.Subset.refl _)).2]
  ext e; rw [coeff_sum]; simp only [coeff_monomial,sum_ite_eq']
  split_ifs with hm; · rfl
  · exact (notMem_support_iff.mp hm).symm
lemma fT {U:Type u} [Gp U] [TS U]
  [TG U] (hU : IU p U) :
  IsNoetherianRing (IA p U):=by
 classical
 let B:=f0.qZ p hU
 rw [isNoetherianRing_iff_ideal_fg]
 intro I
 let S : Set (MP (Option (Fin B.d)) (ZM p)) :=
  {f | ∃ (m:ℕ) (x:IA p U),x∈I∧(m:ℕ∞)≤B.val x∧f=B.sym m x}
 have : IsNoetherianRing (MP (Option (Fin B.d)) (ZM p)):=inferInstance
 have hJfg : (Ideal.span S).FG:=noetherian (Ideal.span S)
 obtain ⟨F,hFsub,hFspan⟩ : ∃ F : FS (MP (Option (Fin B.d)) (ZM p)),(F:Set _) ⊆ S∧Ideal.span (F:Set _)=Ideal.span S:=by
  obtain ⟨T,hT⟩:=hJfg
  have hP : ∀ t∈T,∃ G : FS (MP (Option (Fin B.d)) (ZM p)),(G:Set _) ⊆ S∧t∈Ideal.span (G:Set _):=fun t ht=>by
   have htS : t∈Ideal.span S:=hT ▸ Ideal.subset_span ht
   exact span_induction
    (fun s hs=>⟨{s},by simpa using hs,Ideal.subset_span (by simp)⟩)
    ⟨∅,by simp,Submodule.zero_mem _⟩
    (fun _ _ _ _ ⟨Ga,hGa,ha⟩ ⟨Gb,hGb,hb⟩ =>
     ⟨Ga ∪ Gb,by
      simp [Set.union_subset_iff,hGa,hGb],
      add_mem (Ideal.span_mono (by simp) ha) (Ideal.span_mono (by simp) hb)⟩)
    (fun r _ _ ⟨Ga,hGa,ha⟩ => ⟨Ga,hGa,Ideal.mul_mem_left _ r ha⟩) htS
  choose G hGS htG using hP
  let G₀:=T.attach.biUnion fun t=>G t.1 t.2
  have hG₀S : (G₀ : Set _) ⊆ S:=by
   intro f hf
   simp only [G₀,Finset.mem_coe,Finset.mem_biUnion,Finset.mem_attach,true_and,Subtype.exists] at hf
   obtain ⟨t,ht,hft⟩:=hf; exact hGS t ht hft
  refine ⟨G₀,hG₀S,le_antisymm (Ideal.span_mono hG₀S) ?_⟩
  rw [← hT,Ideal.span_le]
  intro t ht
  refine Ideal.span_mono (fun f hf => ?_) (htG t ht)
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨t,ht⟩,Finset.mem_attach _ _,hf⟩)
 let l:=F.card
 let fe:Fin l ≃ F:=(Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
 have hL : ∀ i:Fin l,∃ (m:ℕ) (x:IA p U),x∈I∧(m:ℕ∞)≤B.val x∧(fe i).1=B.sym m x :=
  fun i=>hFsub (fe i).2
 choose ms xs hxsI hxsv hxsym using hL
 refine ⟨univ.image xs,le_antisymm ?_ ?_⟩
 ·
  rw [Ideal.span_le]; intro y hy
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy; exact hxsI i
 ·
  have hN : ∀ (k:ℕ) (y:IA p U),y∈I→(k:ℕ∞)≤B.val y → ∃ a:Fin l→IA p U,(∀ i,if ms i≤k then ((k - ms i:ℕ):ℕ∞)≤B.val (a i) else a i=0)∧((k+1:ℕ):ℕ∞)≤B.val (y - ∑ i:Fin l,a i*xs i):=by
   intro k y hyI hyv
   have hD : B.sym k y∈Ideal.span (F:Set _):=by
    rw [hFspan]; exact Ideal.subset_span ⟨k,y,hyI,hyv,rfl⟩
   have hB : ∃ g:Fin l→MP (Option (Fin B.d)) (ZM p),B.sym k y = ∑ i:Fin l,g i*B.sym (ms i) (xs i):=by
    refine span_induction
     (fun f hf=>⟨Pi.single (fe.symm ⟨f,hf⟩) 1,by
      simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
      exact hxsym (fe.symm ⟨f,hf⟩) |>.symm.trans (by simp) |>.symm⟩)
     ⟨0,by simp⟩
     (fun _ _ _ _ ⟨g₁,hg₁⟩ ⟨g₂,hg₂⟩ =>
      ⟨g₁ + g₂,by simp [hg₁,hg₂,add_mul,sum_add_distrib]⟩)
     (fun r _ _ ⟨g₁,hg₁⟩ =>
      ⟨fun i=>r*g₁ i,by simp [hg₁,mul_sum,mul_assoc]⟩) hD
   obtain ⟨g,hg⟩:=hB
   have hlift : ∀ i:Fin l,∃ ai : IA p U,(if ms i≤k then ((k - ms i:ℕ):ℕ∞)≤B.val ai else ai=0)∧(k:ℕ∞)≤B.val (ai*xs i)∧B.sym k (ai*xs i)=fK p k (g i*B.sym (ms i) (xs i)):=fun i=>by
    by_cases hik : ms i≤k
    ·
     have hH : ∀ e∈(fK p (k - ms i) (g i)).support,kK e=k - ms i:=by
      intro e he; rw [mem_support_iff] at he
      unfold fK at he
      rw [coeff_sum] at he
      obtain ⟨e',he',hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero he
      rw [coeff_monomial] at hne
      by_cases hee : e'=e
      · subst hee; exact (mem_filter.mp he').2
      · exact absurd (if_neg hee) hne
     have hI : ∀ e∈(B.sym (ms i) (xs i)).support,kK e=ms i:=by
      intro e he
      have hls:=kS B (ms i) (xs i)
      rw [mem_support_iff,← hls] at he
      unfold fK at he
      rw [coeff_sum] at he
      obtain ⟨e',he',hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero he
      rw [coeff_monomial] at hne
      by_cases hee : e'=e
      · subst hee; exact (mem_filter.mp he').2
      · exact absurd (if_neg hee) hne
     obtain ⟨ai,haiv,hais⟩:=B.qR (k - ms i) _ hH
     have hkv : (k:ℕ∞)≤B.val (ai*xs i):=by
      rw [B.val_mul]
      calc
       (k:ℕ∞)=((k - ms i:ℕ):ℕ∞)+((ms i:ℕ):ℕ∞):=by
         exact_mod_cast (Nat.sub_add_cancel hik).symm
       _ ≤ _:=add_le_add haiv (hxsv i)
     refine ⟨ai,by rw [if_pos hik]; exact haiv,hkv,?_⟩
     rw [lO p k (ms i) hik _ _ hI,← hais]; symm; rw [show k=(k - ms i)+ms i by omega,B.va haiv (hxsv i),Nat.add_sub_cancel]
    ·
     refine ⟨0,by simp [hik],by simp [(B.qT _).mpr rfl],?_⟩
     rw [zero_mul,B.v6]; symm
     have hI : ∀ e∈(B.sym (ms i) (xs i)).support,kK e=ms i:=by
      intro e he
      have:=kS B (ms i) (xs i)
      rw [mem_support_iff] at he; rw [← this] at he
      simp only [fK,coeff_sum,coeff_monomial,sum_ite_eq',mem_filter] at he
      split_ifs at he with h; · exact h.2
      · exact absurd rfl he
     unfold fK
     refine sum_eq_zero fun e he => ?_
     exfalso
     obtain ⟨hes,hew⟩:=mem_filter.mp he
     rw [mem_support_iff,MvPolynomial.coeff_mul] at hes
     obtain ⟨⟨e₁,e₂⟩,h12,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hes
     have he₂s : e₂ ∈ (B.sym (ms i) (xs i)).support:=mem_support_iff.mpr (right_ne_zero_of_mul hne)
     have : e₁ + e₂ = e:=Finset.mem_antidiagonal.mp h12
     rw [← this,q1,hI e₂ he₂s] at hew; omega
   choose a ha_bd ha_kv ha_sym using hlift
   refine ⟨a,ha_bd,?_⟩
   have hJ : (k:ℕ∞)≤B.val (∑ i:Fin l,a i*xs i)∧B.sym k (∑ i:Fin l,a i*xs i) = ∑ i:Fin l,fK p k (g i*B.sym (ms i) (xs i)):=by
    have hS : ∀ T : FS (Fin l),(k:ℕ∞)≤B.val (∑ i∈T,a i*xs i)∧B.sym k (∑ i∈T,a i*xs i) = ∑ i∈T,fK p k (g i*B.sym (ms i) (xs i)):=fun T=>by
     induction T using induction_on with
     | empty=>exact ⟨by simp [(B.qT _).mpr rfl],by simp [B.v6]⟩
     | insert i T hnot ih =>
      have hv1 : (k:ℕ∞)≤B.val (∑ j∈insert i T,a j*xs j):=by
       rw [sum_insert hnot]
       exact le_trans (le_min (ha_kv i) ih.1) (B.qX _ _)
      refine ⟨hv1,
       by rw [sum_insert hnot,B.v8 k (ha_kv i) ih.1,ha_sym i,ih.2,sum_insert hnot]⟩
    exact hS univ
   have hF : (k:ℕ∞)≤B.val (y - ∑ i,a i*xs i):=by
    rw [sub_eq_add_neg]
    exact le_trans (le_min hyv (by rw [B.v7]; exact hJ.1)) (B.qX _ _)
   rw [← B.qQ k hF,sub_eq_add_neg,B.v8 k hyv (by rw [B.v7]; exact hJ.1),B.v9 k hJ.1,hJ.2,← sub_eq_add_neg,sub_eq_zero]
   conv_lhs=>rw [← kS B k y,hg]
   have hE : ∀ T : FS (Fin l),fK p k (∑ i∈T,g i*B.sym (ms i) (xs i)) = ∑ i∈T,fK p k (g i*B.sym (ms i) (xs i)):=fun T=>by
    induction T using induction_on with
    | empty=>simp [fK]
    | insert i T hnot ih =>
     rw [sum_insert hnot,sum_insert hnot,← ih]
     ext e; simp only [fK,coeff_add,coeff_sum,coeff_monomial,sum_ite_eq',mem_filter,mem_support_iff]
     set A:=MvPolynomial.coeff e (g i*B.sym (ms i) (xs i))
     set C:=MvPolynomial.coeff e (∑ x∈T,g x*B.sym (ms x) (xs x))
     by_cases hw : kK e=k
     ·
      split_ifs <;> simp_all
     · simp [hw]
   exact hE univ
  choose aStep haStep_bd haStep_rem using hN
  intro x hxI
  let state : ∀ k:ℕ,{y:IA p U // y∈I∧(k:ℕ∞)≤B.val y}:=Nat.rec ⟨x,hxI,by
    simp⟩ fun k st =>
    let a:=aStep k st.1 st.2.1 st.2.2
    ⟨st.1 - ∑ i:Fin l,a i*xs i,I.sub_mem st.2.1 (sum_mem fun i _ => I.mul_mem_left (a i) (hxsI i)),haStep_rem k st.1 st.2.1 st.2.2⟩
  let aSeq:Fin l→ℕ→IA p U :=
   fun i k=>aStep k (state k).1 (state k).2.1 (state k).2.2 i
  have hK : ∀ i:Fin l,fR p (aSeq i):=fun i N r=>by
   obtain ⟨k₀,hk₀⟩:=fw B.hU.1 N
   have : Fn (U⧸(f5 B.hU k₀).1):=f2 B.hU.1 (f5 B.hU k₀)
   let C:=3*r+r*p^(B.d*k₀)
   refine ⟨C+ms i,fun k hk q => ?_⟩
   have hbd:=haStep_bd k (state k).1 (state k).2.1 (state k).2.2 i
   rw [if_pos (by omega : ms i≤k)] at hbd
   have hwf : aSeq i k∈fh B C:=(fk B C _).mpr
     (le_trans (by exact_mod_cast (by omega : C≤k - ms i)) hbd)
   let _ : FT (U⧸(f5 B.hU k₀).1):=@Fintype.ofFinite _ (f2 B.hU.1 (f5 B.hU k₀))
   have hac:=congrArg (fun f : MA ℤ_[p] (U⧸N.1)=>f.coeff q)
    ((aSeq i k).2 (f5 B.hU k₀) N hk₀)
   rw [← hac,fx p (f5 B.hU k₀) N hk₀]
   exact dvd_sum fun q₁ _ => kr B k₀ r hwf q₁
  let A:Fin l→IA p U:=fun i=>g3 p B.hU.1 (aSeq i) (hK i)
  have hV : x = ∑ i:Fin l,A i*xs i:=by
   have hQ : ∀ M:ℕ,x - ∑ i:Fin l,(∑ k∈range M,aSeq i k)*xs i=(state M).1:=fun M=>by
    induction M with
    | zero=>simp [state]
    | succ M ih =>
     have : ∑ i:Fin l,(∑ k∈range (M+1),aSeq i k)*xs i=(∑ i:Fin l,(∑ k∈range M,aSeq i k)*xs i) + ∑ i:Fin l,aSeq i M*xs i:=by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [sum_range_succ,add_mul]
     rw [this,sub_add_eq_sub_sub,ih]
   refine sE (funext fun N=>MonoidAlgebra.ext (Finsupp.ext fun q => ?_))
   have ht1 : Filter.Tendsto
     (fun M:ℕ=>((∑ i:Fin l,(∑ k∈range M,aSeq i k)*xs i).1 N).coeff q)
     Filter.atTop (nhds (((∑ i:Fin l,A i*xs i).1 N).coeff q)):=by
    have hfn : ∀ (f:Fin l→IA p U),((∑ i:Fin l,f i).1 N).coeff q = ∑ i:Fin l,((f i).1 N).coeff q:=fun f=>by
     have : ∀ T : FS (Fin l),((∑ i∈T,f i).1 N).coeff q = ∑ i∈T,((f i).1 N).coeff q:=fun T=>by
      induction T using induction_on with
      | empty=>rfl
      | insert i T hnot ih =>
       rw [sum_insert hnot,sum_insert hnot]; exact congrArg (_ + ·) ih
     exact this univ
    simp_rw [hfn]
    refine tendsto_finsetSum _ fun i _ => ?_
    have hmr:=l9 p B.hU.1 (aSeq i) (hK i) (xs i)
    dsimp only [A]
    rw [← hmr]
    have:=g2 p B.hU.1 (fun k=>aSeq i k*xs i)
     (jL p (hK i) (xs i)) N q
    simpa [sum_mul] using this
   have ht2 : Filter.Tendsto
     (fun M:ℕ=>((x - ∑ i:Fin l,(∑ k∈range M,aSeq i k)*xs i).1 N).coeff q)
     Filter.atTop (nhds 0):=by
    simp_rw [hQ]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r,hr⟩:=exists_pow_lt_of_lt_one hε
     (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1:ℝ) < p))
    have hpr : (p:ℝ)^(-(r:ℤ)) < ε:=by rwa [zpow_neg,zpow_natCast,← inv_pow]
    obtain ⟨k₀,hk₀⟩:=fw B.hU.1 N
    have : Fn (U⧸(f5 B.hU k₀).1):=f2 B.hU.1 (f5 B.hU k₀)
    refine ⟨3*r+r*p^(B.d*k₀),fun M hM => ?_⟩
    rw [dist_zero_right]
    have hdvd : (p:ℤ_[p])^r ∣ (((state M).1).1 N).coeff q:=by
     let _ : FT (U⧸(f5 B.hU k₀).1):=@Fintype.ofFinite _ (f2 B.hU.1 (f5 B.hU k₀))
     have hR:=congrArg (fun f : MA ℤ_[p] (U⧸N.1)=>f.coeff q)
      (((state M).1).2 (f5 B.hU k₀) N hk₀)
     rw [← hR,fx p (f5 B.hU k₀) N hk₀]
     refine dvd_sum fun q₁ _ => kr B k₀ r ?_ q₁
     exact (fk B _ _).mpr
      (le_trans (by exact_mod_cast hM) (state M).2.2)
    exact lt_of_le_of_lt
     ((norm_le_pow_iff_mem_span_pow _ r).mpr (mem_span_singleton.mpr hdvd)) hpr
   have ht3:=ht2.add ht1
   simp only [zero_add] at ht3
   have hO : ∀ M,((x - ∑ i,(∑ k∈range M,aSeq i k)*xs i).1 N).coeff q+((∑ i,(∑ k∈range M,aSeq i k)*xs i).1 N).coeff q=(x.1 N).coeff q:=fun M=>by
    change (((x - _) + _).1 N).coeff q = _; rw [sub_add_cancel]
   simp_rw [hO] at ht3
   exact tendsto_nhds_unique tendsto_const_nhds ht3
  rw [hV]
  exact sum_mem fun i _ =>
   Ideal.mul_mem_left _ (A i) (Ideal.subset_span (Finset.mem_image_of_mem xs (mem_univ i)))
lemma j5 {R:Type u} [Ring R] [ID R] [IsNoetherianRing R]
  (r:R) (s:NZ R) :
  ∃ (s' : NZ R) (r' : R),(s' : R)*r=r'*(s:R):=by
 have hs : (s:R)≠0:=ne_zero s.2
 by_cases hr : r=0
 · exact ⟨1,0,by simp [hr]⟩
 ·
  classical
  let L:ℕ→Ideal R:=fun n =>
   Ideal.span ((range n).image (fun j=>r*(s:R)^j) : Set R)
  have hB : Monotone L:=fun n₁ n₂ h =>
   Ideal.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono h)))
  obtain ⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨L,hB⟩
  have hD : r*(s:R)^n∈L n:=by
   have hLn : L (n+1)=L n:=(hn (n+1) (le_succ n)).symm
   rw [← hLn]
   exact Ideal.subset_span (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_succ_self n),rfl⟩))
  have hC : ∃ c:ℕ→R,r*(s:R)^n = ∑ j∈range n,c j*(r*(s:R)^j):=by
   refine span_induction
    (fun x hx=>by
     classical
     obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
     exact ⟨fun i=>if i=j then 1 else 0,by
      simp [ite_mul,sum_ite_eq',mem_range.mp hj]⟩)
    ⟨0,by simp⟩
    (fun _ _ _ _ ⟨c₁,h₁⟩ ⟨c₂,h₂⟩ =>
     ⟨fun j=>c₁ j+c₂ j,by simp [h₁,h₂,add_mul,sum_add_distrib]⟩)
    (fun a _ _ ⟨c₁,h₁⟩ =>
     ⟨fun j=>a*c₁ j,by simp [h₁,mul_sum,mul_assoc]⟩) hD
  obtain ⟨c,hc⟩:=hC
  have hex : ∃ j:ℕ,j < n∧c j≠0:=by
   by_contra hall; push Not at hall
   rw [sum_eq_zero fun j hj=>by rw [hall j (mem_range.mp hj),zero_mul]] at hc
   exact mul_ne_zero hr (pow_ne_zero n hs) hc
  classical
  let j₀:=Nat.find hex
  obtain ⟨hj₀lt,hcj₀⟩:=Nat.find_spec hex
  have hE : ∀ j < j₀,c j=0:=fun j hj =>
   by_contra fun hne=>Nat.find_min hex hj ⟨lt_trans hj hj₀lt,hne⟩
  have hA : ∑ j∈range n,c j*(r*(s:R)^j)=c j₀ * (r*(s:R)^j₀) + ∑ j∈Finset.Ico (j₀ + 1) n,c j*(r*(s:R)^j):=by
   rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hj₀lt),sum_eq_zero fun j hj=>by rw [hE j (mem_range.mp hj),zero_mul],zero_add,← Finset.add_sum_erase _ _ (Finset.left_mem_Ico.mpr hj₀lt)]
   congr 2; ext j; simp only [Finset.mem_erase,Finset.mem_Ico]; omega
  rw [hA] at hc
  let r' : R:=r*(s:R)^(n - j₀ - 1) -
   ∑ j∈Finset.Ico (j₀ + 1) n,c j*r*(s:R)^(j - j₀ - 1)
  have hF : (c j₀ * r)*(s:R)^j₀ = (r'*(s:R))*(s:R)^j₀:=by
   have hL : (c j₀ * r)*(s:R)^j₀ = c j₀ * (r*(s:R)^j₀):=by rw [mul_assoc]
   have hR : (r'*(s:R))*(s:R)^j₀ = r*(s:R)^n - ∑ j∈Finset.Ico (j₀ + 1) n,c j*(r*(s:R)^j):=by
    dsimp only [r']
    rw [sub_mul,sub_mul,sum_mul,sum_mul]
    congr 1
    ·
     simp only [mul_assoc,← pow_succ,← pow_add,
      show n - j₀ - 1+1+j₀ = n by omega]
    ·
     refine sum_congr rfl fun j hj => ?_
     have h1:=(Finset.mem_Ico.mp hj).1
     simp only [mul_assoc,← pow_succ,← pow_add,
      show j - j₀ - 1+1+j₀ = j by omega]
   rw [hL,hR,hc,add_sub_cancel_right]
  exact ⟨⟨c j₀,mem_nonZeroDivisors_of_ne_zero hcj₀⟩,r',mul_right_cancel₀ (pow_ne_zero j₀ hs) hF⟩
noncomputable abbrev oreSetOfNoetherianDomain (R:Type u) [Ring R] [ID R] [IsNoetherianRing R] :
  OreSet (NZ R) where
 ore_right_cancel _ _ s h:=⟨1,by simp [mul_right_cancel₀ (ne_zero s.2) h]⟩
 oreNum r s:=(j5 r s).choose_spec.choose
 oreDenom r s:=(j5 r s).choose
 ore_eq r s:=(j5 r s).choose_spec.choose_spec
lemma fP {R:Type u} [Ring R] [ID R]
  [OreSet (NZ R)] (r:R) (s:NZ R) :
  (r /ₒ s : OL (NZ R) R)=0↔r=0:=by
 constructor
 ·
  intro h
  rw [OreLocalization.zero_def,oreDiv_eq_iff] at h
  obtain ⟨u,v,hr,hs⟩:=h
  have hr0 : v*r=0:=by simpa [smul_def] using hr.symm
  have hs0 : v*(s:R)=(u:R):=by simpa [smul_def] using hs.symm
  have hv : v≠0:=fun hv0=>by
   rw [hv0,zero_mul] at hs0; exact ne_zero u.2 hs0.symm
  exact (mul_eq_zero.mp hr0).resolve_left hv
 · rintro rfl; exact zero_oreDiv' s
noncomputable abbrev divisionRingOreDomain (R:Type u) [Ring R] [ID R]
  [OreSet (NZ R)] :
  DR (OL (NZ R) R):=by
 classical
 have hA : ∀ q : OL (NZ R) R,q≠0 → ∃ q',q*q'=1∧q'*q=1:=fun q=>by
  refine ind (fun r s hne => ?_) q
  have hr : r≠0:=mt (fP r s).mpr hne
  let sr : NZ R:=⟨r,mem_nonZeroDivisors_of_ne_zero hr⟩
  refine ⟨(s:R) /ₒ sr,?_,?_⟩
  ·
   rw [oreDiv_mul_oreDiv]
   have heq:=ore_eq r sr
   have h1 : oreNum r sr=(oreDenom r sr : R):=mul_right_cancel₀ hr heq.symm
   rw [h1,← coe_mul]
   have hB : (1:OL (NZ R) R)=1 /ₒ 1:=one_def
   rw [hB]
   simpa [smul_def] using
    (expand' (1:R) (1:NZ R)
     (oreDenom r sr*s)).symm
  ·
   rw [oreDiv_mul_oreDiv]
   have heq:=ore_eq (s:R) s
   have h1 : oreNum (s:R) s=(oreDenom (s:R) s : R):=mul_right_cancel₀ (ne_zero s.2) heq.symm
   rw [h1]
   have hsr : r=(sr : R):=rfl
   have hB : (1:OL (NZ R) R)=1 /ₒ 1:=one_def
   rw [hsr,← coe_mul,hB]
   simpa [smul_def] using
    (expand' (1:R) (1:NZ R)
     (oreDenom (s:R) s*sr)).symm
 have : Nontrivial (OL (NZ R) R):=⟨⟨1,0,fun h=>one_ne_zero ((fP (1:R) 1).mp (one_def.symm.trans h))⟩⟩
 exact DivisionRing.ofIsUnitOrEqZero fun q =>
  if h : q=0 then Or.inr h
  else Or.inl ⟨⟨q,(hA q h).choose,(hA q h).choose_spec.1,(hA q h).choose_spec.2⟩,rfl⟩
lemma fD {R:Type u} [Ring R] {S:SN R} [OreSet S]
  {M:Type v} [AG M] [Md R M]
  (hS : ∀ s : S,s.1∈NZ R) (m:M) (s:S) :
  (m /ₒ s : OL S M)=0 ↔ ∃ t : S,t.1•m=0:=by
 constructor
 ·
  intro h
  have hz : (0:OL S M)=(0:M) /ₒ (1:S):=OreLocalization.zero_def
  rw [hz,oreDiv_eq_iff] at h
  obtain ⟨u,v,hm,hs⟩:=h
  have hm0 : v•m=0:=by simpa [smul_def] using hm.symm
  have hs0 : v*(s:R)=(u:R):=by simpa [smul_def] using hs.symm
  let d : S:=oreDenom (s:R) u
  let n : R:=oreNum (s:R) u
  have hds : d.1*(s:R)=(n*v)*(s:R):=by
   rw [mul_assoc,hs0]; exact ore_eq (s:R) u
  have hA : d.1=n*v:=by
   have : (d.1 - n*v)*(s:R)=0:=by rw [sub_mul,hds,sub_self]
   exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hS s)).2 _ this)
  exact ⟨d,by rw [hA,mul_smul,hm0,smul_zero]⟩
 ·
  rintro ⟨t,ht⟩
  have hz : (0:OL S M)=(0:M) /ₒ (1:S):=OreLocalization.zero_def
  rw [hz,oreDiv_eq_iff]
  exact ⟨t*s,t.1,by simp [ht],by simp⟩
lemma jx {R:Type u} [Ring R] {S:SN R} [OreSet S]
  {ι : Type*} (F:FS ι) (s : ι → S) :
  ∃ (t:S) (c : ι → R),∀ i∈F,t.1=c i*(s i).1:=by
 classical
 induction F using induction_on with
 | empty=>exact ⟨1,fun _ => 1,fun _ h=>by simp at h⟩
 | insert i₀ F hnot ih =>
  obtain ⟨t₀,c₀,hc₀⟩:=ih
  let d:=oreDenom t₀.1 (s i₀)
  let n:=oreNum t₀.1 (s i₀)
  refine ⟨d*t₀,fun i=>if i=i₀ then n else d.1*c₀ i,fun i hi => ?_⟩
  rcases mem_insert.mp hi with hi0 | hiF
  · subst hi0; simp only [if_true,coe_mul]; exact ore_eq t₀.1 (s i)
  ·
   simp only [if_neg (fun h : i=i₀ => hnot (h ▸ hiF)),coe_mul]
   rw [hc₀ i hiF,mul_assoc]
def fX {R:Type u} [Ring R] {S:SN R} [OreSet S]
  {M:Type*} {N:Type*} [AG M] [Md R M] [AG N] [Md R N]
  (f:M →ₗ[R] N) :
  OL S M →ₗ[OL S R] OL S N where
 toFun:=OreLocalization.liftExpand (fun m s=>f m /ₒ s) fun m t s hts=>by
  rw [map_smul]; exact expand (f m) s t hts
 map_add' q₁ q₂:=by
  refine ind (fun m₁ s₁ => ind (fun m₂ s₂ => ?_) q₂) q₁
  simp only [oreDiv_add_oreDiv,OreLocalization.liftExpand_of,map_add,smul_def,map_smul]
 map_smul' a q:=by
  refine ind (fun r s₁ => ind (fun m s₂ => ?_) q) a
  simp only [RingHom.id_apply,oreDiv_smul_oreDiv,OreLocalization.liftExpand_of,map_smul]
lemma gw {R:Type u} [Ring R] {S:SN R} [OreSet S]
  {M:Type*} {N:Type*} [AG M] [Md R M] [AG N] [Md R N]
  (f:M →ₗ[R] N) (m:M) (s:S) :
  fX f (m /ₒ s)=f m /ₒ s:=by
 rfl
lemma kk {R:Type u} [Ring R] {S:SN R} [OreSet S]
  {M:Type*} {N:Type*} [AG M] [Md R M] [AG N] [Md R N]
  (hS : ∀ s : S,s.1∈NZ R) {f:M →ₗ[R] N}
  (hA : ∀ m : M,f m=0 → ∃ t : S,t.1•m=0) :
  Injective (fX (S:=S) f):=by
 rw [← LinearMap.ker_eq_bot,eq_bot_iff]
 intro q hq
 refine ind (fun m s hms => ?_) q hq
 rw [mem_ker,gw,fD hS] at hms
 obtain ⟨t,ht⟩:=hms
 rw [← map_smul] at ht
 obtain ⟨t',ht'⟩:=hA (t.1•m) ht
 rw [smul_smul] at ht'
 exact (fD hS m s).mpr ⟨t'*t,ht'⟩
lemma ld {R:Type u} [Ring R] {S:SN R} [OreSet S]
  {M:Type*} {N:Type*} [AG M] [Md R M] [AG N] [Md R N]
  {f:M →ₗ[R] N} (hcoker : ∀ n : N,∃ (t:S) (m:M),t.1•n=f m) :
  Surjective (fX (S:=S) f):=by
 intro q; refine ind (fun n s => ?_) q
 obtain ⟨t,m,htm⟩:=hcoker n
 refine ⟨m /ₒ (t*s),?_⟩
 rw [gw,← htm]
 simpa [smul_def] using (expand' n s t).symm
lemma lP {R:Type u} [Ring R] {S:SN R} [OreSet S]
  {M₁:Type*} {M₂:Type*} {M₃:Type*} [AG M₁] [Md R M₁]
  [AG M₂] [Md R M₂] [AG M₃] [Md R M₃]
  (hS : ∀ s : S,s.1∈NZ R)
  (f:M₁ →ₗ[R] M₂) (g:M₂ →ₗ[R] M₃)
  (hfg : ∀ x,g (f x)=0)
  (hex : ∀ y : M₂,g y=0 → ∃ (t:S) (x:M₁),t.1•y=f x) :
  LinearMap.range (fX (S:=S) f)=LinearMap.ker (fX (S:=S) g):=by
 apply le_antisymm
 ·
  rintro _ ⟨q,rfl⟩
  refine ind (fun x s => ?_) q
  simp [mem_ker,gw,hfg x,zero_oreDiv]
 ·
  intro q hq
  refine ind (fun y s hys => ?_) q hq
  rw [mem_ker,gw,fD hS] at hys
  obtain ⟨t₁,ht₁⟩:=hys
  rw [← map_smul] at ht₁
  obtain ⟨t₂,x,hx⟩:=hex (t₁.1•y) ht₁
  rw [smul_smul] at hx
  refine ⟨x /ₒ ((t₂ * t₁)*s),?_⟩
  rw [gw,← hx]
  simpa [smul_def,mul_smul] using (expand' y s (t₂ * t₁)).symm
lemma fU {R:Type u} [Ring R] {S:SN R}
  [OreSet S] {M:Type*} [AG M] [Md R M] [MF R M] :
  MF (OL S R) (OL S M):=by
 obtain ⟨G,hG⟩:=Module.Finite.fg_top (R:=R) (M:=M)
 classical
 refine finite_def.mpr ⟨G.image (fun m=>(m /ₒ (1:S) : OL S M)),?_⟩
 rw [eq_top_iff]; intro q _
 refine ind (fun m s => ?_) q
 have h1s : m /ₒ s=((1:R) /ₒ s)•(m /ₒ (1:S)):=by
  rw [oreDiv_smul_oreDiv]
  have he:=ore_eq (1:R) (1:S)
  simp only [coe_one,mul_one] at he
  simpa [← he,smul_def] using
   (expand' m s (oreDenom (1:R) (1:S)))
 rw [h1s]
 refine Submodule.smul_mem _ _ ?_
 have hm : m∈Submodule.span R (G:Set M):=hG ▸ mem_top
 refine span_induction
  (fun g hg=>subset_span (by
   classical
   exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg)))
  (by simp [zero_oreDiv])
  (fun a b _ _ ha hb=>by
   have hA : (a+b) /ₒ (1:S)=a /ₒ 1+b /ₒ 1:=by
    exact add_oreDiv.symm
   rw [hA]; exact add_mem ha hb)
  (fun r a _ ha=>by
   have hsm : (r•a) /ₒ (1:S)=(r /ₒ (1:S))•(a /ₒ (1:S)):=by
    rw [oreDiv_smul_oreDiv]
    have he:=ore_eq r (1:S)
    simp only [coe_one,mul_one] at he
    simpa [← he,mul_smul,smul_def] using
     (expand' (r•a) (1:S) (oreDenom r (1:S)))
   rw [hsm]; exact Submodule.smul_mem _ _ ha) hm
lemma gR {R:Type u} [Ring R] [ID R]
  [OreSet (NZ R)]
  {M₁:Type*} {M₂:Type*} {M₃:Type*} [AG M₁] [Md R M₁] [MF R M₁]
  [AG M₂] [Md R M₂] [MF R M₂]
  [AG M₃] [Md R M₃] [MF R M₃]
  (f:M₁ →ₗ[R] M₂) (g:M₂ →ₗ[R] M₃)
  (hf : ∀ x,f x=0 → ∃ s : NZ R,s.1•x=0)
  (hfg : ∀ x,g (f x)=0)
  (hex : ∀ y,g y=0 → ∃ (s:NZ R) (x:M₁),s.1•y=f x)
  (hg : ∀ z,∃ (s:NZ R) (y:M₂),s.1•z=g y) :
  let : DR (OL (NZ R) R):=divisionRingOreDomain R
  finrank (OL (NZ R) R)
    (OL (NZ R) M₂) =
   finrank (OL (NZ R) R)
    (OL (NZ R) M₁) +
   finrank (OL (NZ R) R)
    (OL (NZ R) M₃):=by
 let _ : DR (OL (NZ R) R):=divisionRingOreDomain R
 have : MF (OL (NZ R) R)
   (OL (NZ R) M₁):=fU
 have : MF (OL (NZ R) R)
   (OL (NZ R) M₂):=fU
 have : MF (OL (NZ R) R)
   (OL (NZ R) M₃):=fU
 have hS : ∀ s : NZ R,s.1∈NZ R:=fun s=>s.2
 let F:=fX (S:=NZ R) f
 let G:=fX (S:=NZ R) g
 have hFinj : Injective F:=kk hS hf
 have hGsurj : Surjective G:=ld hg
 have hFG : LinearMap.range F=LinearMap.ker G:=lP hS f g hfg hex
 have hrn:=finrank_quotient_add_finrank (LinearMap.ker G)
 have h1:=(G.quotKerEquivOfSurjective hGsurj).finrank_eq
 have h2 : finrank (OL (NZ R) R) (LinearMap.ker G)=finrank (OL (NZ R) R)
    (OL (NZ R) M₁):=by
  rw [← hFG]; exact (LinearEquiv.ofInjective F hFinj).finrank_eq.symm
 omega
lemma q2 {R:Type u} [Ring R] [ID R]
  [OreSet (NZ R)] (r:ℕ) :
  let : DR (OL (NZ R) R):=divisionRingOreDomain R
  finrank (OL (NZ R) R)
   (OL (NZ R) (Fin r→R))=r:=by
 let D:=OL (NZ R) R
 let _ : DR D:=divisionRingOreDomain R
 let φ : OL (NZ R) (Fin r→R) →ₗ[D] (Fin r→D):=LinearMap.pi fun j=>fX (LinearMap.proj j)
 have hD : Injective φ:=by
  intro v₁ v₂ h12; rw [← sub_eq_zero]
  have hv : φ (v₁ - v₂)=0:=by rw [map_sub,h12,sub_self]
  generalize v₁ - v₂ = q at hv ⊢; revert q; intro q hq
  refine ind (fun f s hfs => ?_) q hq
  have h0 : f=0:=funext fun j =>
   (fP (f j) s).mp (congrFun hfs j)
  rw [h0,zero_oreDiv]
 have hA : Surjective φ:=fun v=>by
  have hC : ∀ j:Fin r,∃ (a:R) (s:NZ R),v j=a /ₒ s:=fun j =>
   ind (fun a s=>⟨a,s,rfl⟩) (v j)
  choose a s has using hC
  obtain ⟨t,c,htc⟩:=jx (univ : FS (Fin r)) s
  refine ⟨(fun j=>c j*a j) /ₒ t,funext fun j => ?_⟩
  change (c j*a j) /ₒ t=v j
  have hj:=htc j (mem_univ j)
  have hB : c j*(s j).1∈NZ R:=hj ▸ t.2
  have hex:=(expand (a j) (s j) (c j) hB).symm
  have hst : (⟨c j*(s j).1,hB⟩ : NZ R)=t:=sE hj.symm
  rw [hst] at hex; rw [has j]; exact hex
 rw [finrank_eq (ofBijective φ ⟨hD,hA⟩),Module.finrank_fin_fun]
lemma kI {R:Type u} [Ring R] [ID R]
  [OreSet (NZ R)]
  {M:Type v} [AG M] [Md R M] [MF R M] :
  let : DR (OL (NZ R) R):=divisionRingOreDomain R
  let r₀:=finrank (OL (NZ R) R)
   (OL (NZ R) M)
  ∃ φ : (Fin r₀ → R) →ₗ[R] M,Injective φ ∧ ∀ q : M⧸LinearMap.range φ,∃ s : NZ R,s.1•q=0:=by
 let D:=OL (NZ R) R
 let _ : DR D:=divisionRingOreDomain R
 have : MF D (OL (NZ R) M):=fU
 set r₀:=finrank D (OL (NZ R) M)
 let b : Module.Basis (Fin r₀) D (OL (NZ R) M):=Module.finBasis D (OL (NZ R) M)
 have hI : ∀ j:Fin r₀,∃ (m:M) (s:NZ R),b j=m /ₒ s:=fun j =>
  ind (fun m s=>⟨m,s,rfl⟩) (b j)
 choose m s hms using hI
 have hsm : ∀ (r:R) (x:M),(r /ₒ (1:NZ R))•(x /ₒ (1:NZ R))=(r•x) /ₒ (1:NZ R):=fun r x=>by
  rw [oreDiv_smul_oreDiv]
  have he:=ore_eq r (1:NZ R)
  simp only [coe_one,mul_one] at he
  simpa [← he,mul_smul,smul_def] using
   (expand' (r•x) (1:NZ R) (oreDenom r 1)).symm
 have hsb : ∀ j:Fin r₀,((s j : R) /ₒ (1:NZ R))•b j=m j /ₒ (1:NZ R):=fun j=>by
  rw [hms j,oreDiv_smul_oreDiv]
  have he:=ore_eq (s j : R) (s j)
  have h1 : oreNum (s j : R) (s j)=(oreDenom (s j : R) (s j) : R):=mul_right_cancel₀ (ne_zero (s j).2) he.symm
  have hex:=(expand' (m j) (1:NZ R)
   (oreDenom (s j : R) (s j))).symm
  rw [smul_def,← h1] at hex; exact hex
 have hG : ∀ j:Fin r₀,((s j : R) /ₒ (1:NZ R) : D)≠0:=fun j =>
  mt (fP _ _).mp (ne_zero (s j).2)
 let φ : (Fin r₀ → R) →ₗ[R] M :=
  {
   toFun:=fun f => ∑ j:Fin r₀,f j•m j
   map_add':=fun f g=>by simp [add_smul,sum_add_distrib]
   map_smul':=fun r f=>by simp [smul_sum,mul_smul] }
 have hB : ∀ x y : M,(x+y) /ₒ (1:NZ R)=x /ₒ 1+y /ₒ 1:=fun _ _ =>
  add_oreDiv.symm
 have hA : ∀ {ι : Type} (T:FS ι) (g : ι → M),(∑ i∈T,g i) /ₒ (1:NZ R) = ∑ i∈T,(g i /ₒ 1):=fun T g=>by
  classical
  induction T using induction_on with
  | empty=>simp [zero_oreDiv]
  | insert i T hnot ih=>rw [sum_insert hnot,hB,ih,sum_insert hnot]
 refine ⟨φ,?_,?_⟩
 ·
  intro f₁ f₂ hf
  have h0 : ∑ j:Fin r₀,(f₁ j - f₂ j)•m j=0:=by
   simp_rw [sub_smul,sum_sub_distrib]; exact sub_eq_zero.mpr hf
  have hH : ∑ j:Fin r₀,(((f₁ j - f₂ j) /ₒ (1:NZ R) : D)*((s j : R) /ₒ 1))•b j=0:=by
   have heq : (∑ j:Fin r₀,(((f₁ j - f₂ j) /ₒ (1:NZ R) : D)*((s j : R) /ₒ 1))•b j) = ∑ j:Fin r₀,((f₁ j - f₂ j)•m j) /ₒ (1:NZ R):=sum_congr rfl fun j _ => by rw [mul_smul,hsb,hsm]
   rw [heq,← hA univ (fun j=>(f₁ j - f₂ j)•m j),h0,zero_oreDiv]
  have hli:=linearIndependent_iff.mp b.linearIndependent _ hH
  ext j
  have hj:=(mul_eq_zero.mp (hli j)).resolve_right (hG j)
  exact sub_eq_zero.mp ((fP _ _).mp hj)
 ·
  intro q; obtain ⟨x,rfl⟩:=sS _ q
  let c:Fin r₀ → D:=fun j=>b.repr (x /ₒ (1:NZ R)) j*((s j : R) /ₒ (1:NZ R))⁻¹
  have hC : (x /ₒ (1:NZ R)) = ∑ j:Fin r₀,c j•(m j /ₒ (1:NZ R)):=by
   conv_lhs=>rw [← b.sum_repr (x /ₒ (1:NZ R))]
   refine sum_congr rfl fun j _ => ?_
   simp only [c,← hsb j,smul_smul,mul_assoc,inv_mul_cancel₀ (hG j),mul_one]
  have hE : ∀ j:Fin r₀,∃ (a:R) (t:NZ R),c j=a /ₒ t:=fun j =>
   ind (fun a t=>⟨a,t,rfl⟩) (c j)
  choose a t hat using hE
  obtain ⟨t₀,k,htk⟩:=jx (univ : FS (Fin r₀)) t
  have ht₀c : ∀ j:Fin r₀,((t₀ : R) /ₒ (1:NZ R))*c j=(k j*a j) /ₒ (1:NZ R):=fun j=>by
   rw [hat j,oreDiv_mul_oreDiv]
   have he:=ore_eq (t₀ : R) (t j)
   rw [htk j (mem_univ j),← mul_assoc] at he
   have h1:=mul_right_cancel₀ (ne_zero (t j).2) he
   have hJ : (oreDenom (t₀ : R) (t j) : R)*(k j*a j)=oreNum (t₀ : R) (t j)*a j:=by rw [← mul_assoc,htk j (mem_univ j),h1]
   have hF:=(expand' (k j*a j) (1:NZ R)
    (oreDenom (t₀ : R) (t j))).symm
   rw [smul_def,smul_eq_mul,hJ] at hF
   exact hF
  have hD : ((t₀.1•x - φ (fun j=>k j*a j)) /ₒ (1:NZ R))=0:=by
   have h1:=congrArg ((t₀.1 /ₒ (1:NZ R) : D) • ·) hC
   rw [hsm,smul_sum] at h1
   have heq : (∑ j:Fin r₀,(t₀.1 /ₒ (1:NZ R) : D)•(c j•(m j /ₒ 1))) = ∑ j:Fin r₀,((k j*a j)•m j) /ₒ (1:NZ R):=sum_congr rfl fun j _ => by rw [← mul_smul,ht₀c,hsm]
   rw [heq,← hA univ (fun j=>(k j*a j)•m j)] at h1
   have hJ : (t₀.1•x - φ (fun j=>k j*a j)) /ₒ (1:NZ R)=(t₀.1•x) /ₒ 1 - (φ (fun j=>k j*a j)) /ₒ 1:=by
    apply eq_sub_of_add_eq; rw [← hB,sub_add_cancel]
   rw [hJ]; exact sub_eq_zero.mpr h1
  obtain ⟨t₁,ht₁⟩:=(fD (fun s=>s.2) _ _).mp hD
  rw [smul_sub,sub_eq_zero,smul_smul] at ht₁
  refine ⟨t₁ * t₀,?_⟩
  change Submodule.Quotient.mk ((t₁.1*t₀.1)•x)=0
  rw [mk_eq_zero,ht₁]
  exact ⟨fun j=>t₁.1*(k j*a j),by simp [φ,smul_sum,mul_smul]⟩
lemma f0.qH {p:ℕ} [hp:Fact p.Prime] {U:Type u}
  [Gp U] [TS U] [TG U] (B:f0 p U) (w:U)
  (hw : ((1+gc p:ℕ):ℕ∞)≤B.val (f6 p w - 1)) :
  w∈lowerPSeries p U (gc p):=by
 classical
 have hw2 : ((2:ℕ):ℕ∞)≤B.val (f6 p w - 1):=le_trans (by have:=lU p; exact_mod_cast (by omega : 2≤1+gc p)) hw
 have h1 : w∈lowerPSeries p U 1:=by
  obtain ⟨a,ha⟩:=(B.hbij 1).2 (QuotientGroup.mk w)
  let u₀:=f1 B.u (fun j=>(a j).1)
  let z:=u₀⁻¹ * w
  have hz1 : z∈lowerPSeries p U 1:=QuotientGroup.eq.mp ha
  have hzv : ((2:ℕ):ℕ∞)≤B.val (f6 p z - 1):=(fk B 2 _).mp (jl B hz1)
  have hB : f6 p w - 1=f6 p u₀ * (f6 p z - 1)+(f6 p u₀ - 1):=by
   have : w=u₀ * z:=by simp [z]
   conv_lhs=>rw [this]
   rw [gT]; noncomm_ring
  have hu₀_sub_v : ((2:ℕ):ℕ∞)≤B.val (f6 p u₀ - 1):=by
   have : f6 p u₀ - 1=(f6 p w - 1)+(-(f6 p u₀ * (f6 p z - 1))):=by
    rw [hB]; abel
   rw [this]
   refine le_trans (le_min hw2 ?_) (B.qX _ _)
   rw [B.v7,B.val_mul]
   exact le_trans (by simpa using hzv) (add_le_add (OrderBot.bot_le _) le_rfl)
  have hA : ((2:ℕ):ℕ∞)≤B.val (∑ j:Fin B.d,((a j).1:ℤ_[p])•fl p B.u j):=by
   have hnd : ∀ l : List (Fin B.d),((2:ℕ):ℕ∞)≤B.val (((l.map fun j=>f6 p (B.u j)^(a j).1).prod - 1) -
      (l.map fun j=>((a j).1:ℤ_[p])•fl p B.u j).sum):=fun l=>by
    induction l with
    | nil=>simp [(B.qT _).mpr rfl]
    | cons i l ih =>
     simp only [List.map_cons,List.prod_cons,List.sum_cons]
     have hH : ∀ n:ℕ,((2:ℕ):ℕ∞)≤B.val ((f6 p (B.u i)^n - 1) - (n:ℤ_[p])•fl p B.u i):=fun n=>by
      induction n with
      | zero=>simp [(B.qT _).mpr rfl]
      | succ n ihn =>
       have hid : (f6 p (B.u i)^(n+1) - 1) -
         (((n+1:ℕ):ℤ_[p])•fl p B.u i) =
         ((f6 p (B.u i)^n - 1) - (n:ℤ_[p])•fl p B.u i) +
         (f6 p (B.u i)^n - 1)*fl p B.u i:=by
        rw [pow_succ,show f6 p (B.u i)=fl p B.u i+1 by
         simp [fl],
         Nat.cast_succ,add_smul,one_smul]; noncomm_ring
       rw [hid]
       refine le_trans (le_min ihn ?_) (B.qX _ _)
       rw [B.val_mul,B.v5]
       have h1v : (1:ℕ∞)≤B.val (f6 p (B.u i)^n - 1):=by
        rw [← ke]; exact (fk B 1 _).mp (ga B _)
       exact add_le_add h1v le_rfl
     set P:=f6 p (B.u i)^(a i).1
     set Q:=(l.map fun j=>f6 p (B.u j)^(a j).1).prod
     have hP1 : (1:ℕ∞)≤B.val (P - 1):=by
      dsimp [P]; rw [← ke]; exact (fk B 1 _).mp (ga B _)
     have hQ1 : (1:ℕ∞)≤B.val (Q - 1):=by
      have hQg : Q=f6 p ((l.map fun j=>B.u j^(a j).1).prod):=by
       exact ((map_list_prod (ky p) (l.map fun j=>B.u j^(a j).1)).trans (by rw [List.map_map]; exact congrArg List.prod (List.map_congr_left fun j _ => ke p (B.u j) (a j).1))).symm
      rw [hQg]; exact (fk B 1 _).mp (ga B _)
     have hid : (P*Q - 1) - (((a i).1:ℤ_[p])•fl p B.u i+(l.map fun j=>((a j).1:ℤ_[p])•fl p B.u j).sum)=((P - 1) - ((a i).1:ℤ_[p])•fl p B.u i)+((Q - 1) - (l.map fun j=>((a j).1:ℤ_[p])•fl p B.u j).sum)+(P - 1)*(Q - 1):=by noncomm_ring
     rw [hid]
     refine le_trans (le_min (le_trans (le_min (hH _) ih) (B.qX _ _)) ?_)
      (B.qX _ _)
     rw [B.val_mul]; exact add_le_add hP1 hQ1
   have hD:=hnd (List.finRange B.d)
   have hls : ((List.finRange B.d).map fun j=>((a j).1:ℤ_[p])•fl p B.u j).sum = ∑ j:Fin B.d,((a j).1:ℤ_[p])•fl p B.u j:=(Fin.sum_univ_def _).symm
   rw [hls] at hD
   have hu₀g : f6 p u₀ = ((List.finRange B.d).map fun j=>f6 p (B.u j)^(a j).1).prod:=fN (ky p) B.u _
   rw [← hu₀g] at hD
   have hJ : ∑ j:Fin B.d,((a j).1:ℤ_[p])•fl p B.u j=(f6 p u₀ - 1)+(-((f6 p u₀ - 1) -
      ∑ j:Fin B.d,((a j).1:ℤ_[p])•fl p B.u j)):=by abel
   rw [hJ]
   exact le_trans (le_min hu₀_sub_v (by rwa [B.v7])) (B.qX _ _)
  have ha0 : ∀ j:Fin B.d,(a j).1=0:=fun j₀ => by
   have hce : B.coeff (∑ j:Fin B.d,((a j).1:ℤ_[p])•fl p B.u j) (Pi.single j₀ 1)=((a j₀).1:ℤ_[p]):=by
    have hb : ∀ j:Fin B.d,fl p B.u j=fG p B.u (Pi.single j 1):=fun j=>by
     unfold fG f1
     have hF : ∀ l : List (Fin B.d),l.Nodup→(l.map fun i=>fl p B.u i^(Pi.single j 1:Fin B.d→ℕ) i).prod =
        if j∈l then fl p B.u j else 1:=fun l=>by
      induction l with
      | nil=>simp
      | cons i l ih =>
       intro hnd; obtain ⟨hG,hndl⟩:=List.nodup_cons.mp hnd
       simp only [List.map_cons,List.prod_cons,ih hndl,List.mem_cons]
       by_cases hij : i=j
       · subst hij; simp [hG]
       · simp [Ne.symm hij]
     rw [hF _ (List.nodup_finRange B.d),if_pos (List.mem_finRange j)]
    have hcs : ∀ j:Fin B.d,B.coeff (fl p B.u j) (Pi.single j₀ 1) =
      if j=j₀ then 1 else 0:=fun j=>by
     rw [hb j]
     have : B.coeff (fG p B.u (Pi.single j 1)) =
       fun β => if β = Pi.single j 1 then (1:ℤ_[p]) else 0:=by
      simpa only [one_smul] using B.qP 1 (Pi.single j 1)
     rw [this]; dsimp only
     by_cases h : j=j₀
     · subst h; simp
     ·
      rw [if_neg h,if_neg (fun he : Pi.single j₀ 1=Pi.single j 1=>h (by
       have h1:=congrFun he j; rw [Pi.single_eq_same,Pi.single_eq_of_ne h] at h1; omega))]
    have hsc : ∀ S : FS (Fin B.d),B.coeff (∑ j∈S,((a j).1:ℤ_[p])•fl p B.u j) (Pi.single j₀ 1) = ∑ j∈S,B.coeff (((a j).1:ℤ_[p])•fl p B.u j) (Pi.single j₀ 1):=fun S=>induction_on S (by simp [f0.coeff]) fun j S hn ih=>by rw [sum_insert hn,sum_insert hn,← ih]; simp [f0.coeff]
    have hcs' : ∀ j:Fin B.d,B.coeff (((a j).1:ℤ_[p])•fl p B.u j) (Pi.single j₀ 1) =
      if j=j₀ then ((a j).1:ℤ_[p]) else 0:=fun j=>by
     have h1 : B.coeff (((a j).1:ℤ_[p])•fl p B.u j) (Pi.single j₀ 1)=((a j).1:ℤ_[p])*B.coeff (fl p B.u j) (Pi.single j₀ 1):=by
      simp [f0.coeff]
     rw [h1,hcs j]; split_ifs <;> simp
    rw [hsc univ,sum_congr rfl fun j _ => hcs' j,sum_ite_eq',if_pos (mem_univ j₀)]
   have hle:=(B.qW 2 _).mp hA (Pi.single j₀ 1)
   rw [hce,show (∑ j:Fin B.d,(Pi.single j₀ 1:Fin B.d→ℕ) j)=1 by simp] at hle
   have hpv : (1:ℕ∞)≤fj p ((a j₀).1:ℤ_[p]):=by
    by_cases h0 : ((a j₀).1:ℤ_[p])=0
    · simp [h0,fH]
    · rw [f7 p h0] at hle ⊢; norm_cast at hle ⊢; omega
   have hdvd:=(fr p _).mpr (by
    simpa only [pow_one] using (fd p 1 ((a j₀).1:ℤ_[p])).mp hpv)
   rw [map_natCast,ZMod.natCast_eq_zero_iff] at hdvd
   have hlt : (a j₀).1 < p:=by simpa using (a j₀).2
   exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  have hu₀1 : u₀ = 1:=by
   dsimp [u₀]; rw [show (fun j=>(a j).1)=fun _ => 0 from funext ha0,jU]
  simpa [z,hu₀1] using hz1
 by_cases hp2 : p=2
 ·
  subst hp2
  have hw3 : ((3:ℕ):ℕ∞)≤B.val (f6 2 w - 1):=by simpa [gc] using hw
  obtain ⟨e,he,hew⟩:=kG B.hU B.u B.hbij w h1
  let u₀:=f1 B.u (fun j=>2*e j)
  let z:=u₀⁻¹ * w
  have hzv : ((4:ℕ):ℕ∞)≤B.val (f6 2 z - 1):=(fk B 4 _).mp (jQ B hew)
  have hB : f6 2 w - 1=f6 2 u₀ * (f6 2 z - 1)+(f6 2 u₀ - 1):=by
   have : w=u₀ * z:=by simp [z]
   conv_lhs=>rw [this]
   rw [gT]; noncomm_ring
  have hu₀v : ((3:ℕ):ℕ∞)≤B.val (f6 2 u₀ - 1):=by
   rw [show f6 2 u₀ - 1=(f6 2 w - 1)+(-(f6 2 u₀ * (f6 2 z - 1))) by
    rw [hB]; abel]
   refine le_trans (le_min hw3 ?_) (B.qX _ _)
   rw [B.v7,B.val_mul]
   exact le_trans (by norm_num : ((3:ℕ):ℕ∞)≤((4:ℕ):ℕ∞)) (le_trans (by simpa using hzv) (add_le_add (OrderBot.bot_le _) le_rfl))
  have hsq : ∀ j:Fin B.d,((3:ℕ):ℕ∞)≤B.val ((f6 2 (B.u j)^(2*e j) - 1) - (e j : ℤ_[2])•(fl 2 B.u j^2)):=fun j=>by
   have hj2:=he j
   interval_cases (e j)
   · simp [(B.qT _).mpr rfl]
   ·
    simp only [mul_one,Nat.cast_one,one_smul]
    have : (f6 2 (B.u j)^2 - 1) - fl 2 B.u j^2=(2:ℤ_[2])•fl 2 B.u j:=by
     have hg2 : f6 2 (B.u j)=fl 2 B.u j+1:=by simp [fl]
     have h2s : (2:ℤ_[2])•fl 2 B.u j=fl 2 B.u j+fl 2 B.u j:=by
      rw [show (2:ℤ_[2])=1+1 by ring,add_smul,one_smul]
     rw [hg2,h2s]; noncomm_ring
    rw [this,B.v3,show (2:ℤ_[2])=((2:ℕ) : ℤ_[2]) from rfl,lx 2,B.v5]; exact (by norm_cast : ((3:ℕ):ℕ∞)≤3*(1:ℕ)+(1:ℕ))
  have hE : ∀ j:Fin B.d,((2:ℕ):ℕ∞)≤B.val (f6 2 (B.u j)^(2*e j) - 1):=fun j=>by
   rw [← ke,← fk]
   apply jl
   have hj2:=he j; interval_cases (e j)
   · simp
   ·
    rw [mul_one,f8]
    exact le_topologicalClosure _ (mem_sup_left (gg 2 ⊤ trivial))
  have hnd : ∀ l : List (Fin B.d),((3:ℕ):ℕ∞)≤B.val (((l.map fun j=>f6 2 (B.u j)^(2*e j)).prod - 1) -
     (l.map fun j=>(e j : ℤ_[2])•(fl 2 B.u j^2)).sum):=fun l=>by
   induction l with
   | nil=>simp [(B.qT _).mpr rfl]
   | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    set P:=f6 2 (B.u i)^(2*e i)
    set Q:=(l.map fun j=>f6 2 (B.u j)^(2*e j)).prod
    have hQ2 : ((2:ℕ):ℕ∞)≤B.val (Q - 1):=by
     have hQmem : (l.map fun j=>B.u j^(2*e j)).prod∈lowerPSeries 2 U 1:=Subgroup.list_prod_mem _ fun y hy=>by
       obtain ⟨j,_,rfl⟩:=List.mem_map.mp hy
       rw [pow_mul,f8]
       exact Subgroup.pow_mem _ (le_topologicalClosure _
        (mem_sup_left (gg 2 ⊤ trivial))) (e j)
     have hQg : Q=f6 2 ((l.map fun j=>B.u j^(2*e j)).prod):=by
      refine ((map_list_prod (ky 2) (l.map fun j=>B.u j^(2*e j))).trans ?_).symm
      rw [List.map_map]; exact congrArg List.prod (List.map_congr_left fun j _ => ke 2 (B.u j) (2*e j))
     rw [hQg,← fk]; exact jl B hQmem
    have hid : (P*Q - 1) - ((e i : ℤ_[2])•fl 2 B.u i^2+(l.map fun j=>(e j : ℤ_[2])•fl 2 B.u j^2).sum)=((P - 1) - (e i : ℤ_[2])•fl 2 B.u i^2)+((Q - 1) - (l.map fun j=>(e j : ℤ_[2])•fl 2 B.u j^2).sum)+(P - 1)*(Q - 1):=by noncomm_ring
    rw [hid]
    refine le_trans (le_min (le_trans (le_min (hsq i) ih) (B.qX _ _)) ?_)
     (B.qX _ _)
    rw [B.val_mul]
    exact le_trans (by norm_num : ((3:ℕ):ℕ∞)≤2+2) (add_le_add (hE i) hQ2)
  have hC : ((3:ℕ):ℕ∞)≤B.val (∑ j:Fin B.d,(e j : ℤ_[2])•(fl 2 B.u j^2)):=by
   have hD:=hnd (List.finRange B.d)
   have hls : ((List.finRange B.d).map fun j=>(e j : ℤ_[2])•(fl 2 B.u j^2)).sum = ∑ j:Fin B.d,(e j : ℤ_[2])•(fl 2 B.u j^2):=(Fin.sum_univ_def _).symm
   have hu0g : ((List.finRange B.d).map fun j=>f6 2 (B.u j)^(2*e j)).prod=f6 2 u₀:=((map_list_prod (ky 2) ((List.finRange B.d).map fun j=>B.u j^(2*e j))).trans (by rw [List.map_map]; exact congrArg List.prod (List.map_congr_left fun j _ => ke 2 (B.u j) (2*e j)))).symm
   rw [hls,hu0g] at hD
   rw [show (∑ j:Fin B.d,(e j : ℤ_[2])•fl 2 B.u j^2)=(f6 2 u₀ - 1)+(-((f6 2 u₀ - 1) -
     ∑ j:Fin B.d,(e j : ℤ_[2])•fl 2 B.u j^2)) by abel]
   exact le_trans (le_min hu₀v (by rwa [B.v7])) (B.qX _ _)
  have he0 : ∀ j:Fin B.d,e j=0:=fun j₀ => by
   have hb2 : ∀ j:Fin B.d,fl 2 B.u j^2=fG 2 B.u (Pi.single j 2):=fun j=>by
    unfold fG f1
    have hF : ∀ l : List (Fin B.d),l.Nodup→(l.map fun i=>fl 2 B.u i^(Pi.single j 2:Fin B.d→ℕ) i).prod =
       if j∈l then fl 2 B.u j^2 else 1:=fun l=>by
     induction l with
     | nil=>simp
     | cons i l ih =>
      intro hndl; obtain ⟨hG,hnd'⟩:=List.nodup_cons.mp hndl
      simp only [List.map_cons,List.prod_cons,ih hnd',List.mem_cons]
      by_cases hij : i=j
      · subst hij; simp [hG]
      · simp [Ne.symm hij]
    rw [hF _ (List.nodup_finRange B.d),if_pos (List.mem_finRange j)]
   have hce : B.coeff (∑ j:Fin B.d,(e j : ℤ_[2])•fl 2 B.u j^2) (Pi.single j₀ 2)=(e j₀ : ℤ_[2]):=by
    have hcs : ∀ j:Fin B.d,B.coeff (fl 2 B.u j^2) (Pi.single j₀ 2) =
      if j=j₀ then 1 else 0:=fun j=>by
     rw [hb2 j]
     have : B.coeff (fG 2 B.u (Pi.single j 2)) =
       fun β => if β = Pi.single j 2 then (1:ℤ_[2]) else 0:=by
      simpa only [one_smul] using B.qP 1 (Pi.single j 2)
     rw [this]; dsimp only
     by_cases h : j=j₀
     · subst h; simp
     ·
      rw [if_neg h,if_neg (fun he : Pi.single j₀ 2=Pi.single j 2=>h (by
       have h1:=congrFun he j; rw [Pi.single_eq_same,Pi.single_eq_of_ne h] at h1; omega))]
    have hsc : ∀ S : FS (Fin B.d),B.coeff (∑ j∈S,(e j : ℤ_[2])•(fl 2 B.u j^2)) (Pi.single j₀ 2) = ∑ j∈S,B.coeff ((e j : ℤ_[2])•(fl 2 B.u j^2)) (Pi.single j₀ 2):=fun S=>induction_on S (by simp [f0.coeff]) fun j S hn ih=>by rw [sum_insert hn,sum_insert hn,← ih]; simp [f0.coeff]
    have hcs2 : ∀ j:Fin B.d,B.coeff ((e j : ℤ_[2])•(fl 2 B.u j^2)) (Pi.single j₀ 2)=if j=j₀ then (e j : ℤ_[2]) else 0:=fun j=>by rw [show B.coeff ((e j : ℤ_[2])•(fl 2 B.u j^2)) (Pi.single j₀ 2)=(e j : ℤ_[2])*B.coeff (fl 2 B.u j^2) (Pi.single j₀ 2) by simp [f0.coeff],hcs j]; split_ifs <;> simp
    rw [hsc univ,sum_congr rfl fun j _ => hcs2 j,sum_ite_eq',if_pos (mem_univ j₀)]
   have hle:=(B.qW 3 _).mp hC (Pi.single j₀ 2)
   rw [hce,show (∑ j:Fin B.d,(Pi.single j₀ 2:Fin B.d→ℕ) j)=2 by simp] at hle
   have hpv : (1:ℕ∞)≤fj 2 (e j₀ : ℤ_[2]):=by
    by_cases h0 : (e j₀ : ℤ_[2])=0
    · simp [h0,fH]
    · rw [f7 2 h0] at hle ⊢; norm_cast at hle ⊢; omega
   have hdvd:=(fr 2 _).mpr ((fd 2 1 _).mp
    (by simpa using hpv))
   rw [map_natCast,ZMod.natCast_eq_zero_iff] at hdvd
   exact Nat.eq_zero_of_dvd_of_lt hdvd (he j₀)
  have hu₀1 : u₀ = 1:=by
   dsimp [u₀]; rw [show (fun j=>2*e j)=fun _ => 0 from funext fun j=>by
    simp [he0 j],
    jU]
  have hI : gc 2=2:=rfl; rw [hI]; simpa [u₀,hu₀1] using hew
 · simpa [gc,hp2] using h1
end LazardUniform
section TorsionFreeLie
variable (p:ℕ) [hp:Fact p.Prime]
def fp {K:Type u} [Gp K] (U:SG K) [hU : U.Normal] (g:K) : U ≃* U where
 toFun w:=⟨g*w.1*g⁻¹,hU.conj_mem w.1 w.2 g⟩
 invFun w:=⟨g⁻¹ * w.1*g,by simpa using hU.conj_mem w.1 w.2 g⁻¹⟩
 left_inv w:=sE (by dsimp; group)
 right_inv w:=sE (by dsimp; group)
 map_mul' a b:=sE (by dsimp; group)
lemma g8 {K:Type u} [Gp K] [TS K] [TG K]
  (U:SG K) [U.Normal] (g:K) : Ct (fp U g) :=
 Continuous.subtype_mk
  (((continuous_const.mul continuous_subtype_val).mul continuous_const)) _
omit hp in
lemma kt {K:Type u} [Gp K] [TS K]
  [TG K] (U:SG K) [U.Normal] (g:K) (i:ℕ) {w:U}
  (hw : w∈lowerPSeries p U i) : fp U g w∈lowerPSeries p U i :=
 gD p (fp U g).toMonoidHom (g8 U g) i hw
lemma k5 {K:Type u} [Gp K] [TS K] [TG K]
  (hK : PG p K) (U' : SG K) (hU'o : IsOpen (U' : Set K)) :
  PG p U':=by
 have:=hK.1; have:=hK.2.1; have:=hK.2.2.1
 have hcl : IsClosed (U' : Set K):=go U' hU'o
 have hB : CompactSpace U':=isCompact_iff_compactSpace.mp hcl.isCompact
 refine ⟨hB,inferInstance,inferInstance,fun V hVn hVo => ?_⟩
 have:=hVn
 obtain ⟨V₀,hV₀o,hV₀eq⟩:=isOpen_induced_iff.mp hVo
 have hVoK : IsOpen (Subtype.val '' (V:Set U')):=by
  have : Subtype.val '' (V:Set U')=V₀ ∩ (U' : Set K):=by
   ext x; simp only [Set.mem_image,SetLike.mem_coe,Set.mem_inter_iff]
   constructor
   ·
    rintro ⟨⟨y,hy⟩,hyV,rfl⟩
    exact ⟨by have : (⟨y,hy⟩ : U')∈Subtype.val ⁻¹' V₀:=hV₀eq ▸ hyV; exact this,hy⟩
   ·
    rintro ⟨hxV,hxU⟩
    exact ⟨⟨x,hxU⟩,by have : (⟨x,hxU⟩ : U')∈Subtype.val ⁻¹' V₀:=hxV; rwa [hV₀eq] at this,rfl⟩
  rw [this]; exact hV₀o.inter hU'o
 obtain ⟨W,hW⟩:=g5 hVoK ⟨1,V.one_mem,rfl⟩
 let WU : SG U':=W.1.comap U'.subtype
 have : WU.Normal:=Subgroup.Normal.comap W.2.1 U'.subtype
 have hWUV : WU≤V:=fun x hx=>by
  obtain ⟨y,hy,hyx⟩:=hW hx
  exact (sE hyx) ▸ hy
 obtain ⟨k,hk⟩:=hK.2.2.2 W.1 W.2.1 W.2.2
 have : Fn (K⧸W.1):=Nat.finite_of_card_ne_zero (hk ▸ pow_ne_zero k hp.out.ne_zero)
 let emb : U'⧸WU →* K⧸W.1:=QuotientGroup.lift WU ((mk' W.1).comp U'.subtype)
   (fun x hx=>(eq_one_iff x.1).mpr hx)
 have hA : Injective emb:=fun q₁ q₂ h =>
  inductionOn₂' q₁ q₂ (fun a b hab =>
   by have h1 : QuotientGroup.mk (s:=W.1) a.1=QuotientGroup.mk b.1:=hab; have h2 : a.1⁻¹ * b.1∈W.1:=QuotientGroup.eq.mp h1; exact QuotientGroup.eq.mpr h2) h
 have : Fn (U'⧸WU):=Finite.of_injective emb hA
 have hPWU : IsPGroup p (U'⧸WU):=fun q=>by
  obtain ⟨m,hm⟩:=(IsPGroup.of_card hk) (emb q)
  exact ⟨m,hA (by rw [map_pow,hm,map_one])⟩
 have hC : Surjective (QuotientGroup.map WU V (MonoidHom.id U') hWUV):=fun q=>by
  obtain ⟨x,rfl⟩:=mk_surjective q; exact ⟨QuotientGroup.mk x,rfl⟩
 have : Fn (U'⧸V):=Finite.of_surjective _ hC
 exact (hPWU.of_surjective _ hC).exists_card_eq
lemma lk {K:Type u} [Gp K] [TS K] [TG K]
  (hK : IsPAdicLieProPGroup p K) (htf : TF K) :
  ∃ (U:SG K) (hUn : U.Normal) (_ : IsOpen (U:Set K)) (B:f0 p U),∀ g : K,g ∉ U → ∃ i:Fin B.d,letI:=hUn
       (⟨g*(B.u i).1*g⁻¹ * (B.u i).1⁻¹,U.mul_mem (hUn.conj_mem _ (B.u i).2 g) (U.inv_mem (B.u i).2)⟩ : U) ∉
         lowerPSeries p U (gc p):=by
 classical
 have hex : ∃ m:ℕ,∃ U : SG K,U.Normal∧IsOpen (U:Set K)∧IU p U∧Nat.card (K⧸U)=m:=by
  obtain ⟨U,hUn,hUo,hUu⟩:=hK.2
  exact ⟨Nat.card (K⧸U),U,hUn,hUo,hUu,rfl⟩
 let m₀:=Nat.find hex
 obtain ⟨U,hUn,hUo,hUu,hm₀⟩:=Nat.find_spec hex
 let _ : U.Normal:=hUn
 let B:=f0.qZ p hUu
 refine ⟨U,hUn,hUo,B,?_⟩
 by_contra hnot; push Not at hnot
 obtain ⟨g₀,hg₀nU,hg₀i⟩:=hnot
 let commU (g:K) (w:U) : U:=⟨g*w.1*g⁻¹ * w.1⁻¹,U.mul_mem (hUn.conj_mem _ w.2 g) (U.inv_mem w.2)⟩
 let Pε:=lowerPSeries p U (gc p)
 have hPεcl : IsClosed (Pε : Set U):=go Pε (B.hU.2.2.2 (gc p)).1
 have hPεconj : ∀ (k:K) {w:U},w∈Pε → fp U k w∈Pε :=
  fun k _ hw=>kt p U k (gc p) hw
 have hg₀all : ∀ w : U,commU g₀ w∈Pε:=by
  let H : SG U :=
   {
     carrier:={w:U | commU g₀ w∈Pε}
     one_mem':=by
       change commU g₀ 1∈Pε
       have : commU g₀ 1=1:=sE (by dsimp [commU]; group)
       rw [this]; exact Pε.one_mem
     mul_mem':=fun {a b} ha hb=>by
       change commU g₀ (a*b)∈Pε
       have : commU g₀ (a*b)=(commU g₀ a)*(a*(commU g₀ b)*a⁻¹):=sE (by dsimp [commU]; group)
       rw [this]; exact Pε.mul_mem ha ((lowerPSeries_normal p U (gc p)).conj_mem _ hb a)
     inv_mem':=fun {a} ha=>by
       change commU g₀ a⁻¹ ∈ Pε
       have : commU g₀ a⁻¹ = a⁻¹ * (commU g₀ a)⁻¹ * (a⁻¹)⁻¹:=sE (by dsimp [commU]; group)
       rw [this]; exact (lowerPSeries_normal p U (gc p)).conj_mem _ (Pε.inv_mem ha) a⁻¹ }
  have hHcl : IsClosed (H:Set U):=hPεcl.preimage ((g8 U g₀).mul continuous_inv)
  have hM : Subgroup.closure (Set.range B.u)≤H:=(closure_le _).mpr (by rintro _ ⟨i,rfl⟩; exact hg₀i i)
  have hG:=Subgroup.topologicalClosure_minimal _ hM hHcl
  rw [B.hdense] at hG
  exact fun w=>hG (Subgroup.mem_top w)
 let E : SG K :=
  {
   carrier:={g:K | ∀ w : U,commU g w∈Pε}
   one_mem':=fun w=>by
     have : commU 1 w=1:=sE (by dsimp [commU]; group)
     rw [this]; exact Pε.one_mem
   mul_mem':=fun {g₁ g₂} h₁ h₂ w=>by
     have : commU (g₁ * g₂) w=fp U g₁ (commU g₂ w)*commU g₁ w:=sE (by dsimp [commU,fp]; group)
     rw [this]; exact Pε.mul_mem (hPεconj g₁ (h₂ w)) (h₁ w)
   inv_mem':=fun {g} hg w=>by
     have : commU g⁻¹ w=fp U g⁻¹ (commU g w)⁻¹:=sE (by dsimp [commU,fp]; group)
     rw [this]; exact hPεconj g⁻¹ (Pε.inv_mem (hg w)) }
 have hEnorm : E.Normal:=⟨fun g hg k w=>by
  have : commU (k*g*k⁻¹) w=fp U k (commU g (fp U k⁻¹ w)):=sE (by dsimp [commU,fp]; group)
  rw [this]; exact hPεconj k (hg _)⟩
 have hUE : U≤E:=fun v hv w=>by
  have heq : commU v w=(⟨v,hv⟩ : U)*w*(⟨v,hv⟩ : U)⁻¹ * w⁻¹:=rfl
  rw [heq]; change _ ∈ lowerPSeries p U (gc p)
  rw [← gW B.hU.1 B.hU.2.2.1]
  exact B.hU.2.2.1 ⟨v,hv⟩ w
 let ON_U : OG K:=⟨U,hUn,hUo⟩
 have : Fn (K⧸U):=f2 hK.1 ON_U
 have hQ : IsPGroup p (K⧸U):=gh hK.1 ON_U
 let π:=mk' U
 have hπ : Surjective π:=QuotientGroup.mk'_surjective U
 have : (E.map π).Normal:=Subgroup.Normal.map hEnorm π hπ
 have hEne : E.map π ≠ ⊥:=fun hF=>hg₀nU <| (eq_one_iff g₀).mp <| by
  have : π g₀ ∈ E.map π:=⟨g₀,hg₀all,rfl⟩
  rwa [hF,mem_bot] at this
 have hZne:=jr hQ (E.map π) hEne
 have hZex : ∃ q : K⧸U,q∈E.map π ⊓ Subgroup.center (K⧸U)∧q≠1:=by
  by_contra hall; push Not at hall; apply hZne; rw [eq_bot_iff]; exact hall
 obtain ⟨q₁,hq₁,hq₁ne⟩:=hZex
 obtain ⟨t,ht⟩:=hQ q₁
 have hH : ∃ q : K⧸U,q∈E.map π ⊓ Subgroup.center (K⧸U)∧q≠1∧q^p=1:=by
  have hI : ∀ (s:ℕ) (q:K⧸U),q∈E.map π ⊓ Subgroup.center (K⧸U)→q≠1→q^(p^s)=1 → ∃ q' : K⧸U,q'∈E.map π ⊓ Subgroup.center (K⧸U)∧q'≠1∧q'^p=1:=fun s=>by
   induction s with
   | zero=>intro q _ hne h1; simp at h1; exact absurd h1 hne
   | succ s ihs =>
     intro q hq hne hqs
     by_cases h1 : q^(p^s)=1
     · exact ihs q hq hne h1
     · exact ⟨q^(p^s),Subgroup.pow_mem _ hq _,h1,by rwa [← pow_mul,← pow_succ]⟩
  exact hI t q₁ hq₁ hq₁ne ht
 obtain ⟨q₀,⟨⟨x,hxE,hxq₀⟩,hq₀C⟩,hq₀ne,hq₀p⟩:=hH
 have hxnU : x ∉ U:=fun hxU=>hq₀ne (hxq₀ ▸ (eq_one_iff x).mpr hxU)
 let U' : SG K:=U ⊔ Subgroup.zpowers x
 have hUU' : U≤U':=le_sup_left
 have hxU' : x∈U':=mem_sup_right (Subgroup.mem_zpowers x)
 have hU'norm : U'.Normal:=⟨fun y hy k=>by
  have hM : U'≤U'.comap (MulAut.conj k).toMonoidHom:=sup_le_iff.mpr
   ⟨fun u hu=>hUU' (hUn.conj_mem u hu k),Subgroup.zpowers_le.mpr (by
      show k*x*k⁻¹ ∈ U'
      have hE : π (k*x*k⁻¹ * x⁻¹)=1:=by
        simp only [map_mul,map_inv,hxq₀,Subgroup.mem_center_iff.mp hq₀C (π k)]; group
      have : k*x*k⁻¹ = (k*x*k⁻¹ * x⁻¹)*x:=by group
      rw [this]; exact U'.mul_mem (hUU' ((eq_one_iff _).mp hE)) hxU')⟩
  exact hM hy⟩
 have _ : U'.Normal:=hU'norm
 have hU'o : IsOpen (U' : Set K):=by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  refine ⟨(fun z=>z*y⁻¹) ⁻¹' (U:Set K),?_,hUo.preimage (continuous_id.mul continuous_const),by show y*y⁻¹ ∈ U; simp⟩
  intro z hz
  have : z=(z*y⁻¹)*y:=by group
  rw [this]; exact U'.mul_mem (hUU' hz) hy
 have hU'pro : PG p U':=k5 p hK.1 U' hU'o
 let incl : U →* U':={ toFun:=fun w=>⟨w.1,hUU' w.2⟩,map_one':=rfl,map_mul':=fun _ _ => rfl }
 have hB : Ct incl:=Continuous.subtype_mk continuous_subtype_val _
 have hU'fg : IsTopologicallyFG U':=by
  obtain ⟨S,hS⟩:=B.hU.2.1
  refine ⟨S.image incl ∪ {⟨x,hxU'⟩},?_⟩
  set L:=(Subgroup.closure ((S.image incl ∪ {⟨x,hxU'⟩} : FS U') : Set U')).topologicalClosure
  have hLcl : IsClosed (L:Set U'):=Subgroup.isClosed_topologicalClosure _
  have hUL : ∀ w : U,incl w∈L:=by
   have hM : Subgroup.closure (S:Set U)≤L.comap incl:=(closure_le _).mpr fun s hs =>
       le_topologicalClosure _ (Subgroup.subset_closure
         (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem incl hs))))
   have hG:=Subgroup.topologicalClosure_minimal _ hM (hLcl.preimage hB)
   rw [hS] at hG; exact fun w=>hG (Subgroup.mem_top w)
  have hxL : (⟨x,hxU'⟩ : U')∈L:=le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  rw [eq_top_iff]; intro y _
  have hKL : U'≤L.map U'.subtype:=sup_le_iff.mpr
   ⟨fun u hu=>⟨incl ⟨u,hu⟩,hUL ⟨u,hu⟩,rfl⟩,Subgroup.zpowers_le.mpr ⟨⟨x,hxU'⟩,hxL,rfl⟩⟩
  obtain ⟨z,hz,hzy⟩:=hKL y.2
  exact (sE hzy) ▸ hz
 have hU'tf : TF U':=fun g hg n hn hgn =>
  htf g.1 (fun h1=>hg (sE h1)) n hn (congrArg Subtype.val hgn)
 have hU'open : ∀ i:ℕ,IsOpen (lowerPSeries p U' i : Set U'):=fun i=>by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨V₀,hV₀o,hV₀eq⟩:=isOpen_induced_iff.mp (B.hU.2.2.2 i).1
  have hUiK : IsOpen (Subtype.val '' (lowerPSeries p U i : Set U)):=by
   have : Subtype.val '' (lowerPSeries p U i : Set U)=V₀ ∩ (U:Set K):=by
     ext z; simp only [Set.mem_image,SetLike.mem_coe,Set.mem_inter_iff]
     exact ⟨by rintro ⟨w,hw,rfl⟩; exact ⟨by
       change w∈Subtype.val ⁻¹' V₀; rw [hV₀eq]; exact hw,w.2⟩,
       fun ⟨hzV,hzU⟩ => ⟨⟨z,hzU⟩,by change (⟨z,hzU⟩ : U)∈(lowerPSeries p U i : Set U); rw [← hV₀eq]; exact hzV,rfl⟩⟩
   rw [this]; exact hV₀o.inter hUo
  let W : Set U':=(fun z : U'=>z.1*y.1⁻¹) ⁻¹' (Subtype.val '' (lowerPSeries p U i : Set U))
  refine ⟨W,?_,hUiK.preimage (continuous_subtype_val.mul continuous_const),⟨1,(lowerPSeries p U i).one_mem,by simp⟩⟩
  intro z hz
  obtain ⟨w,hw,hwz⟩:=hz
  have hwi : incl w∈lowerPSeries p U' i:=gD p incl hB i hw
  have : z=incl w*y:=sE (by
   change z.1=w.1*y.1; rw [hwz]; group)
  rw [this]; exact (lowerPSeries p U' i).mul_mem hwi hy
 have hU'pow : IP p U':=by
  let Q:=CP (if p=2 then 4 else p) U'
  have hpgN : (Subgroup.closure {x:U' | ∃ y : U',x=y^(if p=2 then 4 else p)}).Normal:=⟨fun z hz g=>closure_induction
     (by
       rintro _ ⟨y,rfl⟩; exact Subgroup.subset_closure ⟨g*y*g⁻¹,by
       have hc : ∀ n:ℕ,g*y^n*g⁻¹ = (g*y*g⁻¹)^n:=fun n=>by
         induction n with
         | zero=>simp
         | succ n ih=>rw [pow_succ,pow_succ,← ih]; group
       exact hc _⟩)
     (by
       simp) (fun a b _ _ ha hb=>by
       have : g*(a*b)*g⁻¹ = (g*a*g⁻¹)*(g*b*g⁻¹):=by group
       rw [this]; exact mul_mem ha hb)
     (fun a _ ha=>by
       have : g*a⁻¹ * g⁻¹ = (g*a*g⁻¹)⁻¹:=by group
       rw [this]; exact inv_mem ha) hz⟩
  have hQn : Q.Normal:=@Subgroup.is_normal_topologicalClosure U' _ _ _ _ hpgN
  have hPQ : ∀ w : U,w∈Pε → incl w∈Q:=fun w hw=>by
   dsimp [Pε] at hw
   rw [← gW B.hU.1 B.hU.2.2.1] at hw
   have hM : CP (if p=2 then 4 else p) U≤Q.comap incl:=Subgroup.topologicalClosure_minimal _
       ((closure_le _).mpr fun _ ⟨y,hy⟩ => hy ▸
         le_topologicalClosure _
          (Subgroup.subset_closure ⟨incl y,(map_pow incl y _).symm⟩))
       ((Subgroup.isClosed_topologicalClosure _).preimage hB)
   exact hM hw
  let Gset : SG U':=(Subgroup.map incl ⊤) ⊔ Subgroup.zpowers (⟨x,hxU'⟩ : U')
  have hGtop : Gset = ⊤:=by
   rw [eq_top_iff]; intro y _
   have : U'≤Gset.map U'.subtype:=sup_le_iff.mpr
     ⟨fun u hu=>⟨incl ⟨u,hu⟩,mem_sup_left ⟨⟨u,hu⟩,trivial,rfl⟩,rfl⟩,Subgroup.zpowers_le.mpr ⟨⟨x,hxU'⟩,mem_sup_right (Subgroup.mem_zpowers _),rfl⟩⟩
   obtain ⟨z,hz,hzy⟩:=this y.2; exact (sE hzy) ▸ hz
  have hA : ∀ a : U',(∀ w : U,a*incl w*a⁻¹ * (incl w)⁻¹ ∈ Q)→a*⟨x,hxU'⟩ * a⁻¹ * (⟨x,hxU'⟩ : U')⁻¹ ∈ Q → ∀ b : U',a*b*a⁻¹ * b⁻¹ ∈ Q:=fun a hU_a hx_a b=>by
   let Rb : SG U' :=
     {
       carrier:={b:U' | a*b*a⁻¹ * b⁻¹ ∈ Q}
       one_mem':=by show a*1*a⁻¹ * 1⁻¹ ∈ Q; simp [Q.one_mem]
       mul_mem':=fun {b₁ b₂} h₁ h₂ => by
         show a*(b₁ * b₂)*a⁻¹ * (b₁ * b₂)⁻¹ ∈ Q
         have : a*(b₁ * b₂)*a⁻¹ * (b₁ * b₂)⁻¹ = (a*b₁ * a⁻¹ * b₁⁻¹)*(b₁ * (a*b₂ * a⁻¹ * b₂⁻¹)*b₁⁻¹):=by group
         rw [this]; exact Q.mul_mem h₁ (hQn.conj_mem _ h₂ b₁)
       inv_mem':=fun {b₁} h₁ => by
         show a*b₁⁻¹ * a⁻¹ * (b₁⁻¹)⁻¹ ∈ Q
         have : a*b₁⁻¹ * a⁻¹ * (b₁⁻¹)⁻¹ = b₁⁻¹ * (a*b₁ * a⁻¹ * b₁⁻¹)⁻¹ * (b₁⁻¹)⁻¹:=by group
         rw [this]; exact hQn.conj_mem _ (Q.inv_mem h₁) b₁⁻¹ }
   have hM : Gset≤Rb:=sup_le_iff.mpr
     ⟨by rintro _ ⟨w,_,rfl⟩; exact hU_a w,Subgroup.zpowers_le.mpr hx_a⟩
   exact hM (hGtop ▸ Subgroup.mem_top b)
  have hD : ∀ a b : U',a*b*a⁻¹ * b⁻¹ ∈ Q→b*a*b⁻¹ * a⁻¹ ∈ Q:=fun a b h=>by
   have : b*a*b⁻¹ * a⁻¹ = (a*b*a⁻¹ * b⁻¹)⁻¹:=by group
   rw [this]; exact Q.inv_mem h
  intro a b; apply hD
  refine hA b (fun w=>hD _ _ ?_) (hD _ _ ?_) a
  ·
   refine hA (incl w) (fun w'=>hPQ _ (hUE w.2 w')) ?_ b
   have : incl w*⟨x,hxU'⟩ * (incl w)⁻¹ * (⟨x,hxU'⟩ : U')⁻¹ = (incl (commU x w))⁻¹:=sE (by dsimp [incl,commU]; group)
   rw [this]; exact Q.inv_mem (hPQ _ (hxE w))
  ·
   refine hA ⟨x,hxU'⟩ (fun w=>hPQ _ (hxE w)) ?_ b
   have : (⟨x,hxU'⟩ : U')*⟨x,hxU'⟩ * (⟨x,hxU'⟩ : U')⁻¹ * (⟨x,hxU'⟩ : U')⁻¹ = 1:=by
     group
   rw [this]; exact Q.one_mem
 have hU'unif : IU p U':=kg hU'pro hU'fg hU'pow hU'tf hU'open
 have : Fn (K⧸U'):=f2 hK.1 ⟨U',hU'norm,hU'o⟩
 have hlt : Nat.card (K⧸U') < m₀:=by
  have hL:=relIndex_mul_index hUU'
  have hidxU : U.index=m₀:=hm₀
  have hidxU' : U'.index=Nat.card (K⧸U'):=rfl
  have hC : 1 < U.relIndex U':=by
   change 1 < Nat.card (U'⧸U.comap U'.subtype)
   have : Fn (U'⧸U.comap U'.subtype):=by
     have hJ : U.relIndex U'*U'.index≠0:=by
       rw [hL]; exact (Nat.card_pos (α:=K⧸U)).ne'
     exact Nat.finite_of_card_ne_zero (left_ne_zero_of_mul hJ)
   rw [Finite.one_lt_card_iff_nontrivial]
   refine ⟨⟨QuotientGroup.mk ⟨x,hxU'⟩,1,fun h=>hxnU ?_⟩⟩
   exact (eq_one_iff (⟨x,hxU'⟩ : U')).mp h
  have hpos' : 0 < Nat.card (K⧸U'):=Nat.card_pos
  rw [hidxU,hidxU'] at hL
  nlinarith
 exact Nat.find_min hex hlt ⟨U',hU'norm,hU'o,hU'unif,rfl⟩
def fO {K:Type u} [Gp K] [TS K] [TG K]
  (U:SG K) [U.Normal] (g:K) : IA p U →+* IA p U :=
 iwasawaMap p (fp U g).toMonoidHom (g8 U g)
lemma jn {Γ₁ Γ₂ Γ₃ : Type u} [Gp Γ₁] [TS Γ₁]
  [Gp Γ₂] [TS Γ₂] [Gp Γ₃] [TS Γ₃]
  (ψ : Γ₂ →* Γ₃) (hψ : Ct ψ) (φ : Γ₁ →* Γ₂) (hφ : Ct φ)
  (x:IA p Γ₁) :
  iwasawaMap p ψ hψ (iwasawaMap p φ hφ x)=iwasawaMap p (ψ.comp φ) (hψ.comp hφ) x:=by
 refine sE (funext fun N => ?_)
 let N₂ : OG Γ₂:=⟨N.1.comap ψ,Subgroup.Normal.comap N.2.1 ψ,N.2.2.preimage hψ⟩
 let N₁ : OG Γ₁:=⟨N.1.comap (ψ.comp φ),Subgroup.Normal.comap N.2.1 _,N.2.2.preimage (hψ.comp hφ)⟩
 change mapDomainRingHom ℤ_[p] (QuotientGroup.map N₂.1 N.1 ψ (le_refl _))
   (mapDomainRingHom ℤ_[p] (QuotientGroup.map N₁.1 N₂.1 φ (le_refl _)) (x.1 N₁)) =
  mapDomainRingHom ℤ_[p] (QuotientGroup.map N₁.1 N.1 (ψ.comp φ) (le_refl _))
   (x.1 N₁)
 refine induction_linear (x.1 N₁) (by simp)
  (fun _ _ h₁ h₂ => by rw [map_add,map_add,map_add,h₁,h₂]) fun q r => ?_
 refine inductionOn' q fun g => ?_
 simp only [mapDomainRingHom_apply,mapDomain_single]
 rfl
lemma lI {Γ : Type u} [Gp Γ] [TS Γ] (x:IA p Γ) :
  iwasawaMap p (MonoidHom.id Γ) continuous_id x=x:=by
 refine sE (funext fun N => ?_)
 let N' : OG Γ:=⟨N.1.comap (MonoidHom.id Γ),N.2.1,N.2.2⟩
 have h1 : IT p N' N (le_refl _) (x.1 N')=x.1 N:=x.2 N' N (le_refl _)
 exact h1
lemma q6 {K:Type u} [Gp K] [TS K] [TG K]
  (U:SG K) [U.Normal] (g₁ g₂ : K) (x:IA p U) :
  fO p U g₁ (fO p U g₂ x)=fO p U (g₁ * g₂) x:=by
 have hB : (fp U g₁).toMonoidHom.comp (fp U g₂).toMonoidHom=(fp U (g₁ * g₂)).toMonoidHom:=by
  ext w; dsimp [fp]; group
 have hA : ∀ {φ ψ : U →* U} (hφ : Ct φ) (hψ : Ct ψ),φ = ψ → iwasawaMap p φ hφ x=iwasawaMap p ψ hψ x:=by rintro φ _ _ _ rfl; rfl
 exact (jn p (fp U g₁).toMonoidHom (g8 U g₁)
  (fp U g₂).toMonoidHom (g8 U g₂) x).trans (hA _ _ hB)
lemma lo {K:Type u} [Gp K] [TS K] [TG K]
  (U:SG K) [U.Normal] (x:IA p U) :
  fO p U 1 x=x:=by
 have hid : (fp U (1:K)).toMonoidHom=MonoidHom.id U:=by
  ext w; dsimp [fp]; group
 have hA : ∀ {φ ψ : U →* U} (hφ : Ct φ) (hψ : Ct ψ),φ = ψ → iwasawaMap p φ hφ x=iwasawaMap p ψ hψ x:=by rintro φ _ hφ hψ rfl; rfl
 have heq : fO p U 1 x=iwasawaMap p (MonoidHom.id U) continuous_id x:=hA _ _ hid
 exact heq.trans (lI p x)
lemma gK {K:Type u} [Gp K] [TS K] [TG K]
   (U:SG K) [U.Normal] (g:K) (x:IA p U) :
   fO p U g x=0↔x=0 :=
 ⟨fun h=>by
   have:=congrArg (fO p U g⁻¹) h
   rwa [map_zero,q6,inv_mul_cancel,lo] at this,
  by rintro rfl; exact map_zero _⟩
lemma lX {K:Type u} [Gp K] [TS K] [TG K]
  (U:SG K) [hUn : U.Normal] (B:f0 p U)
  [ID (IA p U)]
  [OreSet (NZ (IA p U))]
  (hmax : ∀ g : K,g ∉ U → ∃ i:Fin B.d,(⟨g*(B.u i).1*g⁻¹ * (B.u i).1⁻¹,U.mul_mem (hUn.conj_mem _ (B.u i).2 g) (U.inv_mem (B.u i).2)⟩ : U) ∉
     lowerPSeries p U (gc p))
  {g:K} (hg : g ∉ U) (r:IA p U) (hr : r≠0)
  (s:NZ (IA p U)) :
  ¬ (∀ a : IA p U,(r /ₒ s : OL (NZ (IA p U)) (IA p U))*(a /ₒ 1)=(fO p U g a /ₒ 1)*(r /ₒ s)):=by
 intro hinn
 obtain ⟨i,hi⟩:=hmax g hg
 let a:=fl p B.u i
 let ag:=fO p U g a
 have hs : (s:IA p U)≠0:=ne_zero s.2
 let c : NZ (IA p U):=oreDenom (s.1*ag) s
 let d : IA p U:=oreNum (s.1*ag) s
 have hcs : c.1*(s.1*ag)=d*s.1:=ore_eq (s.1*ag) s
 have hc : c.1≠0:=ne_zero c.2
 have hF : ∀ x y : IA p U,(x /ₒ (1:NZ (IA p U)))*(y /ₒ 1)=(x*y) /ₒ 1:=fun x y=>by
  rw [oreDiv_mul_oreDiv,oreDiv_eq_iff]
  have he:=ore_eq x (1:NZ (IA p U))
  simp only [coe_one,mul_one] at he
  exact ⟨oreDenom x 1,1,
   by change (oreDenom x 1).1*(x*y)=1*(oreNum x 1*y); rw [one_mul,← mul_assoc,← he],
   by change (oreDenom x 1).1*1=1*((oreDenom x 1).1*1); rw [one_mul]⟩
 have hA : ∀ (x:IA p U),((x*s.1) /ₒ (1:NZ (IA p U)))*(r /ₒ s)=(x*r) /ₒ 1:=fun x=>by
  rw [oreDiv_mul_oreDiv,oreDiv_eq_iff]
  have he:=ore_eq (x*s.1) s
  rw [← mul_assoc] at he
  have h1 : oreNum (x*s.1) s=(oreDenom (x*s.1) s).1*x:=mul_right_cancel₀ hs he.symm
  exact ⟨oreDenom (x*s.1) s,1,
   by change (oreDenom (x*s.1) s).1*(x*r)=1*(oreNum (x*s.1) s*r); rw [one_mul,h1,mul_assoc],
   by change (oreDenom (x*s.1) s).1*1=1*((oreDenom (x*s.1) s).1*1); rw [one_mul]⟩
 have hJ : c.1*r*a=d*r:=by
  have h1:=congrArg (((c.1*s.1) /ₒ (1:NZ (IA p U))) * ·) (hinn a)
  rw [← mul_assoc,hA c.1,hF,← mul_assoc,hF,
   show c.1*s.1*ag=d*s.1 by rwa [mul_assoc],hA d] at h1
  have hO : (c.1*r*a - d*r) /ₒ (1:NZ (IA p U))=0:=by
   have : (c.1*r*a - d*r) /ₒ (1:NZ (IA p U))+(d*r) /ₒ 1=(c.1*r*a) /ₒ 1:=by
    rw [add_oreDiv,sub_add_cancel]
   rw [h1] at this; exact add_right_cancel (this.trans (zero_add _).symm)
  exact sub_eq_zero.mp ((fP _ _).mp hO)
 have hC : ag=f6 p (fp U g (B.u i)) - 1:=by
  simp [ag,a,fl,fO,ju]
 have hH : (1:ℕ∞)≤B.val ag:=by
  rw [hC]; exact (fk B 1 _).mp (ga B _)
 have hM : (1:ℕ∞)≤B.val a:=by rw [B.v5]
 obtain ⟨vc,hvc⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hc)
 obtain ⟨vr,hvr⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hr)
 obtain ⟨vs,hvs⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hs)
 have hL : ((vc+1+gc p:ℕ):ℕ∞)≤B.val (c.1*ag - d):=by
  have hid : (c.1*ag - d)*s.1=c.1*(ag*s.1 - s.1*ag):=by
   have : c.1*s.1*ag=d*s.1:=by rwa [mul_assoc]
   calc
    (c.1*ag - d)*s.1=c.1*ag*s.1 - d*s.1:=sub_mul _ _ _
    _ = c.1*ag*s.1 - c.1*s.1*ag:=by rw [this]
    _ = c.1*(ag*s.1 - s.1*ag):=by noncomm_ring
  have hv:=congrArg B.val hid
  rw [B.val_mul,B.val_mul,← hvs,← hvc] at hv
  have hI:=B.qV ag s.1
  rw [← hvs] at hI
  have hK : ((vc+(1+vs+gc p):ℕ):ℕ∞)≤B.val (c.1*ag - d)+(vs:ℕ∞):=by
   rw [hv]; push_cast
   exact add_le_add le_rfl (le_trans (add_le_add (add_le_add hH le_rfl) le_rfl) hI)
  by_cases h0 : c.1*ag - d=0
  · simp [h0,(B.qT _).mpr rfl]
  ·
   obtain ⟨v1,hv1⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp h0)
   rw [← hv1] at hK ⊢; norm_cast at hK ⊢; omega
 have hN : ((vc+1+gc p:ℕ):ℕ∞)≤B.val (c.1*a - d):=by
  have hid : (c.1*a - d)*r=c.1*(a*r - r*a):=by
   calc
    (c.1*a - d)*r=c.1*a*r - d*r:=sub_mul _ _ _
    _ = c.1*a*r - c.1*r*a:=by rw [hJ]
    _ = c.1*(a*r - r*a):=by noncomm_ring
  have hv:=congrArg B.val hid
  rw [B.val_mul,B.val_mul,← hvr,← hvc] at hv
  have hI:=B.qV a r
  rw [← hvr] at hI
  have hK : ((vc+(1+vr+gc p):ℕ):ℕ∞)≤B.val (c.1*a - d)+(vr:ℕ∞):=by
   rw [hv]; push_cast
   exact add_le_add le_rfl (le_trans (add_le_add (add_le_add hM le_rfl) le_rfl) hI)
  by_cases h0 : c.1*a - d=0
  · simp [h0,(B.qT _).mpr rfl]
  ·
   obtain ⟨v2,hv2⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp h0)
   rw [← hv2] at hK ⊢; norm_cast at hK ⊢; omega
 have hB : ((1+gc p:ℕ):ℕ∞)≤B.val (ag - a):=by
  have h1 : ((vc+1+gc p:ℕ):ℕ∞)≤B.val (c.1*(ag - a)):=by
   rw [show c.1*(ag - a)=(c.1*ag - d)+(-(c.1*a - d)) by noncomm_ring]
   exact le_trans (le_min hL (by rwa [B.v7])) (B.qX _ _)
  rw [B.val_mul,← hvc] at h1
  by_cases h0 : ag - a=0
  · simp [h0,(B.qT _).mpr rfl]
  ·
   obtain ⟨vd,hvd⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp h0)
   rw [← hvd] at h1 ⊢; norm_cast at h1 ⊢; omega
 let w : U:=(B.u i)⁻¹ * fp U g (B.u i)
 have hG : f6 p w - 1=f6 p (B.u i)⁻¹ * (ag - a):=by
  have h1 : f6 p (B.u i)⁻¹ * (f6 p (fp U g (B.u i)) - f6 p (B.u i))=f6 p w - 1:=by
   rw [mul_sub,← gT,← gT,inv_mul_cancel,kd]
  rw [← h1,hC]; dsimp only [a,fl]; congr 1; abel
 have hvw : ((1+gc p:ℕ):ℕ∞)≤B.val (f6 p w - 1):=by
  rw [hG,B.val_mul]
  exact le_trans (by simpa using hB) (add_le_add (OrderBot.bot_le _) le_rfl)
 have hD : w∈lowerPSeries p U (gc p):=B.qH w hvw
 have hE:=(lowerPSeries_normal p U (gc p)).conj_mem w hD (B.u i)
 apply hi
 convert hE using 1
 apply sE; dsimp [w,fp]; group
def fs {Γ : Type u} [Gp Γ] [TS Γ]
  (U:SG Γ) : IA p U →+* IA p Γ :=
 iwasawaMap p U.subtype continuous_subtype_val
lemma kl {Γ : Type u} [Gp Γ] [TS Γ] [TG Γ]
  (U:SG Γ) [U.Normal] (g : Γ) (a:IA p U) :
  f6 p g*fs p U a=fs p U (fO p U g a)*f6 p g:=by
 refine sE (funext fun N => ?_)
 let NU : OG U:=⟨N.1.comap U.subtype,Subgroup.Normal.comap N.2.1 U.subtype,N.2.2.preimage continuous_subtype_val⟩
 let NUg : OG U:=⟨N.1.comap (U.subtype.comp (fp U g).toMonoidHom),Subgroup.Normal.comap N.2.1 _,N.2.2.preimage (continuous_subtype_val.comp (g8 U g))⟩
 have heqN : NUg=NU:=sE (by
  ext w; change g*w.1*g⁻¹ ∈ N.1↔w.1∈N.1
  exact ⟨fun h=>by have:=N.2.1.conj_mem _ h g⁻¹; convert this using 1; group,fun h=>N.2.1.conj_mem _ h g⟩)
 have hA : fs p U (fO p U g a)=iwasawaMap p (U.subtype.comp (fp U g).toMonoidHom)
    (continuous_subtype_val.comp (g8 U g)) a :=
  jn p U.subtype continuous_subtype_val _ _ a
 rw [hA]
 change single (QuotientGroup.mk g) 1*mapDomainRingHom ℤ_[p] (QuotientGroup.map NU.1 N.1 U.subtype (le_refl _))
    (a.1 NU) =
  mapDomainRingHom ℤ_[p]
   (QuotientGroup.map NUg.1 N.1 (U.subtype.comp (fp U g).toMonoidHom) (le_refl _))
   (a.1 NUg)*single (QuotientGroup.mk g) 1
 have hC : ∀ (N' : OG U) (hN' : N'.1=NU.1) (b:MA ℤ_[p] (U⧸N'.1)),single (QuotientGroup.mk (s:=N.1) g) (1:ℤ_[p])*mapDomainRingHom ℤ_[p]
     (QuotientGroup.map N'.1 N.1 U.subtype (by rw [hN'])) b =
   mapDomainRingHom ℤ_[p]
    (QuotientGroup.map N'.1 N.1 (U.subtype.comp (fp U g).toMonoidHom)
     (by rw [hN',← heqN])) b *
    single (QuotientGroup.mk (s:=N.1) g) 1:=fun N' hN' b=>by
  refine induction_linear b (by simp)
   (fun _ _ h₁ h₂ => by rw [map_add,map_add,mul_add,add_mul,h₁,h₂]) fun q r => ?_
  refine inductionOn' q fun w => ?_
  simp only [mapDomainRingHom_apply,mapDomain_single,single_mul_single,one_mul,mul_one]
  congr 1
  change QuotientGroup.mk g*QuotientGroup.mk w.1=QuotientGroup.mk (g*w.1*g⁻¹)*QuotientGroup.mk g
  rw [← mk_mul,← mk_mul]; congr 1; group
 have hB : ∀ (M:OG U) (hM : M=NU),single (QuotientGroup.mk (s:=N.1) g) (1:ℤ_[p])*mapDomainRingHom ℤ_[p]
     (QuotientGroup.map NU.1 N.1 U.subtype (le_refl _)) (a.1 NU) =
   mapDomainRingHom ℤ_[p]
    (QuotientGroup.map M.1 N.1 (U.subtype.comp (fp U g).toMonoidHom)
     (by rw [hM,← heqN])) (a.1 M) *
    single (QuotientGroup.mk (s:=N.1) g) 1:=by
  rintro _ rfl; exact hC NU rfl (a.1 NU)
 exact hB NUg heqN
lemma lA {Γ : Type u} [Gp Γ] [TS Γ] [TG Γ]
  (hΓ : PG p Γ) (U:SG Γ) [hUn : U.Normal] (hUo : IsOpen (U:Set Γ))
  (rep : Γ ⧸ U→Γ) (hI : ∀ q,QuotientGroup.mk (s:=U) (rep q)=q) :
  Injective (fs p U) ∧
  (∀ f : Γ ⧸ U→IA p U,(@Finset.univ (Γ ⧸ U) (@Fintype.ofFinite (Γ ⧸ U)
     (f2 hΓ ⟨U,hUn,hUo⟩))).sum
     (fun q=>fs p U (f q)*f6 p (rep q))=0→f=0) ∧
  (∀ x : IA p Γ,∃ f : Γ ⧸ U→IA p U,x=(@Finset.univ (Γ ⧸ U) (@Fintype.ofFinite (Γ ⧸ U)
     (f2 hΓ ⟨U,hUn,hUo⟩))).sum
     (fun q=>fs p U (f q)*f6 p (rep q))):=by
 classical
 have : Fn (Γ ⧸ U):=f2 hΓ ⟨U,hUn,hUo⟩
 let _ : FT (Γ ⧸ U):=ofFinite _
 have hB : ∀ M : OG U,∃ N : OG Γ,N.1≤U∧N.1.comap U.subtype≤M.1:=fun M=>by
  have:=hΓ.1; have:=hΓ.2.1; have:=hΓ.2.2.1
  obtain ⟨V₀,hV₀o,hV₀eq⟩:=isOpen_induced_iff.mp M.2.2
  have hMo : IsOpen (Subtype.val '' (M.1 : Set U)):=by
   have : Subtype.val '' (M.1 : Set U)=V₀ ∩ (U:Set Γ):=by
     ext z; simp only [Set.mem_image,SetLike.mem_coe,Set.mem_inter_iff]
     exact ⟨by rintro ⟨w,hw,rfl⟩; exact ⟨by
      change w∈Subtype.val ⁻¹' V₀; rw [hV₀eq]; exact hw,w.2⟩,
      fun ⟨hzV,hzU⟩ => ⟨⟨z,hzU⟩,by change (⟨z,hzU⟩ : U)∈(M.1 : Set U); rw [← hV₀eq]; exact hzV,rfl⟩⟩
   rw [this]; exact hV₀o.inter hUo
  obtain ⟨N,hN⟩:=g5 hMo ⟨1,M.1.one_mem,rfl⟩
  refine ⟨N,fun x hx=>by
   obtain ⟨w,_,rfl⟩:=hN hx; exact w.2,
   fun w hw=>by obtain ⟨w',hw',hww'⟩:=hN hw; exact (sE hww') ▸ hw'⟩
 have hC : ∀ (N:OG Γ) (hNU : N.1≤U)
   (f : Γ ⧸ U→IA p U) (q : Γ ⧸ U) (w:U),
   let NU : OG U:=⟨N.1.comap U.subtype,Subgroup.Normal.comap N.2.1 _,N.2.2.preimage continuous_subtype_val⟩
   ((∑ q' : Γ ⧸ U,fs p U (f q')*f6 p (rep q')).1 N).coeff
     (QuotientGroup.mk (w.1*rep q)) =
   ((f q).1 NU).coeff (QuotientGroup.mk w):=by
  intro N hNU f q w NU
  have hG : ((∑ q' : Γ ⧸ U,fs p U (f q')*f6 p (rep q')).1 N).coeff
     (QuotientGroup.mk (w.1*rep q)) =
     ∑ q' : Γ ⧸ U,(((fs p U (f q')).1 N*single (QuotientGroup.mk (rep q')) 1)).coeff
       (QuotientGroup.mk (w.1*rep q)):=by
   have : ∀ T : FS (Γ ⧸ U),((∑ q'∈T,fs p U (f q')*f6 p (rep q')).1 N).coeff
       (QuotientGroup.mk (w.1*rep q)) =
      ∑ q'∈T,(((fs p U (f q')).1 N*single (QuotientGroup.mk (rep q')) 1)).coeff
        (QuotientGroup.mk (w.1*rep q)):=fun T=>by
     induction T using induction_on with
     | empty=>rfl
     | insert a T hnot ih =>
      rw [sum_insert hnot,sum_insert hnot]; exact congrArg (_ + ·) ih
   exact this univ
  rw [hG]
  have hD : ∀ (q' : Γ ⧸ U) (b:MA ℤ_[p] (U⧸NU.1)),((mapDomainRingHom ℤ_[p]
      (QuotientGroup.map NU.1 N.1 U.subtype (le_refl _)) b *
      single (QuotientGroup.mk (rep q')) 1)).coeff
       (QuotientGroup.mk (w.1*rep q)) =
     if q'=q then b.coeff (QuotientGroup.mk w) else 0:=fun q' b=>by
   refine induction_linear b (by simp)
     (fun a₁ a₂ h₁ h₂ => by
      have hca : ∀ (M:Type u) [Gp M] (u v : MA ℤ_[p] M) (z:M),(u+v).coeff z=u.coeff z+v.coeff z:=fun _ _ _ _ _ => rfl
      rw [map_add,add_mul,hca,h₁,h₂,hca]; split_ifs <;> simp) fun qw r => ?_
   refine inductionOn' qw fun w' => ?_
   simp only [mapDomainRingHom_apply,mapDomain_single,single_mul_single,mul_one,MonoidAlgebra.coeff_single,single_apply]
   by_cases hqq : q'=q
   ·
     subst hqq; rw [if_pos rfl]
     have hE : (QuotientGroup.mk (s:=N.1) (w'.1*rep q')=QuotientGroup.mk (w.1*rep q'))↔(QuotientGroup.mk (s:=NU.1) w'=QuotientGroup.mk w):=by
      rw [QuotientGroup.eq,QuotientGroup.eq]
      change (w'.1*rep q')⁻¹ * (w.1*rep q')∈N.1↔(w'⁻¹ * w).1∈N.1
      have : (w'.1*rep q')⁻¹ * (w.1*rep q')=(rep q')⁻¹ * (w'.1⁻¹ * w.1)*((rep q')⁻¹)⁻¹:=by group
      rw [this]; exact ⟨fun h=>by
       have hcm : rep q'*((rep q')⁻¹ * (w'.1⁻¹ * w.1)*((rep q')⁻¹)⁻¹)*(rep q')⁻¹ ∈ N.1:=N.2.1.conj_mem _ h (rep q'); have heq : w'.1⁻¹ * w.1=rep q'*((rep q')⁻¹ * (w'.1⁻¹ * w.1)*((rep q')⁻¹)⁻¹)*(rep q')⁻¹:=by group
       exact show w'.1⁻¹ * w.1∈N.1 from heq.symm ▸ hcm,
       fun h=>N.2.1.conj_mem _ h (rep q')⁻¹⟩
     change (if QuotientGroup.mk (s:=N.1) (w'.1*rep q')=QuotientGroup.mk (w.1*rep q') then r else 0)=if QuotientGroup.mk (s:=NU.1) w'=QuotientGroup.mk w then r else 0
     by_cases hw' : QuotientGroup.mk (s:=NU.1) w'=QuotientGroup.mk w
     · rw [if_pos (hE.mpr hw'),if_pos hw']
     · rw [if_neg (mt hE.mp hw'),if_neg hw']
   ·
     rw [if_neg hqq,if_neg]
     intro heq
     apply hqq
     have hH : (w'.1*rep q')⁻¹ * (w.1*rep q)∈U:=hNU (QuotientGroup.eq.mp heq)
     have hF : QuotientGroup.mk (s:=U) (w'.1*rep q')=QuotientGroup.mk (w.1*rep q):=QuotientGroup.eq.mpr hH
     simp only [mk_mul,(eq_one_iff w'.1).mpr w'.2,(eq_one_iff w.1).mpr w.2,one_mul,hI] at hF
     exact hF
  have hJ : ∀ q',(((fs p U (f q')).1 N*single (QuotientGroup.mk (rep q')) 1)).coeff
      (QuotientGroup.mk (w.1*rep q)) =
     if q'=q then ((f q').1 NU).coeff (QuotientGroup.mk w) else 0 :=
   fun q'=>hD q' ((f q').1 NU)
  simp_rw [hJ,sum_ite_eq',mem_univ,if_true]
 have hli : ∀ f : Γ ⧸ U→IA p U,∑ q : Γ ⧸ U,fs p U (f q)*f6 p (rep q)=0→f=0:=fun f hf=>by
  ext q : 1
  refine sE (funext fun M => ?_)
  obtain ⟨N,hNU,hNM⟩:=hB M
  let NU : OG U:=⟨N.1.comap U.subtype,Subgroup.Normal.comap N.2.1 _,N.2.2.preimage continuous_subtype_val⟩
  rw [← (f q).2 NU M hNM]
  suffices h0 : (f q).1 NU=0 by rw [h0,map_zero]; rfl
  refine MonoidAlgebra.ext (Finsupp.ext fun qw => ?_)
  refine inductionOn' qw fun w => ?_
  have hcw:=hC N hNU f q w
  have hf' : ∑ q' : Γ ⧸ U,fs p U (f q')*f6 p (rep q')=0:=by convert hf
  rw [hf'] at hcw; exact hcw.symm
 refine ⟨?_,hli,?_⟩
 ·
  intro a₁ a₂ h
  have h0 : fs p U (a₁ - a₂)=0:=by rw [map_sub,h,sub_self]
  have hf:=hli (fun q=>if q=1 then a₁ - a₂ else 0) (by
   have : ∑ q : Γ ⧸ U,fs p U (if q=1 then a₁ - a₂ else 0)*f6 p (rep q)=fs p U (a₁ - a₂)*f6 p (rep 1):=by
     simp [apply_ite (fs p U)]
   rw [this,h0,zero_mul])
  exact sub_eq_zero.mp (by simpa using congrFun hf 1)
 ·
  intro x
  have hUpro : PG p U:=k5 p hΓ U hUo
  let slice : ∀ (q : Γ ⧸ U) (N:OG Γ) (_ : N.1≤U),MA ℤ_[p] (U⧸N.1.comap U.subtype):=fun q N _ =>
   let _ : (N.1.comap U.subtype).Normal:=Subgroup.Normal.comap N.2.1 _
   let NU : OG U:=⟨N.1.comap U.subtype,inferInstance,N.2.2.preimage continuous_subtype_val⟩
   have : Fn (U⧸N.1.comap U.subtype):=f2 hUpro NU
   (gP ℤ_[p] (U⧸N.1.comap U.subtype)).symm fun qw =>
     liftOn' qw (fun w : U=>(x.1 N).coeff (QuotientGroup.mk (w.1*rep q)))
      fun w₁ w₂ h12=>by
       have hm : w₁.1⁻¹ * w₂.1∈N.1:=(leftRel_apply (s:=N.1.comap U.subtype)).mp h12
       congr 1; apply QuotientGroup.eq.mpr
       have : (w₁.1*rep q)⁻¹ * (w₂.1*rep q)=(rep q)⁻¹ * (w₁.1⁻¹ * w₂.1)*((rep q)⁻¹)⁻¹:=by group
       rw [this]; exact N.2.1.conj_mem _ hm (rep q)⁻¹
  have hA : ∀ (q : Γ ⧸ U) (N₁ N₂ : OG Γ)
     (h₁ : N₁.1≤U) (h₂ : N₂.1≤U) (h12 : N₁.1≤N₂.1),
     let NU₁ : OG U:=⟨N₁.1.comap U.subtype,Subgroup.Normal.comap N₁.2.1 _,N₁.2.2.preimage continuous_subtype_val⟩
     let NU₂ : OG U:=⟨N₂.1.comap U.subtype,Subgroup.Normal.comap N₂.2.1 _,N₂.2.2.preimage continuous_subtype_val⟩
     IT p NU₁ NU₂ (Subgroup.comap_mono h12) (slice q N₁ h₁)=slice q N₂ h₂:=fun q N₁ N₂ h₁ h₂ h12=>by
   let NU₁ : OG U:=⟨N₁.1.comap U.subtype,Subgroup.Normal.comap N₁.2.1 _,N₁.2.2.preimage continuous_subtype_val⟩
   let NU₂ : OG U:=⟨N₂.1.comap U.subtype,Subgroup.Normal.comap N₂.2.1 _,N₂.2.2.preimage continuous_subtype_val⟩
   have : Fn (U⧸NU₁.1):=f2 hUpro NU₁
   have : Fn (U⧸NU₂.1):=f2 hUpro NU₂
   have : Fn (Γ ⧸ N₁.1):=f2 hΓ N₁
   let _ : FT (U⧸NU₁.1):=ofFinite _
   let _ : FT (Γ ⧸ N₁.1):=ofFinite _
   refine MonoidAlgebra.ext (Finsupp.ext fun qw₂ => ?_)
   refine inductionOn' qw₂ fun w₂ => ?_
   rw [fx p NU₁ NU₂ (Subgroup.comap_mono h12)]
   change (∑ qw₁ : U⧸NU₁.1 with
      QuotientGroup.map NU₁.1 NU₂.1 (MonoidHom.id U) _ qw₁ = QuotientGroup.mk w₂,
      (slice q N₁ h₁).coeff qw₁) =
     (x.1 N₂).coeff (QuotientGroup.mk (w₂.1*rep q))
   rw [← x.2 N₁ N₂ h12,fx p N₁ N₂ h12]
   let ψ : U⧸NU₁.1→Γ ⧸ N₁.1:=fun qw₁ =>
     liftOn' qw₁ (fun w₁ : U=>QuotientGroup.mk (w₁.1*rep q)) fun a b hab=>by
      apply QuotientGroup.eq.mpr
      have hm : a.1⁻¹ * b.1∈N₁.1:=(leftRel_apply (s:=N₁.1.comap U.subtype)).mp hab
      have : (a.1*rep q)⁻¹ * (b.1*rep q)=(rep q)⁻¹ * (a.1⁻¹ * b.1)*((rep q)⁻¹)⁻¹:=by group
      rw [this]; exact N₁.2.1.conj_mem _ hm (rep q)⁻¹
   refine Finset.sum_bij (fun qw₁ _ => ψ qw₁) ?_ ?_ ?_ ?_
   ·
     intro qw₁ hqw₁; refine inductionOn' qw₁ (fun w₁ hw₁ => ?_) hqw₁
     rw [mem_filter] at hw₁ ⊢
     refine ⟨mem_univ _,QuotientGroup.eq.mpr ?_⟩
     have hm : w₁.1⁻¹ * w₂.1∈N₂.1:=(QuotientGroup.eq (s:=NU₂.1)).mp hw₁.2
     change (w₁.1*rep q)⁻¹ * (w₂.1*rep q)∈N₂.1
     have : (w₁.1*rep q)⁻¹ * (w₂.1*rep q)=(rep q)⁻¹ * (w₁.1⁻¹ * w₂.1)*((rep q)⁻¹)⁻¹:=by group
     rw [this]; exact N₂.2.1.conj_mem _ hm (rep q)⁻¹
   ·
     intro a _ b _; refine inductionOn₂' a b fun w₁ w₁' h => ?_
     apply QuotientGroup.eq.mpr
     have hm:=QuotientGroup.eq.mp h
     change w₁.1⁻¹ * w₁'.1∈N₁.1
     have h3:=N₁.2.1.conj_mem _ (show (w₁.1*rep q)⁻¹ * (w₁'.1*rep q)∈N₁.1 from hm) (rep q)
     rwa [show rep q*((w₁.1*rep q)⁻¹ * (w₁'.1*rep q))*(rep q)⁻¹=w₁.1⁻¹ * w₁'.1 by group] at h3
   ·
     intro g₁ hg₁; refine inductionOn' g₁ (fun g hg => ?_) hg₁
     rw [mem_filter] at hg
     have hm : g*(rep q)⁻¹ ∈ U:=by
      have hg2 : g⁻¹ * (w₂.1*rep q)∈N₂.1:=QuotientGroup.eq.mp hg.2
      have h1 : g⁻¹ * (w₂.1*rep q)∈U:=h₂ hg2
      have h2:=U.mul_mem w₂.2 (hUn.conj_mem _ (U.inv_mem h1) (rep q))
      rwa [show w₂.1*(rep q*(g⁻¹ * (w₂.1*rep q))⁻¹ * (rep q)⁻¹)=g*(rep q)⁻¹ by group] at h2
     refine ⟨QuotientGroup.mk ⟨g*(rep q)⁻¹,hm⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,
      by change QuotientGroup.mk (g*(rep q)⁻¹ * rep q)=QuotientGroup.mk g; group⟩
     apply QuotientGroup.eq.mpr
     change (g*(rep q)⁻¹)⁻¹ * w₂.1∈N₂.1
     have h3:=N₂.2.1.conj_mem _ (show g⁻¹ * (w₂.1*rep q)∈N₂.1 from QuotientGroup.eq.mp hg.2) (rep q)
     rwa [show rep q*(g⁻¹ * (w₂.1*rep q))*(rep q)⁻¹=(g*(rep q)⁻¹)⁻¹ * w₂.1 by group] at h3
   · intro qw₁ _; refine inductionOn' qw₁ fun _ => rfl
  let f : Γ ⧸ U→IA p U:=fun q =>
   ⟨fun M =>
     let c:=hB M
     let N:=c.choose
     let NU : OG U:=⟨N.1.comap U.subtype,Subgroup.Normal.comap N.2.1 _,N.2.2.preimage continuous_subtype_val⟩
     IT p NU M c.choose_spec.2 (slice q N c.choose_spec.1),
    fun M₁ M₂ hM=>by
     let N₁:=(hB M₁).choose
     let h₁:=(hB M₁).choose_spec
     let N₂:=(hB M₂).choose
     let h₂:=(hB M₂).choose_spec
     let N₀ : OG Γ:=⟨N₁.1 ⊓ N₂.1,inferInstance,N₁.2.2.inter N₂.2.2⟩
     have h₀U : N₀.1≤U:=le_trans inf_le_left h₁.1
     let NU₀ : OG U:=⟨N₀.1.comap U.subtype,Subgroup.Normal.comap N₀.2.1 _,N₀.2.2.preimage continuous_subtype_val⟩
     let NU₁ : OG U:=⟨N₁.1.comap U.subtype,Subgroup.Normal.comap N₁.2.1 _,N₁.2.2.preimage continuous_subtype_val⟩
     let NU₂ : OG U:=⟨N₂.1.comap U.subtype,Subgroup.Normal.comap N₂.2.1 _,N₂.2.2.preimage continuous_subtype_val⟩
     have htr : ∀ (A B C : OG U) (hAB : A.1≤B.1) (hBC : B.1≤C.1)
       (z:MA ℤ_[p] (U⧸A.1)),
       IT p B C hBC (IT p A B hAB z)=IT p A C (le_trans hAB hBC) z:=fun A B C hAB hBC z =>
      induction_linear z (by simp)
       (fun _ _ ha hb=>by simp [map_add,ha,hb]) fun qw r =>
       inductionOn' qw fun _ => by
        simp only [IT,iwasawaTransition,mapDomainRingHom_apply,mapDomain_single]; rfl
     exact (htr NU₁ M₁ M₂ h₁.2 hM _).trans ((congrArg (IT p NU₁ M₂ _) (hA q N₀ N₁ h₀U h₁.1 inf_le_left).symm).trans
      ((htr NU₀ NU₁ M₂ (Subgroup.comap_mono inf_le_left) _ _).trans ((htr NU₀ NU₂ M₂ (Subgroup.comap_mono inf_le_right) h₂.2 _).symm.trans
       (congrArg (IT p NU₂ M₂ h₂.2) (hA q N₀ N₂ h₀U h₂.1 inf_le_right)))))⟩
  refine Exists.intro f ?_
  have hft : @ofFinite (Γ ⧸ U) (f2 hΓ ⟨U,hUn,hUo⟩)=‹FT (Γ ⧸ U)›:=Subsingleton.elim _ _
  rw [hft]; refine sE (funext fun N => ?_)
  let N' : OG Γ:=⟨N.1 ⊓ U,inferInstance,N.2.2.inter hUo⟩
  have hN'N : N'.1≤N.1:=inf_le_left
  have hN'U : N'.1≤U:=inf_le_right
  rw [← x.2 N' N hN'N,← (∑ q,fs p U (f q)*f6 p (rep q)).2 N' N hN'N]
  congr 1
  refine MonoidAlgebra.ext (Finsupp.ext fun qg => ?_)
  refine inductionOn' qg fun g => ?_
  let q : Γ ⧸ U:=QuotientGroup.mk g
  have hwU : g*(rep q)⁻¹ ∈ U:=by
   have hq : QuotientGroup.mk (s:=U) (rep q)=QuotientGroup.mk g:=hI q
   have hm:=QuotientGroup.eq.mp hq
   have h2:=hUn.conj_mem _ hm (rep q)
   rwa [show rep q*((rep q)⁻¹ * g)*(rep q)⁻¹=g*(rep q)⁻¹ by group] at h2
  let w : U:=⟨g*(rep q)⁻¹,hwU⟩
  have hgw : w.1*rep q=g:=by dsimp [w]; group
  rw [← hgw,hC N' hN'U f q w]
  let NU' : OG U:=⟨N'.1.comap U.subtype,Subgroup.Normal.comap N'.2.1 _,N'.2.2.preimage continuous_subtype_val⟩
  let N₁:=(hB NU').choose
  let h₁:=(hB NU').choose_spec
  let N₀ : OG Γ:=⟨N'.1 ⊓ N₁.1,inferInstance,N'.2.2.inter N₁.2.2⟩
  let NU₀ : OG U:=⟨N₀.1.comap U.subtype,Subgroup.Normal.comap N₀.2.1 _,N₀.2.2.preimage continuous_subtype_val⟩
  let NU₁ : OG U:=⟨N₁.1.comap U.subtype,Subgroup.Normal.comap N₁.2.1 _,N₁.2.2.preimage continuous_subtype_val⟩
  have hfq : (f q).1 NU'=slice q N' hN'U:=by
   change IT p NU₁ NU' h₁.2 (slice q N₁ h₁.1)=slice q N' hN'U
   rw [← hA q N₀ N₁ (le_trans inf_le_left hN'U) h₁.1 inf_le_right,← hA q N₀ N' (le_trans inf_le_left hN'U) hN'U inf_le_left]
   generalize slice q N₀ (le_trans inf_le_left hN'U)=z
   exact induction_linear z (by rw [map_zero,map_zero,map_zero])
     (fun _ _ ha hb=>by rw [map_add,map_add,map_add,ha,hb]) fun qw r =>
     inductionOn' qw fun _ => by
      simp only [IT,iwasawaTransition,mapDomainRingHom_apply,mapDomain_single]; rfl
  rw [hfq]; rfl
lemma kO {Γ : Type u} [Gp Γ] [TS Γ]
  [TG Γ] (hΓ : PG p Γ) (U:SG Γ) [hUn : U.Normal]
  (hUo : IsOpen (U:Set Γ)) {M:Type v} [AG M] [Md (IA p Γ) M]
  (hM : MF (IA p Γ) M) :
  letI : Md (IA p U) M:=compHom M (fs p U)
  MF (IA p U) M:=by
 classical
 let _ : Md (IA p U) M:=compHom M (fs p U)
 have : Fn (Γ ⧸ U):=f2 hΓ ⟨U,hUn,hUo⟩
 let _ : FT (Γ ⧸ U):=ofFinite _
 choose rep hA using mk_surjective (s:=U)
 obtain ⟨_,_,hspan⟩:=lA p hΓ U hUo rep hA
 obtain ⟨G,hG⟩:=hM.fg_top
 let S : FS M:=G.biUnion fun m=>univ.image fun q : Γ ⧸ U=>f6 p (rep q)•m
 have hrm : ∀ (r:IA p Γ) (m:M),m∈G → r•m∈Submodule.span (IA p U) (S:Set M):=fun r m hm=>by
  obtain ⟨f,hf⟩:=hspan r
  rw [hf,sum_smul]
  exact sum_mem fun q _ => mul_smul (fs p U (f q)) (f6 p (rep q)) m ▸
   Submodule.smul_mem _ (f q) (subset_span (Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_image_of_mem _ (mem_univ q)⟩)))
 have hall : ∀ y∈Submodule.span (IA p Γ) (G:Set M),∀ r : IA p Γ,r•y∈Submodule.span (IA p U) (S:Set M):=fun y hy =>
  span_induction (fun m hm r=>hrm r m hm) (fun _ => by simp)
   (fun _ _ _ _ ha hb r=>by rw [smul_add]; exact add_mem (ha r) (hb r))
   (fun r' _ _ hz r=>by rw [smul_smul]; exact hz (r*r')) hy
 refine finite_def.mpr ⟨S,eq_top_iff.mpr fun x _ => ?_⟩
 simpa using hall x (hG ▸ mem_top) 1
lemma simpleArtinian_isotypic.{w} {D A : Type u} [DR D] [Ring A] (ι : D →+* A)
  (L:SM A A) (dL:ℕ)
  (hL_fin : letI : Md D L:=compHom L ι; MF D L)
  (hdL : (letI : Md D L:=compHom L ι; finrank D L)=dL)
  (hL_simple : ∀ J : SM A A,J≤L→J = ⊥ ∨ J=L)
  {W:Type w} [AG W] [Md A W]
  (hWf : letI : Md D W:=compHom W ι; MF D W)
  (hspan : ∀ y : W,y ∈ ⨆ φ : L →ₗ[A] W,LinearMap.range φ) :
  ∃ q:ℕ,Nonempty ((Fin q→L) ≃ₗ[A] W):=by
 let _ : Md D L:=compHom L ι
 let _ : Md D W:=compHom W ι
 have _ : MF D L:=hL_fin
 have _ : MF D W:=hWf
 have hA : ∀ (rem q:ℕ) (P:(Fin q→L) →ₗ[A] W),Injective P→finrank D W - q*dL≤rem → ∃ q':ℕ,Nonempty ((Fin q'→L) ≃ₗ[A] W):=by
  intro rem
  induction rem with
  | zero =>
   intro q P hPinj hE
   let _ : Md D (Fin q→L):=compHom (Fin q→L) ι
   let PD : (Fin q→L) →ₗ[D] W :=
    { toFun:=P,map_add':=P.map_add,map_smul':=fun d x=>P.map_smul (ι d) x }
   have hfr : finrank D (Fin q→L)=q*dL:=by
    rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_fin,smul_eq_mul,hdL]
   have hle : q*dL≤finrank D W:=hfr ▸ LinearMap.finrank_le_finrank_of_injective (f:=PD) hPinj
   have heq : finrank D (LinearMap.range PD)=finrank D W:=by
    rw [finrank_range_of_inj (f:=PD) hPinj,hfr]; omega
   have hq0:=finrank_quotient_add_finrank (LinearMap.range PD)
   have h0 : finrank D (W⧸LinearMap.range PD)=0:=by omega
   have hC : Surjective P:=fun y=>by
    have hm : Submodule.Quotient.mk (p:=LinearMap.range PD) y=0:=@Subsingleton.elim _ (finrank_zero_iff.mp h0) _ _
    exact LinearMap.mem_range.mp ((mk_eq_zero _).mp hm)
   exact ⟨q,⟨ofBijective P ⟨hPinj,hC⟩⟩⟩
  | succ rem ih =>
   intro q P hPinj hE
   by_cases hC : Surjective P
   · exact ⟨q,⟨ofBijective P ⟨hPinj,hC⟩⟩⟩
   ·
    have hne : ∃ φ : L →ₗ[A] W,¬ LinearMap.range φ ≤ LinearMap.range P:=by
     by_contra hall; have hall' : ∀ φ : L →ₗ[A] W,LinearMap.range φ ≤ LinearMap.range P:=fun φ => Classical.not_not.mp fun h=>hall ⟨φ,h⟩
     apply hC; intro y
     exact (iSup_le hall') (hspan y)
    obtain ⟨φ,hφ⟩:=hne
    have hB : LinearMap.range P ⊓ LinearMap.range φ = ⊥:=by
     let J : SM A A:=(Submodule.comap φ (LinearMap.range P)).map L.subtype
     rcases hL_simple J (by rintro _ ⟨x,_,rfl⟩; exact x.2) with hD | hF
     ·
      rw [eq_bot_iff]; rintro _ ⟨⟨f,rfl⟩,⟨x,hfx⟩⟩
      have hxJ : x.1∈J:=⟨x,⟨f,hfx.symm⟩,rfl⟩
      rw [hD,Submodule.mem_bot] at hxJ
      rw [← hfx,show x=0 from sE hxJ,map_zero]; exact Submodule.zero_mem _
     ·
      exfalso; apply hφ; rintro _ ⟨x,rfl⟩
      have hxJ : x.1∈J:=by rw [hF]; exact x.2
      obtain ⟨x',hx',hxx'⟩:=hxJ
      rw [show x=x' from sE hxx'.symm]; exact hx'
    have hφinj : Injective φ:=fun x y hxy=>by
     have h0 : φ (x - y)=0:=by rw [map_sub,hxy,sub_self]
     let J : SM A A:=(LinearMap.ker φ).map L.subtype
     rcases hL_simple J (by rintro _ ⟨z,_,rfl⟩; exact z.2) with hD | hF
     ·
      have hH : (x - y).1∈J:=⟨x - y,h0,rfl⟩
      rw [hD,Submodule.mem_bot] at hH
      exact sub_eq_zero.mp (sE hH)
     ·
      exfalso; apply hφ; rintro _ ⟨z,rfl⟩
      have hzJ : z.1∈J:=by rw [hF]; exact z.2
      obtain ⟨z',hz',hzz'⟩:=hzJ
      have hz0 : φ z'=0:=hz'
      rw [show z=z' from sE hzz'.symm,hz0]; exact ⟨0,map_zero P⟩
    let P' : (Fin (q+1)→L) →ₗ[A] W :=
     {
      toFun:=fun f=>P (f ∘ castSucc) + φ (f (Fin.last q))
      map_add':=fun f g=>by
       change P (f ∘ castSucc+g ∘ castSucc) + φ (f _ + g _) = _
       rw [map_add,map_add]; abel
      map_smul':=fun a f=>by
       change P (a•(f ∘ castSucc)) + φ (a•f _) = _
       rw [map_smul,map_smul,smul_add]; rfl }
    have hP'inj : Injective P':=fun f g hfg=>by
     have heq : P ((f - g) ∘ castSucc) = φ (-(f - g) (Fin.last q)):=by
      have h0 : P' (f - g)=0:=by rw [map_sub,hfg,sub_self]
      change P ((f - g) ∘ castSucc) + φ ((f - g) (Fin.last q))=0 at h0
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0
     have hH : P ((f - g) ∘ castSucc)∈LinearMap.range P ⊓ LinearMap.range φ:=⟨⟨_,rfl⟩,⟨_,heq.symm⟩⟩
     rw [hB,Submodule.mem_bot] at hH
     have hf1 : (f - g) ∘ castSucc=0:=hPinj (hH.trans (map_zero P).symm)
     have hf2 : (f - g) (Fin.last q)=0:=neg_eq_zero.mp
      (hφinj (heq.symm.trans (hH.trans (map_zero φ).symm)))
     funext i; refine lastCases ?_ ?_ i
     · exact sub_eq_zero.mp hf2
     · intro j; exact sub_eq_zero.mp (congrFun hf1 j)
    have hdL_pos : 0 < dL:=by
     rw [← hdL]; have : Nontrivial L:=by
      by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
      apply hφ; rintro _ ⟨x,rfl⟩
      rw [Subsingleton.elim x 0,map_zero]; exact ⟨0,map_zero P⟩
     exact Module.finrank_pos
    let _ : Md D (Fin (q+1)→L):=compHom (Fin (q+1)→L) ι
    let P'D : (Fin (q+1)→L) →ₗ[D] W :=
     { toFun:=P',map_add':=P'.map_add,map_smul':=fun d x=>P'.map_smul (ι d) x }
    have hfr' : finrank D (Fin (q+1)→L)=(q+1)*dL:=by
     rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_fin,smul_eq_mul,hdL]
    have hle' : (q+1)*dL≤finrank D W:=hfr' ▸ LinearMap.finrank_le_finrank_of_injective (f:=P'D) hP'inj
    have hG : (q+1)*dL=q*dL+dL:=by ring
    exact ih (q+1) P' hP'inj (by omega)
 exact hA (finrank D W) 0 0
  (fun f g _ => funext fun i=>Fin.elim0 i) (by simp)
lemma kT {D:Type u} [DR D] {A:Type u} [Ring A]
  (ι : D →+* A) (hsimple : ∀ x : A,x≠0 → ∀ I : SM A A,x∈I→(∀ y∈I,∀ b : A,y*b∈I)→(1:A)∈I)
  (hm_pos : 0 < letI : Md D A:=compHom A ι; finrank D A)
  (hA_fin : letI : Md D A:=compHom A ι; MF D A)
  {V:Type (max u v)} [AG V] [Md A V]
  (hV_fin : letI : Md D V:=compHom V ι; MF D V) (r:ℕ) :
  letI : Md D A:=compHom A ι
  letI : Md D V:=compHom V ι
  finrank D V=finrank D A*r↔Nonempty ((Fin r→A) ≃ₗ[A] V):=by
 classical
 let _ : Md D A:=compHom A ι
 let _ : Md D V:=compHom V ι
 let m:=finrank D A
 let toD : ∀ {X:Type u} {Y:Type u} [AG X] [Md A X]
   [AG Y] [Md A Y],
   letI : Md D X:=compHom X ι
   letI : Md D Y:=compHom Y ι
   (X →ₗ[A] Y)→(X →ₗ[D] Y):=by
  intro X Y _ _ _ _ f
  letI : Md D X:=compHom X ι
  letI : Md D Y:=compHom Y ι
  exact { toFun:=f,map_add':=f.map_add,map_smul':=fun d x=>f.map_smul (ι d) x }
 have hexL : ∃ k:ℕ,0 < k ∧ ∃ L : SM A A,
   let _ : Md D L:=compHom L ι; finrank D L=k :=
  ⟨m,hm_pos,⊤,by
   let _ : Md D (⊤ : SM A A):=compHom _ ι
   exact finrank_eq
     {
      toFun:=fun x=>x.1,invFun:=fun x=>⟨x,trivial⟩,
      left_inv:=fun _ => rfl,right_inv:=fun _ => rfl,
      map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl }⟩
 let dL:=Nat.find hexL
 obtain ⟨hdL_pos,L,hdL⟩:=Nat.find_spec hexL
 let _ : Md D L:=compHom L ι
 have hL_simple : ∀ J : SM A A,J≤L→J = ⊥ ∨ J=L:=fun J hJL=>by
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  ·
   refine Or.inr ?_
   let _ : Md D J:=compHom J ι
   let inc : J →ₗ[D] L :=
     {
      toFun:=fun x=>⟨x.1,hJL x.2⟩,map_add':=fun _ _ => rfl,
      map_smul':=fun _ _ => rfl }
   have hB : Injective inc:=fun a b h=>sE (congrArg (fun z : L=>z.1) h)
   let subL : SM D A :=
     { toAddSubmonoid:=L.toAddSubmonoid,smul_mem':=fun d _ hx=>L.smul_mem (ι d) hx }
   have : MF D L:=equiv (show subL ≃ₗ[D] L from
      {
       toFun:=fun x=>x,invFun:=fun x=>x,left_inv:=fun _ => rfl,
       right_inv:=fun _ => rfl,map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl })
   have : MF D J:=Module.Finite.of_injective inc hB
   obtain ⟨x,hxJ,hxne⟩ : ∃ x : A,x∈J∧x≠0:=by
     by_contra hall; push Not at hall; apply hJ; rw [eq_bot_iff]; exact hall
   have hJpos : 0 < finrank D J:=Module.finrank_pos_iff_exists_ne_zero.mpr
     ⟨⟨x,hxJ⟩,fun h=>hxne (congrArg Subtype.val h)⟩
   have hge : dL≤finrank D J:=Nat.find_min' hexL ⟨hJpos,J,rfl⟩
   have hle : finrank D J≤dL:=by have:=LinearMap.finrank_le_finrank_of_injective hB; omega
   have heq : finrank D J=finrank D L:=by omega
   have hE : Surjective inc:=by
     have hfr : finrank D (LinearMap.range inc)=finrank D L:=(finrank_range_of_inj hB).trans heq
     have hq0:=finrank_quotient_add_finrank (LinearMap.range inc)
     have h0 : finrank D (L⧸LinearMap.range inc)=0:=by omega
     intro y
     have hG : Submodule.Quotient.mk (p:=LinearMap.range inc) y=0:=@Subsingleton.elim _ (finrank_zero_iff.mp h0) _ _
     exact LinearMap.mem_range.mp ((mk_eq_zero _).mp hG)
   apply le_antisymm hJL; intro y hy
   obtain ⟨z,hz⟩:=hE ⟨y,hy⟩
   have hzy : z.1=y:=congrArg (fun t : L=>t.1) hz; exact hzy ▸ z.2
 have hA_span : ∀ a : A,a ∈ ⨆ φ : L →ₗ[A] A,LinearMap.range φ:=by
  let I : SM A A:=⨆ φ : L →ₗ[A] A,LinearMap.range φ
  have hLne : ∃ x : A,x∈L∧x≠0:=by
   by_contra hall; push Not at hall
   have : Subsingleton L:=⟨fun a b=>sE <| sub_eq_zero.mp <|
     hall (a.1 - b.1) (L.sub_mem a.2 b.2)⟩
   have h0 : finrank D L=0:=finrank_zero_of_subsingleton; omega
  obtain ⟨x₀,hx₀L,hx₀ne⟩:=hLne
  have hx₀I : x₀ ∈ I:=Submodule.mem_iSup_of_mem L.subtype ⟨⟨x₀,hx₀L⟩,rfl⟩
  have hC : ∀ y∈I,∀ b : A,y*b∈I:=fun y hy b=>by
   let rb : A →ₗ[A] A :=
     {
      toFun:=fun z=>z*b,map_add':=fun _ _ => add_mul _ _ b,
      map_smul':=fun a z=>mul_assoc a z b }
   have hH : I≤I.comap rb:=iSup_le fun φ => by
     rintro _ ⟨z,rfl⟩
     exact Submodule.mem_iSup_of_mem (rb.comp φ) ⟨z,rfl⟩
   exact hH hy
  have h1I : (1:A)∈I:=hsimple x₀ hx₀ne I hx₀I hC
  exact fun a=>by simpa using I.smul_mem a h1I
 have hV_span : ∀ v : V,v ∈ ⨆ φ : L →ₗ[A] V,LinearMap.range φ:=fun v=>by
  let fv : A →ₗ[A] V :=
   {
     toFun:=fun a=>a•v,map_add':=fun _ _ => add_smul _ _ v,
     map_smul':=fun a b=>mul_smul a b v }
  have h1 : fv 1∈(⨆ φ : L →ₗ[A] A,LinearMap.range φ).map fv:=⟨1,hA_span 1,rfl⟩
  change (1:A)•v ∈ _ at h1; rw [one_smul] at h1
  refine (Submodule.map_le_iff_le_comap.mpr (iSup_le fun φ => ?_)) h1
  rintro _ ⟨z,rfl⟩
  exact Submodule.mem_iSup_of_mem (fv.comp φ) ⟨z,rfl⟩
 obtain ⟨t,⟨eA⟩⟩:=simpleArtinian_isotypic ι L dL (by let _ : Md D L:=compHom L ι; let LD : SM D A:={ carrier:=L,add_mem':=L.add_mem,zero_mem':=L.zero_mem,smul_mem':=fun d _ hx=>L.smul_mem (ι d) hx }; exact (iff_fg.mpr (noetherian LD) : MF D LD)) hdL hL_simple hA_fin hA_span
 obtain ⟨q,⟨eV⟩⟩:=simpleArtinian_isotypic ι L dL (by let _ : Md D L:=compHom L ι; let LD : SM D A:={ carrier:=L,add_mem':=L.add_mem,zero_mem':=L.zero_mem,smul_mem':=fun d _ hx=>L.smul_mem (ι d) hx }; exact (iff_fg.mpr (noetherian LD) : MF D LD)) hdL hL_simple hV_fin hV_span
 have _ : MF D L:=by
  let LD : SM D A:={ carrier:=L,add_mem':=L.add_mem,zero_mem':=L.zero_mem,smul_mem':=fun d _ hx=>L.smul_mem (ι d) hx }
  exact (iff_fg.mpr (noetherian LD) : MF D LD)
 have hfinrank_L : ∀ k:ℕ,(letI : Md D (Fin k→L):=compHom (Fin k→L) ι
    finrank D (Fin k→L))=k*dL:=fun k=>by
  let _ : Md D (Fin k→L):=compHom (Fin k→L) ι
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_fin,smul_eq_mul,hdL]
 have hD : m=t*dL:=by
  let _ : Md D (Fin t→L):=compHom (Fin t→L) ι
  have he : finrank D (Fin t→L)=m:=finrank_eq
     {
      toFun:=eA,invFun:=eA.symm,left_inv:=eA.left_inv,right_inv:=eA.right_inv,
      map_add':=eA.map_add,map_smul':=fun d x=>eA.map_smul (ι d) x }
  exact he.symm.trans (hfinrank_L t)
 have hV_eq : finrank D V=q*dL:=by
  let _ : Md D (Fin q→L):=compHom (Fin q→L) ι
  have he : finrank D (Fin q→L)=finrank D V:=finrank_eq
     {
      toFun:=eV,invFun:=eV.symm,left_inv:=eV.left_inv,right_inv:=eV.right_inv,
      map_add':=eV.map_add,map_smul':=fun d x=>eV.map_smul (ι d) x }
  exact he.symm.trans (hfinrank_L q)
 have hA : Nonempty ((Fin r→A) ≃ₗ[A] (Fin (t*r)→L)):=by
  let e1 : (Fin r→A) ≃ₗ[A] (Fin r→Fin t→L) :=
   {
     toFun:=fun f i=>eA.symm (f i)
     invFun:=fun g i=>eA (g i)
     left_inv:=fun f=>funext fun i=>eA.apply_symm_apply (f i)
     right_inv:=fun g=>funext fun i=>eA.symm_apply_apply (g i)
     map_add':=fun f g=>funext fun i=>map_add eA.symm (f i) (g i)
     map_smul':=fun a f=>funext fun i=>map_smul eA.symm a (f i) }
  let idx:Fin (t*r) ≃ Fin r×Fin t:=(finProdFinEquiv.symm).trans (Equiv.prodComm (Fin t) (Fin r))
  let e2 : (Fin r→Fin t→L) ≃ₗ[A] (Fin (t*r)→L) :=
   {
     toFun:=fun g k=>g (idx k).1 (idx k).2
     invFun:=fun h i j=>h (idx.symm (i,j))
     left_inv:=fun g=>funext fun i=>funext fun j=>by simp
     right_inv:=fun h=>funext fun k=>by simp
     map_add':=fun _ _ => rfl
     map_smul':=fun _ _ => rfl }
  exact ⟨e1.trans e2⟩
 obtain ⟨eAr⟩:=hA
 constructor
 ·
  intro h
  have hF : q=t*r:=by
   have : q*dL=(t*r)*dL:=by rw [← hV_eq,h]; change m*r = _; rw [hD]; ring
   exact Nat.eq_of_mul_eq_mul_right hdL_pos this
  subst hF
  exact ⟨eAr.trans eV⟩
 ·
  rintro ⟨e⟩
  let _ : Md D (Fin r→A):=compHom (Fin r→A) ι
  have he : finrank D (Fin r→A)=finrank D V:=finrank_eq
     {
      toFun:=e,invFun:=e.symm,left_inv:=e.left_inv,right_inv:=e.right_inv,
      map_add':=e.map_add,map_smul':=fun d x=>e.map_smul (ι d) x }
  rw [← he,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_fin,smul_eq_mul,mul_comm]
def kU {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
  {S₁ : SN R₁} {S₂ : SN R₂}
  [OreSet S₁] [OreSet S₂]
  (hS₂ : ∀ s : S₂,s.1∈NZ R₂)
  (φ : R₁ →+* R₂) (hφ : ∀ s : S₁,φ s.1∈S₂) :
  OL S₁ R₁ →+* OL S₂ R₂ where
 toFun:=liftExpand (fun a s => φ a /ₒ ⟨φ s.1,hφ s⟩) fun a t s hts=>by
  have h1:=expand (φ a) ⟨φ s.1,hφ s⟩ (φ t) (by
   change φ t * φ s.1∈S₂; rw [← map_mul]; exact hφ ⟨t*s.1,hts⟩)
  rw [h1]; simp only [smul_eq_mul,← map_mul]
 map_one':=by
  rw [one_def,liftExpand_of]
  have : (⟨φ (1:S₁).1,hφ 1⟩ : S₂)=1:=sE (map_one φ)
  rw [this,map_one,← one_def]
 map_zero':=by
  rw [OreLocalization.zero_def,liftExpand_of,map_zero,zero_oreDiv']
 map_mul' q₁ q₂:=ind (fun a₁ s₁ => ind (fun a₂ s₂ => by
  simp only [oreDiv_mul_oreDiv,liftExpand_of]
  set s₂' : S₂:=⟨φ s₂.1,hφ s₂⟩
  set d₁:=oreDenom (φ a₁) s₂'; set n₁:=oreNum (φ a₁) s₂'
  set d₂:=oreDenom a₁ s₂; set n₂:=oreNum a₁ s₂
  set d₂' : S₂:=⟨φ d₂.1,hφ d₂⟩
  set u:=oreDenom d₁.1 d₂'; set v:=oreNum d₁.1 d₂'
  have huv : u.1*d₁.1=v * φ d₂.1:=ore_eq d₁.1 d₂'
  have hn : u.1*n₁ = v * φ n₂:=sub_eq_zero.mp
   ((mem_nonZeroDivisors_iff.mp (hS₂ s₂')).2 _ (by
    rw [sub_mul,mul_assoc,← ore_eq (φ a₁) s₂',← mul_assoc,huv,mul_assoc,← map_mul,ore_eq a₁ s₂,map_mul,mul_assoc,sub_self]))
  have hL:=expand' (n₁ * φ a₂) (d₁ * ⟨φ s₁.1,hφ s₁⟩) u
  have hR:=expand (φ (n₂ * a₂)) ⟨φ (d₂ * s₁).1,hφ (d₂ * s₁)⟩ v (by
   change v * φ (d₂.1*s₁.1)∈S₂; rw [map_mul,← mul_assoc,← huv,mul_assoc]
   exact S₂.mul_mem u.2 (S₂.mul_mem d₁.2 (hφ s₁)))
  rw [hL,hR]; simp only [smul_def,smul_eq_mul,map_mul,← mul_assoc,hn]
  congr 1; exact sE (by simp [coe_mul,map_mul,← mul_assoc,huv])) q₂) q₁
 map_add' q₁ q₂:=by
  refine ind (fun a₁ s₁ => ?_) q₁
  refine ind (fun a₂ s₂ => ?_) q₂
  simp only [oreDiv_add_oreDiv,liftExpand_of]
  set s₁' : S₂:=⟨φ s₁.1,hφ s₁⟩; set s₂' : S₂:=⟨φ s₂.1,hφ s₂⟩
  set d₁:=oreDenom s₁'.1 s₂'; set n₁:=oreNum s₁'.1 s₂'
  set d₂:=oreDenom s₁.1 s₂; set n₂:=oreNum s₁.1 s₂
  set d₂' : S₂:=⟨φ d₂.1,hφ d₂⟩
  set u:=oreDenom d₁.1 d₂'; set v:=oreNum d₁.1 d₂'
  have huv : u.1*d₁.1=v * φ d₂.1:=ore_eq d₁.1 d₂'
  have hn : u.1*n₁ = v * φ n₂:=sub_eq_zero.mp
   ((mem_nonZeroDivisors_iff.mp (hS₂ s₂')).2 _ (by
    rw [sub_mul,mul_assoc,← ore_eq s₁'.1 s₂',← mul_assoc,huv,mul_assoc,← map_mul,ore_eq s₁.1 s₂,map_mul,mul_assoc,sub_self]))
  have hL:=expand' (d₁.1 * φ a₁ + n₁ * φ a₂) (d₁ * s₁') u
  have hR:=expand (φ (d₂.1*a₁ + n₂ * a₂)) ⟨φ (d₂ * s₁).1,hφ (d₂ * s₁)⟩ v (by
   change v * φ (d₂.1*s₁.1)∈S₂; rw [map_mul,← mul_assoc,← huv,mul_assoc]
   exact S₂.mul_mem u.2 (S₂.mul_mem d₁.2 s₁'.2))
  have hA : (u.1•(d₁.1 * φ a₁ + n₁ * φ a₂)) /ₒ (u*(d₁ * s₁'))=(v • φ (d₂.1*a₁ + n₂ * a₂)) /ₒ
     (⟨v*(⟨φ (d₂ * s₁).1,hφ (d₂ * s₁)⟩ : S₂).1,by
      change v * φ (d₂.1*s₁.1)∈S₂; rw [map_mul,← mul_assoc,← huv,mul_assoc]
      exact S₂.mul_mem u.2 (S₂.mul_mem d₁.2 s₁'.2)⟩ : S₂):=by
   refine oreDiv_eq_iff.mpr ⟨1,1,?_,?_⟩
   ·
    simp only [smul_def,smul_eq_mul,coe_one,one_mul,map_add,map_mul,mul_add]
    simp only [← mul_assoc,← huv,← hn]
   ·
    change (1:S₂).1*(v * φ (d₂ * s₁).1)=(1:R₂)*(u*(d₁ * s₁')).1
    simp only [coe_one,one_mul,coe_mul,map_mul]
    simp only [← mul_assoc,← huv]; rfl
  exact (hR.trans hA.symm).trans hL.symm
lemma kz {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
  {S₁ : SN R₁} {S₂ : SN R₂}
  [OreSet S₁] [OreSet S₂]
  (hS₂ : ∀ s : S₂,s.1∈NZ R₂)
  (φ : R₁ →+* R₂) (hφ : ∀ s : S₁,φ s.1∈S₂) (a:R₁) (s:S₁) :
  kU hS₂ φ hφ (a /ₒ s) = φ a /ₒ ⟨φ s.1,hφ s⟩ :=
 rfl
def zB {D A Q:Type*} [DR D] [Ring A] [FT Q] (ι:D →+* A) (e:Q→A) (h:Function.Bijective fun c:Q→D => ∑ q,ι (c q)*e q) :
  let _ : Md D A:=compHom A ι; (Q→D) ≃ₗ[D] A :=
 let _ : Md D A:=compHom A ι
 ofBijective { toFun:=fun c => ∑ q,ι (c q)*e q, map_add':=fun a b => by simp only [Pi.add_apply,map_add,add_mul,sum_add_distrib], map_smul':=fun d c => by change ∑ q,ι (d*c q)*e q = ι d * ∑ q,ι (c q)*e q; simp only [map_mul,mul_assoc,mul_sum] } h
lemma zS {D A Q:Type*} [DR D] [Ring A] [Nontrivial A] [Gp Q] [FT Q] (ι:D →+* A) (eR:Q→A)
  (hb:Function.Bijective fun c:Q→D => ∑ q,ι (c q)*eR q) (he1:eR 1=1)
  (hsh:∀ q₀:Q,∃ v:A,eR q₀*v=1 ∧ ∀ q:Q,∃ u:D,u≠0∧eR q*v = ι u*eR (q*q₀⁻¹))
  (σ:Q→D →+* D) (hσ1:∀ z,σ 1 z=z) (hcm:∀ q z,eR q * ι z = ι (σ q z)*eR q)
  (hout:∀ q,q≠1 → ∀ d:D,d≠0 → ¬∀ z:D,z*d=d*σ q z)
  (x:A) (hx:x≠0) (I:SM A A) (hxI:x∈I) (hL:∀ y∈I,∀ b:A,y*b∈I) : (1:A)∈I:=by
 classical
 let _ : Md D A:=compHom A ι
 let B : (Q→D) ≃ₗ[D] A:=zB ι eR hb
 have hBa : ∀ c,B c = ∑ q,ι (c q)*eR q:=fun _ => rfl
 let sp (y:A) : FS Q:=univ.filter fun q=>B.symm y q≠0
 have hex : ∃ k,∃ y,y∈I∧y≠0∧(sp y).card=k:=⟨_,x,hxI,hx,rfl⟩
 obtain ⟨y,hyI,hyne,hyk⟩:=Nat.find_spec hex
 obtain ⟨q₀,hq₀⟩ : ∃ q₀,B.symm y q₀ ≠ 0:=by_contra fun h=>hyne (B.symm.injective ((funext fun q=>not_not.mp (not_exists.mp h q)).trans (map_zero _).symm))
 obtain ⟨v,hrv,h4⟩:=hsh q₀
 choose uq hune hueq using h4
 let c:=B.symm y
 let y₁ : A:=(ι (c q₀)⁻¹ * y)*v
 have hy₁I : y₁ ∈ I:=hL _ (I.smul_mem (ι (c q₀)⁻¹) hyI) v
 have hrep : B.symm y₁ = fun q'=>(c q₀)⁻¹ * c (q'*q₀)*uq (q'*q₀):=B.injective (by
  rw [B.apply_symm_apply,hBa]; dsimp only [y₁]; conv_lhs=>rw [← B.apply_symm_apply y,hBa]
  rw [mul_sum,sum_mul]; simp_rw [← mul_assoc,← map_mul,mul_assoc (ι _),hueq,← mul_assoc,← map_mul]
  exact Finset.sum_bij (fun q _ => q*q₀⁻¹) (fun _ _ => mem_univ _) (fun _ _ _ _ h=>mul_right_cancel h) (fun q' _ => ⟨q'*q₀,mem_univ _,by group⟩) (fun _ _ => by dsimp only [c]; simp only [inv_mul_cancel_right]))
 have h11 : B.symm y₁ 1=1:=by
  have hu0 : uq q₀ = 1:=ι.injective (by have h:=hueq q₀; rw [mul_inv_cancel,he1,mul_one,hrv] at h; exact h.symm.trans ι.map_one.symm)
  rw [congrFun hrep 1,one_mul,inv_mul_cancel₀ hq₀,one_mul,hu0]
 have hcd : (sp y₁).card=Nat.find hex:=hyk ▸ Finset.card_bij (fun q' _ => q'*q₀)
  (fun q' hq'=>mem_filter.mpr ⟨mem_univ _,fun h0=>(mem_filter.mp hq').2 (by rw [congrFun hrep q']; dsimp only [c]; rw [h0,mul_zero,zero_mul])⟩)
  (fun _ _ _ _ h=>mul_right_cancel h)
  (fun q hq=>⟨q*q₀⁻¹,mem_filter.mpr ⟨mem_univ _,by rw [congrFun hrep (q*q₀⁻¹),inv_mul_cancel_right]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hq₀) (mem_filter.mp hq).2) (hune q)⟩,by group⟩)
 by_cases ha : ∀ q',q'≠1→B.symm y₁ q'=0
 · exact (show y₁=1 by rw [← B.apply_symm_apply y₁,hBa,sum_eq_single 1 (fun q' _ h=>by rw [ha q' h,map_zero,zero_mul]) (fun h=>absurd (mem_univ 1) h),h11,map_one,one_mul,he1]) ▸ hy₁I
 · push Not at ha; obtain ⟨q₁,hq₁,hc₁⟩:=ha
   refine (hout q₁ hq₁ (B.symm y₁ q₁) hc₁ fun z => ?_).elim
   let w : A:=ι z*y₁ - y₁ * ι z
   have hH : B.symm w=fun q'=>z*B.symm y₁ q' - B.symm y₁ q'*σ q' z:=B.injective (by
    rw [B.apply_symm_apply,hBa]; dsimp only [w]; conv_lhs=>rw [← B.apply_symm_apply y₁,hBa]
    rw [mul_sum,sum_mul,← sum_sub_distrib]; refine sum_congr rfl fun q' _ => ?_
    rw [← mul_assoc,← map_mul,mul_assoc (ι _),hcm,← mul_assoc,← map_mul,map_sub,sub_mul])
   have hsub : sp w ⊆ sp y₁:=fun q' hq'=>mem_filter.mpr ⟨mem_univ _,fun h0=>(mem_filter.mp hq').2 (by rw [congrFun hH q',h0,mul_zero,zero_mul,sub_self])⟩
   have hO : sp w ⊂ sp y₁:=(Finset.ssubset_iff_of_subset hsub).mpr ⟨1,mem_filter.mpr ⟨mem_univ _,h11.symm ▸ one_ne_zero⟩,fun h1=>(mem_filter.mp h1).2 (by rw [congrFun hH 1,h11,hσ1,mul_one,one_mul,sub_self])⟩
   have hw0 : w=0:=by_contra fun hn=>Nat.find_min hex (hcd ▸ Finset.card_lt_card hO) ⟨w,I.sub_mem (I.smul_mem (ι z) hy₁I) (hL y₁ hy₁I (ι z)),hn,rfl⟩
   exact sub_eq_zero.mp (by have:=congrFun (congrArg B.symm hw0) q₁; rwa [map_zero,Pi.zero_apply,hH] at this)
lemma zN {RU RK Q:Type u} [Ring RU] [ID RU] [OreSet (NZ RU)] [Ring RK] [FT Q] (ι:RU →+* RK) (eK:Q→RK)
  (hli:∀ f:Q→RU,∑ q,ι (f q)*eK q=0→f=0) (hsp:∀ x:RK,∃ f:Q→RU,x = ∑ q,ι (f q)*eK q)
  (τ:Q→RU →+* RU) (hτ0:∀ q u,τ q u=0↔u=0) (hcm:∀ q u,eK q * ι u = ι (τ q u)*eK q) :
  let S:=(NZ RU).map ι.toMonoidHom
  (∀ s:S,s.1∈NZ RK) ∧ (∀ (x:RK) (s:S),∃ (s':S) (x':RK),s'.1*x=x'*s.1) :=
 ⟨by
  rintro ⟨_,⟨u,hu,rfl⟩⟩; have h5:=ne_zero hu
  refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨f,rfl⟩:=hsp x; rw [mul_sum] at hx
    have hf0:=hli (fun q=>u*f q) ((sum_congr rfl fun q _ => by rw [map_mul,mul_assoc]; rfl).trans hx)
    simp [show f=0 from funext fun q=>(mul_eq_zero.mp (congrFun hf0 q)).resolve_left h5]
  · obtain ⟨f,rfl⟩:=hsp x; rw [sum_mul] at hx
    have hf0:=hli (fun q=>f q*τ q u) ((sum_congr rfl fun q _ => by rw [map_mul,mul_assoc,← hcm,← mul_assoc]; rfl).trans hx)
    simp [show f=0 from funext fun q=>(mul_eq_zero.mp (congrFun hf0 q)).resolve_right (mt (hτ0 q u).mp h5)],
  by
  rintro x ⟨_,⟨u,hu,rfl⟩⟩; have h5:=ne_zero hu; obtain ⟨f,rfl⟩:=hsp x
  let ug : Q→NZ RU:=fun q=>⟨τ q u,mem_nonZeroDivisors_of_ne_zero (mt (hτ0 q u).mp h5)⟩
  obtain ⟨t,c,htc⟩:=jx (univ:FS Q) fun q=>oreDenom (f q) (ug q)
  refine ⟨⟨ι t.1,t.1,t.2,rfl⟩,∑ q,ι (c q*oreNum (f q) (ug q))*eK q,?_⟩
  rw [mul_sum,sum_mul]; refine sum_congr rfl fun q _ => ?_
  rw [← mul_assoc,← map_mul,htc q (mem_univ q),mul_assoc,ore_eq (f q) (ug q),← mul_assoc (c q),map_mul,mul_assoc,← hcm,mul_assoc]; rfl⟩
lemma zM {R:Type*} [Ring R] [ID R] [OreSet (NZ R)] (t u:NZ R) (k a:R) (h:t.1=k*u.1) :
  (t.1 /ₒ (1:NZ R))*(a /ₒ u) = (k*a) /ₒ (1:NZ R):=by
 rw [oreDiv_mul_oreDiv,oreDiv_eq_iff]
 have h1:=mul_right_cancel₀ (ne_zero u.2) (by calc (oreDenom t.1 u).1*k*u.1 = (oreDenom t.1 u).1*t.1:=by rw [mul_assoc,← h]
  _ = oreNum t.1 u*u.1:=ore_eq t.1 u)
 exact ⟨oreDenom t.1 u,1,by rw [smul_def,smul_eq_mul,one_smul,← mul_assoc,h1],by rw [coe_mul,coe_one,mul_one,one_mul]⟩
lemma zK {RU RK Q:Type u} [Ring RU] [ID RU] [OreSet (NZ RU)] [Ring RK] [FT Q] (ι:RU →+* RK) (eK:Q→RK)
  (hli:∀ f:Q→RU,∑ q,ι (f q)*eK q=0→f=0) (hsp:∀ x:RK,∃ f:Q→RU,x = ∑ q,ι (f q)*eK q)
  {S:SN RK} [OreSet S] (hSn:∀ s:S,s.1∈NZ RK) (hS:∀ s:S,∃ u:NZ RU,ι u.1=s.1) (hφ:∀ u:NZ RU,ι u.1∈S)
  (h0z:∀ (x:RK) (s:S),(x /ₒ s:OL S RK)=0↔x=0) (hd:∀ (x y:RK) (s:S),(x /ₒ s:OL S RK)*(y /ₒ 1)=(x*y) /ₒ s) :
  let ιD:=kU hSn ι hφ
  Function.Bijective fun c:Q→OL (NZ RU) RU => ∑ q,ιD (c q)*(eK q /ₒ (1:S)):=by
 classical
 intro ιD
 have had : ∀ (x y:RK) (s:S),(x /ₒ s:OL S RK)+(y /ₒ s)=(x+y) /ₒ s:=fun x y s=>by
  rw [oreDiv_add_oreDiv,oreDiv_eq_iff]; have h0 : (oreDenom s.1 s).1=oreNum s.1 s:=sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hSn s)).2 _ (by rw [sub_mul,← ore_eq s.1 s,sub_self]))
  exact ⟨oreDenom s.1 s,1,by simp [smul_def,← h0,mul_add],by simp [coe_mul]⟩
 refine ⟨fun c₁ c₂ h => ?_,fun z=>ind (fun x s => ?_) z⟩
 · have h0 : ∑ q,ιD (c₁ q - c₂ q)*(eK q /ₒ (1:S))=0:=by
    have hs : ∀ q,ιD (c₁ q - c₂ q)*(eK q /ₒ (1:S)) = ιD (c₁ q)*(eK q /ₒ 1) - ιD (c₂ q)*(eK q /ₒ 1):=fun q=>by rw [map_sub,sub_mul]
    simp_rw [hs]; rw [sum_sub_distrib]; exact sub_eq_zero.mpr h
   have hM : ∀ q,∃ (a:RU) (u:NZ RU),c₁ q - c₂ q=a /ₒ u:=fun q=>ind (fun a u=>⟨a,u,rfl⟩) (c₁ q - c₂ q)
   choose a u hau using hM
   obtain ⟨t,k,htk⟩:=jx (univ:FS Q) u
   have h1:=congrArg (ιD (t.1 /ₒ (1:NZ RU)) * ·) h0
   rw [mul_zero,mul_sum] at h1
   have hE : ∀ q,ιD (t.1 /ₒ 1)*(ιD (c₁ q - c₂ q)*(eK q /ₒ 1))=(ι (k q*a q)*eK q) /ₒ (1:S):=fun q=>by
    rw [← mul_assoc,← map_mul,hau q,zM t (u q) (k q) (a q) (htk q (mem_univ q)),kz,← hd]; congr 2; exact sE ι.map_one
   simp_rw [hE] at h1
   have hN : ∀ T:FS Q,∑ q∈T,((ι (k q*a q)*eK q) /ₒ (1:S))=(∑ q∈T,ι (k q*a q)*eK q) /ₒ (1:S):=fun T=>Finset.induction_on T (by simp [zero_oreDiv']) fun q T hn ih=>by rw [sum_insert hn,ih,had,sum_insert hn]
   rw [hN] at h1; have hf0:=hli _ ((h0z _ _).mp h1)
   refine funext fun q=>sub_eq_zero.mp ?_
   have hk : k q≠0:=fun h2=>ne_zero t.2 (by have:=htk q (mem_univ q); rwa [h2,zero_mul] at this)
   rw [hau q,(mul_eq_zero.mp (congrFun hf0 q)).resolve_left hk,zero_oreDiv']
 · obtain ⟨u0,hu0⟩:=hS s; have hs : s=⟨ι u0.1,hφ u0⟩:=sE hu0.symm; subst hs
   obtain ⟨f,rfl⟩:=hsp x; refine ⟨fun q=>f q /ₒ u0,?_⟩
   have hE : ∀ q,ιD (f q /ₒ u0)*(eK q /ₒ 1)=(ι (f q)*eK q) /ₒ ⟨ι u0.1,hφ u0⟩:=fun q=>hd _ _ _
   simp_rw [hE]
   have hJ : ∀ T:FS Q,∑ q∈T,((ι (f q)*eK q) /ₒ (⟨ι u0.1,hφ u0⟩:S))=(∑ q∈T,ι (f q)*eK q) /ₒ ⟨ι u0.1,hφ u0⟩:=fun T=>Finset.induction_on T (by simp [zero_oreDiv']) fun q T hn ih=>by rw [sum_insert hn,ih,had,sum_insert hn]
   exact hJ univ
def zE {RU RK:Type u} [Ring RU] [ID RU] [OreSet (NZ RU)] [Ring RK] (ι:RU →+* RK)
  {S:SN RK} [OreSet S] (hSn:∀ s:S,s.1∈NZ RK) (hS:∀ s:S,∃ u:NZ RU,ι u.1=s.1) (hφ:∀ u:NZ RU,ι u.1∈S)
  (N:Type v) [AG N] [Md RK N] :
  let _ : Md RU N:=compHom N ι
  let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
  let _ : Md (OL (NZ RU) RU) (OL S N):=compHom (OL S N) (kU hSn ι hφ)
  OL (NZ RU) N ≃ₗ[OL (NZ RU) RU] OL S N :=
 let _ : Md RU N:=compHom N ι
 let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
 let _ : Md (OL (NZ RU) RU) (OL S N):=compHom (OL S N) (kU hSn ι hφ)
 let tS : NZ RU →* S:={ toFun:=fun u=>⟨ι u.1,hφ u⟩, map_one':=sE ι.map_one, map_mul':=fun _ _ => sE (ι.map_mul _ _) }
 let lm : OL (NZ RU) N →ₗ[OL (NZ RU) RU] OL S N :=
  { toFun:=liftExpand (fun n u=>n /ₒ tS u) fun n t u htu => by rw [oreDiv_eq_iff]; exact ⟨1,ι t,by rw [one_smul]; rfl,by change (1:RK) * ι (t*u.1) = ι t * ι u.1; rw [one_mul,map_mul]⟩
    map_add':=fun q₁ q₂ => ind (fun n₁ u₁ => ind (fun n₂ u₂ => by
     simp only [oreDiv_add_oreDiv,liftExpand_of]; symm; rw [oreDiv_eq_iff]
     let d₁:=oreDenom u₁.1 u₂; let k₁:=oreNum u₁.1 u₂; let d₂:=oreDenom (tS u₁).1 (tS u₂); let k₂:=oreNum (tS u₁).1 (tS u₂)
     let u:=oreDenom (tS d₁).1 d₂; let v:=oreNum (tS d₁).1 d₂
     have huv : u.1 * ι d₁.1=v*d₂.1:=ore_eq (tS d₁).1 d₂
     have hk : u.1 * ι k₁ = v*k₂:=sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hSn (tS u₂))).2 _ (by change (u.1 * ι k₁ - v*k₂) * ι u₂.1=0; rw [sub_mul,mul_assoc,← map_mul,← ore_eq u₁.1 u₂,map_mul,← mul_assoc,huv,mul_assoc]; exact sub_eq_zero.mpr ((congrArg (v * ·) (ore_eq (tS u₁).1 (tS u₂))).trans (mul_assoc _ _ _).symm)))
     exact ⟨u,v,by change u.1•(ι d₁.1•n₁ + ι k₁ • n₂)=v•(d₂.1•n₁ + k₂ • n₂); simp only [smul_add,← mul_smul,huv,hk],by change u.1 * ι (d₁.1*u₁.1)=v*(d₂.1 * ι u₁.1); rw [map_mul,← mul_assoc,huv,mul_assoc]⟩) q₂) q₁
    map_smul':=fun d q=>ind (fun a u₁ => ind (fun n u₂ => by
     simp only [oreDiv_smul_oreDiv,liftExpand_of]
     change (ι (oreNum a u₂)•n) /ₒ tS (oreDenom a u₂ * u₁)=(ι a /ₒ tS u₁)•(n /ₒ tS u₂)
     rw [oreDiv_smul_oreDiv]; symm; rw [oreDiv_eq_iff]
     let d₁:=oreDenom a u₂; let k₁:=oreNum a u₂; let d₂:=oreDenom (ι a) (tS u₂); let k₂:=oreNum (ι a) (tS u₂)
     let u:=oreDenom (tS d₁).1 d₂; let v:=oreNum (tS d₁).1 d₂
     have huv : u.1 * ι d₁.1=v*d₂.1:=ore_eq (tS d₁).1 d₂
     have hk : u.1 * ι k₁ = v*k₂:=sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hSn (tS u₂))).2 _ (by change (u.1 * ι k₁ - v*k₂) * ι u₂.1=0; rw [sub_mul,mul_assoc,← map_mul,← ore_eq a u₂,map_mul,← mul_assoc,huv,mul_assoc]; exact sub_eq_zero.mpr ((congrArg (v * ·) (ore_eq (ι a) (tS u₂))).trans (mul_assoc _ _ _).symm)))
     exact ⟨u,v,by change u.1•(ι k₁ • n)=v•(k₂ • n); rw [← mul_smul,← mul_smul,hk],by change u.1 * ι (d₁.1*u₁.1)=v*(d₂.1 * ι u₁.1); rw [map_mul,← mul_assoc,huv,mul_assoc]⟩) q) d }
 ofBijective lm ⟨fun q₁ q₂ h=>by
   have hz : ∀ q,lm q=0→q=0:=ind fun n u hnu=>by
    obtain ⟨m,htn⟩:=(fD hSn n (tS u)).mp hnu; obtain ⟨t,ht⟩:=hS m
    exact (fD (fun s=>s.2) n u).mpr ⟨t,show ι t.1•n=0 from ht.symm ▸ htn⟩
   exact sub_eq_zero.mp (hz (q₁ - q₂) (by rw [map_sub,h,sub_self])),
  fun q=>ind (fun n s=>by obtain ⟨u,hu⟩:=hS s; exact ⟨n /ₒ u,by change n /ₒ tS u=n /ₒ s; congr 1; exact sE hu⟩) q⟩
lemma zO {R:Type*} [Ring R] [ID R] [OreSet (NZ R)] (s:NZ R) (r:R) :
  ((1:R) /ₒ s)*(r /ₒ (1:NZ R)) = r /ₒ s:=by
 rw [oreDiv_mul_oreDiv,oreDiv_eq_iff]
 have he:=ore_eq (1:R) (1:NZ R); simp only [coe_one,mul_one] at he
 exact ⟨oreDenom (1:R) (1:NZ R),1,by rw [smul_def,smul_eq_mul,one_smul,he],by rw [coe_mul,one_mul]⟩
lemma zP {R:Type*} [Ring R] [ID R] [OreSet (NZ R)] (s:NZ R) (r:R) :
  (s.1 /ₒ (1:NZ R))*(r /ₒ s) = r /ₒ (1:NZ R):=by
 rw [oreDiv_mul_oreDiv,oreDiv_eq_iff]
 have h1:=mul_right_cancel₀ (ne_zero s.2) (ore_eq s.1 s).symm
 exact ⟨oreDenom s.1 s,1,by rw [smul_def,smul_eq_mul,one_smul,h1],by rw [coe_mul,coe_one,mul_one,one_mul]⟩
lemma zH {RK:Type u} [Ring RK] {SU:SN RK} [OreSet SU] (hSn:∀ s:SU,s.1∈NZ RK)
  (hA:∀ s∈NZ RK,∃ y:OL SU RK,y*(s /ₒ (1:SU))=1) (hU:∀ s:SU,∃ y:OL SU RK,(s.1 /ₒ (1:SU))*y=1∧y*(s.1 /ₒ 1)=1)
  (N:Type v) [AG N] [Md RK N] (r:ℕ) :
  (∃ f:(Fin r→RK) →ₗ[RK] N,Injective f ∧ ∀ q:N⧸LinearMap.range f,∃ s∈NZ RK,s•q=0) ↔ Nonempty ((Fin r→OL SU RK) ≃ₗ[OL SU RK] OL SU N):=by
 let AK:=OL SU RK
 have h0z : ∀ (x:RK) (s:SU),(x /ₒ s:AK)=0↔x=0:=fun x s=>(fD hSn x s).trans ⟨fun ⟨t,ht⟩=>(mem_nonZeroDivisors_iff.mp (hSn t)).1 x ht,fun h=>⟨1,by simp [h]⟩⟩
 have h9 : ∀ (a:RK) (x:N),(a /ₒ (1:SU):AK)•(x /ₒ (1:SU):OL SU N)=(a•x) /ₒ 1:=fun a x=>by
  rw [oreDiv_smul_oreDiv,oreDiv_eq_iff]; have he:=ore_eq a (1:SU); simp only [coe_one,mul_one] at he
  exact ⟨oreDenom a (1:SU),1,by rw [smul_def,← mul_smul,he,one_smul],by rw [coe_mul,coe_one,mul_one,one_mul]⟩
 have hadM : ∀ (x y:N) (t:SU),(x /ₒ t:OL SU N)+(y /ₒ t)=(x+y) /ₒ t:=fun x y t=>by
  rw [oreDiv_add_oreDiv,oreDiv_eq_iff]
  have h1 : (oreDenom t.1 t).1=oreNum t.1 t:=sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hSn t)).2 _ (by rw [sub_mul,← ore_eq t.1 t,sub_self]))
  exact ⟨oreDenom t.1 t,1,by rw [smul_def,smul_add,one_smul,smul_def,← h1],by rw [coe_mul,one_mul]⟩
 have hsumM : ∀ (T:FS (Fin r)) (g:Fin r→N) (t:SU),(∑ j∈T,g j) /ₒ t = ∑ j∈T,(g j /ₒ t:OL SU N):=fun T g t=>
  Finset.induction_on T (by rw [sum_empty,sum_empty,zero_oreDiv]) fun j T hn ih=>by rw [sum_insert hn,sum_insert hn,← ih,← hadM]
 refine ⟨?_,?_⟩
 · rintro ⟨f,hfi,hft⟩
   let F:=fX (S:=SU) f
   have hFi : Injective F:=kk hSn fun v hv=>⟨1,by rw [coe_one,one_smul]; exact hfi (hv.trans f.map_zero.symm)⟩
   have hFs : Surjective F:=ind fun x t=>by
    obtain ⟨s,hs,hsx⟩:=hft (Submodule.Quotient.mk x)
    obtain ⟨v,hv⟩:=(mk_eq_zero _).mp (show Submodule.Quotient.mk (s•x)=0 from hsx)
    obtain ⟨y,hy⟩:=hA s hs
    have h1s : ((1:RK) /ₒ t:AK)•(x /ₒ (1:SU))=(x /ₒ t:OL SU N):=by
     rw [oreDiv_smul_oreDiv,oreDiv_eq_iff]; have he:=ore_eq (1:RK) (1:SU); simp only [coe_one,mul_one] at he
     exact ⟨oreDenom (1:RK) (1:SU),1,by rw [smul_def,he,one_smul],by rw [coe_mul,one_mul]⟩
    refine ⟨(((1:RK) /ₒ t:AK)*y)•(v /ₒ (1:SU)),?_⟩
    rw [map_smul,gw,hv,← h9,← mul_smul,mul_assoc,hy,mul_one,h1s]
   let eF : (Fin r→AK) →ₗ[AK] OL SU (Fin r→RK):={ toFun:=fun g => ∑ j,g j•(Pi.single j (1:RK) /ₒ (1:SU)), map_add':=fun a b => by rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => add_smul (a j) (b j) (_:OL SU (Fin r→RK)), map_smul':=fun a g => by change ∑ j,(a*g j)•_ = a • ∑ j,g j•_; rw [smul_sum]; exact sum_congr rfl fun j _ => mul_smul a (g j) _ }
   let eI : OL SU (Fin r→RK) →ₗ[AK] (Fin r→AK):=LinearMap.pi fun j=>fX (S:=SU) (LinearMap.proj j)
   have hLR : Function.LeftInverse eI eF:=fun g=>funext fun j=>by
    change fX (S:=SU) (LinearMap.proj j) (∑ i,g i•(Pi.single i (1:RK) /ₒ (1:SU)))=g j
    rw [map_sum,sum_eq_single j (fun i _ hne=>by rw [map_smul,gw,LinearMap.proj_apply,single_eq_of_ne hne.symm,zero_oreDiv,smul_zero]) (fun h=>absurd (mem_univ j) h),map_smul,gw,LinearMap.proj_apply,Pi.single_eq_same,← one_def]; exact mul_one (g j)
   have hRL : Function.RightInverse eI eF:=ind fun v t=>by
    change ∑ j,(v j /ₒ t:AK)•(Pi.single j (1:RK) /ₒ (1:SU))=v /ₒ t
    have hX : ∀ j,(v j /ₒ t:AK)•((Pi.single j (1:RK):Fin r→RK) /ₒ (1:SU))=(Pi.single j (v j):Fin r→RK) /ₒ t:=fun j=>by
     rw [oreDiv_smul_oreDiv,oreDiv_eq_iff]; have he:=ore_eq (v j) (1:SU); simp only [coe_one,mul_one] at he
     have hps : (oreDenom (v j) (1:SU)).1•Pi.single j (v j)=oreNum (v j) (1:SU)•Pi.single j (1:RK):=funext fun i=>if hij:i=j then by subst hij; simp only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,he] else by simp only [Pi.smul_apply,single_eq_of_ne hij,smul_zero]
     exact ⟨oreDenom (v j) (1:SU),1,by rw [smul_def,hps,one_smul],by rw [coe_mul,one_mul]⟩
    have hF : ∀ T:FS (Fin r),∑ j∈T,(Pi.single j (v j) /ₒ t:OL SU (Fin r→RK))=(∑ j∈T,Pi.single j (v j)) /ₒ t:=fun T=>Finset.induction_on T (by rw [sum_empty,sum_empty,zero_oreDiv]) fun j T hn ih=>by
     rw [sum_insert hn,sum_insert hn,ih,oreDiv_add_oreDiv,oreDiv_eq_iff]
     have h1 : (oreDenom t.1 t).1=oreNum t.1 t:=sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hSn t)).2 _ (by rw [sub_mul,← ore_eq t.1 t,sub_self]))
     exact ⟨oreDenom t.1 t,1,by rw [smul_def,smul_add,one_smul,smul_def,← h1],by rw [coe_mul,one_mul]⟩
    simp_rw [hX]; rw [hF]; congr 1; exact funext fun j=>by rw [Finset.sum_apply,sum_eq_single j (fun i _ h=>by rw [single_eq_of_ne h.symm]) (fun h=>absurd (mem_univ j) h),Pi.single_eq_same]
   exact ⟨({ toLinearMap:=eF, invFun:=eI, left_inv:=hLR, right_inv:=hRL } : (Fin r→AK) ≃ₗ[AK] _).trans (ofBijective F ⟨hFi,hFs⟩)⟩
 · rintro ⟨e⟩
   have hI : ∀ j:Fin r,∃ (n:N) (s:SU),e (Pi.single j 1)=n /ₒ s:=fun j=>ind (fun n s=>⟨n,s,rfl⟩) (e (Pi.single j 1))
   choose n s hns using hI
   have hsn : ∀ j,((s j).1 /ₒ (1:SU):AK)•e (Pi.single j 1)=n j /ₒ (1:SU):=fun j=>by
    rw [hns j,oreDiv_smul_oreDiv,oreDiv_eq_iff]
    have h1 : oreNum (s j).1 (s j)=(oreDenom (s j).1 (s j)).1:=sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hSn (s j))).2 _ (by rw [sub_mul,ore_eq (s j).1 (s j),sub_self]))
    exact ⟨oreDenom (s j).1 (s j),1,by rw [smul_def,one_smul,h1],by rw [coe_mul,coe_one,mul_one,one_mul]⟩
   let f : (Fin r→RK) →ₗ[RK] N:={ toFun:=fun v => ∑ j,v j•n j, map_add':=fun _ _ => by simp only [Pi.add_apply,add_smul,sum_add_distrib], map_smul':=fun a v => (sum_congr rfl fun j _ => mul_smul a (v j) _).trans smul_sum.symm }
   refine ⟨f,fun v₁ v₂ hv => ?_,fun q=>inductionOn' q fun x => ?_⟩
   · have h0 : ∑ j,(v₁ j - v₂ j)•n j=0:=by simp_rw [sub_smul]; rw [sum_sub_distrib]; exact sub_eq_zero.mpr hv
     have h3 : (fun j=>((v₁ j - v₂ j) /ₒ (1:SU):AK)*((s j).1 /ₒ 1)) = ∑ j,(((v₁ j - v₂ j) /ₒ 1:AK)*((s j).1 /ₒ 1))•Pi.single j (1:AK):=funext fun i=>by rw [Finset.sum_apply,sum_eq_single i (fun j _ h=>by rw [Pi.smul_apply,single_eq_of_ne h.symm,smul_zero]) (fun h=>absurd (mem_univ i) h),Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
     have h7 : e (fun j=>((v₁ j - v₂ j) /ₒ (1:SU):AK)*((s j).1 /ₒ 1))=0:=by rw [h3,map_sum]; simp_rw [map_smul,mul_smul,hsn,h9]; rw [← hsumM,h0,zero_oreDiv]
     have hZ:=e.injective (h7.trans e.map_zero.symm)
     refine funext fun j=>sub_eq_zero.mp ((h0z _ 1).mp ?_)
     obtain ⟨y,hy,_⟩:=hU (s j); have h2:=congrArg (· * y) (congrFun hZ j); dsimp only [Pi.zero_apply] at h2; rwa [zero_mul,mul_assoc,hy,mul_one] at h2
   · choose si _ hsil using fun j=>hU (s j)
     let c:Fin r→AK:=fun j=>e.symm (x /ₒ (1:SU)) j*si j
     have hP : (x /ₒ (1:SU):OL SU N) = ∑ j,c j•(n j /ₒ (1:SU)):=by
      have h1 : e.symm (x /ₒ (1:SU)) = ∑ j,(c j*((s j).1 /ₒ 1))•Pi.single j (1:AK):=funext fun i=>by rw [Finset.sum_apply,sum_eq_single i (fun j _ h=>by simp [single_eq_of_ne h.symm]) (fun h=>absurd (mem_univ i) h)]; simp [c,mul_assoc,hsil i]
      have h2:=congrArg e h1; rw [e.apply_symm_apply,map_sum] at h2; simp_rw [map_smul,mul_smul,hsn] at h2; exact h2
     have hW : ∀ j,∃ (a:RK) (t:SU),c j=a /ₒ t:=fun j=>ind (fun a t=>⟨a,t,rfl⟩) (c j)
     choose a t hat using hW
     obtain ⟨t₀,k,htk⟩:=jx (univ:FS (Fin r)) t
     have htc : ∀ j,(t₀.1 /ₒ (1:SU):AK)*c j=(k j*a j) /ₒ 1:=fun j=>by
      rw [hat j,oreDiv_mul_oreDiv,oreDiv_eq_iff]
      have h1 : oreNum t₀.1 (t j)=(oreDenom t₀.1 (t j)).1*k j:=sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hSn (t j))).2 _ (by rw [sub_mul,← ore_eq t₀.1 (t j),mul_assoc (oreDenom _ _).1,← htk j (mem_univ j),sub_self]))
      exact ⟨oreDenom t₀.1 (t j),1,by rw [smul_def,smul_eq_mul,one_smul,← mul_assoc,h1],by rw [coe_mul,coe_one,mul_one,one_mul]⟩
     have h1:=congrArg ((t₀.1 /ₒ (1:SU):AK) • ·) hP
     rw [h9,smul_sum] at h1; simp_rw [← mul_smul,htc,h9] at h1; rw [← hsumM] at h1
     have hQ : ((t₀.1•x - f (fun j=>k j*a j)) /ₒ (1:SU):OL SU N)=0:=by
      have : ((t₀.1•x - f (fun j=>k j*a j)) /ₒ (1:SU):OL SU N)=(t₀.1•x) /ₒ 1 - f (fun j=>k j*a j) /ₒ 1:=by rw [sub_eq_add_neg,← hadM,← OreLocalization.neg_def,← sub_eq_add_neg]
      rw [this]; exact sub_eq_zero.mpr h1
     obtain ⟨m,hm⟩:=(fD hSn _ _).mp hQ
     refine ⟨m.1*t₀.1,mul_mem (hSn m) (hSn t₀),?_⟩
     change Submodule.Quotient.mk ((m.1*t₀.1)•x)=0; rw [mk_eq_zero]
     exact ⟨fun j=>m.1*(k j*a j),by rw [smul_sub,sub_eq_zero] at hm; exact (f.map_smul m.1 (fun j=>k j*a j)).trans (hm.symm.trans (mul_smul _ _ _).symm)⟩
lemma zG {RU RK Q:Type u} [Ring RU] [ID RU] [OreSet (NZ RU)] [Ring RK] [Gp Q] [FT Q]
  (ιU:RU →+* RK) (hinj:Injective ιU) (eK:Q→RK) (he1:eK 1=1) (heU:∀ q,∃ y:RK,eK q*y=1∧y*eK q=1)
  (hsh0:∀ q₀ q:Q,∃ u:RU,u≠0 ∧ eK q*(heU q₀).choose = ιU u*eK (q*q₀⁻¹))
  (hli:∀ f:Q→RU,∑ q,ιU (f q)*eK q=0→f=0) (hsp:∀ x:RK,∃ f:Q→RU,x = ∑ q,ιU (f q)*eK q)
  (τ:Q→RU →+* RU) (hτ1:∀ a,τ 1 a=a) (hτ0:∀ q u,τ q u=0↔u=0) (hcm:∀ q u,eK q * ιU u = ιU (τ q u)*eK q)
  (hout:∀ q,q≠1 → ∀ (r₀:RU),r₀≠0 → ∀ (s₀:NZ RU),¬∀ a:RU,(r₀ /ₒ s₀:OL (NZ RU) RU)*(a /ₒ 1)=(τ q a /ₒ 1)*(r₀ /ₒ s₀))
  (N:Type v) [AG N] [Md RK N] (hNf:let _:=compHom N ιU; MF RU N) (r:ℕ) :
  let _ : Md RU N:=compHom N ιU
  let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
  (∃ f:(Fin r→RK) →ₗ[RK] N,Injective f ∧ ∀ q:N⧸LinearMap.range f,∃ s∈NZ RK,s•q=0) ↔
  finrank (OL (NZ RU) RU) (OL (NZ RU) N)=Fintype.card Q*r:=by
 classical
 let SU0:=NZ RU; let D:=OL SU0 RU; let _ : DR D:=divisionRingOreDomain RU; let _ : Md RU N:=compHom N ιU
 let SU : SN RK:=SU0.map ιU.toMonoidHom
 obtain ⟨hSn,hSo⟩:=zN ιU eK hli hsp τ hτ0 hcm
 let _ : OreSet SU:={ ore_right_cancel:=fun r₁ r₂ s h=>⟨1,congrArg ((1:SU) • ·) (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hSn s)).2 _ (by rw [sub_mul,h,sub_self])))⟩, oreNum:=fun x s=>(hSo x s).choose_spec.choose, oreDenom:=fun x s=>(hSo x s).choose, ore_eq:=fun x s=>(hSo x s).choose_spec.choose_spec }
 let AK:=OL SU RK
 have h0z : ∀ (x:RK) (s:SU),(x /ₒ s:AK)=0↔x=0:=fun x s=>(fD hSn x s).trans ⟨fun ⟨t,ht⟩=>(mem_nonZeroDivisors_iff.mp (hSn t)).1 x ht,fun h=>⟨1,by simp [h]⟩⟩
 have hd : ∀ (x y:RK) (s:SU),(x /ₒ s:AK)*(y /ₒ 1)=(x*y) /ₒ s:=fun x y s=>by rw [oreDiv_mul_oreDiv,oreDiv_eq_iff]; have he:=ore_eq x (1:SU); simp only [coe_one,mul_one] at he; exact ⟨oreDenom x (1:SU),1,by rw [smul_def,smul_eq_mul,one_smul,← mul_assoc,he],by rw [coe_mul,one_mul]⟩
 have hm1 : ∀ x y:RK,(x /ₒ (1:SU):AK)*(y /ₒ 1)=(x*y) /ₒ 1:=fun x y=>hd x y 1
 let ιD : D →+* AK:=kU hSn ιU fun u=>⟨u.1,u.2,rfl⟩
 have hι1 : ∀ b:RU,(ιU b /ₒ (1:SU):AK)=ιD (b /ₒ 1):=fun b=>by change _ = ιU b /ₒ _; congr 1; exact sE ιU.map_one.symm
 let _ : Md D AK:=compHom AK ιD
 let eR : Q→AK:=fun q=>eK q /ₒ (1:SU)
 have heR1 : eR 1=1:=by change eK 1 /ₒ (1:SU)=1; rw [he1,one_def]
 let cD : Q→D →+* D:=fun q=>kU (fun u=>u.2) (τ q) fun u=>mem_nonZeroDivisors_of_ne_zero (mt (hτ0 q u.1).mp (ne_zero u.2))
 have hrc : ∀ q z,eR q * ιD z = ιD (cD q z)*eR q:=fun q=>ind fun a u=>by
  have hcu : ∀ b,eR q*(ιU b /ₒ 1)=(ιU (τ q b) /ₒ 1)*eR q:=fun b=>by change (eK q /ₒ 1)*(ιU b /ₒ 1)=_; rw [hm1,hm1,hcm]
  let ug : SU0:=⟨τ q u.1,mem_nonZeroDivisors_of_ne_zero (mt (hτ0 q u.1).mp (ne_zero u.2))⟩
  have hC : ιD ((1:RU) /ₒ ug)*(ιU ug.1 /ₒ 1)=1:=by have hi:((1:RU) /ₒ ug:D)*(ug.1 /ₒ 1)=1:=(zO ug ug.1).trans (by rw [one_def,oreDiv_eq_iff]; exact ⟨ug,1,by simp [smul_def],by simp⟩); rw [hι1,← map_mul,hi,map_one]
  have hG : (ιU u.1 /ₒ (1:SU):AK)*ιD (a /ₒ u)=ιU a /ₒ 1:=by rw [hι1 u.1,hι1 a,← map_mul,zP u a]
  have h1 : (ιU ug.1 /ₒ (1:SU):AK)*(eR q * ιD (a /ₒ u))=(ιU (τ q a) /ₒ 1)*eR q:=by rw [← mul_assoc,← hcu u.1,mul_assoc,hG,hcu a]
  have h2 : (ιD ((1:RU) /ₒ ug)*(ιU ug.1 /ₒ 1))*(eR q * ιD (a /ₒ u))=(ιD ((1:RU) /ₒ ug)*(ιU (τ q a) /ₒ 1))*eR q:=by rw [mul_assoc,h1,← mul_assoc]
  rw [hC,one_mul] at h2; rw [h2,hι1,← map_mul,zO ug _]; rfl
 have hbij:=zK ιU eK hli hsp hSn (fun s=>let ⟨u,hu,h⟩:=s.2; ⟨⟨u,hu⟩,h⟩) (fun u=>⟨u.1,u.2,rfl⟩) h0z hd
 let bAK : (Q→D) ≃ₗ[D] AK:=zB ιD eR hbij
 have hAf : MF D AK:=equiv bAK
 have hfr : finrank D AK=Fintype.card Q:=by rw [← finrank_eq bAK,Module.finrank_pi]
 have _ : Nontrivial AK:=⟨⟨1,0,fun h=>(one_ne_zero (α:=RU)) (hinj (((h0z (ιU 1) 1).mp (by rwa [ιU.map_one,← one_def])).trans ιU.map_zero.symm))⟩⟩
 have hAs:=zS ιD eR hbij heR1 (fun q₀=>⟨(heU q₀).choose /ₒ 1,(hm1 _ _).trans (by rw [(heU q₀).choose_spec.1,one_def]),fun q=>let ⟨u,hu,he⟩:=hsh0 q₀ q; ⟨u /ₒ 1,mt (fP _ _).mp hu,by rw [hm1,he,← hm1,hι1]⟩⟩) cD (fun z=>ind (fun a u=>by change τ 1 a /ₒ _ = a /ₒ u; simp_rw [hτ1]) z) hrc
  (fun q hq d hd0 hB=>by obtain ⟨r₀,s₀,hr⟩:∃ (r₀:RU) (s₀:SU0),d⁻¹=r₀ /ₒ s₀:=ind (fun r₀ s₀=>⟨r₀,s₀,rfl⟩) d⁻¹; exact hout q hq r₀ (fun h0=>inv_ne_zero hd0 (by rw [hr,h0,zero_oreDiv'])) s₀ fun a=>by rw [← hr]; have h1:=congrArg (d⁻¹ * · * d⁻¹) (hB (a /ₒ 1)); have h2 : d⁻¹*(d*cD q (a /ₒ 1))*d⁻¹=cD q (a /ₒ 1)*d⁻¹:=by { rw [← mul_assoc,inv_mul_cancel₀ hd0,one_mul] }; have h3 : d⁻¹*(a /ₒ 1*d)*d⁻¹=d⁻¹*(a /ₒ 1):=by { rw [mul_assoc,mul_assoc,mul_inv_cancel₀ hd0,mul_one] }; exact h3.symm.trans (h1.trans (h2.trans (congrArg (· * d⁻¹) (by change τ q a /ₒ _ = τ q a /ₒ 1; congr 1; exact sE (τ q).map_one)))))
 have hA : ∀ s∈NZ RK,∃ y:AK,y*(s /ₒ (1:SU))=1:=fun s hs=>by
  let rs : AK →ₗ[D] AK:={ toFun:=fun x=>x*(s /ₒ 1), map_add':=fun _ _ => add_mul _ _ _, map_smul':=fun d x=>mul_assoc (ιD d) x _ }
  have hi : Injective rs:=LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q=>ind (fun x t hxt=>by change (x /ₒ t:AK)*(s /ₒ 1)=0 at hxt; rw [hd,h0z] at hxt; rw [(mem_nonZeroDivisors_iff.mp hs).2 x hxt,zero_oreDiv']; rfl) q)
  have hq:=finrank_quotient_add_finrank (R:=D) (LinearMap.range rs); rw [finrank_range_of_inj hi] at hq; have h0 : finrank D (AK⧸LinearMap.range rs)=0:=Nat.add_right_cancel (hq.trans (zero_add _).symm); have : Subsingleton (AK⧸LinearMap.range rs):=finrank_zero_iff.mp h0; exact (mk_eq_zero (LinearMap.range rs)).mp (Subsingleton.elim (Submodule.Quotient.mk 1) 0)
 have hU : ∀ s:SU,∃ y:AK,(s.1 /ₒ (1:SU))*y=1∧y*(s.1 /ₒ 1)=1:=fun s=>by
  obtain ⟨u,hu,hsu⟩:=s.2; have hn : (u /ₒ (1:SU0):D)≠0:=mt (fP _ _).mp (ne_zero hu)
  have he : (s.1 /ₒ (1:SU):AK)=ιD (u /ₒ 1):=hsu ▸ hι1 u
  exact ⟨ιD (u /ₒ 1)⁻¹,by rw [he,← map_mul,mul_inv_cancel₀ hn,map_one],by rw [he,← map_mul,inv_mul_cancel₀ hn,map_one]⟩
 let _ : Md D (OL SU N):=compHom (OL SU N) ιD
 let lE : OL SU0 N ≃ₗ[D] OL SU N:=zE ιU hSn (fun s=>let ⟨u,hu,h⟩:=s.2; ⟨⟨u,hu⟩,h⟩) (fun u=>⟨u.1,u.2,rfl⟩) N
 have : MF D (OL SU0 N):=fU
 exact (zH hSn hA hU N r).trans ((kT ιD hAs (hfr ▸ Fintype.card_pos) hAf (equiv lE) r).symm.trans ⟨fun h=>(finrank_eq lE).trans (h.trans (by rw [hfr])),fun h=>(finrank_eq lE).symm.trans (h.trans (by rw [hfr]))⟩)
lemma k9 {K:Type u} [Gp K] [TS K]
  [TG K] (hK : PG p K)
  (U:SG K) [hUn : U.Normal] (hUo : IsOpen (U:Set K)) (B:f0 p U)
  [ID (IA p U)] [IsNoetherianRing (IA p U)]
  [OreSet (NZ (IA p U))]
  (hmax : ∀ g : K,g ∉ U → ∃ i:Fin B.d,(⟨g*(B.u i).1*g⁻¹ * (B.u i).1⁻¹,U.mul_mem (hUn.conj_mem _ (B.u i).2 g) (U.inv_mem (B.u i).2)⟩ : U) ∉
      lowerPSeries p U (gc p))
  (N:Type v) [AG N] [Md (IA p K) N]
  (hNfin : letI : Md (IA p U) N:=compHom N (fs p U)
        MF (IA p U) N)
  (r:ℕ) :
  letI : Md (IA p U) N:=compHom N (fs p U)
  letI : DR (OL (NZ (IA p U)) (IA p U)):=divisionRingOreDomain (IA p U)
  HasIwasawaRank p K N r↔finrank (OL (NZ (IA p U)) (IA p U))
     (OL (NZ (IA p U)) N)=Nat.card (K⧸U)*r:=by
 classical
 let _ : FT (K⧸U):=@ofFinite (K⧸U) (f2 hK ⟨U,hUn,hUo⟩)
 choose rep₀ hrep₀ using mk_surjective (s:=U)
 let rep : K⧸U→K:=fun q=>if q=1 then 1 else rep₀ q
 have h00 : ∀ q,QuotientGroup.mk (s:=U) (rep q)=q:=fun q=>if h:q=1 then by subst h; exact (congrArg (QuotientGroup.mk (s:=U)) (if_pos rfl)).trans rfl else by simp only [rep,if_neg h,hrep₀]
 have hV : rep 1=1:=if_pos rfl
 obtain ⟨hinj,hli,hspan⟩:=lA p hK U hUo rep h00
 have heU : ∀ q,∃ y:IA p K,f6 p (rep q)*y=1∧y*f6 p (rep q)=1:=fun q=>⟨f6 p (rep q)⁻¹,l3 p (rep q),lG p (rep q)⟩
 rw [card_eq_fintype_card]
 exact zG (fs p U) hinj (fun q=>f6 p (rep q)) (by rw [hV,kd]) heU
  (fun q₀ q=>by
   have hy : (heU q₀).choose=f6 p (rep q₀)⁻¹:=by have h:=(heU q₀).choose_spec.1; have:=congrArg (f6 p (rep q₀)⁻¹ * ·) h; rwa [← mul_assoc,lG,one_mul,mul_one] at this
   let w : U:=⟨rep q*(rep q₀)⁻¹ * (rep (q*q₀⁻¹))⁻¹,(eq_one_iff _).mp (by simp only [mk_mul,mk_inv,h00]; group)⟩
   refine ⟨f6 p w,fun h0=>(one_ne_zero (α:=IA p U)) (by have:=congrArg (· * f6 p w⁻¹) h0; rwa [zero_mul,l3] at this),?_⟩
   rw [hy,show fs p U (f6 p w)=f6 p w.1 from ju p U.subtype _ w,← gT p,← gT p]; congr 1; dsimp only [w]; group)
  hli hspan (fun q=>fO p U (rep q)) (fun a=>by rw [hV,lo]) (fun q u=>gK p U (rep q) u) (fun q u=>kl p U (rep q) u)
  (fun q hq=>lX p U B hmax fun h6=>hq ((h00 q).symm.trans ((eq_one_iff _).mpr h6))) N hNfin r
def f0.vb {p:ℕ} [hp : Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) :
  f0 p (ULift.{u} (ZG p)×U) where
 hU:=kc (jd p) B.hU
 d:=B.d+1
 u:=Fin.snoc (fun j : Fin B.d=>((1:ULift.{u} (ZG p)),B.u j)) (ji.{u} p,(1:U))
 hcard k:=by
  have hbij:=jt p B.hU B.u B.hbij k
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij),Nat.card_fun,Nat.card_fin,Nat.card_fin,← pow_mul,mul_comm]
 hbij:=jt p B.hU B.u B.hbij
 hdense:=by
  have hHU:=kc (jd p) B.hU
  let uHU : Fin (B.d+1)→ULift.{u} (ZG p)×U:=Fin.snoc (fun j : Fin B.d=>(1,B.u j)) (ji.{u} p,1)
  let C:=Subgroup.closure (Set.range uHU)
  rw [eq_top_iff]; intro x _
  rw [fC hHU.1]; intro N
  obtain ⟨k,hk⟩:=fw hHU.1 N
  obtain ⟨a,ha⟩:=(jt p B.hU B.u B.hbij k).2 (QuotientGroup.mk x)
  have hB : f1 uHU (fun j=>(a j).1)∈C:=by
   unfold f1
   exact C.list_prod_mem fun y hy=>by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hy
    exact C.pow_mem (Subgroup.subset_closure ⟨j,rfl⟩) _
  have hA : (f1 uHU (fun j=>(a j).1))⁻¹ * x∈N.1:=hk (QuotientGroup.eq.mp ha)
  refine ⟨f1 uHU (fun j=>(a j).1),hB,?_⟩
  exact QuotientGroup.eq.mpr hA
lemma kp {Γ : Type u} [Gp Γ] [TS Γ]
  (g : Γ) (hg : ∀ h : Γ,g*h=h*g) (x:IA p Γ) :
  f6 p g*x=x*f6 p g :=
 sE (funext fun N=>by
  change single (QuotientGroup.mk g) 1*x.1 N=x.1 N*single (QuotientGroup.mk g) 1
  refine induction_linear (x.1 N) (by simp)
   (fun _ _ h₁ h₂ => by rw [mul_add,add_mul,h₁,h₂]) fun q r => ?_
  obtain ⟨h,rfl⟩:=mk_surjective q
  simp only [single_mul_single,one_mul,mul_one,← mk_mul,hg h])
def fy (U:Type u) [Gp U] [TS U] :
  IA p (ULift.{u} (ZG p)×U) :=
 f6 p (ji.{u} p,(1:U)) - 1
lemma qc {U:Type u} [Gp U] [TS U]
  (x:IA p (ULift.{u} (ZG p)×U)) :
  fy p U*x=x*fy p U:=by
 have hc : f6 p (ji.{u} p,(1:U))*x=x*f6 p (ji.{u} p,(1:U)):=kp p _ (fun ⟨h,u⟩ => Prod.ext
   (ULift.ext _ _ (mul_comm _ h.down)) (by change (1:U)*u=u*1; rw [one_mul,mul_one])) x
 simp only [fy,sub_mul,mul_sub,one_mul,mul_one,hc]
lemma qd {U:Type u} [Gp U] [TS U] (k:ℕ)
  (x:IA p (ULift.{u} (ZG p)×U)) :
  fy p U^k*x=x*fy p U^k :=
 (Commute.pow_left (qc p x) k).eq
def ft (U:Type u) [Gp U] [TS U] :
  IA p U →+* IA p (ULift.{u} (ZG p)×U) :=
 iwasawaMap p (MonoidHom.inr (ULift.{u} (ZG p)) U) (continuous_const.prodMk continuous_id)
lemma jW {U:Type u} [Gp U] [TS U] (z:ℤ_[p]) :
  ft p U (fa p U z)=fa p (ULift.{u} (ZG p)×U) z :=
 kj p _ _ z
lemma kP {U:Type u} [Gp U] [TS U] (z:ℤ_[p]) (x:IA p U) :
  ft p U (z•x)=z•ft p U x:=by
 rw [fS,map_mul,jW,← fS p]
lemma k1 {G₁ G₂ : Type u} [Gp G₁] [Gp G₂] [FT G₁] [DecidableEq G₂]
  (ψ : G₁ →* G₂) (a:MA ℤ_[p] G₁) (q₂ : G₂) :
  (mapDomainRingHom ℤ_[p] ψ a).coeff q₂ = ∑ q₁ : G₁ with ψ q₁ = q₂,a.coeff q₁:=by
 refine induction_linear a (by simp)
  (fun a₁ a₂ h₁ h₂ => by
   rw [map_add]
   change (mapDomainRingHom ℤ_[p] ψ a₁).coeff q₂ + (mapDomainRingHom ℤ_[p] ψ a₂).coeff q₂ = ∑ q₁ : G₁ with ψ q₁ = q₂,(a₁.coeff q₁ + a₂.coeff q₁)
   rw [h₁,h₂,sum_add_distrib]) fun g c => ?_
 have hs : mapDomainRingHom ℤ_[p] ψ (single g c)=single (ψ g) c:=mapDomain_single
 rw [hs,MonoidAlgebra.coeff_single,MonoidAlgebra.coeff_single]
 simp only [single_apply]
 by_cases hgq : ψ g=q₂
 ·
  rw [if_pos hgq]; symm
  refine (sum_eq_single g (fun q₁ _ hne=>by simp [hne.symm])
   fun hnot=>absurd (mem_filter.mpr ⟨mem_univ g,hgq⟩) hnot).trans (by simp)
 ·
  rw [if_neg hgq]; symm
  refine sum_eq_zero fun q₁ hq₁ => ?_
  have hne : g≠q₁:=by rintro rfl; exact hgq (mem_filter.mp hq₁).2
  simp [hne]
lemma k2 {Γ₁ Γ₂ : Type u} [Gp Γ₁] [TS Γ₁]
  [Gp Γ₂] [TS Γ₂] (hΓ₁ : PG p Γ₁)
  (φ : Γ₁ →* Γ₂) (hφ : Ct φ) {a:ℕ→IA p Γ₁}
  (ha : fR p a) :
  fR p (fun m=>iwasawaMap p φ hφ (a m)):=fun N₂ r=>by
 classical
 let N₁ : OG Γ₁:=⟨N₂.1.comap φ,Subgroup.Normal.comap N₂.2.1 φ,N₂.2.2.preimage hφ⟩
 let _ : FT (Γ₁ ⧸ N₁.1):=@Fintype.ofFinite _ (f2 hΓ₁ N₁)
 obtain ⟨M,hM⟩:=ha N₁ r
 refine ⟨M,fun m hm q₂ => ?_⟩
 change (p:ℤ_[p])^r ∣ (mapDomainRingHom ℤ_[p] _ ((a m).1 N₁)).coeff q₂
 rw [k1]
 exact dvd_sum fun q₁ _ => hM m hm q₁
lemma k6 {Γ₁ Γ₂ : Type u} [Gp Γ₁] [TS Γ₁]
  [Gp Γ₂] [TS Γ₂] (hΓ₁ : PG p Γ₁) (hΓ₂ : PG p Γ₂)
  (φ : Γ₁ →* Γ₂) (hφ : Ct φ) (a:ℕ→IA p Γ₁)
  (ha : fR p a) :
  iwasawaMap p φ hφ (g3 p hΓ₁ a ha)=g3 p hΓ₂ (fun m=>iwasawaMap p φ hφ (a m))
    (k2 p hΓ₁ φ hφ ha):=by
 classical
 symm; rw [gI]; intro N₂ q₂
 let N₁ : OG Γ₁:=⟨N₂.1.comap φ,Subgroup.Normal.comap N₂.2.1 φ,N₂.2.2.preimage hφ⟩
 let _ : FT (Γ₁ ⧸ N₁.1):=@Fintype.ofFinite _ (f2 hΓ₁ N₁)
 let ψ:=QuotientGroup.map N₁.1 N₂.1 φ (le_refl _)
 have hA : ∀ x : IA p Γ₁,((iwasawaMap p φ hφ x).1 N₂).coeff q₂ = ∑ q₁ : Γ₁ ⧸ N₁.1 with ψ q₁ = q₂,(x.1 N₁).coeff q₁:=fun x =>
  k1 p ψ (x.1 N₁) q₂
 rw [hA]
 have ht:=tendsto_finsetSum (univ.filter fun q₁ : Γ₁ ⧸ N₁.1 => ψ q₁ = q₂)
  fun q₁ _ => g2 p hΓ₁ a ha N₁ q₁
 refine ht.congr fun M => ?_
 have hsumN : (∑ m∈range M,a m).1 N₁ = ∑ m∈range M,(a m).1 N₁:=by
  induction M with
  | zero=>rfl
  | succ t ih=>rw [sum_range_succ,sum_range_succ]; exact congrArg (· + _) ih
 rw [← map_sum (iwasawaMap p φ hφ),hA (∑ m∈range M,a m),hsumN]
lemma lB {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (β:Fin (B.d+1)→ℕ) :
  fG p B.vb.u β = ft p U (fG p B.u (β ∘ castSucc))*fy p U^β (Fin.last B.d):=by
 let uHU:Fin (B.d+1)→ULift.{u} (ZG p)×U:=Fin.snoc (fun i:Fin B.d=>((1:ULift.{u} (ZG p)),B.u i)) (ji.{u} p,(1:U))
 have hB : ∀ j:Fin B.d,fl p B.vb.u j.castSucc=ft p U (fl p B.u j):=fun j=>by
  have hu : B.vb.u j.castSucc=((1:ULift.{u} (ZG p)),B.u j):=snoc_castSucc (α:=fun _ => ULift.{u} (ZG p)×U)
    (ji.{u} p,(1:U)) (fun i:Fin B.d=>((1:ULift.{u} (ZG p)),B.u i)) j
  have him : ft p U (f6 p (B.u j))=f6 p ((1:ULift.{u} (ZG p)),B.u j):=ju p _ _ (B.u j)
  change f6 p (B.vb.u j.castSucc) - 1=ft p U (f6 p (B.u j) - 1)
  rw [hu,map_sub,map_one,him]
 have hA : fl p B.vb.u (Fin.last B.d)=fy p U:=by
  have hu : B.vb.u (Fin.last B.d)=(ji.{u} p,(1:U)):=snoc_last (α:=fun _ => ULift.{u} (ZG p)×U)
    (ji.{u} p,(1:U)) (fun i:Fin B.d=>((1:ULift.{u} (ZG p)),B.u i))
  change f6 p (B.vb.u (Fin.last B.d)) - 1=fy p U
  rw [hu]; rfl
 have hC:=fN (ft p U).toMonoidHom (fl p B.u) (β ∘ castSucc)
 change ft p U (fG p B.u (β ∘ castSucc)) = _ at hC
 rw [hC]; unfold fG f1
 let F:Fin (B.d+1)→IA p (ULift.{u} (ZG p)×U) :=
  fun j=>fl p B.vb.u j^β j
 change ((List.finRange (B.d+1)).map F).prod = _
 rw [List.finRange_succ_last,List.map_append,List.prod_append,List.map_map]
 simp only [F,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hA]
 congr 2; exact List.map_congr_left fun j _ => by dsimp [F]; rw [hB]
lemma gB {d:ℕ} (α:Fin d→ℕ) (x:ℕ) :
  (Fin.snoc α x:Fin (d+1)→ℕ) (Fin.last d)=x :=
 snoc_last (α:=fun _ => ℕ) x α
lemma gl {d:ℕ} (α:Fin d→ℕ) (x:ℕ) (j:Fin d) :
  (Fin.snoc α x:Fin (d+1)→ℕ) j.castSucc = α j :=
 snoc_castSucc (α:=fun _ => ℕ) x α j
lemma l6 (d m:ℕ) (α:Fin d→ℕ) :
  α ∈ fc d m↔(Fin.snoc α 0:Fin (d+1)→ℕ)∈fc (d+1) m:=by
 have hA : ∀ K:ℕ,0 < K→(α ∈ fF d K↔(Fin.snoc α 0:Fin (d+1)→ℕ)∈fF (d+1) K) :=
  fun K hK=>by
   simp only [g0]
   refine ⟨fun h i=>lastCases (by rw [gB α 0]; exact hK)
    (fun j=>by rw [gl α 0 j]; exact h j) i,
    fun h j=>by have hj:=h j.castSucc; rwa [gl α 0 j] at hj⟩
 cases d with
 | zero =>
  rcases m with _ | m
  ·
   simp only [fc,jB,mem_singleton,mem_sdiff,g0]
   refine ⟨fun _ => ⟨fun i=>by
     rw [(Fin.ext (by omega) : i=Fin.last 0),gB α 0]; exact Nat.one_pos,
    fun h=>not_lt_zero _ (h (Fin.last 0))⟩,
    fun _ => funext fun j=>Fin.elim0 j⟩
  ·
   simp only [fc,jB,notMem_empty,false_iff,mem_sdiff,g0,not_and,not_not]
   intro _ i; rw [(Fin.ext (by omega) : i=Fin.last 0),gB α 0]; exact succ_pos m
 | succ d' =>
  rcases m with _ | m
  ·
   simp only [fc,jB,mem_sdiff]
   rw [← hA 1 Nat.one_pos]; simp only [g0]
   exact ⟨fun ⟨h,_⟩ => ⟨h,fun h0=>not_lt_zero _ (h0 (Fin.last (d'+1)))⟩,
    fun ⟨h,_⟩ => ⟨h,fun h0=>not_lt_zero _ (h0 0)⟩⟩
  ·
   simp only [fc,jB,mem_sdiff]
   rw [← hA (m+2) (succ_pos _),← hA (m+1) (succ_pos _)]
lemma qe {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (c:(Fin B.d→ℕ)→ℤ_[p]) :
  ft p U (fq p B.hU B.u c)=fq p B.vb.hU B.vb.u
    (fun β => if β (Fin.last B.d)=0 then c (β ∘ castSucc) else 0):=by
 have his:=k6 p B.hU.1 B.vb.hU.1
  (MonoidHom.inr (ULift.{u} (ZG p)) U) (continuous_const.prodMk continuous_id)
  (fun m => ∑ α ∈ fc B.d m,c α • fG p B.u α)
  (fi p B.hU B.u c)
 change iwasawaMap p (MonoidHom.inr (ULift.{u} (ZG p)) U)
  (continuous_const.prodMk continuous_id) (g3 p B.hU.1 _ _) =
  g3 p B.vb.hU.1 _ _
 rw [his]
 have hA : ∀ m,iwasawaMap p (MonoidHom.inr (ULift.{u} (ZG p)) U)
   (continuous_const.prodMk continuous_id) (∑ α ∈ fc B.d m,c α • fG p B.u α) =
   ∑ β ∈ fc (B.d+1) m,(if β (Fin.last B.d)=0 then c (β ∘ castSucc) else 0)•fG p B.vb.u β:=fun m=>by
  change ft p U (∑ α ∈ fc B.d m,c α • fG p B.u α) = _
  rw [map_sum]
  let emb : (Fin B.d→ℕ) ↪ (Fin (B.d+1)→ℕ):=⟨fun α => Fin.snoc α 0,fun α₁ α₂ h=>funext fun j=>by
    simpa using congrFun h j.castSucc⟩
  have hC : ∀ α:Fin B.d→ℕ,ft p U (c α • fG p B.u α)=(if (emb α) (Fin.last B.d)=0 then c ((emb α) ∘ castSucc) else 0) •
     fG p B.vb.u (emb α):=fun α => by
   have hc : emb α ∘ castSucc = α:=funext fun j =>
    snoc_castSucc (α:=fun _ => ℕ) 0 α j
   have hl : emb α (Fin.last B.d)=0:=snoc_last (α:=fun _ => ℕ) 0 α
   have hsm : (if emb α (Fin.last B.d)=0 then c (emb α ∘ castSucc) else 0)=c α:=by
    rw [hl,if_pos rfl]; exact congrArg c hc
   rw [kP,hsm,lB B (emb α),hc,hl,pow_zero,mul_one]
  rw [sum_congr rfl fun α _ => hC α,← sum_map (fc B.d m) emb
    (fun β => (if β (Fin.last B.d)=0 then c (β ∘ castSucc) else 0)•fG p B.vb.u β)]
  have hB : ∀ α:Fin B.d→ℕ,α ∈ fc B.d m↔emb α ∈ fc (B.d+1) m:=l6 B.d m
  refine sum_subset (fun β hβ => by
    obtain ⟨α,hα,rfl⟩:=Finset.mem_map.mp hβ; exact (hB α).mp hα)
   fun β hβ hnot => ?_
  by_cases h0 : β (Fin.last B.d)=0
  ·
   exfalso; apply hnot
   have hD : emb (β ∘ castSucc) = β:=funext fun i=>lastCases
    ((gB _ 0).trans h0.symm) (fun j=>gl _ 0 j) i
   exact Finset.mem_map.mpr ⟨β ∘ castSucc,(hB _).mpr (hD.symm ▸ hβ),hD⟩
  · rw [if_neg h0,zero_smul]
 congr 1; funext m; exact hA m
lemma f0.coeff_zero {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (α:Fin B.d→ℕ) :
  B.coeff 0 α = 0:=by
 unfold f0.coeff; rw [map_zero]; rfl
lemma jy {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (c:(Fin (B.d+1)→ℕ)→ℤ_[p]) (δ:ℕ) :
  fq p B.vb.hU B.vb.u c*fy p U^δ = fq p B.vb.hU B.vb.u
    (fun β => if δ ≤ β (Fin.last B.d) then
     c (Fin.snoc (β ∘ castSucc) (β (Fin.last B.d) - δ)) else 0):=by
 classical
 let c' : (Fin (B.d+1)→ℕ)→ℤ_[p]:=fun β =>
  if δ ≤ β (Fin.last B.d) then c (Fin.snoc (β ∘ castSucc) (β (Fin.last B.d) - δ)) else 0
 apply sub_eq_zero.mp; apply fZ p _
 intro r N q
 obtain ⟨k,hk⟩:=fw B.vb.hU.1 N
 obtain ⟨M₁,hM₁⟩:=fi p B.vb.hU B.vb.u c N r
 obtain ⟨M₂,hM₂⟩:=fi p B.vb.hU B.vb.u c' N r
 let M:=max (max (M₁ + 1) (M₂ + 1)) (r*p^k+1)
 have hMpos : 0 < M:=by omega
 have hM'pos : 0 < M + δ:=by omega
 have htail₁ : ∀ q',(p:ℤ_[p])^r ∣ (((fq p B.vb.hU B.vb.u c -
    ∑ α ∈ fF (B.d+1) M,c α • fG p B.vb.u α).1 N)).coeff q':=fun q'=>by
  have hbx : ∑ α ∈ fF (B.d+1) M,c α • fG p B.vb.u α = ∑ m∈range M,∑ α ∈ fc (B.d+1) m,c α • fG p B.vb.u α:=by
   rw [← jE (B.d+1) M hMpos,sum_biUnion fun _ _ _ _ hne=>j7 _ hne]
  rw [hbx]
  exact gi p B.vb.hU.1 _
   (fi p B.vb.hU B.vb.u c) N r M
   (fun m hm=>hM₁ m (le_trans (le_trans (le_succ M₁)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hm)) q'
 have htail₁_mul : (p:ℤ_[p])^r ∣ ((((fq p B.vb.hU B.vb.u c -
    ∑ α ∈ fF (B.d+1) M,c α • fG p B.vb.u α)*fy p U^δ).1 N)).coeff q:=by
  simpa using gq p _ ((fy p U^δ).1 N) r 0 htail₁ (fun _ => by simp) q
 have htail₂ : (p:ℤ_[p])^r ∣ (((fq p B.vb.hU B.vb.u c' -
    ∑ β ∈ fF (B.d+1) (M + δ),c' β • fG p B.vb.u β).1 N)).coeff q:=by
  rw [← jE (B.d+1) (M + δ) hM'pos,sum_biUnion fun _ _ _ _ hne=>j7 _ hne]
  exact gi p B.vb.hU.1 _
   (fi p B.vb.hU B.vb.u c') N r (M + δ)
   (fun m hm=>hM₂ m (le_trans (le_trans (le_trans (le_succ M₂)
    (le_trans (le_max_right _ _) (le_max_left _ _))) (le_add_right M δ)) hm)) q
 let sh : (Fin (B.d+1)→ℕ) ↪ (Fin (B.d+1)→ℕ):=⟨fun α => Fin.snoc (α ∘ castSucc) (α (Fin.last B.d) + δ),fun α₁ α₂ h=>funext fun i=>by
   refine lastCases ?_ (fun j => ?_) i
   · have:=congrFun h (Fin.last B.d); simp at this; omega
   · simpa using congrFun h j.castSucc⟩
 have hB : (fF (B.d+1) M).map sh ⊆ fF (B.d+1) (M + δ):=by
  intro β hβ; obtain ⟨α,hα,rfl⟩:=Finset.mem_map.mp hβ
  rw [g0] at hα ⊢
  intro i; refine lastCases ?_ ?_ i
  ·
   rw [show sh α (Fin.last B.d) = α (Fin.last B.d) + δ from gB _ _]
   exact Nat.add_lt_add_right (hα (Fin.last B.d)) δ
  ·
   intro j
   rw [show sh α j.castSucc = α j.castSucc from gl _ _ j]
   exact lt_of_lt_of_le (hα j.castSucc) (le_add_right M δ)
 have hA : (∑ α ∈ fF (B.d+1) M,c α • fG p B.vb.u α)*fy p U^δ -
   ∑ β ∈ fF (B.d+1) (M + δ),c' β • fG p B.vb.u β =
   -(∑ β ∈ fF (B.d+1) (M + δ) \ (fF (B.d+1) M).map sh,c' β • fG p B.vb.u β):=by
  rw [sum_mul]
  have hG : ∑ α ∈ fF (B.d+1) M,c α • fG p B.vb.u α * fy p U^δ = ∑ β ∈ (fF (B.d+1) M).map sh,c' β • fG p B.vb.u β:=by
   rw [sum_map]; refine sum_congr rfl fun α _ => ?_
   have hc' : c' (sh α)=c α:=by
    have hl : (sh α) (Fin.last B.d) = α (Fin.last B.d) + δ:=snoc_last (α:=fun _ => ℕ) _ (α ∘ castSucc)
    dsimp only [c']; rw [if_pos (by omega)]
    congr 1; funext i; refine lastCases ?_ ?_ i
    · rw [snoc_last (α:=fun _ => ℕ),hl,Nat.add_sub_cancel]
    ·
     intro j
     rw [snoc_castSucc (α:=fun _ => ℕ)]
     exact snoc_castSucc (α:=fun _ => ℕ) _ (α ∘ castSucc) j
   rw [hc',lB B α,lB B (sh α),smul_mul_assoc,mul_assoc,← pow_add]
   have h1 : (sh α) (Fin.last B.d) = α (Fin.last B.d) + δ:=gB (α ∘ castSucc) (α (Fin.last B.d) + δ)
   have h2 : sh α ∘ castSucc = α ∘ castSucc:=funext (gl (α ∘ castSucc) (α (Fin.last B.d) + δ))
   rw [h1,h2]
  rw [hG,← Finset.sum_sdiff hB]; abel
 have hC : ∀ (S:FS (Fin (B.d+1)→ℕ))
   (F:(Fin (B.d+1)→ℕ)→IA p (ULift.{u} (ZG p)×U)),
   ((∑ β ∈ S,F β).1 N).coeff q = ∑ β ∈ S,((F β).1 N).coeff q:=fun S F=>by
  induction S using induction_on with
  | empty=>rfl
  | insert β S hnot ih =>
   rw [sum_insert hnot,sum_insert hnot]
   exact congrArg (_ + ·) ih
 have hE : (p:ℤ_[p])^r ∣ (((∑ β ∈ fF (B.d+1) (M + δ) \ (fF (B.d+1) M).map sh,c' β • fG p B.vb.u β).1 N)).coeff q:=by
  let _ : FT (_ ⧸ (f5 B.vb.hU k).1):=@Fintype.ofFinite _ (f2 B.vb.hU.1 (f5 B.vb.hU k))
  rw [hC]; refine dvd_sum fun β hβ => ?_
  obtain ⟨_,hnot⟩:=mem_sdiff.mp hβ
  by_cases hle : δ ≤ β (Fin.last B.d)
  ·
   have hβbig : ∃ i:Fin (B.d+1),r*p^k ≤ β i:=by
    by_contra hall; push Not at hall
    let α:Fin (B.d+1)→ℕ:=Fin.snoc (β ∘ castSucc) (β (Fin.last B.d) - δ)
    have hαl : α (Fin.last B.d) = β (Fin.last B.d) - δ:=snoc_last (α:=fun _ => ℕ) _ (β ∘ castSucc)
    have hαc : ∀ j:Fin B.d,α j.castSucc = β j.castSucc:=fun j =>
     snoc_castSucc (α:=fun _ => ℕ) _ (β ∘ castSucc) j
    have hsh : sh α = β:=by
     funext i; refine lastCases ?_ ?_ i
     · exact (gB (α ∘ castSucc) _).trans (by rw [hαl,Nat.sub_add_cancel hle])
     · intro j; exact (gl (α ∘ castSucc) _ j).trans (hαc j)
    refine hnot (Finset.mem_map.mpr ⟨α,g0.mpr fun i => ?_,hsh⟩)
    refine lastCases ?_ ?_ i
    · rw [hαl]; have:=hall (Fin.last B.d); omega
    · intro j; rw [hαc j]; have:=hall j.castSucc; omega
   rcases r with _ | r
   · simp
   ·
    have hxc:=congrArg (fun f : MA ℤ_[p] _ => f.coeff q)
     ((c' β • fG p B.vb.u β).2 (f5 B.vb.hU k) N hk)
    rw [← hxc,fx p (f5 B.vb.hU k) N hk]
    refine dvd_sum fun q₁ _ => ?_
    rw [g6]
    have hpd : (p:ℤ_[p])^(r+1) ∣ (((fG p B.vb.u β).1 (f5 B.vb.hU k))).coeff q₁:=j1 p B.vb.hU (d:=B.d+1) B.vb.u k (r+1) β hβbig q₁
    exact dvd_mul_of_dvd_right hpd (c' β)
  · have hc0 : c' β = 0:=if_neg hle; rw [hc0,zero_smul]; exact dvd_zero _
 have hD : fq p B.vb.hU B.vb.u c*fy p U^δ -
   fq p B.vb.hU B.vb.u c' =
   (fq p B.vb.hU B.vb.u c -
    ∑ α ∈ fF (B.d+1) M,c α • fG p B.vb.u α)*fy p U^δ -
   (fq p B.vb.hU B.vb.u c' -
    ∑ β ∈ fF (B.d+1) (M + δ),c' β • fG p B.vb.u β) -
   ∑ β ∈ fF (B.d+1) (M + δ) \ (fF (B.d+1) M).map sh,c' β • fG p B.vb.u β:=by
  rw [sub_mul]
  have h1 : ∀ (a₁ a₂ b₁ b₂ e : IA p (ULift.{u} (ZG p)×U)),a₂ - b₂ = -e→a₁ - b₁ = (a₁ - a₂) - (b₁ - b₂) - e:=fun a₁ a₂ b₁ b₂ e h=>by
   have h' : a₂ = -e+b₂:=eq_add_of_sub_eq h
   rw [h']; abel
  exact h1 _ _ _ _ _ hA
 change (p:ℤ_[p])^r ∣ ((fq p B.vb.hU B.vb.u c*fy p U^δ -
   fq p B.vb.hU B.vb.u c').1 N).coeff q
 rw [hD]
 exact dvd_sub (dvd_sub htail₁_mul htail₂) hE
def fE {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x:IA p (ULift.{u} (ZG p)×U)) (i:ℕ) : IA p U :=
 fq p B.hU B.u fun α => B.vb.coeff x (Fin.snoc α i)
def lf {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (δ:ℕ)
  (x:IA p (ULift.{u} (ZG p)×U)) :
  IA p (ULift.{u} (ZG p)×U) :=
 fq p B.vb.hU B.vb.u fun β =>
  B.vb.coeff x (Fin.snoc (β ∘ castSucc) (β (Fin.last B.d) + δ))
lemma gf {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x:IA p (ULift.{u} (ZG p)×U)) (i:ℕ) (α:Fin B.d→ℕ) :
  B.coeff (fE B x i) α = B.vb.coeff x (Fin.snoc α i) :=
 congrFun (B.qL _) α
lemma gj {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  {x y : IA p U} (h : ∀ α,B.coeff x α = B.coeff y α) : x=y:=by
 rw [← B.qO x,← B.qO y,funext h]
lemma l1 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x y : IA p (ULift.{u} (ZG p)×U)) (i:ℕ) :
  fE B (x+y) i=fE B x i+fE B y i :=
 gj B fun α => by
  have ha : B.coeff (fE B x i+fE B y i) α = B.coeff (fE B x i) α + B.coeff (fE B y i) α:=by simp [f0.coeff]
  have hb : B.vb.coeff (x+y) (Fin.snoc α i)=B.vb.coeff x (Fin.snoc α i)+B.vb.coeff y (Fin.snoc α i):=congrFun (map_add (jC p B.vb.hU B.vb.u B.vb.hbij).symm x y) _
  rw [ha,gf,gf,gf,hb]
lemma kJ {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (z:ℤ_[p])
  (x:IA p (ULift.{u} (ZG p)×U)) (i:ℕ) :
  fE B (z•x) i=z•fE B x i :=
 gj B fun α => by
  have ha : B.coeff (z•fE B x i) α = z*B.coeff (fE B x i) α:=by
   simp [f0.coeff]
  have hb : B.vb.coeff (z•x) (Fin.snoc α i)=z*B.vb.coeff x (Fin.snoc α i):=congrFun (map_smul (jC p B.vb.hU B.vb.u B.vb.hbij).symm z x) _
  rw [ha,gf,gf,hb]
lemma kL {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x:IA p (ULift.{u} (ZG p)×U)) :
  x=0 ↔ ∀ i:ℕ,fE B x i=0:=by
 have hA : x=0 → ∀ i:ℕ,fE B x i=0:=by
  rintro rfl i; exact gj B fun α => by
   rw [gf]; exact (B.vb.coeff_zero _).trans (B.coeff_zero _).symm
 refine ⟨hA,
  fun h=>gj B.vb fun β => ?_⟩
 have hsn : Fin.snoc (β ∘ castSucc) (β (Fin.last B.d)) = β:=Fin.snoc_init_self β
 have h0:=congrArg (fun w=>B.coeff w (β ∘ castSucc)) (h (β (Fin.last B.d)))
 rw [gf,hsn] at h0
 rw [B.coeff_zero] at h0; exact h0.trans (B.vb.coeff_zero β).symm
lemma kV {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (a:IA p U) (j:ℕ) (β:Fin (B.d+1)→ℕ) :
  B.vb.coeff (ft p U a*fy p U^j) β =
   if β (Fin.last B.d)=j then B.coeff a (β ∘ castSucc) else 0:=by
 have ha : ft p U a*fy p U^j=(ft p U (fq p B.hU B.u (B.coeff a)))*fy p U^j:=by
  rw [B.qO]
 rw [ha,qe B]
 let c0 : (Fin (B.d+1)→ℕ)→ℤ_[p] :=
  fun γ => if γ (Fin.last B.d)=0 then B.coeff a (γ ∘ castSucc) else 0
 let c1 : (Fin (B.d+1)→ℕ)→ℤ_[p] :=
  fun γ => if j ≤ γ (Fin.last B.d) then c0 (Fin.snoc (γ ∘ castSucc) (γ (Fin.last B.d) - j)) else 0
 exact (congrArg (fun z=>B.vb.coeff z β) (jy B c0 j)).trans (by
 have hc:=congrFun (B.vb.qL c1) β
 refine hc.trans ?_; dsimp only [c1,c0]
 by_cases h : β (Fin.last B.d)=j
 ·
  rw [if_pos h,if_pos (le_of_eq h.symm),h,Nat.sub_self,gB,if_pos rfl]
  congr 1; ext l; simp
 ·
  rw [if_neg h]; split_ifs with hle h0
  · rw [gB] at h0; exact absurd (by omega) h
  · rfl
  · rfl)
lemma lp {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (x:IA p (ULift.{u} (ZG p)×U)) (δ i:ℕ) :
  fE B (x*fy p U^δ) i=if δ ≤ i then fE B x (i - δ) else 0 :=
 gj B fun α => by
  rw [gf]
  have hx : x*fy p U^δ = fq p B.vb.hU B.vb.u (B.vb.coeff x)*fy p U^δ:=by
   rw [B.vb.qO]
  rw [hx,congrArg (fun z=>B.vb.coeff z (Fin.snoc α i)) (jy B (B.vb.coeff x) δ),congrFun (B.vb.qL _) (Fin.snoc α i)]
  have hA : (fun β:Fin (B.d+1)→ℕ =>
    if δ ≤ β (Fin.last B.d) then
     B.vb.coeff x (Fin.snoc (β ∘ castSucc) (β (Fin.last B.d) - δ)) else 0)
    (Fin.snoc α i) =
    if δ ≤ i then B.vb.coeff x (Fin.snoc α (i - δ)) else 0:=by
   dsimp only; rw [gB α i]
   by_cases h : δ ≤ i
   · rw [if_pos h,if_pos h]; congr 2; funext j; exact gl α i j
   · rw [if_neg h,if_neg h]
  exact hA.trans (by
  by_cases h : δ ≤ i
  · rw [if_pos h,if_pos h,gf]
  · rw [if_neg h,if_neg h,B.coeff_zero])
lemma kC {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (a:IA p U) (j i:ℕ) :
  fE B (ft p U a*fy p U^j) i=if i=j then a else 0 :=
 gj B fun α => by
  rw [gf,show B.vb.coeff (ft p U a*fy p U^j) (Fin.snoc α i) = _ from kV B a j (Fin.snoc α i)]
  have hl : (Fin.snoc α i:Fin (B.d+1)→ℕ) (Fin.last B.d)=i:=snoc_last _ _
  rw [hl]
  by_cases h : i=j
  · rw [if_pos h,if_pos h]; congr 1; ext l; simp
  · rw [if_neg h,if_neg h]; simp [f0.coeff]
lemma qm {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (δ:ℕ)
  (x:IA p (ULift.{u} (ZG p)×U)) :
  x=lf B δ x*fy p U^δ + ∑ j:Fin δ,ft p U (fE B x j.1)*fy p U^j.1 :=
 gj B.vb fun β => by
  have hA : ∀ (S:FS (Fin δ))
    (F:Fin δ → IA p (ULift.{u} (ZG p)×U)),
    B.vb.coeff (∑ j∈S,F j) β = ∑ j∈S,B.vb.coeff (F j) β:=fun S F=>by
   induction S using induction_on with
   | empty=>simp [f0.coeff]
   | insert j S hnot ih =>
    have : B.vb.coeff (F j + ∑ l∈S,F l) β = B.vb.coeff (F j) β + B.vb.coeff (∑ l∈S,F l) β:=by
     simp [f0.coeff]
    rw [sum_insert hnot,this,ih,sum_insert hnot]
  have hB : B.vb.coeff (lf B δ x*fy p U^δ + ∑ j:Fin δ,ft p U (fE B x j.1)*fy p U^j.1) β = B.vb.coeff (lf B δ x*fy p U^δ) β + ∑ j:Fin δ,B.vb.coeff (ft p U (fE B x j.1)*fy p U^j.1) β:=by
   rw [← hA]; simp [f0.coeff]
  rw [hB]
  rw [show lf B δ x*fy p U^δ = _ from jy B (fun γ => B.vb.coeff x (Fin.snoc (γ ∘ castSucc) (γ (Fin.last B.d) + δ))) δ,congrFun (B.vb.qL _) β]
  have hkV : ∀ j:Fin δ,B.vb.coeff (ft p U (fE B x j.1)*fy p U^j.1) β = if β (Fin.last B.d)=j.1 then B.coeff (fE B x j.1) (β ∘ castSucc) else 0:=fun j=>kV B (fE B x j.1) j.1 β
  simp only [hkV,gf]
  by_cases hle : δ ≤ β (Fin.last B.d)
  ·
   rw [if_pos hle,sum_eq_zero (fun j _ => if_neg (by omega)),add_zero]
   congr 1; funext (i:Fin (B.d+1))
   exact lastCases (((@Fin.snoc_last B.d (fun _ => ℕ) _ _).trans ((congrArg (· + δ) (@Fin.snoc_last B.d (fun _ => ℕ) _ _)).trans (Nat.sub_add_cancel hle))).symm)
    (fun l=>((@Fin.snoc_castSucc B.d (fun _ => ℕ) _ _ l).trans (@Fin.snoc_castSucc B.d (fun _ => ℕ) _ (β ∘ castSucc) l)).symm) i
  ·
   push Not at hle
   rw [if_neg (by omega),zero_add,sum_eq_single ⟨β (Fin.last B.d),hle⟩
    (fun j _ hne=>if_neg fun h=>hne (Fin.ext h.symm))
    (fun hnot=>absurd (mem_univ _) hnot),if_pos rfl]
   congr 1; funext (i:Fin (B.d+1))
   exact lastCases (@Fin.snoc_last B.d (fun _ => ℕ) _ _).symm (fun l=>(@Fin.snoc_castSucc B.d (fun _ => ℕ) _ (β ∘ castSucc) l).symm) i
lemma qC {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (δ:ℕ)
  (x:IA p (ULift.{u} (ZG p)×U)) (β:Fin (B.d+1)→ℕ) :
  B.vb.coeff (lf B δ x) β = B.vb.coeff x (Fin.snoc (β ∘ castSucc) (β (Fin.last B.d) + δ)) :=
 congrFun (B.vb.qL _) β
def fm (U:Type u) [Gp U] [TS U] :
  Pl ℤ_[p] →+* IA p (ULift.{u} (ZG p)×U) :=
 Polynomial.eval₂RingHom' (fa p (ULift.{u} (ZG p)×U)) (fy p U)
  fun z=>gk p z (fy p U)
lemma qr {U:Type u} [Gp U] [TS U] :
 fm p U Polynomial.X=fy p U:=eval₂_X _ _
lemma q8 {U:Type u} [Gp U] [TS U] (z:ℤ_[p]) :
  fm p U (Polynomial.C z)=fa p (ULift.{u} (ZG p)×U) z :=
 eval₂_C _ _
lemma gS {U:Type u} [Gp U] [TS U] (f:Pl ℤ_[p])
  (x:IA p (ULift.{u} (ZG p)×U)) :
  fm p U f*x=x*fm p U f:=by
 refine Polynomial.induction_on' f
  (fun a b ha hb=>by rw [map_add,add_mul,mul_add,ha,hb]) fun k z => ?_
 have hm : fm p U (Polynomial.monomial k z)=fa p _ z*fy p U^k:=Polynomial.eval₂_monomial _ _
 rw [hm]
 rw [mul_assoc,qd,← mul_assoc,gk,mul_assoc]
def gm (f:Pl ℤ_[p]) (δ:ℕ) : Prop:=f.Monic∧f.natDegree = δ ∧ ∀ j < δ,(p:ℤ_[p]) ∣ f.coeff j
lemma lY {U:Type u} [Gp U] [TS U] {f:Pl ℤ_[p]}
  {δ:ℕ} (hf : gm p f δ) :
  ∃ h₀ : IA p (ULift.{u} (ZG p)×U),fm p U f=fy p U^δ + (p:ℤ_[p])•h₀:=by
 have hA : f=Polynomial.X^δ + ∑ j∈range δ,Polynomial.C (f.coeff j)*Polynomial.X^j:=by
  conv_lhs=>rw [Polynomial.as_sum_range_C_mul_X_pow f,hf.2.1]
  rw [sum_range_succ,add_comm]
  have hlc : f.coeff δ = 1:=by rw [← hf.2.1]; exact hf.1.leadingCoeff
  rw [hlc,map_one,one_mul]
 have hdvd : ∀ j:ℕ,∃ c:ℤ_[p],(if j < δ then f.coeff j else 0)=(p:ℤ_[p])*c:=fun j=>by
  by_cases h : j < δ
  · rw [if_pos h]; exact hf.2.2 j h
  · rw [if_neg h]; exact ⟨0,by simp⟩
 choose c hc using hdvd
 refine ⟨∑ j∈range δ,c j•fy p U^j,?_⟩
 conv_lhs=>rw [hA]
 simp only [map_add,map_sum,map_mul,map_pow,smul_sum,qr,q8]
 congr 1; refine sum_congr rfl fun j hj => ?_
 have hcj:=hc j; rw [if_pos (mem_range.mp hj)] at hcj
 rw [hcj,← fS,mul_smul]
lemma gs {Γ : Type u} [Gp Γ] [TS Γ]
  (a:ℕ→IA p Γ) :
  fR p (fun t=>((p:ℤ_[p])^t)•a t):=fun N r =>
 ⟨r,fun t ht q=>by
  rw [g6]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p:ℤ_[p]) ht) _⟩
lemma kQ {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  (f:Pl ℤ_[p]) (δ:ℕ) (h₀ : IA p (ULift.{u} (ZG p)×U))
  (hH : fm p U f=fy p U^δ + (p:ℤ_[p])•h₀)
  {q q' : IA p (ULift.{u} (ZG p)×U)}
  {r r':Fin δ → IA p U}
  (hE : (q' - q)*fm p U f + ∑ j:Fin δ,ft p U (r' j - r j)*fy p U^j.1=0) :
  q'=q∧r'=r:=by
 have hA : ∀ (q₀ : IA p (ULift.{u} (ZG p)×U))
   (r₀:Fin δ → IA p U),
   q₀ * fm p U f + ∑ j:Fin δ,ft p U (r₀ j)*fy p U^j.1=0 →
   q₀ = 0∧r₀ = 0:=fun q₀ r₀ h0=>by
  have hD : ∀ (qa : IA p (ULift.{u} (ZG p)×U))
    (ra:Fin δ → IA p U),
    qa*fm p U f + ∑ j:Fin δ,ft p U (ra j)*fy p U^j.1=0 →
    ∃ (qb : IA p (ULift.{u} (ZG p)×U)) (rb:Fin δ → IA p U),qa=(p:ℤ_[p])•qb∧(∀ j,ra j=(p:ℤ_[p])•rb j)∧qb*fm p U f + ∑ j:Fin δ,ft p U (rb j)*fy p U^j.1=0:=by
   intro qa ra ha
   have heq : qa*fy p U^δ + ∑ j:Fin δ,ft p U (ra j)*fy p U^j.1=(p:ℤ_[p])•(-(qa*h₀)):=by
    rw [hH,mul_add,fS p (p:ℤ_[p]) h₀,← mul_assoc,← gk,mul_assoc,← fS p] at ha
    rw [smul_neg]; apply eq_neg_of_add_eq_zero_left
    rw [← ha]; abel
   have hB : ∀ (i:ℕ) (S:FS (Fin δ)),fE B (∑ j∈S,ft p U (ra j)*fy p U^j.1) i = ∑ j∈S,fE B (ft p U (ra j)*fy p U^j.1) i:=fun i S =>
    induction_on S (gj B fun α => by
     rw [sum_empty,gf]; exact (B.vb.coeff_zero _).trans (B.coeff_zero _).symm)
     fun j S hnot ih=>by rw [sum_insert hnot,l1,ih,sum_insert hnot]
   let rb:Fin δ → IA p U:=fun j=>fE B (-(qa*h₀)) j.1
   have hra : ∀ j:Fin δ,ra j=(p:ℤ_[p])•rb j:=fun j=>by
    have hi:=congrArg (fun w=>fE B w j.1) heq
    rw [l1,lp,if_neg (by omega),zero_add,hB,kJ] at hi
    simp only [kC] at hi
    rwa [sum_eq_single j (fun l _ hne=>if_neg fun h=>hne (Fin.ext h.symm))
     (fun hnot=>absurd (mem_univ j) hnot),if_pos rfl] at hi
   let qb : IA p (ULift.{u} (ZG p)×U):=lf B δ (-(qa*h₀))
   have hqa : qa=(p:ℤ_[p])•qb:=by
    rw [← sub_eq_zero,kL]; intro i
    have hi:=congrArg (fun w=>fE B w (i + δ)) heq
    rw [l1,lp,if_pos (le_add_left δ i),Nat.add_sub_cancel,hB,sum_eq_zero (fun j _ => by
      rw [kC,if_neg (by omega)]),
     add_zero,kJ] at hi
    have hC : fE B qb i=fE B (-(qa*h₀)) (i + δ):=gj B fun α => by
      rw [gf,gf,qC]; congr 1; funext l
      refine lastCases ?_ ?_ l
      · exact (gB _ _).trans ((congrArg (· + δ) (gB α i)).trans (gB α (i + δ)).symm)
      ·
       intro m; exact (gl _ _ m).trans ((gl _ _ m).trans
        (gl _ _ m).symm)
    have hF : fE B (qa - (p:ℤ_[p])•qb) i=fE B qa i - (p:ℤ_[p])•fE B qb i:=by
     apply eq_sub_of_add_eq
     rw [← kJ,← l1,sub_add_cancel]
    rw [hF,hC,hi,sub_self]
   refine ⟨qb,rb,hqa,hra,?_⟩
   apply k3 p (r:=1)
   simp only [pow_one]
   rw [smul_zero,smul_add,← smul_mul_assoc,← hqa,smul_sum]
   have hsr : ∑ j:Fin δ,(p:ℤ_[p])•(ft p U (rb j)*fy p U^j.1) = ∑ j:Fin δ,ft p U (ra j)*fy p U^j.1:=sum_congr rfl fun j _ => by rw [hra j,kP,smul_mul_assoc]
   rwa [hsr]
  have hG : ∀ t:ℕ,∃ (qt : IA p (ULift.{u} (ZG p)×U))
    (rt:Fin δ → IA p U),
    q₀ = ((p:ℤ_[p])^t)•qt∧(∀ j,r₀ j=((p:ℤ_[p])^t)•rt j) ∧
    qt*fm p U f + ∑ j:Fin δ,ft p U (rt j)*fy p U^j.1=0:=fun t=>by
   induction t with
   | zero=>exact ⟨q₀,r₀,by simp,fun _ => by simp,h0⟩
   | succ t ih =>
    obtain ⟨qt,rt,hqt,hrt,hzt⟩:=ih
    obtain ⟨qb,rb,hqb,hrb,hzb⟩:=hD qt rt hzt
    exact ⟨qb,rb,by
     rw [hqt,hqb,← mul_smul,← pow_succ],
     fun j=>by rw [hrt j,hrb j,← mul_smul,← pow_succ],hzb⟩
  refine ⟨fZ p _ fun t N qN => ?_,funext fun j=>fZ p _ fun t N qN => ?_⟩
  ·
   obtain ⟨qt,_,hqt,_,_⟩:=hG t
   rw [hqt,g6]; exact dvd_mul_right _ _
  ·
   obtain ⟨_,rt,_,hrt,_⟩:=hG t
   rw [hrt j,g6]; exact dvd_mul_right _ _
 obtain ⟨hq0,hr0⟩:=hA (q' - q) (fun j=>r' j - r j) hE
 exact ⟨sub_eq_zero.mp hq0,funext fun j=>sub_eq_zero.mp (congrFun hr0 j)⟩
lemma ls {G:Type u} [AG G] (a₁ b₁ a₂ b₂ e : G) :
 a₁ + b₁ + (a₂ + b₂ + e)=a₁ + a₂ + (b₁ + b₂)+e:=by abel
lemma gH {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  {f:Pl ℤ_[p]} {δ:ℕ} (hf : gm p f δ)
  (g:IA p (ULift.{u} (ZG p)×U)) :
  ∃ (q:IA p (ULift.{u} (ZG p)×U)) (r:Fin δ → IA p U),g=q*fm p U f + ∑ j:Fin δ,ft p U (r j)*fy p U^j.1 ∧ ∀ (q' : IA p (ULift.{u} (ZG p)×U)) (r':Fin δ → IA p U),g=q'*fm p U f + ∑ j:Fin δ,ft p U (r' j)*fy p U^j.1→q'=q∧r'=r:=by
 obtain ⟨h₀,hG⟩:=lY p (U:=U) hf
 let gSeq:ℕ→IA p (ULift.{u} (ZG p)×U):=Nat.rec g fun _ gt => -(lf B δ gt*h₀)
 let q : IA p (ULift.{u} (ZG p)×U):=g3 p B.vb.hU.1 (fun t=>((p:ℤ_[p])^t)•lf B δ (gSeq t))
   (gs p _)
 let r:Fin δ → IA p U:=fun j =>
  g3 p B.hU.1 (fun t=>((p:ℤ_[p])^t)•fE B (gSeq t) j.1)
   (gs p _)
 have hF : ∀ M:ℕ,g=(∑ t∈range M,((p:ℤ_[p])^t)•lf B δ (gSeq t))*fm p U f+(∑ j:Fin δ,ft p U (∑ t∈range M,((p:ℤ_[p])^t)•fE B (gSeq t) j.1)*fy p U^j.1)+((p:ℤ_[p])^M)•gSeq M:=fun M=>by
  induction M with
  | zero=>simp [gSeq]
  | succ M ih =>
   have hD : gSeq M=lf B δ (gSeq M)*fm p U f+(∑ j:Fin δ,ft p U (fE B (gSeq M) j.1)*fy p U^j.1)+(p:ℤ_[p])•gSeq (M+1):=by
    have hd:=qm B δ (gSeq M)
    have hgs : gSeq (M+1) = -(lf B δ (gSeq M)*h₀):=rfl
    rw [hG,mul_add,hgs,smul_neg,fS p (p:ℤ_[p]) h₀,← mul_assoc,← gk,mul_assoc,← fS p]
    conv_lhs=>rw [hd]
    abel
   set qM:=∑ t∈range M,((p:ℤ_[p])^t)•lf B δ (gSeq t)
   set qS:=((p:ℤ_[p])^M)•lf B δ (gSeq M)
   set rM:=∑ j:Fin δ,ft p U (∑ t∈range M,((p:ℤ_[p])^t)•fE B (gSeq t) j.1)*fy p U^j.1
   set rS:=∑ j:Fin δ,ft p U (((p:ℤ_[p])^M)•fE B (gSeq M) j.1)*fy p U^j.1
   have hq1 : (∑ t∈range (M+1),((p:ℤ_[p])^t)•lf B δ (gSeq t))*fm p U f=qM*fm p U f+qS*fm p U f:=by
    rw [sum_range_succ,add_mul]
   have hr1 : (∑ j:Fin δ,ft p U (∑ t∈range (M+1),((p:ℤ_[p])^t)•fE B (gSeq t) j.1)*fy p U^j.1)=rM+rS:=by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [sum_range_succ,map_add,add_mul]
   have hgm : ((p:ℤ_[p])^M)•gSeq M=qS*fm p U f+rS+((p:ℤ_[p])^(M+1))•gSeq (M+1):=by
    rw [hD,smul_add,smul_add,smul_mul_assoc,← mul_smul,← pow_succ,smul_sum]
    congr 2; exact sum_congr rfl fun j _ => by rw [kP,smul_mul_assoc]
   rw [ih,hq1,hr1,hgm]; exact ls _ _ _ _ _
 have hex : g=q*fm p U f + ∑ j:Fin δ,ft p U (r j)*fy p U^j.1:=by
  apply sub_eq_zero.mp; apply fZ p _
  intro M N qN
  have hB : (p:ℤ_[p])^M ∣ ((((q - ∑ t∈range M,((p:ℤ_[p])^t)•lf B δ (gSeq t))*fm p U f).1 N)).coeff qN:=by
   have ht : ∀ q',(p:ℤ_[p])^M ∣ (((q - ∑ t∈range M,((p:ℤ_[p])^t)•lf B δ (gSeq t)).1 N)).coeff q':=gi p B.vb.hU.1 _ (gs p _) N M M
     (fun m hm q₀ => by
      rw [g6]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _)
   simpa using gq p _ ((fm p U f).1 N) M 0 ht (fun _ => by simp) qN
  have hA : ∀ j:Fin δ,(p:ℤ_[p])^M ∣ (((ft p U (r j - ∑ t∈range M,((p:ℤ_[p])^t)•fE B (gSeq t) j.1)*fy p U^j.1).1 N)).coeff qN:=fun j=>by
   have hir : ft p U (r j)=g3 p B.vb.hU.1
     (fun t=>ft p U (((p:ℤ_[p])^t)•fE B (gSeq t) j.1))
     (k2 p B.hU.1 _ _ (gs p _)) :=
    k6 p B.hU.1 B.vb.hU.1 _ _ _ _
   have ht : ∀ q',(p:ℤ_[p])^M ∣ (((ft p U (r j - ∑ t∈range M,((p:ℤ_[p])^t)•fE B (gSeq t) j.1)).1
      N)).coeff q':=fun q'=>by
    rw [map_sub,map_sum,hir]
    exact gi p B.vb.hU.1 _
     (k2 p B.hU.1 _ _ (gs p _)) N M M
     (fun m hm q₀ => by
      change (p:ℤ_[p])^M ∣ ((ft p U (((p:ℤ_[p])^m)•fE B (gSeq m) j.1)).1 N).coeff q₀
      rw [kP,g6]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _) q'
   simpa using gq p _ ((fy p U^j.1).1 N) M 0 ht (fun _ => by simp) qN
  have hE : g - (q*fm p U f + ∑ j:Fin δ,ft p U (r j)*fy p U^j.1)=((p:ℤ_[p])^M)•gSeq M -
    (q - ∑ t∈range M,((p:ℤ_[p])^t)•lf B δ (gSeq t))*fm p U f -
    ∑ j:Fin δ,ft p U (r j - ∑ t∈range M,((p:ℤ_[p])^t)•fE B (gSeq t) j.1)*fy p U^j.1:=by
   conv_lhs=>rw [hF M]
   simp only [sub_mul,map_sub,sum_sub_distrib]; abel
  rw [hE]
  have hgM : (p:ℤ_[p])^M ∣ ((((p:ℤ_[p])^M)•gSeq M).1 N).coeff qN:=by
   rw [g6]; exact dvd_mul_right _ _
  have hC : (p:ℤ_[p])^M ∣ (((∑ j:Fin δ,ft p U (r j - ∑ t∈range M,((p:ℤ_[p])^t)•fE B (gSeq t) j.1)*fy p U^j.1).1 N)).coeff qN:=by
   have : ∀ S : FS (Fin δ),(p:ℤ_[p])^M ∣ (((∑ j∈S,ft p U (r j - ∑ t∈range M,((p:ℤ_[p])^t)•fE B (gSeq t) j.1)*fy p U^j.1).1 N)).coeff qN :=
    fun S=>induction_on S (by simp) fun j S hnot ih=>by
     rw [sum_insert hnot]; exact dvd_add (hA j) ih
   exact this univ
  exact dvd_sub (dvd_sub hgM hB) hC
 refine ⟨q,r,hex,fun q' r' h'=>kQ B f δ h₀ hG ?_⟩
 have h1 : (q'*fm p U f + ∑ j:Fin δ,ft p U (r' j)*fy p U^j.1) -
   (q*fm p U f + ∑ j:Fin δ,ft p U (r j)*fy p U^j.1)=0:=by
  rw [← h',← hex,sub_self]
 rw [← h1]; simp only [sub_mul,map_sub,sum_sub_distrib]; abel
lemma jm {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  {f:Pl ℤ_[p]} {δ:ℕ} (hf : gm p f δ)
  {M:Type v} [AG M] [Md (IA p (ULift.{u} (ZG p)×U)) M]
  (hM : MF (IA p (ULift.{u} (ZG p)×U)) M) :
  ∀ (J:ℕ),(∀ m : M,(fm p U f^J)•m=0)→(letI : Md (IA p U) M:=compHom M (ft p U)
    MF (IA p U) M):=by
 classical
 have h1 : ∀ {X:Type v} [AG X]
   [Md (IA p (ULift.{u} (ZG p)×U)) X],
   MF (IA p (ULift.{u} (ZG p)×U)) X →
   (∀ x : X,fm p U f•x=0) →
   (letI : Md (IA p U) X:=compHom X (ft p U)
    MF (IA p U) X):=by
  intro X _ _ hX hann
  let _ : Md (IA p U) X:=compHom X (ft p U)
  obtain ⟨G,hG⟩:=hX.fg_top
  let S : FS X:=G.biUnion fun x =>
   (univ : FS (Fin δ)).image fun j=>(fy p U^j.1)•x
  refine finite_def.mpr ⟨S,eq_top_iff.mpr fun y _ => ?_⟩
  have hrm : ∀ (g:IA p (ULift.{u} (ZG p)×U)) {x:X},x∈G→g•x∈Submodule.span (IA p U) (S:Set X):=fun g x hx=>by
   obtain ⟨q,r,hqr,_⟩:=gH B hf g
   rw [hqr,add_smul,mul_smul,hann x,smul_zero,zero_add,sum_smul]
   refine sum_mem fun j _ => ?_
   rw [mul_smul]
   exact Submodule.smul_mem _ (r j) (subset_span (Finset.mem_coe.mpr
     (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image_of_mem _ (mem_univ j)⟩)))
  have hall : ∀ z∈Submodule.span (IA p (ULift.{u} (ZG p)×U)) (G:Set X),∀ g : IA p (ULift.{u} (ZG p)×U),g•z∈Submodule.span (IA p U) (S:Set X):=fun z hz =>
   span_induction (fun x hx g=>hrm g hx) (fun _ => by simp)
     (fun _ _ _ _ ha hb g=>by rw [smul_add]; exact add_mem (ha g) (hb g))
     (fun a _ _ ha g=>by rw [← mul_smul]; exact ha (g*a)) hz
  simpa using hall y (hG ▸ mem_top) 1
 have _ : IsNoetherianRing (IA p (ULift.{u} (ZG p)×U)):=fT p B.vb.hU
 intro J
 induction J generalizing M with
 | zero =>
  intro hann
  let _ : Md (IA p U) M:=compHom M (ft p U)
  refine finite_def.mpr ⟨∅,eq_top_iff.mpr fun m _ => ?_⟩
  have hm:=hann m; rw [pow_zero,one_smul] at hm; simp [hm]
 | succ J ih =>
  intro hann
  let _ : IN (IA p (ULift.{u} (ZG p)×U)) M:=inferInstance
  let Ksub : SM (IA p (ULift.{u} (ZG p)×U)) M :=
   {
     carrier:={m | fm p U f•m=0}
     add_mem':=fun ha hb=>by change fm p U f • _ = 0; rw [smul_add,ha,hb,add_zero]
     zero_mem':=smul_zero _
     smul_mem':=fun a m hm=>by
      change fm p U f•(a•m)=0
      rw [← mul_smul,gS,mul_smul,hm,smul_zero] }
  have hKfin : MF (IA p (ULift.{u} (ZG p)×U)) Ksub:=iff_fg.mpr (noetherian Ksub)
  have hK_U:=h1 hKfin fun x=>sE x.2
  have hQfin : MF (IA p (ULift.{u} (ZG p)×U)) (M⧸Ksub):=of_surjective (Submodule.mkQ Ksub) (mkQ_surjective Ksub)
  have hQ_ann : ∀ q : M⧸Ksub,(fm p U f^J)•q=0:=fun q=>by
   obtain ⟨m,rfl⟩:=mkQ_surjective Ksub q
   rw [← map_smul,Submodule.mkQ_apply,mk_eq_zero]
   change fm p U f•((fm p U f^J)•m)=0
   rw [← mul_smul,← pow_succ']; exact hann m
  have hQ_U:=ih hQfin hQ_ann
  let _ : Md (IA p U) M:=compHom M (ft p U)
  let _ : Md (IA p U) Ksub:=compHom Ksub (ft p U)
  let _ : Md (IA p U) (M⧸Ksub):=compHom (M⧸Ksub) (ft p U)
  obtain ⟨GK,hGK⟩:=hK_U.fg_top
  obtain ⟨GQ,hGQ⟩:=hQ_U.fg_top
  choose lift hlift using mkQ_surjective Ksub
  let S : FS M:=GK.image Subtype.val ∪ GQ.image lift
  refine finite_def.mpr ⟨S,eq_top_iff.mpr fun m _ => ?_⟩
  have hB : Submodule.mkQ Ksub m∈Submodule.span (IA p U) (GQ : Set (M⧸Ksub)):=hGQ ▸ mem_top
  obtain ⟨m₁,hm₁S,hmk⟩ : ∃ m₁ ∈ Submodule.span (IA p U) (S:Set M),Submodule.mkQ Ksub m₁ = Submodule.mkQ Ksub m:=by
   refine span_induction
     (fun q hq=>⟨lift q,subset_span (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem lift hq))),hlift q⟩)
     ⟨0,Submodule.zero_mem _,map_zero _⟩
     (fun _ _ _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ => ⟨a+b,add_mem ha hb,by rw [map_add,ea,eb]⟩)
     (fun r _ _ ⟨a,ha,ea⟩ => ⟨ft p U r•a,Submodule.smul_mem _ r ha,
      by rw [map_smul,ea]; rfl⟩) hB
  have hC : m - m₁ ∈ Ksub:=(Submodule.Quotient.eq _).mp hmk.symm
  have hA : (⟨m - m₁,hC⟩ : Ksub)∈Submodule.span (IA p U) (GK : Set Ksub):=hGK ▸ mem_top
  have hdS : ∀ k : Ksub,k∈Submodule.span (IA p U) (GK : Set Ksub)→k.1∈Submodule.span (IA p U) (S:Set M):=fun k hk =>
   span_induction
     (fun k hk=>subset_span (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hk))))
     (Submodule.zero_mem _)
     (fun _ _ _ _ ha hb=>add_mem ha hb)
     (fun r _ _ ha=>Submodule.smul_mem _ r ha) hk
  simpa using add_mem (hdS ⟨m - m₁,hC⟩ hA) hm₁S
def fb (p n:ℕ) [Fact p.Prime] : Pl ℤ_[p]:=(1+Polynomial.X)^(p^n) - 1
def fo (p:ℕ) [Fact p.Prime]:ℕ→Pl ℤ_[p]
 | 0=>Polynomial.X
 | k+1 => ∑ j∈range p,(1+Polynomial.X)^(j*p^k)
def fV (p:ℕ):ℕ→ℕ
 | 0=>1
 | k+1=>(p - 1)*p^k
lemma qf : fb p 0=fo p 0:=by
 simp [fb,fo]
lemma jz (k:ℕ) :
  fb p (k+1)=fb p k*fo p (k+1):=by
 have hB : ∀ (m:ℕ) (y:Pl ℤ_[p]),(y - 1) * ∑ j∈range m,y^j=y^m - 1:=fun m y=>by
  induction m with
  | zero=>simp
  | succ m ih=>rw [sum_range_succ,mul_add,ih,pow_succ']; ring
 have hA : fo p (k+1) = ∑ j∈range p,((1+Polynomial.X)^(p^k))^j:=sum_congr rfl fun j _ => by rw [← pow_mul,mul_comm]
 rw [fb,fb,hA,hB,← pow_mul,← pow_succ]
lemma lJ {k m:ℕ} (h:k≤m) : fb p k ∣ fb p m:=by
 induction m with
 | zero=>obtain rfl : k=0:=Nat.eq_zero_of_le_zero h; exact dvd_rfl
 | succ m ih =>
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact dvd_rfl
  · rw [jz]; exact dvd_mul_of_dvd_left (ih (Nat.lt_succ_iff.mp hlt)) _
omit hp in
lemma ka (n:ℕ) (hp : p.Prime) : 0 < fV p n:=by
 cases n with
 | zero=>exact Nat.one_pos
 | succ k=>exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos k)
omit hp in
lemma lQ (n:ℕ) (hp : p.Prime) :
  ∑ k∈range (n+1),fV p k=p^n:=by
 induction n with
 | zero=>simp [fV]
 | succ n ih =>
  rw [sum_range_succ,ih,fV,pow_succ']
  have h2 : 1≤p:=hp.one_lt.le
  calc
   p^n+(p - 1)*p^n=(1+(p - 1))*p^n:=by ring
   _ = p*p^n:=by rw [Nat.add_sub_of_le h2]
lemma jA (R:Type*) [CommRing R] [Nontrivial R] (m:ℕ) :
  ((1+Polynomial.X : Pl R)^m).Monic ∧
  ((1+Polynomial.X : Pl R)^m).natDegree=m:=by
 have h1 : (1+Polynomial.X : Pl R).Monic:=by
  rw [add_comm]; exact Polynomial.monic_X_add_C 1
 have hd1 : (1+Polynomial.X : Pl R).natDegree=1:=by
  rw [add_comm]; exact Polynomial.natDegree_X_add_C 1
 exact ⟨h1.pow m,by rw [h1.natDegree_pow,hd1,mul_one]⟩
lemma jR (n:ℕ) :
  Polynomial.map toZMod (fb p n)=Polynomial.X^(p^n):=by
 simp only [fb,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,Polynomial.map_X]
 have h:=ja p (1+Polynomial.X : Pl (ZM p)) n
 simpa using h.symm
lemma jI (n:ℕ) : gm p (fb p n) (p^n):=by
 obtain ⟨hm,hd⟩:=jA ℤ_[p] (p^n)
 have hlt : (1:Pl ℤ_[p]).degree < ((1+Polynomial.X : Pl ℤ_[p])^(p^n)).degree:=by
  rw [Polynomial.degree_one,Polynomial.degree_eq_natDegree hm.ne_zero,hd]
  exact_mod_cast pow_pos hp.out.pos n
 refine ⟨hm.sub_of_left hlt,?_,fun j hj => ?_⟩
 ·
  rw [fb,Polynomial.natDegree_sub_eq_left_of_natDegree_lt
   (by rw [Polynomial.natDegree_one,hd]; exact pow_pos hp.out.pos n),hd]
 ·
  rw [← fr,← coeff_map,jR,coeff_X_pow,if_neg (Nat.ne_of_lt hj)]
lemma g4 (n:ℕ) : gm p (fo p n) (fV p n):=by
 rcases n with _ | k
 ·
  refine ⟨Polynomial.monic_X,Polynomial.natDegree_X,fun j hj => ?_⟩
  dsimp [fV] at hj
  obtain rfl : j=0:=by omega
  simp [fo]
 ·
  have hp2:=hp.out.two_le
  have hA : fo p (k+1)=(1+Polynomial.X)^((p - 1)*p^k) + ∑ j∈range (p - 1),(1+Polynomial.X)^(j*p^k):=by
   have hB : ∀ m,(∑ j∈range (m+1),(1+Polynomial.X : Pl ℤ_[p])^(j*p^k))=(1+Polynomial.X)^(m*p^k) + ∑ j∈range m,(1+Polynomial.X)^(j*p^k):=fun m=>by
    rw [sum_range_succ,add_comm]
   have hp1 : p - 1+1=p:=by omega
   unfold fo; rw [← hB (p - 1),hp1]
  obtain ⟨hm,hd⟩:=jA ℤ_[p] ((p - 1)*p^k)
  have hF : (∑ j∈range (p - 1),(1+Polynomial.X : Pl ℤ_[p])^(j*p^k)).degree < ((1+Polynomial.X : Pl ℤ_[p])^((p - 1)*p^k)).degree:=by
   rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
   refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j hj => ?_)
   obtain ⟨hmj,hdj⟩:=jA ℤ_[p] (j*p^k)
   rw [Polynomial.degree_eq_natDegree hmj.ne_zero,hdj]
   exact_mod_cast Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) (pow_pos hp.out.pos k)
  have hE : (fo p (k+1)).Monic:=by rw [hA]; exact hm.add_of_left hF
  have hdeg : (fo p (k+1)).natDegree=(p - 1)*p^k:=by
   have:=Polynomial.degree_add_eq_left_of_degree_lt hF
   rw [← hA,Polynomial.degree_eq_natDegree hm.ne_zero,hd,Polynomial.degree_eq_natDegree hE.ne_zero] at this
   exact WithBot.coe_injective this
  have hD : Polynomial.map toZMod (fo p (k+1))=Polynomial.X^((p - 1)*p^k):=by
   have hG:=congrArg (Polynomial.map toZMod) (jz p k)
   rw [Polynomial.map_mul,jR,jR] at hG
   have hC : p^(k+1)=p^k+(p - 1)*p^k:=by
    rw [pow_succ']
    calc
     p*p^k=(1+(p - 1))*p^k:=by rw [Nat.add_sub_of_le hp.out.one_lt.le]
     _ = p^k+(p - 1)*p^k:=by ring
   rw [hC,pow_add] at hG
   exact mul_left_cancel₀ (pow_ne_zero (p^k) Polynomial.X_ne_zero) hG.symm
  refine ⟨hE,hdeg,fun j hj => ?_⟩
  dsimp [fV] at hj
  rw [← fr,← coeff_map,hD,coeff_X_pow,if_neg (Nat.ne_of_lt hj)]
lemma lR (k:ℕ) : (fo p (k+1)).coeff 0=(p:ℤ_[p]):=by
 change Polynomial.lcoeff ℤ_[p] 0 (fo p (k+1))=(p:ℤ_[p])
 rw [fo,map_sum]; simp [Polynomial.coeff_zero_eq_eval_zero]
lemma lg {k n:ℕ} (hkn : k < n) :
  ∃ a b : Pl ℤ_[p],a*fb p k+b*fo p n=Polynomial.C (p:ℤ_[p]):=by
 obtain ⟨m,rfl⟩ : ∃ m,n=m+1:=⟨n - 1,by omega⟩
 have hkm : k≤m:=Nat.lt_succ_iff.mp hkn
 have hB : ∀ (j:ℕ) (y:Pl ℤ_[p]),y^j - 1=(∑ l∈range j,y^l)*(y - 1):=fun j y=>by
  induction j with
  | zero=>simp
  | succ j ih=>rw [sum_range_succ,add_mul,← ih,pow_succ']; ring
 let q : Pl ℤ_[p]:=∑ j∈range p,∑ l∈range j,(1+Polynomial.X)^(l*p^m)
 have hid : -(q)*fb p m+1*fo p (m+1)=Polynomial.C (p:ℤ_[p]):=by
  have hA : fo p (m+1) - Polynomial.C (p:ℤ_[p])=q*fb p m:=by
   have hpC : (Polynomial.C (p:ℤ_[p])) = ∑ _j∈range p,(1:Pl ℤ_[p]):=by
    simp
   rw [fo,hpC,← sum_sub_distrib,sum_mul]
   refine sum_congr rfl fun j _ => ?_
   rw [mul_comm j,pow_mul,hB j ((1+Polynomial.X)^(p^m)),fb]
   congr 1; refine sum_congr rfl fun l _ => by rw [← pow_mul,mul_comm]
  linear_combination hA
 obtain ⟨c,hc⟩:=lJ p hkm
 exact ⟨-(q*c),1,by
  have : -(q*c)*fb p k = -q*fb p m:=by rw [hc]; ring
  rw [this]; exact hid⟩
lemma q7 {U:Type u} [Gp U] [TS U] (n:ℕ) :
  fm p U (fb p n)=f6 p ((ji.{u} p)^(p^n),(1:U)) - 1:=by
 simp only [fb,map_sub,map_pow,map_add,map_one,qr]
 have h1 : 1+fy p U=f6 p (ji.{u} p,(1:U)):=by simp [fy]
 rw [h1,← ke,Prod.pow_def,one_pow]
lemma gF {m₁ m₂:ℕ} (hm : m₁ ≤ m₂) :
  zpLayerULift.{u} p m₂ ≤ zpLayerULift.{u} p m₁:=fun _ hx =>
 (fY p m₁ _).mpr
  (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hm)
   ((fY p m₂ _).mp hx))
lemma kD {r:ℕ} {z:ℤ_[p]} (hd : (p:ℤ_[p])^r ∣ z) :
  ‖z‖ ≤ ((p:ℝ)^r)⁻¹:=by
 have h:=(norm_le_pow_iff_mem_span_pow z r).mpr (mem_span_singleton.mpr hd)
 rwa [zpow_neg,zpow_natCast] at h
lemma lS {K:Type u} [Gp K] [TS K] [TG K]
  (hK : PG p K) (n:ℕ) (a ω : IA p (ULift.{u} (ZG p)×K))
  (P:ℕ→OG K→OG (ULift.{u} (ZG p)×K))
  (hP : ∀ m N,P m N=⟨(zpLayerULift.{u} p m).prod N.1,Subgroup.prod_normal _ _,(gC.{u} p m).prod N.2.2⟩)
  (rawSol : ∀ (m:ℕ),n≤m → ∀ (N:OG K),MA ℤ_[p] ((ULift.{u} (ZG p)×K)⧸(P m N).1))
  (hraw_mul : ∀ (m:ℕ) (hm : n≤m) (N:OG K),rawSol m hm N * ω.1 (P m N)=a.1 (P m N))
  (hB : ∀ (m s:ℕ),n≤m → ∀ (N:OG K)
   (y:MA ℤ_[p] ((ULift.{u} (ZG p)×K)⧸(P (m+s) N).1)),
   y * ω.1 (P (m+s) N)=0 →
   ∀ q : (ULift.{u} (ZG p)×K)⧸(P m N).1,(p:ℤ_[p])^s ∣ (IT p (P (m+s) N) (P m N)
     (by rw [hP,hP]; exact prod_mono (gF p (le_add_right m s)) (le_refl _))
     y).coeff q) :
  ∃ b : IA p (ULift.{u} (ZG p)×K),a=b * ω:=by
 let H:=ULift.{u} (ZG p)
 classical
 have hHK : PG p (H×K):=jV (gn p) hK
 have hPle : ∀ {m₁ m₂:ℕ} (hm : m₁ ≤ m₂) {N₁ N₂ : OG K} (hN : N₁.1≤N₂.1),(P m₂ N₁).1≤(P m₁ N₂).1:=fun {m₁ m₂} hm {N₁ N₂} hN=>by
  rw [hP m₂ N₁,hP m₁ N₂]; exact prod_mono (gF p hm) hN
 let seq : ∀ (m:ℕ) (hm : n≤m) (N:OG K) (s:ℕ),MA ℤ_[p] ((H×K)⧸(P m N).1):=fun m hm N s =>
  IT p (P (m+s) N) (P m N)
   (hPle (le_add_right m s) (le_refl _))
   (rawSol (m+s) (by omega) N)
 have hF : ∀ {W₁ W₂ W₃ : OG (H×K)} (h12 : W₁.1≤W₂.1)
   (h23 : W₂.1≤W₃.1) (x:MA ℤ_[p] ((H×K)⧸W₁.1)),
   IT p W₂ W₃ h23 (IT p W₁ W₂ h12 x)=IT p W₁ W₃ (le_trans h12 h23) x:=fun h12 h23 x =>
  induction_linear x (by simp)
   (fun _ _ ha hb=>by rw [map_add,map_add,ha,hb,map_add]) fun g c=>by
   obtain ⟨y,rfl⟩:=mk_surjective g
   simp only [IT,iwasawaTransition,mapDomainRingHom_apply,mapDomain_single]; rfl
 have hH : ∀ (m:ℕ) (hm : n≤m) (N:OG K) {s₁ s₂:ℕ} (hs : s₁ ≤ s₂)
   (q:(H×K)⧸(P m N).1),
   (p:ℤ_[p])^s₁ ∣ (seq m hm N s₂ - seq m hm N s₁).coeff q:=by
  intro m hm N s₁ s₂ hs q
  have hQ : (P (m+s₂) N).1≤(P (m+s₁) N).1:=hPle (by omega) (le_refl _)
  let y:=IT p (P (m+s₂) N) (P (m+s₁) N) hQ
   (rawSol (m+s₂) (by omega) N) - rawSol (m+s₁) (by omega) N
  have hy0 : y * ω.1 (P (m+s₁) N)=0:=by
   rw [sub_mul,hraw_mul,← ω.2 _ _ hQ,← map_mul,hraw_mul,a.2 _ _ hQ,sub_self]
  have hR : IT p (P (m+s₁) N) (P m N)
    (hPle (le_add_right m s₁) (le_refl _)) y =
    seq m hm N s₂ - seq m hm N s₁:=by
   simp only [y,map_sub,seq,hF]
  rw [← hR]; exact hB m s₁ hm N y hy0 q
 have hA : ∀ (m:ℕ) (hm : n≤m) (N:OG K)
   (q:(H×K)⧸(P m N).1),
   ∃ z:ℤ_[p],∀ s:ℕ,(p:ℤ_[p])^s ∣ z - (seq m hm N s).coeff q:=by
  intro m hm N q
  have hV : CauchySeq (fun s:ℕ=>(seq m hm N s).coeff q):=by
   rw [Metric.cauchySeq_iff]
   intro ε hε
   obtain ⟨r,hr⟩ : ∃ r:ℕ,((p:ℝ)⁻¹)^r < ε:=exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
   refine ⟨r,fun s₁ hs₁ s₂ hs₂ => ?_⟩
   rw [dist_eq_norm]
   have hd : (p:ℤ_[p])^r ∣ (seq m hm N s₁).coeff q - (seq m hm N s₂).coeff q:=by
    rcases le_total s₁ s₂ with h | h
    ·
     have:=dvd_trans (pow_dvd_pow _ hs₁) (hH m hm N h q)
     have h' : (p:ℤ_[p])^r ∣ -((seq m hm N s₂).coeff q - (seq m hm N s₁).coeff q):=dvd_neg.mpr this
     rwa [neg_sub] at h'
    · exact dvd_trans (pow_dvd_pow _ hs₂) (hH m hm N h q)
   exact lt_of_le_of_lt (kD p hd) (by simpa [inv_pow] using hr)
  obtain ⟨z,hz⟩:=cauchySeq_tendsto_of_complete hV
  refine ⟨z,fun s => ?_⟩
  have hcl : IsClosed {w:ℤ_[p] | (p:ℤ_[p])^s ∣ w - (seq m hm N s).coeff q}:=by
   by_cases h0 : s=0
   · subst h0; simp
   ·
    convert (Metric.isClosed_closedBall (x:=(seq m hm N s).coeff q) (ε:=((p:ℝ)^s)⁻¹)) using 1
    ext w; simp only [Metric.mem_closedBall,dist_eq_norm]
    refine ⟨kD p,fun hn => ?_⟩
    by_cases hw : w - (seq m hm N s).coeff q=0
    · simp [hw]
    ·
     rw [norm_eq_zpow_neg_valuation hw] at hn
     have h1 : (p:ℝ)^(-((w - (seq m hm N s).coeff q).valuation : ℤ))≤(p:ℝ)^(-(s:ℤ)):=by rwa [← zpow_natCast,← zpow_neg] at hn
     have hle:=(zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt : (1:ℝ) < p)).mp h1
     exact (fd p s _).mp
      (by rw [f7 p hw]; exact_mod_cast (by omega : s≤(w - (seq m hm N s).coeff q).valuation))
  refine hcl.mem_of_tendsto hz (eventually_atTop.mpr ⟨s,fun s₂ hs₂ => ?_⟩)
  exact hH m hm N hs₂ q
 let limSol : ∀ (m:ℕ) (hm : n≤m) (N:OG K),MA ℤ_[p] ((H×K)⧸(P m N).1):=fun m hm N =>
  have : Fn ((H×K)⧸(P m N).1):=f2 hHK (P m N)
  (gP ℤ_[p] _).symm fun q=>(hA m hm N q).choose
 have hE : ∀ (m:ℕ) (hm : n≤m) (N:OG K) (s:ℕ)
   (q:(H×K)⧸(P m N).1),
   (p:ℤ_[p])^s ∣ (limSol m hm N - seq m hm N s).coeff q :=
  fun m hm N s q=>(hA m hm N q).choose_spec s
 have hJ : ∀ {x y:ℤ_[p]},(∀ s:ℕ,(p:ℤ_[p])^s ∣ x - y)→x=y:=by
  intro x y h
  apply sub_eq_zero.mp; by_contra hne
  have hd:=h ((x - y).valuation+1)
  have hle:=(fd p _ _).mpr hd
  rw [f7 p hne] at hle; norm_cast at hle; omega
 have hG : ∀ (m:ℕ) (hm : n≤m) (N:OG K),limSol m hm N * ω.1 (P m N)=a.1 (P m N):=fun m hm N =>
  MonoidAlgebra.ext (Finsupp.ext fun q=>hJ fun s=>by
   have hC : seq m hm N s * ω.1 (P m N)=a.1 (P m N):=by
    dsimp only [seq]; rw [← ω.2 _ _ (hPle (le_add_right m s) (le_refl _)),← map_mul,hraw_mul (m+s) (by omega) N,a.2 _ _ (hPle (le_add_right m s) (le_refl _))]
   have : (limSol m hm N * ω.1 (P m N)).coeff q - (a.1 (P m N)).coeff q=((limSol m hm N - seq m hm N s) * ω.1 (P m N)).coeff q:=by
    rw [sub_mul,hC]; rfl
   rw [this]
   simpa using gq p _ _ s 0 (hE m hm N s) (fun _ => by simp) q)
 have hI : ∀ {m₁ m₂:ℕ} (hm₁ : n≤m₁) (hm : m₁ ≤ m₂)
   {N₁ N₂ : OG K} (hN : N₁.1≤N₂.1),
   IT p (P m₂ N₁) (P m₁ N₂)
    (hPle hm hN)
    (limSol m₂ (le_trans hm₁ hm) N₁)=limSol m₁ hm₁ N₂:=by
  intro m₁ m₂ hm₁ hm N₁ N₂ hN
  let _ : FT ((H×K)⧸(P m₂ N₁).1):=@Fintype.ofFinite _ (f2 hHK (P m₂ N₁))
  refine MonoidAlgebra.ext (Finsupp.ext fun q=>hJ fun s => ?_)
  have hT : (P m₂ N₁).1≤(P m₁ N₂).1:=hPle hm hN
  have hd1 : (p:ℤ_[p])^s ∣ (IT p (P m₂ N₁) (P m₁ N₂) hT
     (limSol m₂ (le_trans hm₁ hm) N₁ - seq m₂ (le_trans hm₁ hm) N₁ s)).coeff q:=by
   rw [fx]; exact dvd_sum fun q₁ _ => hE m₂ (le_trans hm₁ hm) N₁ s q₁
  have hd2 : (p:ℤ_[p])^s ∣ (limSol m₁ hm₁ N₂ - seq m₁ hm₁ N₂ s).coeff q:=hE m₁ hm₁ N₂ s q
  have hO : (P (m₂ + s) N₁).1≤(P (m₁ + s) N₂).1:=hPle (Nat.add_le_add_right hm s) hN
  let y:=IT p (P (m₂ + s) N₁) (P (m₁ + s) N₂) hO
   (rawSol (m₂ + s) (by omega) N₁) - rawSol (m₁ + s) (by omega) N₂
  have hy0 : y * ω.1 (P (m₁ + s) N₂)=0:=by
   rw [sub_mul,hraw_mul (m₁ + s) (by omega) N₂,← ω.2 _ _ hO,← map_mul,hraw_mul (m₂ + s) (by omega) N₁,a.2 _ _ hO,sub_self]
  have hd3 : (p:ℤ_[p])^s ∣ (IT p (P m₂ N₁) (P m₁ N₂) hT (seq m₂ (le_trans hm₁ hm) N₁ s) -
     seq m₁ hm₁ N₂ s).coeff q:=by
   have heq : IT p (P (m₁ + s) N₂) (P m₁ N₂)
     (hPle (le_add_right m₁ s) (le_refl _)) y =
     IT p (P m₂ N₁) (P m₁ N₂) hT (seq m₂ (le_trans hm₁ hm) N₁ s) -
      seq m₁ hm₁ N₂ s:=by
    simp only [y,map_sub,seq,hF]
   rw [← heq]; exact hB m₁ s hm₁ N₂ y hy0 q
  have hL : (IT p (P m₂ N₁) (P m₁ N₂) hT
     (limSol m₂ (le_trans hm₁ hm) N₁)).coeff q - (limSol m₁ hm₁ N₂).coeff q =
    (IT p (P m₂ N₁) (P m₁ N₂) hT
     (limSol m₂ (le_trans hm₁ hm) N₁ - seq m₂ (le_trans hm₁ hm) N₁ s)).coeff q +
    (IT p (P m₂ N₁) (P m₁ N₂) hT (seq m₂ (le_trans hm₁ hm) N₁ s) -
     seq m₁ hm₁ N₂ s).coeff q -
    (limSol m₁ hm₁ N₂ - seq m₁ hm₁ N₂ s).coeff q:=by
   have hcs : ∀ (W:OG (H×K)) (u v : MA ℤ_[p] ((H×K)⧸W.1))
     (q₀ : (H×K)⧸W.1),(u - v).coeff q₀ = u.coeff q₀ - v.coeff q₀:=fun _ _ _ _ => rfl
   simp only [map_sub,hcs]; ring
  rw [hL]; exact dvd_sub (dvd_add hd1 hd3) hd2
 have hS : ∀ W : OG (H×K),∃ (m:ℕ) (N:OG K),n≤m∧(P m N).1≤W.1:=fun W=>by
  obtain ⟨NH,NK,hU⟩:=kb (gn p) hK W
  obtain ⟨k,hk⟩:=fw (gn p) NH
  rw [gv] at hk
  refine ⟨max n k,NK,le_max_left n k,?_⟩
  rw [hP]
  exact le_trans (prod_mono (le_trans (gF p (le_max_right n k)) hk) (le_refl _)) hU
 let bFun : ∀ W : OG (H×K),MA ℤ_[p] ((H×K)⧸W.1):=fun W =>
  let m:=(hS W).choose
  let N:=(hS W).choose_spec.choose
  let hM:=(hS W).choose_spec.choose_spec
  IT p (P m N) W hM.2 (limSol m hM.1 N)
 have hD : ∀ (W:OG (H×K)) (m:ℕ) (hm : n≤m)
   (N:OG K) (hle : (P m N).1≤W.1),
   bFun W=IT p (P m N) W hle (limSol m hm N):=by
  intro W m hm N hle
  set m₀:=(hS W).choose; set N₀:=(hS W).choose_spec.choose
  have hs₀:=(hS W).choose_spec.choose_spec
  let m':=max m₀ m
  let N' : OG K:=⟨N₀.1 ⊓ N.1,normal_inf_normal N₀.1 N.1,N₀.2.2.inter N.2.2⟩
  have h0 : limSol m₀ hs₀.1 N₀ = IT p (P m' N') (P m₀ N₀)
    (hPle (le_max_left m₀ m) inf_le_left)
    (limSol m' (le_trans hs₀.1 (le_max_left m₀ m)) N') :=
   (@hI m₀ m' hs₀.1 (le_max_left m₀ m) N' N₀ inf_le_left).symm
  have h1 : limSol m hm N=IT p (P m' N') (P m N)
    (hPle (le_max_right m₀ m) inf_le_right)
    (limSol m' (le_trans hm (le_max_right m₀ m)) N') :=
   (@hI m m' hm (le_max_right m₀ m) N' N inf_le_right).symm
  change IT p (P m₀ N₀) W hs₀.2 (limSol m₀ hs₀.1 N₀) = _
  rw [h0,h1,hF,hF]
 let b : IA p (H×K):=⟨bFun,fun W₁ W₂ h12=>by
  obtain ⟨m,N,hm,hle⟩:=hS W₁
  rw [hD W₁ m hm N hle,hD W₂ m hm N (le_trans hle h12),hF]⟩
 refine ⟨b,sE (funext fun W => ?_)⟩
 obtain ⟨m,N,hm,hle⟩:=hS W
 change a.1 W=bFun W * ω.1 W
 rw [hD W m hm N hle,← ω.2 (P m N) W hle,← map_mul,hG m hm N,a.2 (P m N) W hle]
lemma jS {K:Type u} [Gp K] [TS K]
  [TG K] (hK : PG p K) (n:ℕ)
  (a:IA p (ULift.{u} (ZG p)×K)) :
  a∈layerAugIdeal p K n ↔ ∃ b : IA p (ULift.{u} (ZG p)×K),a=b*(f6 p ((ji.{u} p)^(p^n),(1:K)) - 1):=by
 classical
 let H:=ULift.{u} (ZG p)
 let ω : IA p (H×K):=f6 p ((ji.{u} p)^(p^n),(1:K)) - 1
 let πn : H×K →* (H⧸zpLayerULift.{u} p n)×K:=(mk' (zpLayerULift.{u} p n)).prodMap (MonoidHom.id K)
 have hπn_cont : Ct πn:=continuous_coinduced_rng.prodMap continuous_id
 have hF : (ji.{u} p)^(p^n)∈zpLayerULift.{u} p n:=by
  rw [fY,mem_span_singleton]
  have : toAdd (((ji.{u} p)^(p^n)).down)=(p:ℤ_[p])^n:=by
   change (p^n)•(1:ℤ_[p])=(p:ℤ_[p])^n
   rw [nsmul_one,Nat.cast_pow]
  rw [this]
 constructor
 ·
  intro ha
  have hHK : PG p (H×K):=jV (gn p) hK
  let P:ℕ→OG K→OG (H×K):=fun m N =>
   ⟨(zpLayerULift.{u} p m).prod N.1,Subgroup.prod_normal _ _,(gC p m).prod N.2.2⟩
  have hY : ∀ N : OG K,a.1 (P n N)=0:=fun N=>by
   have hD : IsOpen ((⊥ : SG (H⧸zpLayerULift.{u} p n)) :
     Set (H⧸zpLayerULift.{u} p n)):=by
    rw [isOpen_coinduced]
    convert gC.{u} p n using 1
    ext h; exact eq_one_iff h
   let W : OG ((H⧸zpLayerULift.{u} p n)×K):=⟨(⊥ : SG _).prod N.1,Subgroup.prod_normal _ _,hD.prod N.2.2⟩
   have h0 : (iwasawaMap p πn hπn_cont a).1 W=0:=congrFun ha W
   let Wc : OG (H×K):=⟨W.1.comap πn,Subgroup.Normal.comap W.2.1 πn,W.2.2.preimage hπn_cont⟩
   have hWc_eq : Wc=P n N:=sE (by
    ext ⟨h,k⟩; simp [Wc,W,P,πn,Subgroup.mem_prod,eq_one_iff])
   have hψ_inj : Injective (QuotientGroup.map Wc.1 W.1 πn (le_refl _)):=by
    intro q₁ q₂ h12
    obtain ⟨x₁,rfl⟩:=mk_surjective q₁
    obtain ⟨x₂,rfl⟩:=mk_surjective q₂
    exact QuotientGroup.eq.mpr (by change πn (x₁⁻¹ * x₂)∈W.1; rw [map_mul,map_inv]; exact QuotientGroup.eq.mp h12)
   have hmd : mapDomainRingHom ℤ_[p]
     (QuotientGroup.map Wc.1 W.1 πn (le_refl _)) (a.1 Wc)=0:=h0
   have haWc : a.1 Wc=0:=MonoidAlgebra.ext (Finsupp.ext fun q=>by
    let _ : FT ((H×K)⧸Wc.1):=@Fintype.ofFinite _ (f2 hHK Wc)
    have hc:=congrArg (fun f : MA ℤ_[p] _ =>
     f.coeff (QuotientGroup.map Wc.1 W.1 πn (le_refl _) q)) hmd
    rw [k1] at hc
    change (a.1 Wc).coeff q=0
    have hs : (∑ q₁ : (H×K)⧸Wc.1 with
      QuotientGroup.map Wc.1 W.1 πn (le_refl _) q₁ = QuotientGroup.map Wc.1 W.1 πn (le_refl _) q,(a.1 Wc).coeff q₁) =
      (a.1 Wc).coeff q :=
     sum_eq_single q (fun q₁ hq₁ hne=>absurd (hψ_inj (mem_filter.mp hq₁).2) hne)
      (fun hnot=>absurd (by simp : q∈univ.filter _) hnot)
    exact hs.symm.trans hc)
   have hV : Wc.1≤(P n N).1:=le_of_eq (congrArg Subtype.val hWc_eq)
   rw [← a.2 Wc (P n N) hV,haWc,map_zero]
  have hG : ∀ m:ℕ,0 < p^m:=fun m=>pow_pos hp.out.pos m
  let qv : ∀ (m:ℕ) (N:OG K),(H×K)⧸(P m N).1 ≃ ZM (p^m)×(K⧸N.1):=fun m N =>
   {
    toFun:=Quotient.lift (fun x : H×K =>
     (toAdd (fJ p m (QuotientGroup.mk x.1)),QuotientGroup.mk x.2)) fun x y hxy=>by
     have hm : x⁻¹ * y∈(P m N).1:=QuotientGroup.eq.mp (Quotient.sound hxy)
     exact Prod.ext (congrArg (fun q=>toAdd (fJ p m q))
      (QuotientGroup.eq.mpr hm.1)) (QuotientGroup.eq.mpr hm.2)
    invFun:=fun ⟨z,qk⟩ =>
     liftOn' qk (fun k =>
      liftOn' ((fJ p m).symm (ofAdd z))
       (fun h=>(QuotientGroup.mk (h,k) : (H×K)⧸(P m N).1)) fun h₁ h₂ hh =>
       QuotientGroup.eq.mpr ⟨leftRel_apply.mp hh,by simp⟩)
      fun k₁ k₂ hk=>by
       obtain ⟨h,hh⟩:=mk_surjective
        ((fJ p m).symm (ofAdd z))
       have h1 : ∀ k' : K,liftOn'
         ((fJ p m).symm (ofAdd z))
         (fun h'=>(QuotientGroup.mk (h',k') : (H×K)⧸(P m N).1))
         (fun h₁ h₂ hh'=>QuotientGroup.eq.mpr
          ⟨leftRel_apply.mp hh',by simp⟩) =
         QuotientGroup.mk (h,k'):=fun k'=>by rw [← hh]; rfl
       rw [h1 k₁,h1 k₂]
       exact QuotientGroup.eq.mpr ⟨by
        simp,
        QuotientGroup.eq.mp (Quotient.sound' hk)⟩
    left_inv:=fun q=>by
     obtain ⟨⟨h,k⟩,rfl⟩:=mk_surjective q
     have h1 : (fJ p m).symm (ofAdd
       (toAdd (fJ p m (QuotientGroup.mk h)))) =
       QuotientGroup.mk h:=(fJ p m).symm_apply_apply (QuotientGroup.mk h)
     exact congrArg (fun qh : H⧸zpLayerULift.{u} p m =>
      liftOn' qh (fun h'=>(QuotientGroup.mk (h',k) : (H×K)⧸(P m N).1))
       (fun h₁ h₂ hh'=>QuotientGroup.eq.mpr
        ⟨leftRel_apply.mp hh',by simp⟩)) h1
    right_inv:=fun ⟨z,qk⟩ => by
     obtain ⟨k,rfl⟩:=mk_surjective qk
     obtain ⟨h,hh⟩:=mk_surjective
      ((fJ p m).symm (ofAdd z))
     have hhz : toAdd (fJ p m (QuotientGroup.mk h))=z:=by
      rw [hh,MulEquiv.apply_symm_apply]; rfl
     have hl : liftOn' ((fJ p m).symm (ofAdd z))
       (fun h'=>(QuotientGroup.mk (h',k) : (H×K)⧸(P m N).1))
       (fun h₁ h₂ hh'=>QuotientGroup.eq.mpr ⟨leftRel_apply.mp hh',by simp⟩) =
       QuotientGroup.mk (h,k):=by rw [← hh]; rfl
     exact (congrArg (fun x : (H×K)⧸(P m N).1=>liftOn' x (fun hk : H×K =>
      (toAdd (fJ p m (QuotientGroup.mk hk.1)),(QuotientGroup.mk hk.2 : K⧸N.1)))
      (fun a b hab=>by
       obtain ⟨ha,hb⟩:=leftRel_apply.mp hab
       exact Prod.ext (congrArg (fun w=>toAdd (fJ p m w)) (QuotientGroup.eq.mpr ha)) (QuotientGroup.eq.mpr hb))) hl).trans
      (Prod.ext hhz rfl) }
  have hB : ∀ (m:ℕ) (N:OG K) (q:(H×K)⧸(P m N).1),qv m N (q*QuotientGroup.mk ((ji.{u} p)^(p^n),(1:K)))=((qv m N q).1+(p^n : ZM (p^m)),(qv m N q).2):=fun m N q=>by
   obtain ⟨⟨h,k⟩,rfl⟩:=mk_surjective q
   rw [← mk_mul]
   have hP : toAdd (fJ p m (QuotientGroup.mk (ji.{u} p)))=(1:ZM (p^m)):=by
    change PadicInt.toZModPow m (1:ℤ_[p])=1; exact map_one _
   have hU : toAdd (fJ p m
     (QuotientGroup.mk (h*(ji.{u} p)^(p^n)))) =
     toAdd (fJ p m (QuotientGroup.mk h))+(p^n : ZM (p^m)):=by
    rw [mk_mul,map_mul,toAdd_mul,mk_pow,map_pow,toAdd_pow,hP,nsmul_one,Nat.cast_pow]
   exact Prod.ext hU (by change QuotientGroup.mk (k*1)=QuotientGroup.mk k; rw [mul_one])
  have hI : ∀ {m₁ m₂:ℕ} (hm : m₁ ≤ m₂) {N₁ N₂ : OG K} (hN : N₁.1≤N₂.1)
    (q:(H×K)⧸(P m₂ N₁).1),
    qv m₁ N₂ (QuotientGroup.map (P m₂ N₁).1 (P m₁ N₂).1 (MonoidHom.id _)
     (prod_mono (gF p hm) hN) q) =
     (ZMod.castHom (pow_dvd_pow p hm) (ZM (p^m₁)) (qv m₂ N₁ q).1,QuotientGroup.map N₁.1 N₂.1 (MonoidHom.id K) hN (qv m₂ N₁ q).2):=by
   intro m₁ m₂ hm N₁ N₂ hN q
   obtain ⟨⟨h,k⟩,rfl⟩:=mk_surjective q
   refine Prod.ext ?_ rfl
   change PadicInt.toZModPow m₁ (toAdd h.down)=ZMod.castHom (pow_dvd_pow p hm) (ZM (p^m₁))
     (PadicInt.toZModPow m₂ (toAdd h.down))
   exact (PadicInt.cast_toZModPow m₁ m₂ hm _).symm
  have hmul_ω : ∀ (m:ℕ) (N:OG K)
    (y:MA ℤ_[p] ((H×K)⧸(P m N).1)) (z:ZM (p^m)) (qk : K⧸N.1),
    (y * ω.1 (P m N)).coeff ((qv m N).symm (z,qk))=y.coeff ((qv m N).symm (z - (p^n : ZM (p^m)),qk)) -
      y.coeff ((qv m N).symm (z,qk)):=fun m N y z qk=>by
   let g₀ : (H×K)⧸(P m N).1:=QuotientGroup.mk ((ji.{u} p)^(p^n),(1:K))
   change (y*(single g₀ 1 - 1)).coeff ((qv m N).symm (z,qk)) = _
   rw [mul_sub,mul_one]
   have hsg : (y*single g₀ 1).coeff ((qv m N).symm (z,qk))=y.coeff ((qv m N).symm (z,qk)*g₀⁻¹):=by
    refine induction_linear y (by simp)
     (fun _ _ h₁ h₂ => by simp [add_mul,h₁,h₂]) fun g c => ?_
    rw [single_mul_single,mul_one,MonoidAlgebra.coeff_single,MonoidAlgebra.coeff_single]
    simp only [single_apply]
    have : g*g₀ = (qv m N).symm (z,qk)↔g=(qv m N).symm (z,qk)*g₀⁻¹:=⟨fun h=>by rw [← h]; group,fun h=>by rw [h]; group⟩
    by_cases h : g=(qv m N).symm (z,qk)*g₀⁻¹
    · rw [if_pos (this.mpr h),if_pos h]
    · rw [if_neg (mt this.mp h),if_neg h]
   have hZ : (qv m N).symm (z,qk)*g₀⁻¹ = (qv m N).symm (z - (p^n : ZM (p^m)),qk):=by
    have hs:=hB m N ((qv m N).symm (z - (p^n : ZM (p^m)),qk))
    rw [apply_symm_apply,sub_add_cancel] at hs
    have : (qv m N).symm (z - (p^n : ZM (p^m)),qk)*g₀ = (qv m N).symm (z,qk):=(qv m N).injective (hs.trans ((qv m N).apply_symm_apply _).symm)
    rw [← this]; group
   change (y*single g₀ 1).coeff _ - y.coeff _ = _
   rw [hsg,hZ]
  let rawSol : ∀ (m:ℕ),n≤m → ∀ (N:OG K),MA ℤ_[p] ((H×K)⧸(P m N).1):=fun m _ N =>
   have : Fn ((H×K)⧸(P m N).1):=f2 hHK (P m N)
   (gP ℤ_[p] _).symm fun q =>
    let z:=(qv m N q).1
    let qk:=(qv m N q).2
    have : NeZero (p^m):=⟨(hG m).ne'⟩
    let r:=z.val % p^n
    let l:=z.val / p^n;
    -(∑ t∈range (l+1),(a.1 (P m N)).coeff ((qv m N).symm (((r+t*p^n:ℕ) : ZM (p^m)),qk)))
  have hA : ∀ {m₁ m₂:ℕ} (hm : m₁ ≤ m₂) (r:ℕ) (hr : r < p^m₁) (z:ZM (p^m₂)),ZMod.castHom (pow_dvd_pow p hm) (ZM (p^m₁)) z=(r:ZM (p^m₁)) ↔ ∃ t < p^(m₂ - m₁),z=((r+t*p^m₁:ℕ) : ZM (p^m₂)):=by
   intro m₁ m₂ hm r hr z
   have : NeZero (p^m₁):=⟨(hG m₁).ne'⟩
   have : NeZero (p^m₂):=⟨(hG m₂).ne'⟩
   have hpm : p^m₂ = p^m₁ * p^(m₂ - m₁):=by rw [← pow_add,Nat.add_sub_of_le hm]
   constructor
   ·
    intro hz
    have hzv : z.val % p^m₁ = r:=by
     have h1 : ((z.val:ℕ) : ZM (p^m₁))=(r:ZM (p^m₁)):=by
      rw [← hz,ZMod.castHom_apply,ZMod.cast_eq_val]
     have h2:=congrArg ZMod.val h1
     rwa [ZMod.val_natCast,ZMod.val_natCast_of_lt hr] at h2
    refine ⟨z.val / p^m₁,Nat.div_lt_of_lt_mul (hpm ▸ z.val_lt),?_⟩
    conv_lhs=>rw [← ZMod.natCast_zmod_val z]
    congr 1; rw [← hzv,mul_comm,Nat.mod_add_div]
   ·
    rintro ⟨t,_,rfl⟩
    rw [map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  have hC : ∀ (m:ℕ) (hm : n≤m) (N:OG K),rawSol m hm N * ω.1 (P m N)=a.1 (P m N):=fun m hm N=>by
   have _ : Fn ((H×K)⧸(P m N).1):=f2 hHK (P m N)
   let _ : FT ((H×K)⧸(P m N).1):=ofFinite _
   let _ : NeZero (p^m):=⟨(hG m).ne'⟩
   let _ : NeZero (p^n):=⟨(hG n).ne'⟩
   have hpm : p^m=p^n*p^(m - n):=by rw [← pow_add,Nat.add_sub_of_le hm]
   refine MonoidAlgebra.ext (Finsupp.ext fun q => ?_)
   have hQ : q=(qv m N).symm (qv m N q):=((qv m N).symm_apply_apply q).symm
   set z:=(qv m N q).1; set qk:=(qv m N q).2
   rw [hQ,hmul_ω]
   let r:=z.val % p^n; let l:=z.val / p^n
   have hr : r < p^n:=mod_lt _ (hG n)
   have hl : l < p^(m - n):=Nat.div_lt_of_lt_mul (hpm ▸ z.val_lt)
   have hrl : r+l*p^n=z.val:=by rw [mul_comm]; exact Nat.mod_add_div z.val (p^n)
   have hH : ((r+l*p^n:ℕ) : ZM (p^m))=z:=by
    rw [hrl,ZMod.natCast_zmod_val]
   have hJ : ∀ l' < p^(m - n),(rawSol m hm N).coeff ((qv m N).symm (((r+l'*p^n:ℕ) : ZM (p^m)),qk)) =
     -(∑ t∈range (l'+1),(a.1 (P m N)).coeff ((qv m N).symm (((r+t*p^n:ℕ) : ZM (p^m)),qk))):=by
    intro l' hl'
    have hlt' : r+l'*p^n < p^m:=by
     rw [hpm]; nlinarith
    have hrc : (rawSol m hm N).coeff ((qv m N).symm (((r+l'*p^n:ℕ) : ZM (p^m)),qk)) =
      -(∑ t∈range ((((r+l'*p^n:ℕ) : ZM (p^m)).val / p^n)+1),(a.1 (P m N)).coeff ((qv m N).symm
        (((((r+l'*p^n:ℕ) : ZM (p^m)).val % p^n+t*p^n:ℕ) :
         ZM (p^m)),qk))):=by
     dsimp only [rawSol]; rw [kH,apply_symm_apply]
    have hv : ((r+l'*p^n:ℕ) : ZM (p^m)).val=r+l'*p^n:=ZMod.val_natCast_of_lt hlt'
    have h5 : (r+l'*p^n) % p^n=r:=by
     rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
    have hT : (r+l'*p^n) / p^n=l':=by
     rw [Nat.add_mul_div_right _ _ (hG n),Nat.div_eq_zero_iff.mpr (Or.inr hr),zero_add]
    rw [hrc,hv,h5,hT]
   rcases Nat.eq_zero_or_pos l with hl0 | hlpos
   ·
    have hO : z - (p^n : ZM (p^m))=((r+(p^(m - n) - 1)*p^n:ℕ) : ZM (p^m)):=by
     apply eq_of_sub_eq_zero
     have h1 : (r+(p^(m - n) - 1)*p^n)+p^n=r+p^m:=by
      have hW:=hG (m - n)
      calc
       r+(p^(m - n) - 1)*p^n+p^n
        = r+((p^(m - n) - 1)+1)*p^n:=by ring
       _ = r+p^(m - n)*p^n:=by rw [Nat.sub_add_cancel hW]
       _ = r+p^m:=by rw [hpm,mul_comm]
     have h2 : (((r+(p^(m - n) - 1)*p^n:ℕ) : ZM (p^m))+(p^n : ZM (p^m)))=(r:ZM (p^m)):=by
      rw [← Nat.cast_pow,← Nat.cast_add,h1,Nat.cast_add,ZMod.natCast_self,add_zero]
     have hX : z=(r:ZM (p^m)):=by change (qv m N q).1 = _; rw [show (qv m N q).1=((r+l*p^n:ℕ) : ZM (p^m)) from hH.symm,hl0,zero_mul,add_zero]
     rw [hX,← h2]; ring
    have hM : ∑ t∈range (p^(m - n)),(a.1 (P m N)).coeff ((qv m N).symm (((r+t*p^n:ℕ) : ZM (p^m)),qk))=0:=by
     have hle : (P m N).1≤(P n N).1:=prod_mono (gF p hm) (le_refl _)
     have htr:=congrArg (fun f : MA ℤ_[p] _ =>
      f.coeff ((qv n N).symm ((r:ZM (p^n)),qk))) (a.2 (P m N) (P n N) hle)
     rw [hY N,fx p (P m N) (P n N) hle] at htr
     have h0 : (0:MA ℤ_[p] ((H×K)⧸(P n N).1)).coeff
       ((qv n N).symm ((r:ZM (p^n)),qk))=0:=rfl
     rw [h0] at htr; rw [← htr]
     let emb:Fin (p^(m - n)) ↪ (H×K)⧸(P m N).1:=⟨fun t=>(qv m N).symm (((r+t.1*p^n:ℕ) : ZM (p^m)),qk),fun t₁ t₂ h=>by
       have h1:=congrArg (fun x=>(qv m N x).1.val) h
       simp only [apply_symm_apply] at h1
       rw [ZMod.val_natCast_of_lt (by rw [hpm]; nlinarith [t₁.2]),ZMod.val_natCast_of_lt (by rw [hpm]; nlinarith [t₂.2])] at h1
       exact Fin.ext (Nat.eq_of_mul_eq_mul_right (hG n) (by omega))⟩
     have h1:=Fin.sum_univ_eq_sum_range (fun t =>
      (a.1 (P m N)).coeff ((qv m N).symm (((r+t*p^n:ℕ) : ZM (p^m)),qk)))
     have h2 : (∑ x∈univ.map emb,(a.1 (P m N)).coeff x) = ∑ t:Fin (p^(m - n)),(a.1 (P m N)).coeff ((qv m N).symm (((r+t.1*p^n:ℕ) : ZM (p^m)),qk)):=sum_map univ emb _
     rw [← h1,← h2]
     refine sum_congr ?_ fun _ _ => rfl
     ext q₁; simp only [Finset.mem_map,mem_univ,true_and,mem_filter,emb]
     constructor
     ·
      rintro ⟨t,rfl⟩
      apply (qv n N).injective
      rw [hI hm (le_refl N.1),show emb t=(qv m N).symm (((r+t.1*p^n:ℕ) : ZM (p^m)),qk) from rfl,apply_symm_apply]
      refine Prod.ext (((hA hm r hr _).mpr ⟨t.1,t.2,rfl⟩).trans ?_) ?_
      ·
       have : NeZero (p^n):=⟨(hG n).ne'⟩
       have : NeZero (p^m):=⟨(hG m).ne'⟩
       rw [apply_symm_apply]
      · obtain ⟨k₀,hk₀⟩:=mk_surjective qk; rw [← hk₀]; rfl
     ·
      intro hq₁
      have hpr:=congrArg (qv n N) hq₁
      rw [hI hm (le_refl N.1),apply_symm_apply] at hpr
      obtain ⟨t,ht,hzt⟩:=(hA hm r hr _).mp (congrArg Prod.fst hpr)
      have hqk : (qv m N q₁).2=qk:=by
       have hs2:=congrArg Prod.snd hpr
       obtain ⟨k₁,hk₁⟩:=mk_surjective (qv m N q₁).2
       rw [← hk₁] at hs2 ⊢; exact hs2
      refine ⟨⟨t,ht⟩,(qv m N).injective ?_⟩
      exact ((qv m N).apply_symm_apply _).trans (Prod.ext hzt.symm hqk.symm)
    change (rawSol m hm N).coeff ((qv m N).symm (z - (p^n : ZM (p^m)),qk)) -
      (rawSol m hm N).coeff ((qv m N).symm (z,qk)) = _
    rw [hO,hJ _ (Nat.sub_lt (hG (m - n)) Nat.one_pos),Nat.sub_add_cancel (hG (m - n)),hM,
     show z=((r+l*p^n:ℕ) : ZM (p^m)) from hH.symm,hJ l hl,hl0]
    simp only [neg_zero,zero_add,Finset.range_one,sum_singleton,zero_mul,add_zero,sub_neg_eq_add]
    refine congrArg ((a.1 (P m N)).coeff) ((qv m N).injective ?_)
    rw [apply_symm_apply,apply_symm_apply]; exact Prod.ext (show (r:ZM (p^m))=z by rw [← hH,hl0,zero_mul,add_zero]) rfl
   ·
    have hO : z - (p^n : ZM (p^m))=((r+(l - 1)*p^n:ℕ) : ZM (p^m)):=by
     rw [← hH]
     have : r+l*p^n=(r+(l - 1)*p^n)+p^n:=by
      calc
       r+l*p^n=r+((l - 1)+1)*p^n:=by rw [Nat.sub_add_cancel hlpos]
       _ = r+(l - 1)*p^n+p^n:=by ring
     rw [this,Nat.cast_add,Nat.cast_pow,add_sub_cancel_right]
    change (rawSol m hm N).coeff ((qv m N).symm (z - (p^n : ZM (p^m)),qk)) -
      (rawSol m hm N).coeff ((qv m N).symm (z,qk)) = _
    rw [hO,show z=((r+l*p^n:ℕ) : ZM (p^m)) from hH.symm,hJ (l - 1) (by omega),hJ l hl,Nat.sub_add_cancel hlpos,sum_range_succ]
    refine (by
     ring : _ = (a.1 (P m N)).coeff
     ((qv m N).symm (((r+l*p^n:ℕ) : ZM (p^m)),qk))).trans ?_
    refine congrArg ((a.1 (P m N)).coeff) ((qv m N).injective ?_)
    rw [apply_symm_apply,apply_symm_apply]; exact Prod.ext hH rfl
  have hE : ∀ (m s:ℕ),n≤m → ∀ (N:OG K)
    (y:MA ℤ_[p] ((H×K)⧸(P (m+s) N).1)),
    y * ω.1 (P (m+s) N)=0 →
    ∀ q : (H×K)⧸(P m N).1,(p:ℤ_[p])^s ∣ (IT p (P (m+s) N) (P m N)
      (prod_mono (gF p (le_add_right m s)) (le_refl _))
      y).coeff q:=by
   intro m s hm N y hy q
   let _ : FT ((H×K)⧸(P (m+s) N).1):=@Fintype.ofFinite _ (f2 hHK (P (m+s) N))
   let _ : NeZero (p^m):=⟨(hG m).ne'⟩
   let _ : NeZero (p^(m+s)):=⟨(hG (m+s)).ne'⟩
   have hL : ∀ (z:ZM (p^(m+s))) (qk : K⧸N.1) (u:ℕ),y.coeff ((qv (m+s) N).symm (z+(u:ZM (p^(m+s)))*(p^n : ZM (p^(m+s))),qk))=y.coeff ((qv (m+s) N).symm (z,qk)):=fun z qk u=>by
    induction u with
    | zero=>simp
    | succ u ih =>
     have h0:=congrArg (fun f : MA ℤ_[p] _ =>
      f.coeff ((qv (m+s) N).symm
       (z+((u+1:ℕ) : ZM (p^(m+s)))*(p^n : ZM (p^(m+s))),qk))) hy
     rw [hmul_ω] at h0
     have heq : y.coeff ((qv (m+s) N).symm
       (z+((u+1:ℕ) : ZM (p^(m+s)))*(p^n : ZM (p^(m+s))),qk)) =
       y.coeff ((qv (m+s) N).symm
       (z+(u:ZM (p^(m+s)))*(p^n : ZM (p^(m+s))),qk)):=by
      refine (sub_eq_zero.mp h0).symm.trans ?_
      rw [show z+((u+1:ℕ):ZM (p^(m+s)))*(p^n:ZM (p^(m+s))) - (p^n:ZM (p^(m+s)))=z+(u:ZM (p^(m+s)))*(p^n:ZM (p^(m+s))) by push_cast; ring]
     exact heq.trans ih
   have hle:(P (m+s) N).1≤(P m N).1:=prod_mono (gF p (le_add_right m s)) (le_refl _)
   rw [fx p (P (m+s) N) (P m N) hle]
   set z₀:=(qv m N q).1; set qk:=(qv m N q).2
   let zBase : ZM (p^(m+s)):=(z₀.val : ZM (p^(m+s)))
   have hconst : ∀ q₁ ∈ univ.filter (fun q₁ : (H×K)⧸(P (m+s) N).1 =>
     QuotientGroup.map (P (m+s) N).1 (P m N).1 (MonoidHom.id _) hle q₁ = q),
     y.coeff q₁ = y.coeff ((qv (m+s) N).symm (zBase,qk)):=fun q₁ hq₁ => by
    have hpr:=congrArg (qv m N) (mem_filter.mp hq₁).2
    have hR:=hI (le_add_right m s) (le_refl N.1) q₁
    have hpr' : (ZMod.castHom (pow_dvd_pow p (le_add_right m s)) (ZM (p^m))
      (qv (m+s) N q₁).1,
      QuotientGroup.map N.1 N.1 (MonoidHom.id K) (le_refl N.1) (qv (m+s) N q₁).2) =
      qv m N q:=hR.symm.trans hpr
    have hz1 : ZMod.castHom (pow_dvd_pow p (le_add_right m s)) (ZM (p^m))
      (qv (m+s) N q₁).1=(z₀.val : ZM (p^m)):=by
     simpa [z₀,ZMod.natCast_zmod_val] using congrArg Prod.fst hpr'
    obtain ⟨t,_,hzt⟩:=(hA (le_add_right m s) z₀.val z₀.val_lt _).mp hz1
    have h4 : (qv (m+s) N q₁).2=qk:=by
     have hs2:=congrArg Prod.snd hpr'
     obtain ⟨k₁,hk₁⟩:=mk_surjective (qv (m+s) N q₁).2
     rw [← hk₁] at hs2 ⊢; exact hs2
    have hq₁eq : q₁ = (qv (m+s) N).symm
      (zBase+((t*p^(m - n):ℕ) : ZM (p^(m+s)))*(p^n : ZM (p^(m+s))),qk):=by
     apply (qv (m+s) N).injective; rw [apply_symm_apply]
     refine Prod.ext (hzt.trans ?_) h4
     simp only [zBase,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,mul_assoc,← pow_add,Nat.sub_add_cancel hm]
    rw [hq₁eq]; exact hL zBase qk _
   rw [sum_congr rfl hconst,Finset.sum_const,nsmul_eq_mul]
   refine dvd_mul_of_dvd_left ?_ _
   have hcard : (univ.filter fun q₁ : (H×K)⧸(P (m+s) N).1 =>
     QuotientGroup.map (P (m+s) N).1 (P m N).1 (MonoidHom.id _) hle q₁ = q).card=p^s:=by
    let emb:Fin (p^s) ↪ (H×K)⧸(P (m+s) N).1:=⟨fun t=>(qv (m+s) N).symm (((z₀.val+t.1*p^m:ℕ) : ZM (p^(m+s))),qk),
      fun t₁ t₂ h=>by
       have h1:=congrArg (fun x=>(qv (m+s) N x).1.val) h
       simp only [apply_symm_apply] at h1
       have hps : p^(m+s)=p^m*p^s:=pow_add p m s
       rw [ZMod.val_natCast_of_lt (by rw [hps]; nlinarith [t₁.2,z₀.val_lt]),ZMod.val_natCast_of_lt (by rw [hps]; nlinarith [t₂.2,z₀.val_lt])] at h1
       exact Fin.ext (Nat.eq_of_mul_eq_mul_right (hG m) (by omega))⟩
    have hS : (univ.filter fun q₁ : (H×K)⧸(P (m+s) N).1 =>
      QuotientGroup.map (P (m+s) N).1 (P m N).1 (MonoidHom.id _) hle q₁ = q) =
      univ.map emb:=by
     ext q₁; simp only [mem_filter,mem_univ,true_and,Finset.mem_map,emb]
     constructor
     ·
      intro hq₁
      have hpr:=congrArg (qv m N) hq₁
      rw [hI (le_add_right m s) (le_refl N.1)] at hpr
      have hz1 : ZMod.castHom (pow_dvd_pow p (le_add_right m s)) (ZM (p^m)) (qv (m+s) N q₁).1=(z₀.val : ZM (p^m)):=by
       simpa [ZMod.natCast_zmod_val] using congrArg Prod.fst hpr
      obtain ⟨t,ht,hzt⟩:=(hA (le_add_right m s) z₀.val z₀.val_lt _).mp hz1
      rw [Nat.add_sub_cancel_left] at ht
      refine ⟨⟨t,ht⟩,(qv (m+s) N).injective ?_⟩
      exact ((qv (m+s) N).apply_symm_apply _).trans (Prod.ext hzt.symm (by obtain ⟨k₁,hk₁⟩:=mk_surjective (qv (m+s) N q₁).2; have h2:=congrArg Prod.snd hpr; rw [← hk₁] at h2 ⊢; exact h2.symm))
     ·
      rintro ⟨t,rfl⟩
      apply (qv m N).injective
      rw [hI (le_add_right m s) (le_refl N.1),show ({toFun:=fun t:Fin (p^s)=>(qv (m+s) N).symm (((z₀.val+t.1*p^m:ℕ):ZM (p^(m+s))),qk),inj':=emb.2}:Fin (p^s)↪_) t=(qv (m+s) N).symm _ from rfl,apply_symm_apply]
      refine Prod.ext ?_ (by obtain ⟨k₀,hk₀⟩:=mk_surjective qk; change QuotientGroup.map N.1 N.1 (MonoidHom.id K) (le_refl N.1) qk=qk; rw [← hk₀]; rfl)
      exact ((hA (le_add_right m s) z₀.val z₀.val_lt _).mpr
       ⟨t.1,by rw [Nat.add_sub_cancel_left]; exact t.2,rfl⟩).trans
       (ZMod.natCast_zmod_val z₀)
    rw [hS,Finset.card_map,Finset.card_fin]
   rw [hcard,Nat.cast_pow]
  exact lS p hK n a ω P (fun _ _ => rfl) rawSol hC hE
 ·
  rintro ⟨b,rfl⟩
  change (iwasawaMap p πn hπn_cont (b * ω)).1=0
  suffices hω0 : iwasawaMap p πn hπn_cont ω = 0 by rw [map_mul,hω0,mul_zero]; rfl
  dsimp only [ω]; rw [map_sub,map_one,ju]
  have h1 : πn ((ji.{u} p)^(p^n),(1:K))=1:=Prod.ext ((eq_one_iff _).mpr hF) rfl
  rw [h1,kd,sub_self]
def ku {K:Type u} [Gp K] [TS K] (U:SG K) :
  IA p (ULift.{u} (ZG p)×U) →+* IA p (ULift.{u} (ZG p)×K) :=
 iwasawaMap p ((MonoidHom.id (ULift.{u} (ZG p))).prodMap U.subtype)
  (continuous_id.prodMap continuous_subtype_val)
lemma lC {K:Type u} [Gp K] [TS K] [TG K]
  (hK : PG p K) (U:SG K) [U.Normal] (hUo : IsOpen (U:Set K))
  {M:Type v} [AG M] [Md (IA p (ULift.{u} (ZG p)×K)) M]
  (hM : MF (IA p (ULift.{u} (ZG p)×K)) M) :
  letI : Md (IA p (ULift.{u} (ZG p)×U)) M:=compHom M (ku p U)
  MF (IA p (ULift.{u} (ZG p)×U)) M:=by
 let H:=ULift.{u} (ZG p)
 let HU : SG (H×K):=(⊤ : SG H).prod U
 have _ : HU.Normal:=Subgroup.prod_normal ⊤ U
 have hHUo : IsOpen (HU : Set (H×K)):=isOpen_univ.prod hUo
 have hHK : PG p (H×K):=jV (gn p) hK
 have hfin_HU:=kO p hHK HU hHUo hM
 let ψ : HU →* H×U :=
  {
   toFun:=fun x=>(x.1.1,⟨x.1.2,x.2.2⟩)
   map_one':=rfl
   map_mul':=fun _ _ => rfl }
 have hψc : Ct ψ:=(continuous_fst.comp continuous_subtype_val).prodMk
   ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
 let φ : H×U →* HU :=
  {
   toFun:=fun x=>⟨(x.1,x.2.1),⟨Subgroup.mem_top _,x.2.2⟩⟩
   map_one':=rfl
   map_mul':=fun _ _ => rfl }
 have hφc : Ct φ:=(continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
 have hA : Surjective (iwasawaMap p φ hφc):=fun y =>
  ⟨iwasawaMap p ψ hψc y,by
   rw [jn]; exact lI p y⟩
 let _ : Md (IA p HU) M:=compHom M (fs p HU)
 let _ : Md (IA p (H×U)) M:=compHom M (ku p U)
 obtain ⟨G,hG⟩:=hfin_HU.fg_top
 refine finite_def.mpr ⟨G,eq_top_iff.mpr fun m _ => ?_⟩
 have hm : m∈Submodule.span (IA p HU) (G:Set M):=hG ▸ mem_top
 refine span_induction (fun x hx=>subset_span hx) (Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>add_mem ha hb) (fun r x _ hx => ?_) hm
 obtain ⟨s,rfl⟩:=hA r
 have heq : fs p HU (iwasawaMap p φ hφc s)=ku p U s:=jn p HU.subtype continuous_subtype_val φ hφc s
 change (fs p HU (iwasawaMap p φ hφc s))•x ∈ _
 rw [heq]; exact Submodule.smul_mem _ s hx
def gZ (U:Type u) [Gp U] [TS U]
  (M:Type v) [AG M] [Md (IA p (ULift.{u} (ZG p)×U)) M]
  (f:Pl ℤ_[p]) : SM (IA p (ULift.{u} (ZG p)×U)) M where
 carrier:={y | ∃ m : M,fm p U f•m=y}
 add_mem':=by rintro _ _ ⟨m₁,rfl⟩ ⟨m₂,rfl⟩; exact ⟨m₁ + m₂,smul_add _ m₁ m₂⟩
 zero_mem':=⟨0,smul_zero _⟩
 smul_mem':=by
  rintro a _ ⟨m,rfl⟩
  exact ⟨a•m,by rw [← mul_smul,gS,mul_smul]⟩
abbrev fg (U:Type u) [Gp U] [TS U]
  (M:Type v) [AG M] [Md (IA p (ULift.{u} (ZG p)×U)) M]
  (f:Pl ℤ_[p]) : Type v :=
 M⧸gZ p U M f
def fM (U:Type u) [Gp U] [TS U]
  (M:Type v) [AG M] [Md (IA p (ULift.{u} (ZG p)×U)) M]
  (f:Pl ℤ_[p]) : SM (IA p (ULift.{u} (ZG p)×U)) M where
 carrier:={m | fm p U f•m=0}
 add_mem':=fun ha hb=>by change fm p U f • _ = 0; rw [smul_add,ha,hb,add_zero]
 zero_mem':=smul_zero _
 smul_mem':=fun a m hm=>by
  change fm p U f•(a•m)=0; rw [← mul_smul,gS,mul_smul,hm,smul_zero]
noncomputable abbrev restrictU (U:Type u) [Gp U] [TS U]
  (X:Type v) [AG X] [Md (IA p (ULift.{u} (ZG p)×U)) X] :
  Md (IA p U) X :=
 compHom X (ft p U)
lemma gG {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  {f:Pl ℤ_[p]} {δ:ℕ} (hf : gm p f δ)
  {M:Type v} [AG M] [Md (IA p (ULift.{u} (ZG p)×U)) M]
  (hM : MF (IA p (ULift.{u} (ZG p)×U)) M) :
  letI : Md (IA p U) (fg p U M f):=restrictU p U (fg p U M f)
  MF (IA p U) (fg p U M f):=by
 have hQ : MF (IA p (ULift.{u} (ZG p)×U)) (fg p U M f):=of_surjective (Submodule.mkQ (gZ p U M f))
   (mkQ_surjective (gZ p U M f))
 refine jm B hf hQ 1 fun q => ?_
 obtain ⟨m,rfl⟩:=mkQ_surjective (gZ p U M f) q
 rw [pow_one,← map_smul,Submodule.mkQ_apply,mk_eq_zero]
 exact ⟨m,rfl⟩
lemma jT {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  {f:Pl ℤ_[p]} {δ:ℕ} (hf : gm p f δ)
  {M:Type v} [AG M] [Md (IA p (ULift.{u} (ZG p)×U)) M]
  (hM : MF (IA p (ULift.{u} (ZG p)×U)) M) :
  letI : Md (IA p U) (fM p U M f):=restrictU p U (fM p U M f)
  MF (IA p U) (fM p U M f):=by
 have _ : IsNoetherianRing (IA p (ULift.{u} (ZG p)×U)):=fT p B.vb.hU
 have _ : IN (IA p (ULift.{u} (ZG p)×U)) M:=inferInstance
 have hA : MF (IA p (ULift.{u} (ZG p)×U)) (fM p U M f):=iff_fg.mpr (noetherian _)
 exact jm B hf hA 1 fun x=>by rw [pow_one]; exact sE x.2
lemma kW {K:Type u} [Gp K] [TS K]
  [TG K] (hK : PG p K) (U:SG K) [U.Normal]
  (n:ℕ) (M:Type v) [AG M]
  [Md (IA p (ULift.{u} (ZG p)×K)) M] :
  letI : Md (IA p K) (coinvariants p K n M):=coinvariantsModule p K n M
  letI : Md (IA p U) (coinvariants p K n M):=compHom (coinvariants p K n M) (fs p U)
  letI : Md (IA p (ULift.{u} (ZG p)×U)) M:=compHom M (ku p U)
  letI : Md (IA p U) (fg p U M (fb p n)):=restrictU p U (fg p U M (fb p n))
  Nonempty (coinvariants p K n M ≃ₗ[IA p U] fg p U M (fb p n)):=by
 let H:=ULift.{u} (ZG p)
 let _ : Md (IA p K) (coinvariants p K n M):=coinvariantsModule p K n M
 let _ : Md (IA p U) (coinvariants p K n M):=compHom (coinvariants p K n M) (fs p U)
 let _ : Md (IA p (H×U)) M:=compHom M (ku p U)
 let _ : Md (IA p U) (fg p U M (fb p n)):=restrictU p U (fg p U M (fb p n))
 let ωK : IA p (H×K):=f6 p ((ji.{u} p)^(p^n),(1:K)) - 1
 have hω_comm : ∀ x : IA p (H×K),ωK*x=x * ωK:=fun x=>by
  have hc:=kp p ((ji.{u} p)^(p^n),(1:K))
   (fun ⟨h,k⟩ => Prod.ext (ULift.ext _ _ (mul_comm _ h.down)) (by change (1:K)*k=k*1; rw [one_mul,mul_one])) x
  simp only [ωK,sub_mul,mul_sub,one_mul,mul_one,hc]
 have hω_eq : ku p U (fm p U (fb p n)) = ωK:=by
  rw [q7,map_sub,map_one]
  have him : ku p U (f6 p ((ji.{u} p)^(p^n),(1:U)))=f6 p ((ji.{u} p)^(p^n),(1:K)):=ju p _ _ _
  rw [him]
 let S₁:=Submodule.span (IA p (H×K))
  {y:M | ∃ a∈layerAugIdeal p K n,∃ m : M,y=a•m}
 let S₂:=gZ p U M (fb p n)
 have hC : (S₁ : Set M)=(S₂ : Set M):=by
  ext y; constructor
  ·
   intro hy
   refine span_induction ?_ ⟨0,smul_zero _⟩
    (fun _ _ _ _ ⟨m₁,hm₁⟩ ⟨m₂,hm₂⟩ => ⟨m₁ + m₂,by rw [smul_add,hm₁,hm₂]⟩)
    (fun r _ _ ⟨m,hm⟩ => ⟨r•m,?_⟩) hy
   ·
    rintro _ ⟨a,ha,m,rfl⟩
    obtain ⟨b,rfl⟩:=(jS p hK n a).mp ha
    refine ⟨b•m,?_⟩
    change ku p U (fm p U (fb p n))•(b•m)=(b * ωK)•m
    rw [hω_eq,← mul_smul,hω_comm]
   ·
    have hm' : ku p U (fm p U (fb p n))•m = _:=hm
    show ku p U (fm p U (fb p n))•(r•m) = _
    rw [← hm',hω_eq,← mul_smul,hω_comm,mul_smul]
  ·
   rintro ⟨m,rfl⟩
   have hA : ωK∈layerAugIdeal p K n:=(jS p hK n ωK).mpr ⟨1,(one_mul ωK).symm⟩
   exact subset_span ⟨ωK,hA,m,hω_eq.symm ▸ rfl⟩
 have hB : ∀ (a:IA p U) (m:M),(iwasawaMap p (MonoidHom.inr H K) (continuous_const.prodMk continuous_id)
    (fs p U a))•m=(ku p U (ft p U a))•m:=fun a m=>by
  congr 1
  have h1:=jn p ((MonoidHom.id H).prodMap U.subtype)
   (continuous_id.prodMap continuous_subtype_val)
   (MonoidHom.inr H U) (continuous_const.prodMk continuous_id) a
  have h3:=jn p (MonoidHom.inr H K) (continuous_const.prodMk continuous_id)
   U.subtype continuous_subtype_val a
  have h2 : ∀ (f₁ f₂ : U →* H×K) (hf₁ : Ct f₁) (hf₂ : Ct f₂),f₁ = f₂ → iwasawaMap p f₁ hf₁ a=iwasawaMap p f₂ hf₂ a:=by
   rintro f₁ _ hf₁ _ rfl; rfl
  exact h3.trans ((h2 _ _ _ _ (by ext x <;> rfl)).trans h1.symm)
 exact ⟨{
  toFun:=Quotient.lift (fun m : M=>Submodule.Quotient.mk (p:=S₂) m) fun a b hab =>
   (Submodule.Quotient.eq _).mpr (by
    have h0 : -a+b∈S₁:=QuotientAddGroup.leftRel_apply.mp hab
    have h1 : a - b∈(S₁ : Set M):=by
     have hn : -(-a+b)∈S₁:=S₁.neg_mem h0
     have heq : -(-a+b)=a - b:=by abel
     rwa [heq] at hn
    exact (Set.ext_iff.mp hC _).mp h1)
  invFun:=Quotient.lift (fun m : M=>Submodule.Quotient.mk (p:=S₁) m) fun a b hab =>
   (Submodule.Quotient.eq _).mpr (by
    have h0 : -a+b∈S₂:=QuotientAddGroup.leftRel_apply.mp hab
    have h1 : a - b∈(S₂ : Set M):=by
     have hn : -(-a+b)∈S₂:=S₂.neg_mem h0
     have heq : -(-a+b)=a - b:=by abel
     rwa [heq] at hn
    exact (Set.ext_iff.mp hC _).mpr h1)
  left_inv:=fun q=>inductionOn' q fun _ => rfl
  right_inv:=fun q=>inductionOn' q fun _ => rfl
  map_add':=fun q₁ q₂ => inductionOn₂' q₁ q₂ fun _ _ => rfl
  map_smul':=fun a q=>inductionOn' q fun m =>
   congrArg (Submodule.Quotient.mk (p:=S₂)) (hB a m) }⟩
lemma kq {U:Type u} [Gp U] [TS U] (_hU : PG p U) :
  fa p U (p:ℤ_[p])≠0:=fun h=>by
 have hc:=congrArg (fun x : IA p U=>(x.1 ⟨⊤,normal_top,isOpen_univ⟩).coeff 1) h
 have hc' : (p:ℤ_[p])=0:=by
  change (Finsupp.single (1:U⧸(⊤ : SG U)) (p:ℤ_[p])) 1=0 at hc
  rwa [single_eq_same] at hc
 exact (Nat.cast_ne_zero (R:=ℤ_[p]).mpr hp.out.ne_zero) hc'
def j3 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (_B : f0 p U)
  [ID (IA p U)] [OreSet (NZ (IA p U))]
  (X:Type v) [AG X] [Md (IA p U) X]:ℕ :=
 letI : DR (OL (NZ (IA p U)) (IA p U)):=divisionRingOreDomain (IA p U)
 finrank (OL (NZ (IA p U)) (IA p U))
  (OL (NZ (IA p U)) X)
def zIm {R:Type u} [Ring R] (M:Type v) [AG M] [Md R M] (w:R) (hw:∀ a:R,Commute w a) : SM R M where
 carrier:={y | ∃ m:M,w•m=y}
 add_mem':=fun ⟨m₁,h₁⟩ ⟨m₂,h₂⟩=>⟨m₁+m₂,by rw [smul_add,h₁,h₂]⟩
 zero_mem':=⟨0,smul_zero w⟩
 smul_mem':=fun a _ ⟨m,hm⟩=>⟨a•m,by rw [← mul_smul,(hw a).eq,mul_smul,hm]⟩
lemma zLl {RU RHU:Type u} [Ring RU] [ID RU] [OreSet (NZ RU)] [Ring RHU]
  (ι:RU →+* RHU) (sp:NZ RU) (u v w:RHU) (hu:∀ x,Commute u x) (hv:∀ x,Commute v x) (hw:∀ x,Commute w x)
  (hwuv:w=u*v) (ha hb:RHU) (hbez:ha*u+hb*v=ι sp.1) (M:Type v) [AG M] [Md RHU M]
  (hfu:letI:=compHom (M⧸zIm M u hu) ι; MF RU (M⧸zIm M u hu))
  (hfv:letI:=compHom (M⧸zIm M v hv) ι; MF RU (M⧸zIm M v hv))
  (hfw:letI:=compHom (M⧸zIm M w hw) ι; MF RU (M⧸zIm M w hw)) :
  letI:=divisionRingOreDomain RU
  letI:=compHom (M⧸zIm M u hu) ι; letI:=compHom (M⧸zIm M v hv) ι; letI:=compHom (M⧸zIm M w hw) ι
  finrank (OL (NZ RU) RU) (OL (NZ RU) (M⧸zIm M w hw)) =
   finrank (OL (NZ RU) RU) (OL (NZ RU) (M⧸zIm M u hu))+finrank (OL (NZ RU) RU) (OL (NZ RU) (M⧸zIm M v hv)):=by
 let _:=divisionRingOreDomain RU
 let _:=compHom (M⧸zIm M u hu) ι; let _:=compHom (M⧸zIm M v hv) ι; let _:=compHom (M⧸zIm M w hw) ι
 let α:(M⧸zIm M v hv) →ₗ[RU] (M⧸zIm M w hw):={
  toFun:=Quotient.lift (fun m:M=>Submodule.Quotient.mk (p:=zIm M w hw) (u•m)) fun a b hab=>by
   obtain ⟨m,hm⟩:=(quotientRel_def _).mp hab; exact (Submodule.Quotient.eq _).mpr ⟨m,by rw [← smul_sub,← hm,hwuv,mul_smul]⟩
  map_add':=fun q₁ q₂=>inductionOn₂' q₁ q₂ fun m₁ m₂=>congrArg Submodule.Quotient.mk (smul_add u m₁ m₂)
  map_smul':=fun r q=>inductionOn' q fun m=>congrArg Submodule.Quotient.mk (by change u•(ι r•m)=ι r•(u•m); rw [← mul_smul,(hu (ι r)).eq,mul_smul]) }
 let β:(M⧸zIm M w hw) →ₗ[RU] (M⧸zIm M u hu):={
  toFun:=Quotient.lift (fun m:M=>Submodule.Quotient.mk (p:=zIm M u hu) m) fun a b hab=>by
   obtain ⟨m,hm⟩:=(quotientRel_def _).mp hab; exact (Submodule.Quotient.eq _).mpr ⟨v•m,by rw [← mul_smul,← hwuv,hm]⟩
  map_add':=fun q₁ q₂=>inductionOn₂' q₁ q₂ fun _ _=>rfl
  map_smul':=fun _ q=>inductionOn' q fun _=>rfl }
 refine (gR α β ?_ ?_ ?_ ?_).trans (add_comm _ _)
 · exact fun q hq=>inductionOn' q (fun m hq=>by
    obtain ⟨m',hm'⟩:∃ m',w•m'=u•m:=(mk_eq_zero _).mp hq
    have hA:u•(m - v•m')=0:=by rw [smul_sub,← mul_smul,← hwuv,hm',sub_self]
    have hB: (ha*u+hb*v)•(m - v•m')=ι sp.1•(m - v•m'):=congrArg (· • (m - v•m')) hbez
    rw [add_smul,mul_smul,mul_smul,hA,smul_zero,zero_add] at hB
    refine ⟨sp,(mk_eq_zero (zIm M v hv)).mpr ⟨hb•(m - v•m')+ι sp.1•m',?_⟩⟩
    have h1:v•(hb•(m - v•m'))=ι sp.1•m - ι sp.1•(v•m'):=by rw [← mul_smul,(hv hb).eq,mul_smul,hB,smul_sub]
    have h2:v•(ι sp.1•m')=ι sp.1•(v•m'):=by rw [← mul_smul,(hv (ι sp.1)).eq,mul_smul]
    rw [smul_add,h1,h2,sub_add_cancel]; rfl) hq
 · exact fun q=>inductionOn' q fun m=>(mk_eq_zero (zIm M u hu)).mpr ⟨m,rfl⟩
 · exact fun q hq=>inductionOn' q (fun m hq=>by
    obtain ⟨m',hm'⟩:=(mk_eq_zero (zIm M u hu)).mp hq
    exact ⟨1,Submodule.Quotient.mk m',by rw [coe_one,one_smul]; exact congrArg Submodule.Quotient.mk hm'.symm⟩) hq
 · exact fun q=>inductionOn' q fun m=>⟨1,Submodule.Quotient.mk m,by rw [coe_one,one_smul]; rfl⟩
lemma ll {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  [ID (IA p U)] [OreSet (NZ (IA p U))]
  (M:Type v) [AG M] [Md (IA p (ULift.{u} (ZG p)×U)) M]
  (hM : MF (IA p (ULift.{u} (ZG p)×U)) M) (n:ℕ) :
  (letI:=restrictU p U (fg p U M (fb p n))
   j3 B (fg p U M (fb p n))) = ∑ k∈range (n+1),(letI:=restrictU p U (fg p U M (fo p k))
      j3 B (fg p U M (fo p k))):=by
 let RU:=IA p U
 let sp : NZ RU:=⟨fa p U (p:ℤ_[p]),mem_nonZeroDivisors_of_ne_zero (kq p B.hU.1)⟩
 induction n with
 | zero =>
  rw [Finset.sum_range_one,qf]
 | succ k ih =>
   rw [sum_range_succ,← ih]
   obtain ⟨a,b,hab⟩:=lg p (Nat.lt_succ_self k)
   exact zLl (ft p U) sp (fm p U (fb p k)) (fm p U (fo p (k+1))) (fm p U (fb p (k+1)))
    (gS p _) (gS p _) (gS p _) (by rw [jz,map_mul]) (fm p U a) (fm p U b)
    (by rw [← map_mul,← map_mul,← map_add,hab]; exact (q8 (U:=U) p (p:ℤ_[p])).trans (jW (U:=U) p (p:ℤ_[p])).symm) M
    (gG B (jI p k) hM) (gG B (g4 p (k+1)) hM) (gG B (jI p (k+1)) hM)
def jJ {R:Type u} [Ring R] [ID R]
  [OreSet (NZ R)]
  {X Y : Type v} [AG X] [Md R X] [AG Y] [Md R Y]
  (e:X ≃ₗ[R] Y) :
  OL (NZ R) X ≃ₗ[OL (NZ R) R]
   OL (NZ R) Y :=
 {
  toLinearMap:=fX e.toLinearMap
  invFun:=fX e.symm.toLinearMap
  left_inv:=fun z=>ind (fun m s=>by simp [fX]) z
  right_inv:=fun z=>ind (fun m s=>by simp [fX]) z }
lemma lT {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  [ID (IA p U)] [OreSet (NZ (IA p U))]
  {f:Pl ℤ_[p]} {δ:ℕ} (hf : gm p f δ) (r₀:ℕ) :
  letI:=restrictU p U (fg p U (Fin r₀ → IA p (ULift.{u} (ZG p)×U)) f)
  j3 B (fg p U (Fin r₀ → IA p (ULift.{u} (ZG p)×U)) f) = δ * r₀:=by
 let RU:=IA p U
 let RHU:=IA p (ULift.{u} (ZG p)×U)
 let F:=Fin r₀ → RHU
 let _ : Md RU (fg p U F f):=restrictU p U (fg p U F f)
 let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
 let e:Fin (δ * r₀) ≃ Fin δ × Fin r₀:=finProdFinEquiv.symm
 let ψ : (Fin (δ * r₀)→RU) →ₗ[RU] fg p U F f :=
  {
   toFun:=fun c=>Submodule.Quotient.mk (p:=gZ p U F f) fun i:Fin r₀ =>
    ∑ j:Fin δ,ft p U (c (e.symm (j,i)))*fy p U^j.1
   map_add':=fun c₁ c₂ => congrArg (Submodule.Quotient.mk (p:=gZ p U F f)) (funext fun i=>by
    change ∑ j:Fin δ,ft p U (c₁ (e.symm (j,i))+c₂ (e.symm (j,i)))*fy p U^j.1=(∑ j:Fin δ,ft p U (c₁ (e.symm (j,i)))*fy p U^j.1)+(∑ j:Fin δ,ft p U (c₂ (e.symm (j,i)))*fy p U^j.1)
    simp only [map_add,add_mul,sum_add_distrib])
   map_smul':=fun a c=>congrArg (Submodule.Quotient.mk (p:=gZ p U F f)) (funext fun i=>by
    change ∑ j:Fin δ,ft p U (a*c (e.symm (j,i)))*fy p U^j.1=ft p U a * ∑ j:Fin δ,ft p U (c (e.symm (j,i)))*fy p U^j.1
    simp only [map_mul,mul_sum,mul_assoc]) }
 have hbij : Bijective ψ:=by
  refine ⟨fun c₁ c₂ h => ?_,fun q => ?_⟩
  ·
   obtain ⟨qv,hqv⟩:=(Submodule.Quotient.eq _).mp h
   funext k; let j:=(e k).1; let i:=(e k).2
   have hi:=congrFun hqv i
   change fm p U f*qv i=(∑ l:Fin δ,ft p U (c₁ (e.symm (l,i)))*fy p U^l.1) -
    (∑ l:Fin δ,ft p U (c₂ (e.symm (l,i)))*fy p U^l.1) at hi
   rw [gS] at hi
   have h1 : 0*fm p U f + ∑ l:Fin δ,ft p U (c₁ (e.symm (l,i)) - c₂ (e.symm (l,i)))*fy p U^l.1=qv i*fm p U f + ∑ l:Fin δ,ft p U (0:RU)*fy p U^l.1:=by
    simp only [zero_mul,zero_add,map_zero,Finset.sum_const_zero,add_zero,map_sub,sub_mul,sum_sub_distrib]; exact hi.symm
   obtain ⟨_,_,_,hun⟩:=gH B hf (qv i*fm p U f)
   have hu1:=hun 0 (fun l=>c₁ (e.symm (l,i)) - c₂ (e.symm (l,i))) (by simpa using h1.symm)
   have hu2:=hun (qv i) 0 (by simp)
   have hr : c₁ (e.symm (j,i)) - c₂ (e.symm (j,i))=0:=congrFun (hu1.2.trans hu2.2.symm) j
   have hk : e.symm (j,i)=k:=e.symm_apply_apply k
   rw [hk] at hr; exact sub_eq_zero.mp hr
  ·
   obtain ⟨v,rfl⟩:=sS _ q
   have hdv : ∀ i:Fin r₀,∃ (qi : RHU) (ri:Fin δ → RU),v i=qi*fm p U f + ∑ j:Fin δ,ft p U (ri j)*fy p U^j.1 :=
    fun i=>let ⟨qi,ri,h,_⟩:=gH B hf (v i); ⟨qi,ri,h⟩
   choose qv rv hrv using hdv
   refine ⟨fun k=>rv (e k).2 (e k).1,(Submodule.Quotient.eq _).mpr ⟨-qv,?_⟩⟩
   funext i
   have hsm : (fm p U f•(-qv)) i=fm p U f*(-qv i):=rfl
   rw [hsm,Pi.sub_apply,mul_neg,gS,hrv i]; simp only [apply_symm_apply]; abel
 let eqv : (Fin (δ * r₀)→RU) ≃ₗ[RU] fg p U F f:=ofBijective ψ hbij
 let locEqv : OL (NZ RU) (Fin (δ * r₀)→RU) ≃ₗ[
   OL (NZ RU) RU]
   OL (NZ RU) (fg p U F f) :=
  jJ eqv
 change finrank _ _ = δ * r₀
 rw [← locEqv.finrank_eq]; exact q2 (δ * r₀)
lemma zW {p:ℕ} [hp:Fact p.Prime] {f:Pl ℤ_[p]} {δ:ℕ} (hf:gm p f δ) : ∀ m:ℕ,gm p (f^m) (δ * m)
 | 0 => ⟨by simp,by simp,fun _ hj=>by omega⟩
 | t+1 => by
  have iht:=zW hf t
  have hC : ∀ {g:Pl ℤ_[p]} {d:ℕ},gm p g d→Polynomial.map toZMod g=Polynomial.X^d:=fun {g d} hg=>Polynomial.ext fun m=>by
   rw [coeff_map,coeff_X_pow]; rcases lt_trichotomy m d with h | rfl | h
   · rw [if_neg h.ne,(fr p _).mpr (hg.2.2 m h)]
   · rw [if_pos rfl,← hg.2.1,Polynomial.coeff_natDegree,hg.1.leadingCoeff,map_one]
   · rw [if_neg h.ne',Polynomial.coeff_eq_zero_of_natDegree_lt (hg.2.1 ▸ h),map_zero]
  exact ⟨iht.1.mul hf.1,by rw [pow_succ,natDegree_mul iht.1.ne_zero hf.1.ne_zero,iht.2.1,hf.2.1]; ring,
   fun j hj=>by rw [← fr,← coeff_map,pow_succ,Polynomial.map_mul,hC iht,hC hf,← pow_add,coeff_X_pow,if_neg (by rw [Nat.mul_succ] at hj; omega)]⟩
lemma zA {R:Type u} [Ring R] [IsNoetherianRing R] {Q:Type v} [AG Q] [Md R Q] (_hQ:MF R Q) (w:R) (hw:∀ a:R,Commute w a) :
  ∃ (J:ℕ) (A:SM R Q),MF R A ∧ (∀ q:Q,q∈A ↔ (w^J)•q=0) ∧ (∀ q:Q,w•q=0→q∈A) ∧ (∀ qb:Q⧸A,w•qb=0→qb=0):=by
 have _ : IN R Q:=isNoetherian_of_isNoetherianRing_of_finite R Q
 let P:ℕ→SM R Q:=fun k=>{ carrier:={q | (w^k)•q=0}, add_mem':=fun ha hb=>by change _=0; rw [smul_add,ha,hb,add_zero], zero_mem':=smul_zero _, smul_mem':=fun a q hq=>by change _=0; rw [← mul_smul,(hw a).pow_left k,mul_smul,hq,smul_zero] }
 obtain ⟨J,hJ⟩:=monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨P,fun a b hab q hq=>by change (w^b)•q=0; rw [show b=(b - a)+a by omega,pow_add,mul_smul]; change _ • ((w^a)•q)=0; rw [hq,smul_zero]⟩
 have hJe : P J=P (J+1):=hJ (J+1) (le_succ J)
 refine ⟨J,P J,iff_fg.mpr (noetherian (P J)),fun _ => Iff.rfl,fun q hq => ?_,fun qb hqb => ?_⟩
 · have hE : ∀ t,(w^(t+1))•q=0:=fun t=>by rw [pow_succ,mul_smul,hq,smul_zero]
   rcases J with _ | t
   · exact (SetLike.ext_iff.mp hJe q).mpr (hE 0)
   · exact hE t
 · obtain ⟨q,rfl⟩:=sS _ qb; have h1 : q∈P (J+1):=by change (w^(J+1))•q=0; rw [pow_succ,mul_smul]; exact (mk_eq_zero _).mp hqb
   rw [← hJe] at h1; exact (mk_eq_zero _).mpr h1
lemma zF {R:Type u} [Ring R] [ID R] [OreSet (NZ R)] {A:Type v} [AG A] [Md R A] [MF R A] (φ:A →ₗ[R] A)
  [MF R (ker φ)] [MF R (A⧸LinearMap.range φ)] :
  (let _:=divisionRingOreDomain R; finrank (OL (NZ R) R) (OL (NZ R) (ker φ)))=(let _:=divisionRingOreDomain R; finrank (OL (NZ R) R) (OL (NZ R) (A⧸LinearMap.range φ))):=by
 let _:=divisionRingOreDomain R
 have _ : MF R (LinearMap.range φ):=of_surjective φ.rangeRestrict φ.surjective_rangeRestrict
 have h1:=gR (ker φ).subtype φ.rangeRestrict (fun x hx=>⟨1,by rw [coe_one,one_smul]; exact Subtype.ext hx⟩) (fun x=>Subtype.ext x.2) (fun y hy=>⟨1,⟨y,congrArg Subtype.val hy⟩,by rw [coe_one,one_smul]; rfl⟩) (fun ⟨_,x,hx⟩=>⟨1,x,by rw [coe_one,one_smul]; exact Subtype.ext hx.symm⟩)
 have h2:=gR (LinearMap.range φ).subtype (LinearMap.range φ).mkQ (fun x hx=>⟨1,by rw [coe_one,one_smul]; exact Subtype.ext hx⟩) (fun x=>(mk_eq_zero _).mpr x.2) (fun y hy=>⟨1,⟨y,(mk_eq_zero _).mp hy⟩,by rw [coe_one,one_smul]; rfl⟩) (fun z=>Quotient.inductionOn' z fun y=>⟨1,y,by rw [coe_one,one_smul]; rfl⟩)
 dsimp only; omega
lemma zQ {R:Type u} [Ring R] [ID R] [OreSet (NZ R)] {M₁ M₂:Type v} [AG M₁] [AG M₂] [Md R M₁] [Md R M₂] [MF R M₁] [MF R M₂] (e:M₁ ≃ₗ[R] M₂) :
  (let _:=divisionRingOreDomain R; finrank (OL (NZ R) R) (OL (NZ R) M₁))=(let _:=divisionRingOreDomain R; finrank (OL (NZ R) R) (OL (NZ R) M₂)):=
 (let _ : MF R PUnit.{v+1}:=of_surjective (0:R →ₗ[R] PUnit.{v+1}) fun _ => ⟨0,rfl⟩
  gR e.symm.toLinearMap (0:M₁ →ₗ[R] PUnit.{v+1}) (fun x hx=>⟨1,by rw [coe_one,one_smul]; exact e.symm.injective (hx.trans (map_zero e.symm).symm)⟩) (fun _ => rfl)
  (fun y _ => ⟨1,e y,by rw [coe_one,one_smul]; exact (e.symm_apply_apply y).symm⟩) (fun _ => ⟨1,0,rfl⟩)).trans (by
  let _:=divisionRingOreDomain R
  have : Subsingleton (OL (NZ R) PUnit.{v+1}):=subsingleton_of_forall_eq 0 (ind fun z _ => by cases z; exact zero_oreDiv _)
  exact (congrArg _ finrank_zero_of_subsingleton).trans (Nat.add_zero _))
lemma zJ {RU RHU:Type u} [Ring RU] [ID RU] [OreSet (NZ RU)] [Ring RHU] (ι:RU →+* RHU)
  {Q:Type v} [AG Q] [Md RHU Q] (A:SM RHU Q) (w:RHU) (hQb:∀ qb:Q⧸A,w•qb=0→qb=0)
  (SA:SM RHU A) (hSA:∀ a:A,a∈SA ↔ ∃ c:A,w•c=a) (SQ:SM RHU Q) (hSQ:∀ q:Q,q∈SQ ↔ ∃ c:Q,w•c=q)
  (SB:SM RHU (Q⧸A)) (hSB:∀ b:Q⧸A,b∈SB ↔ ∃ c:Q⧸A,w•c=b) :
  let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
  let _ : Md RU (A⧸SA):=compHom _ ι; let _ : Md RU (Q⧸SQ):=compHom _ ι; let _ : Md RU ((Q⧸A)⧸SB):=compHom _ ι
  ∀ [MF RU (A⧸SA)] [MF RU (Q⧸SQ)] [MF RU ((Q⧸A)⧸SB)],
  finrank (OL (NZ RU) RU) (OL (NZ RU) (Q⧸SQ))=finrank (OL (NZ RU) RU) (OL (NZ RU) (A⧸SA))+finrank (OL (NZ RU) RU) (OL (NZ RU) ((Q⧸A)⧸SB)):=by
 intro _ _ _ _ _ _ _
 exact gR
  { toFun:=Quotient.lift (fun a:A=>Submodule.Quotient.mk (p:=SQ) a.1) fun a b h=>(Submodule.Quotient.eq SQ).mpr (by obtain ⟨c,hc⟩:=(hSA _).mp (QuotientAddGroup.leftRel_apply.mp h); exact (hSQ _).mpr ⟨-c.1,by rw [smul_neg,show w•c.1 = -a.1+b.1 from congrArg Subtype.val hc]; abel⟩), map_add':=fun x y=>Quotient.inductionOn₂' x y fun _ _ => rfl, map_smul':=fun _ x=>Quotient.inductionOn' x fun _ => rfl }
  { toFun:=Quotient.lift (fun q:Q=>Submodule.Quotient.mk (p:=SB) (Submodule.Quotient.mk (p:=A) q)) fun a b h=>(Submodule.Quotient.eq SB).mpr (by obtain ⟨c,hc⟩:=(hSQ _).mp (QuotientAddGroup.leftRel_apply.mp h); exact (hSB _).mpr ⟨Submodule.Quotient.mk (-c),by change Submodule.Quotient.mk (w•(-c))=_; rw [smul_neg,hc]; congr 1; abel⟩), map_add':=fun x y=>Quotient.inductionOn₂' x y fun _ _ => rfl, map_smul':=fun _ x=>Quotient.inductionOn' x fun _ => rfl }
  (fun x hx=>Quotient.inductionOn' x (fun a hx=>by obtain ⟨q,hq⟩:=(hSQ _).mp ((mk_eq_zero _).mp hx); have hqA:q∈A:=(mk_eq_zero _).mp (hQb _ (by change Submodule.Quotient.mk (p:=A) (w•q)=0; rw [hq]; exact (mk_eq_zero _).mpr a.2)); exact ⟨1,by rw [coe_one,one_smul]; exact (mk_eq_zero _).mpr ((hSA _).mpr ⟨⟨q,hqA⟩,sE hq⟩)⟩) hx)
  (fun x=>Quotient.inductionOn' x fun a=>by change Submodule.Quotient.mk (p:=SB) (Submodule.Quotient.mk (p:=A) a.1)=0; rw [(mk_eq_zero _).mpr a.2]; rfl)
  (fun y hy=>Quotient.inductionOn' y (fun q hy=>by obtain ⟨qb,hqb⟩:=(hSB _).mp ((mk_eq_zero _).mp hy); obtain ⟨q',rfl⟩:=Submodule.Quotient.mk_surjective A qb; refine ⟨1,Submodule.Quotient.mk ⟨q - w•q',(Submodule.Quotient.eq A).mp hqb.symm⟩,?_⟩; rw [coe_one,one_smul]; exact (Submodule.Quotient.eq SQ).mpr ((hSQ _).mpr ⟨q',(sub_sub_cancel q (w•q')).symm⟩)) hy)
  (fun z=>Quotient.inductionOn' z fun qb=>by obtain ⟨q,rfl⟩:=Submodule.Quotient.mk_surjective A qb; exact ⟨1,Submodule.Quotient.mk q,by rw [coe_one,one_smul]; rfl⟩)
def zAn {R:Type u} [Ring R] (M:Type v) [AG M] [Md R M] (w:R) (hw:∀ a:R,Commute w a) : SM R M where
 carrier:={m | w•m=0}
 add_mem':=fun ha hb=>show w•(_+_)=0 by rw [smul_add,ha,hb,add_zero]
 zero_mem':=smul_zero w
 smul_mem':=fun a m hm=>show w•(a•m)=0 by rw [← mul_smul,(hw a).eq,mul_smul,hm,smul_zero]
lemma zKo {RU RHU:Type u} [Ring RU] [ID RU] [OreSet (NZ RU)] [Ring RHU] [IsNoetherianRing RHU]
  (ι:RU →+* RHU) (w:RHU) (hw:∀ a:RHU,Commute w a)
  (hAnF:∀ {X:Type v} [AG X] [Md RHU X],MF RHU X → ∀ (m:ℕ) (hm:∀ a,Commute (w^m) a),let _:=compHom (zAn X (w^m) hm) ι; MF RU (zAn X (w^m) hm))
  (hAn1:∀ {X:Type v} [AG X] [Md RHU X],MF RHU X → let _:=compHom (zAn X w hw) ι; MF RU (zAn X w hw))
  (hCk1:∀ {X:Type v} [AG X] [Md RHU X],MF RHU X → let _:=compHom (X⧸zIm X w hw) ι; MF RU (X⧸zIm X w hw))
  {Q:Type v} [AG Q] [Md RHU Q] (hQ:MF RHU Q) :
  let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
  let _ : Md RU (zAn Q w hw):=compHom _ ι; let _ : Md RU (Q⧸zIm Q w hw):=compHom _ ι
  finrank (OL (NZ RU) RU) (OL (NZ RU) (zAn Q w hw))≤finrank (OL (NZ RU) RU) (OL (NZ RU) (Q⧸zIm Q w hw)):=by
 let _:=divisionRingOreDomain RU
 let _ : Md RU (zAn Q w hw):=compHom _ ι; let _ : Md RU (Q⧸zIm Q w hw):=compHom _ ι
 have _ : MF RU (zAn Q w hw):=hAn1 hQ; have _ : MF RU (Q⧸zIm Q w hw):=hCk1 hQ
 obtain ⟨J,A,hAf,hAm,hQA0,hQb⟩:=zA hQ w hw
 have hwJ : ∀ a,Commute (w^J) a:=fun a=>(hw a).pow_left J
 let _ : Md RU A:=compHom _ ι; let _ : Md RU (zAn Q (w^J) hwJ):=compHom _ ι
 have _ : MF RU (zAn Q (w^J) hwJ):=hAnF hQ J hwJ
 have _ : MF RU A:=equiv ({ toFun:=fun x:zAn Q (w^J) hwJ=>⟨x.1,(hAm x.1).mpr x.2⟩, invFun:=fun x=>⟨x.1,(hAm x.1).mp x.2⟩, left_inv:=fun _ => rfl, right_inv:=fun _ => rfl, map_add':=fun _ _ => rfl, map_smul':=fun _ _ => rfl } : zAn Q (w^J) hwJ ≃ₗ[RU] A)
 let _ : Md RU (zAn A w hw):=compHom _ ι; let _ : Md RU (A⧸zIm A w hw):=compHom _ ι
 have _ : MF RU (zAn A w hw):=hAn1 hAf; have _ : MF RU (A⧸zIm A w hw):=hCk1 hAf
 let fA : A →ₗ[RU] A:={ toFun:=fun x=>⟨w•x.1,A.smul_mem w x.2⟩, map_add':=fun _ _ => sE (smul_add _ _ _), map_smul':=fun r x=>sE (by change w•(ι r•x.1)=ι r•(w•x.1); rw [← mul_smul,← mul_smul,(hw (ι r)).eq]) }
 let ek : zAn A w hw ≃ₗ[RU] ker fA:={ toFun:=fun x=>⟨x.1,x.2⟩, invFun:=fun x=>⟨x.1,x.2⟩, left_inv:=fun _ => rfl, right_inv:=fun _ => rfl, map_add':=fun _ _ => rfl, map_smul':=fun _ _ => rfl }
 let ec : (A⧸zIm A w hw) ≃ₗ[RU] (A⧸LinearMap.range fA):={ toFun:=Quotient.lift Submodule.Quotient.mk fun a b h=>(Submodule.Quotient.eq _).mpr (let ⟨c,hc⟩:=QuotientAddGroup.leftRel_apply.mp h; ⟨-c,show w•(-c)=a - b by rw [smul_neg,show w•c = -a+b from hc]; abel⟩), invFun:=Quotient.lift Submodule.Quotient.mk fun a b h=>(Submodule.Quotient.eq _).mpr (let ⟨c,hc⟩:=QuotientAddGroup.leftRel_apply.mp h; ⟨-c,show w•(-c)=a - b by rw [smul_neg,show w•c = -a+b from hc]; abel⟩), left_inv:=fun x=>inductionOn' x fun _ => rfl, right_inv:=fun x=>inductionOn' x fun _ => rfl, map_add':=fun x y=>inductionOn₂' x y fun _ _ => rfl, map_smul':=fun _ x=>inductionOn' x fun _ => rfl }
 have _ : MF RU (ker fA):=equiv ek; have _ : MF RU (A⧸LinearMap.range fA):=equiv ec
 have h12:=((zQ ek).trans (zF fA)).trans (zQ ec).symm
 have h1 : finrank (OL (NZ RU) RU) (OL (NZ RU) (zAn Q w hw))=finrank (OL (NZ RU) RU) (OL (NZ RU) (zAn A w hw)):=zQ { toFun:=fun x=>⟨⟨x.1,hQA0 x.1 x.2⟩,sE x.2⟩, invFun:=fun x=>⟨x.1.1,congrArg Subtype.val x.2⟩, left_inv:=fun _ => rfl, right_inv:=fun _ => rfl, map_add':=fun _ _ => rfl, map_smul':=fun _ _ => rfl }
 have hQbf : MF RHU (Q⧸A):=of_surjective A.mkQ A.mkQ_surjective
 let _ : Md RU ((Q⧸A)⧸zIm (Q⧸A) w hw):=compHom _ ι; have _ : MF RU ((Q⧸A)⧸zIm (Q⧸A) w hw):=hCk1 hQbf
 have hAQ:=zJ ι A w hQb (zIm A w hw) (fun _ => Iff.rfl) (zIm Q w hw) (fun _ => Iff.rfl) (zIm (Q⧸A) w hw) (fun _ => Iff.rfl)
 exact h1.trans_le (h12.trans_le (hAQ ▸ Nat.le_add_right _ _))
lemma zK7 {RU RHU:Type u} [Ring RU] [ID RU] [IsNoetherianRing RU] [OreSet (NZ RU)] [Ring RHU]
  (ι:RU →+* RHU) (w:RHU) (hw:∀ a:RHU,Commute w a) (hw0:∀ a:RHU,w*a=0→a=0)
  {M:Type v} [AG M] [Md RHU M] {r₀:ℕ} (φ:(Fin r₀ → RHU) →ₗ[RHU] M) (hφ:Injective φ) {δ:ℕ}
  (hFfr:let _:=divisionRingOreDomain RU; let _:=compHom ((Fin r₀ → RHU)⧸zIm (Fin r₀ → RHU) w hw) ι; finrank (OL (NZ RU) RU) (OL (NZ RU) ((Fin r₀ → RHU)⧸zIm (Fin r₀ → RHU) w hw))=δ*r₀)
  (hFf:let _:=compHom ((Fin r₀ → RHU)⧸zIm (Fin r₀ → RHU) w hw) ι; MF RU ((Fin r₀ → RHU)⧸zIm (Fin r₀ → RHU) w hw))
  (hMf:let _:=compHom (M⧸zIm M w hw) ι; MF RU (M⧸zIm M w hw)) (hMa:let _:=compHom (zAn M w hw) ι; MF RU (zAn M w hw))
  (hQf:let _:=compHom ((M⧸LinearMap.range φ)⧸zIm (M⧸LinearMap.range φ) w hw) ι; MF RU ((M⧸LinearMap.range φ)⧸zIm (M⧸LinearMap.range φ) w hw))
  (hQa:let _:=compHom (zAn (M⧸LinearMap.range φ) w hw) ι; MF RU (zAn (M⧸LinearMap.range φ) w hw))
  (hkle:let _:=divisionRingOreDomain RU; let _:=compHom (zAn (M⧸LinearMap.range φ) w hw) ι; let _:=compHom ((M⧸LinearMap.range φ)⧸zIm (M⧸LinearMap.range φ) w hw) ι; finrank (OL (NZ RU) RU) (OL (NZ RU) (zAn (M⧸LinearMap.range φ) w hw))≤finrank (OL (NZ RU) RU) (OL (NZ RU) ((M⧸LinearMap.range φ)⧸zIm (M⧸LinearMap.range φ) w hw))) :
  let Q:=M⧸LinearMap.range φ; let _:=divisionRingOreDomain RU
  let _:=compHom (M⧸zIm M w hw) ι; let _:=compHom (zAn Q w hw) ι; let _:=compHom (Q⧸zIm Q w hw) ι
  δ*r₀ ≤ finrank (OL (NZ RU) RU) (OL (NZ RU) (M⧸zIm M w hw)) ∧
  (finrank (OL (NZ RU) RU) (OL (NZ RU) (zAn Q w hw))=0 → finrank (OL (NZ RU) RU) (OL (NZ RU) (Q⧸zIm Q w hw))=0 → finrank (OL (NZ RU) RU) (OL (NZ RU) (M⧸zIm M w hw))=δ*r₀):=by
 let F:=Fin r₀ → RHU; let Q:=M⧸LinearMap.range φ; let D:=OL (NZ RU) RU; let _ : DR D:=divisionRingOreDomain RU
 let _ : Md RU (F⧸zIm F w hw):=compHom _ ι; let _ : Md RU (M⧸zIm M w hw):=compHom _ ι; let _ : Md RU (Q⧸zIm Q w hw):=compHom _ ι
 let _ : Md RU (zAn M w hw):=compHom _ ι; let _ : Md RU (zAn Q w hw):=compHom _ ι
 have _:=hFf; have _:=hMf; have _:=hMa; have _:=hQf; have _:=hQa
 let φb : (F⧸zIm F w hw) →ₗ[RU] (M⧸zIm M w hw):={ toFun:=Quotient.lift (fun v=>Submodule.Quotient.mk (φ v)) fun a b h=>(Submodule.Quotient.eq _).mpr (let ⟨c,hc⟩:=QuotientAddGroup.leftRel_apply.mp h; ⟨φ (-c),by rw [← map_smul,smul_neg,hc,← map_sub]; congr 1; abel⟩), map_add':=fun x y=>inductionOn₂' x y fun a b=>congrArg Submodule.Quotient.mk (φ.map_add a b), map_smul':=fun r x=>inductionOn' x fun v=>by change Submodule.Quotient.mk (φ (ι r•v))=Submodule.Quotient.mk (ι r•φ v); rw [map_smul] }
 let πb : (M⧸zIm M w hw) →ₗ[RU] (Q⧸zIm Q w hw):={ toFun:=Quotient.lift (fun m=>Submodule.Quotient.mk ((LinearMap.range φ).mkQ m)) fun a b h=>(Submodule.Quotient.eq _).mpr (let ⟨c,hc⟩:=QuotientAddGroup.leftRel_apply.mp h; ⟨(LinearMap.range φ).mkQ (-c),by rw [← map_smul,smul_neg,hc,← map_sub]; congr 1; abel⟩), map_add':=fun x y=>inductionOn₂' x y fun a b=>congrArg Submodule.Quotient.mk (map_add _ a b), map_smul':=fun r x=>inductionOn' x fun m=>congrArg Submodule.Quotient.mk ((LinearMap.range φ).mkQ.map_smul (ι r) m) }
 let Kφ:=ker φb; let Iφ:=LinearMap.range φb
 have _ : IN RU (F⧸zIm F w hw):=isNoetherian_of_isNoetherianRing_of_finite _ _; have _ : IN RU (M⧸zIm M w hw):=isNoetherian_of_isNoetherianRing_of_finite _ _
 have _ : MF RU Kφ:=iff_fg.mpr (noetherian Kφ); have _ : MF RU Iφ:=iff_fg.mpr (noetherian Iφ)
 have hB : ∀ q:zAn Q w hw,∃ v:F,∃ m:M,(LinearMap.range φ).mkQ m=q.1∧w•m=φ v:=fun q=>by obtain ⟨m,hm⟩:=mkQ_surjective _ q.1; obtain ⟨v,hv⟩:=LinearMap.mem_range.mp ((mk_eq_zero _).mp (show (LinearMap.range φ).mkQ (w•m)=0 by rw [map_smul,hm]; exact q.2)); exact ⟨v,m,hm,hv.symm⟩
 have hA : ∀ (q:zAn Q w hw) {v₁ v₂:F} {m₁ m₂:M},(LinearMap.range φ).mkQ m₁=q.1→w•m₁=φ v₁→(LinearMap.range φ).mkQ m₂=q.1→w•m₂=φ v₂→(Submodule.Quotient.mk v₁:F⧸zIm F w hw)=Submodule.Quotient.mk v₂:=fun _ {_ _ _ _} hm₁ hv₁ hm₂ hv₂=>by obtain ⟨u,hu⟩:=(Submodule.Quotient.eq _).mp (hm₁.trans hm₂.symm); exact (Submodule.Quotient.eq _).mpr ⟨u,hφ (by rw [map_sub,map_smul,← hv₁,← hv₂,hu,smul_sub])⟩
 let cn : zAn Q w hw →ₗ[RU] Kφ:={ toFun:=fun q=>⟨Submodule.Quotient.mk (hB q).choose,by obtain ⟨m,_,hv⟩:=(hB q).choose_spec; change Submodule.Quotient.mk (p:=zIm M w hw) (φ _)=0; rw [← hv]; exact (mk_eq_zero _).mpr ⟨m,rfl⟩⟩, map_add':=fun q₁ q₂=>sE (by obtain ⟨m₁,hm₁,hv₁⟩:=(hB q₁).choose_spec; obtain ⟨m₂,hm₂,hv₂⟩:=(hB q₂).choose_spec; obtain ⟨m₃,hm₃,hv₃⟩:=(hB (q₁+q₂)).choose_spec; exact hA (q₁+q₂) (m₂:=m₁+m₂) hm₃ hv₃ (by rw [map_add,hm₁,hm₂]; rfl) (by rw [smul_add,hv₁,hv₂,← φ.map_add])), map_smul':=fun r q=>sE (by obtain ⟨m₁,hm₁,hv₁⟩:=(hB q).choose_spec; obtain ⟨m₂,hm₂,hv₂⟩:=(hB (r•q)).choose_spec; exact hA (r•q) (m₂:=ι r•m₁) hm₂ hv₂ (by rw [map_smul,hm₁]; rfl) (by rw [← mul_smul]; change (w * ι r)•m₁=φ (ι r • _); rw [(hw (ι r)).eq,mul_smul,hv₁,map_smul])) }
 let ia : zAn M w hw →ₗ[RU] zAn Q w hw:={ toFun:=fun m=>⟨(LinearMap.range φ).mkQ m.1,show w•_=0 by rw [← map_smul,m.2,map_zero]⟩, map_add':=fun _ _ => sE rfl, map_smul':=fun _ _ => sE rfl }
 have hD:=gR ia cn (fun m hm=>⟨1,by rw [coe_one,one_smul]; apply sE; obtain ⟨v,hv⟩:=(mk_eq_zero (LinearMap.range φ)).mp (congrArg Subtype.val hm); have hfv:v=0:=funext fun i=>hw0 (v i) (congrFun (hφ (show φ (w•v)=φ 0 by rw [map_smul,hv,m.2,map_zero])) i); change m.1=0; rw [← hv,hfv,map_zero]⟩)
  (fun m=>Subtype.ext (by obtain ⟨m',hm',hv'⟩:=(hB (ia m)).choose_spec; exact (hA (ia m) (v₂:=0) (m₂:=m.1) hm' hv' rfl (m.2.trans φ.map_zero.symm)).trans (Submodule.Quotient.mk_zero _)))
  (fun q hq=>by obtain ⟨m,hm,hv⟩:=(hB q).choose_spec; obtain ⟨u,hu⟩:=(mk_eq_zero (zIm F w hw)).mp (congrArg Subtype.val hq); exact ⟨1,⟨m - φ u,show w•_=0 by rw [smul_sub,hv,← map_smul,hu,sub_self]⟩,sE (by rw [coe_one,one_smul]; change q.1=(LinearMap.range φ).mkQ (m - φ u); rw [map_sub,hm,Submodule.mkQ_apply,(mk_eq_zero (LinearMap.range φ)).mpr ⟨u,rfl⟩,sub_zero])⟩)
  (fun kv=>by obtain ⟨v,hv⟩:=Submodule.Quotient.mk_surjective _ kv.1; obtain ⟨m,hm⟩:=(mk_eq_zero _).mp (show (Submodule.Quotient.mk (φ v):M⧸zIm M w hw)=0 by have:=kv.2; rwa [← hv] at this); let q:zAn Q w hw:=⟨(LinearMap.range φ).mkQ m,show w•_=0 by rw [← map_smul,hm]; exact (mk_eq_zero _).mpr ⟨v,rfl⟩⟩; refine ⟨1,q,Subtype.ext ?_⟩; rw [coe_one,one_smul,← hv]; obtain ⟨m',hm',hv'⟩:=(hB q).choose_spec; exact hA q rfl hm hm' hv')
 have hG : δ*r₀ = finrank D (OL (NZ RU) Kφ)+finrank D (OL (NZ RU) Iφ):=hFfr.symm.trans (gR Kφ.subtype φb.rangeRestrict (fun x hx=>⟨1,by rw [coe_one,one_smul]; exact sE hx⟩) (fun x=>sE x.2) (fun y hy=>⟨1,⟨y,congrArg Subtype.val hy⟩,by rw [coe_one,one_smul]; rfl⟩) (fun ⟨_,y,hy⟩=>⟨1,y,sE (by rw [coe_one,one_smul]; exact hy.symm)⟩))
 have hE:=gR Iφ.subtype πb (fun x hx=>⟨1,by rw [coe_one,one_smul]; exact sE hx⟩) (fun ⟨_,x,hx⟩=>by subst hx; exact Quotient.inductionOn' x fun v=>by change Submodule.Quotient.mk ((LinearMap.range φ).mkQ (φ v))=0; rw [Submodule.mkQ_apply,(mk_eq_zero φ.range).mpr ⟨v,rfl⟩,Submodule.Quotient.mk_zero])
  (fun y hy=>Quotient.inductionOn' y (fun m hy=>by obtain ⟨q',hq'⟩:=(mk_eq_zero _).mp hy; obtain ⟨m',rfl⟩:=mkQ_surjective _ q'; obtain ⟨v,hv⟩:=(Submodule.Quotient.eq _).mp hq'.symm; exact ⟨1,⟨Submodule.Quotient.mk (φ v),Submodule.Quotient.mk v,rfl⟩,by rw [coe_one,one_smul]; exact (Submodule.Quotient.eq _).mpr ⟨m',by change φ v = m - w • m' at hv; rw [hv,sub_sub_cancel]⟩⟩) hy)
  (fun z=>Quotient.inductionOn' z fun q=>by obtain ⟨m,rfl⟩:=mkQ_surjective _ q; exact ⟨1,Submodule.Quotient.mk m,by rw [coe_one,one_smul]; rfl⟩)
 dsimp only [D,F,Q] at *; exact ⟨by omega,fun h1 h2=>by omega⟩
lemma ko {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  [ID (IA p U)] [OreSet (NZ (IA p U))]
  [IsNoetherianRing (IA p (ULift.{u} (ZG p)×U))]
  {Q:Type v} [AG Q] [Md (IA p (ULift.{u} (ZG p)×U)) Q]
  (hQ : MF (IA p (ULift.{u} (ZG p)×U)) Q)
  {f:Pl ℤ_[p]} {δ:ℕ} (hf : gm p f δ) :
  (letI:=restrictU p U (fM p U Q f); j3 B (fM p U Q f))≤(letI:=restrictU p U (fg p U Q f); j3 B (fg p U Q f)):=
 zKo (ft p U) (fm p U f) (fun a=>gS p f a)
  (fun {X _ _} hX m hm => by let _:=restrictU p U (fM p U X (f^m)); let _:=compHom (zAn X (fm p U f^m) hm) (ft p U); have _:=jT B (zW hf m) hX; exact equiv ({ toFun:=fun x:fM p U X (f^m)=>⟨x.1,show (fm p U f^m)•x.1=0 by rw [← map_pow]; exact x.2⟩, invFun:=fun x=>⟨x.1,show fm p U (f^m)•x.1=0 by rw [map_pow]; exact x.2⟩, left_inv:=fun _ => rfl, right_inv:=fun _ => rfl, map_add':=fun _ _ => rfl, map_smul':=fun _ _ => rfl } : fM p U X (f^m) ≃ₗ[IA p U] zAn X (fm p U f^m) hm))
  (fun hX=>jT B hf hX) (fun hX=>gG B hf hX) hQ
lemma k7 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  [ID (IA p U)] [IsNoetherianRing (IA p U)]
  [OreSet (NZ (IA p U))]
  {M:Type v} [AG M] [Md (IA p (ULift.{u} (ZG p)×U)) M]
  (hM : MF (IA p (ULift.{u} (ZG p)×U)) M)
  {r₀:ℕ} (φ : (Fin r₀ → IA p (ULift.{u} (ZG p)×U)) →ₗ[
   IA p (ULift.{u} (ZG p)×U)] M)
  (hφ : Injective φ)
  {f:Pl ℤ_[p]} {δ:ℕ} (hf : gm p f δ) :
  let Q:=M⧸LinearMap.range φ
  letI:=restrictU p U (fg p U M f)
  letI:=restrictU p U (fM p U Q f)
  letI:=restrictU p U (fg p U Q f)
  δ * r₀ ≤ j3 B (fg p U M f) ∧
  (j3 B (fM p U Q f)=0→j3 B (fg p U Q f)=0→j3 B (fg p U M f) = δ * r₀):=by
 have _ : ID (IA p (ULift.{u} (ZG p)×U)):=gY p B.vb.hU
 have _ : IsNoetherianRing (IA p (ULift.{u} (ZG p)×U)):=fT p B.vb.hU
 have hQf : MF (IA p (ULift.{u} (ZG p)×U)) (M⧸LinearMap.range φ):=of_surjective (mkQ _) (mkQ_surjective _)
 have hf0 : fm p U f≠0:=fun h0=>let ⟨_,_,_,u⟩:=gH B hf 0; one_ne_zero ((u 1 0 (by simp [h0])).1.trans (u 0 0 (by simp)).1.symm)
 exact zK7 (ft p U) (fm p U f) (fun a=>gS p f a) (fun a ha=>(mul_eq_zero.mp ha).resolve_left hf0) φ hφ
  (lT B hf r₀) (gG B hf inferInstance) (gG B hf hM) (jT B hf hM) (gG B hf hQf) (jT B hf hQf) (ko B hQf hf)
lemma lm {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  [ID (IA p U)] [OreSet (NZ (IA p U))]
  (Q:Type v) [AG Q] [Md (IA p (ULift.{u} (ZG p)×U)) Q]
  (hQ : MF (IA p (ULift.{u} (ZG p)×U)) Q) :
  ∃ N₂:ℕ,∀ n:ℕ,N₂ + 1≤n→(letI:=restrictU p U (fM p U Q (fo p n))
    j3 B (fM p U Q (fo p n))=0):=by
 let RU:=IA p U
 let RHU:=IA p (ULift.{u} (ZG p)×U)
 have _ : IsNoetherianRing RHU:=fT p B.vb.hU
 have _ : IN RHU Q:=inferInstance
 have hB : Monotone (fun m=>fM p U Q (fb p m)):=fun m₁ m₂ h q hq=>by
  obtain ⟨c,hc⟩:=lJ p h
  change fm p U (fb p m₂)•q=0
  rw [hc,mul_comm,map_mul,mul_smul]; change _ • (fm p U (fb p m₁)•q)=0
  rw [hq,smul_zero]
 obtain ⟨N₂,hN₂⟩:=monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨_,hB⟩
 let sp : NZ RU:=⟨fa p U (p:ℤ_[p]),mem_nonZeroDivisors_of_ne_zero (kq p B.hU.1)⟩
 refine ⟨N₂,fun n hn => ?_⟩
 let _:=restrictU p U (fM p U Q (fo p n))
 let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
 have hD : Subsingleton (OL (NZ RU) (fM p U Q (fo p n))):=subsingleton_of_forall_eq 0 fun z=>ind (fun q s=>by
   rw [fD (fun t=>t.2)]
   refine ⟨sp,sE ?_⟩
   obtain ⟨k,rfl⟩ : ∃ k,n=k+1:=⟨n - 1,by omega⟩
   have hωn : q.1∈fM p U Q (fb p (k+1)):=by
     change fm p U (fb p (k+1))•q.1=0
     rw [jz,map_mul,mul_smul,q.2,smul_zero]
   have hA : q.1∈fM p U Q (fb p (k+1)):=hωn
   have hNeq : fM p U Q (fb p N₂)=fM p U Q (fb p (k+1)):=hN₂ (k+1) (by omega)
   rw [← hNeq] at hA
   have hωN : fm p U (fb p N₂)•q.1=0:=hA
   obtain ⟨a,b,hab⟩:=lg p (by omega : N₂ < k+1)
   have hb0:=congrArg (fun g=>fm p U g•q.1) hab
   have hqk : fm p U (fo p (k+1))•q.1=0:=q.2
   simp only [map_add,map_mul,add_smul,mul_smul,hωN,hqk,smul_zero,add_zero] at hb0
   have hC : fm p U (Polynomial.C (p:ℤ_[p]))=ft p U sp.1:=by
     rw [q8,jW]
   change (ft p U sp.1)•q.1=0
   rw [← hC]; exact hb0.symm) z
 exact finrank_zero_of_subsingleton
lemma gX {U:Type u} [Gp U] [TS U] (k:ℕ)
  (x:IA p (ULift.{u} (ZG p)×U)) :
  x∈Ideal.span ({fm p U (fo p (k+1))} :
   Set (IA p (ULift.{u} (ZG p)×U))) ↔
   ∃ q,x=q*fm p U (fo p (k+1)):=by
 let fn:=fm p U (fo p (k+1))
 let I : Ideal (IA p (ULift.{u} (ZG p)×U)) :=
  {
   carrier:={y | ∃ q,y=q*fn}
   add_mem':=by rintro _ _ ⟨q₁,rfl⟩ ⟨q₂,rfl⟩; exact ⟨q₁ + q₂,(add_mul q₁ q₂ fn).symm⟩
   zero_mem':=⟨0,(zero_mul fn).symm⟩
   smul_mem':=by rintro r _ ⟨q,rfl⟩; exact ⟨r*q,(mul_assoc r q fn).symm⟩ }
 have hle : Ideal.span ({fn} : Set _)≤I:=Ideal.span_le.mpr (by rintro _ rfl; exact ⟨1,(one_mul fn).symm⟩)
 exact ⟨fun hx=>hle hx,by rintro ⟨q,rfl⟩; exact Ideal.mul_mem_left _ q (Ideal.subset_span rfl)⟩
structure fu (p:ℕ) [Fact p.Prime] (U:Type u) [Gp U] [TS U]
  (k:ℕ) : Type u where
 raw : IA p (ULift.{u} (ZG p)×U) ⧸
  Ideal.span ({fm p U (fo p (k+1))} :
   Set (IA p (ULift.{u} (ZG p)×U)))
noncomputable instance instRingQuotCyc (U:Type u) [Gp U] [TS U] (k:ℕ) :
  Ring (fu p U k) :=
 let J:=Ideal.span ({fm p U (fo p (k+1))} :
  Set (IA p (ULift.{u} (ZG p)×U)))
 let mulR : (IA p (ULift.{u} (ZG p)×U)⧸J)→(IA p (ULift.{u} (ZG p)×U)⧸J)→(IA p (ULift.{u} (ZG p)×U)⧸J):=Quotient.lift₂ (fun a b=>Submodule.Quotient.mk (p:=J) (a*b)) fun a₁ a₂ b₁ b₂ h₁ h₂ =>
   (Submodule.Quotient.eq J).mpr (by
    obtain ⟨q₁,hq₁⟩:=(gX p k _).mp (QuotientAddGroup.leftRel_apply.mp h₁)
    obtain ⟨q₂,hq₂⟩:=(gX p k _).mp (QuotientAddGroup.leftRel_apply.mp h₂)
    refine (gX p k _).mpr ⟨-(q₁ * b₂ + a₁ * q₂),?_⟩
    have h1 : a₁ - b₁ = -(q₁ * fm p U (fo p (k+1))):=by rw [← hq₁]; abel
    have h2 : a₂ - b₂ = -(q₂ * fm p U (fo p (k+1))):=by rw [← hq₂]; abel
    have hsp : a₁ * a₂ - b₁ * b₂ = (a₁ - b₁)*b₂ + a₁ * (a₂ - b₂):=by noncomm_ring
    rw [hsp,h1,h2,neg_mul,mul_assoc,gS p (fo p (k+1)) b₂,← mul_assoc,mul_neg,← mul_assoc,← neg_add,← add_mul,← neg_mul])
 {
  add:=fun x y=>⟨x.1+y.1⟩
  add_assoc:=fun x y z=>congrArg fu.mk (add_assoc x.1 y.1 z.1)
  zero:=⟨0⟩
  zero_add:=fun x=>congrArg fu.mk (zero_add x.1)
  add_zero:=fun x=>congrArg fu.mk (add_zero x.1)
  neg:=fun x=>⟨-x.1⟩
  neg_add_cancel:=fun x=>congrArg fu.mk (neg_add_cancel x.1)
  add_comm:=fun x y=>congrArg fu.mk (add_comm x.1 y.1)
  nsmul:=fun n x=>⟨n•x.1⟩
  nsmul_zero:=fun x=>congrArg fu.mk (zero_nsmul x.1)
  nsmul_succ:=fun n x=>congrArg fu.mk (succ_nsmul x.1 n)
  zsmul:=fun n x=>⟨n•x.1⟩
  zsmul_zero':=fun x=>congrArg fu.mk (zero_zsmul x.1)
  zsmul_succ':=fun n x=>congrArg fu.mk (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg':=fun n x=>congrArg fu.mk (SubNegMonoid.zsmul_neg' n x.1)
  mul:=fun x y=>⟨mulR x.1 y.1⟩
  one:=⟨Submodule.Quotient.mk 1⟩
  one_mul:=fun x=>congrArg fu.mk (inductionOn' x.1 fun a =>
   congrArg Submodule.Quotient.mk (one_mul a))
  mul_one:=fun x=>congrArg fu.mk (inductionOn' x.1 fun a =>
   congrArg Submodule.Quotient.mk (mul_one a))
  mul_assoc:=fun ⟨rx⟩ ⟨ry⟩ ⟨rz⟩ => inductionOn₃' rx ry rz fun a b c =>
   congrArg fu.mk (congrArg (Submodule.Quotient.mk (p:=J)) (mul_assoc a b c))
  left_distrib:=fun ⟨rx⟩ ⟨ry⟩ ⟨rz⟩ => inductionOn₃' rx ry rz fun a b c =>
   congrArg fu.mk (congrArg (Submodule.Quotient.mk (p:=J)) (mul_add a b c))
  right_distrib:=fun ⟨rx⟩ ⟨ry⟩ ⟨rz⟩ => inductionOn₃' rx ry rz fun a b c =>
   congrArg fu.mk (congrArg (Submodule.Quotient.mk (p:=J)) (add_mul a b c))
  zero_mul:=fun x=>congrArg fu.mk (inductionOn' x.1 fun a =>
   congrArg Submodule.Quotient.mk (zero_mul a))
  mul_zero:=fun x=>congrArg fu.mk (inductionOn' x.1 fun a =>
   congrArg Submodule.Quotient.mk (mul_zero a)) }
def f4 (U:Type u) [Gp U] [TS U] (k:ℕ) :
  IA p (ULift.{u} (ZG p)×U) →+* fu p U k where
 toFun a:=⟨Submodule.Quotient.mk a⟩
 map_one':=rfl
 map_mul' _ _:=rfl
 map_zero':=rfl
 map_add' _ _:=rfl
lemma j2 (U:Type u) [Gp U] [TS U] (k:ℕ) :
  Surjective (f4 p U k):=fun x =>
 let ⟨g,hg⟩:=sS _ x.1
 ⟨g,by cases x; exact congrArg fu.mk hg⟩
lemma jK (U:Type u) [Gp U] [TS U] (k:ℕ)
   (g:IA p (ULift.{u} (ZG p)×U)) :
   f4 p U k g=0 ↔ ∃ q,g=q*fm p U (fo p (k+1)) :=
 ⟨fun h=>(gX p k g).mp ((mk_eq_zero _).mp (congrArg fu.raw h)),
  fun h=>congrArg fu.mk ((mk_eq_zero _).mpr ((gX p k g).mpr h))⟩
def ff {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (x:fu p U k):Fin (fV p (k+1))→IA p U :=
 liftOn' x.raw
  (fun g=>(gH B (g4 p (k+1)) g).choose_spec.choose)
  fun g₁ g₂ h12=>by
   obtain ⟨q₀,hq₀⟩:=(gX p k _).mp (QuotientAddGroup.leftRel_apply.mp h12)
   set d₁:=gH B (g4 p (k+1)) g₁
   set d₂:=gH B (g4 p (k+1)) g₂
   have hg₁ : g₁ = (d₂.choose - q₀)*fm p U (fo p (k+1)) + ∑ j,ft p U (d₂.choose_spec.choose j)*fy p U^j.1:=by
    have h1 : g₂ = g₁ + q₀ * fm p U (fo p (k+1)):=by
     rw [← hq₀,← add_assoc,add_neg_cancel,zero_add]
    have hA : g₁ = g₂ - q₀ * fm p U (fo p (k+1)):=by
     rw [h1,add_sub_cancel_right]
    rw [hA,sub_mul]; conv_lhs=>arg 1; rw [d₂.choose_spec.choose_spec.1]
    rw [add_sub_right_comm]
   exact (d₁.choose_spec.choose_spec.2 (d₂.choose - q₀) d₂.choose_spec.choose hg₁).2.symm
lemma je {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (x:fu p U k) :
  x = ∑ j:Fin (fV p (k+1)),f4 p U k (ft p U (ff B k x j))*f4 p U k (fy p U)^j.1:=by
 obtain ⟨g,rfl⟩:=j2 p U k x
 set d:=gH B (g4 p (k+1)) g
 have hA : f4 p U k (d.choose*fm p U (fo p (k+1)))=0:=(jK p U k _).mpr ( ⟨d.choose,rfl⟩)
 change f4 p U k g = _
 conv_lhs=>rw [d.choose_spec.choose_spec.1]
 simp only [map_add,hA,zero_add,map_sum,map_mul,map_pow]; rfl
lemma j6 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (r:Fin (fV p (k+1))→IA p U) :
  ff B k (∑ j:Fin (fV p (k+1)),f4 p U k (ft p U (r j))*f4 p U k (fy p U)^j.1)=r:=by
 let g:=∑ j:Fin (fV p (k+1)),ft p U (r j)*fy p U^j.1
 have heq : (∑ j:Fin (fV p (k+1)),f4 p U k (ft p U (r j))*f4 p U k (fy p U)^j.1)=f4 p U k g:=by simp [g,map_sum,map_mul,map_pow]
 rw [heq]
 exact ((gH B (g4 p (k+1)) g).choose_spec.choose_spec.2
  0 r (by rw [zero_mul,zero_add])).2.symm
lemma kX {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (x y : fu p U k) :
  ff B k (x+y)=ff B k x+ff B k y:=by
 conv_lhs=>rw [je B k x,je B k y,← sum_add_distrib]
 have : (∑ j:Fin (fV p (k+1)),(f4 p U k (ft p U (ff B k x j))*f4 p U k (fy p U)^j.1+f4 p U k (ft p U (ff B k y j))*f4 p U k (fy p U)^j.1)) = ∑ j:Fin (fV p (k+1)),f4 p U k (ft p U (ff B k x j+ff B k y j))*f4 p U k (fy p U)^j.1:=sum_congr rfl fun j _ => by simp [map_add,add_mul]
 rw [this,j6]; rfl
lemma lF {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (a:IA p U) (x:fu p U k) (j:Fin (fV p (k+1))) :
  ff B k (f4 p U k (ft p U a)*x) j=a*ff B k x j:=by
 conv_lhs=>rw [je B k x,mul_sum]
 have : (∑ l:Fin (fV p (k+1)),f4 p U k (ft p U a)*(f4 p U k (ft p U (ff B k x l))*f4 p U k (fy p U)^l.1)) = ∑ l:Fin (fV p (k+1)),f4 p U k (ft p U (a*ff B k x l))*f4 p U k (fy p U)^l.1:=sum_congr rfl fun l _ => by simp [map_mul,mul_assoc]
 rw [this,j6]
lemma jN {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (a:IA p U) (j₀ j:Fin (fV p (k+1))) :
  ff B k (f4 p U k (ft p U a)*f4 p U k (fy p U)^j₀.1) j =
   if j=j₀ then a else 0:=by
 classical
 let r:Fin (fV p (k+1))→IA p U:=fun l=>if l=j₀ then a else 0
 have : f4 p U k (ft p U a)*f4 p U k (fy p U)^j₀.1 = ∑ l:Fin (fV p (k+1)),f4 p U k (ft p U (r l))*f4 p U k (fy p U)^l.1:=by
  symm; refine (sum_eq_single j₀ (fun l _ hne=>by simp [r,hne])
   (fun hnot=>absurd (mem_univ j₀) hnot)).trans (by simp [r])
 rw [this,j6]
def gO {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (x:fu p U k):ℕ∞ :=
 ⨅ j:Fin (fV p (k+1)),(((fV p (k+1):ℕ):ℕ∞)*B.val (ff B k x j)+((3*j.1:ℕ):ℕ∞))
def kf {p:ℕ} [hp:Fact p.Prime] (d δ:ℕ) :
  MP (Option (Fin d)) (ZM p) →+* MP (Option (Fin d)) (ZM p) :=
 MvPolynomial.eval₂Hom MvPolynomial.C fun o =>
  Option.casesOn o (-(MvPolynomial.X (none : Option (Fin d))^δ)) fun l =>
   MvPolynomial.X (some l)
def jH {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k m:ℕ)
  (x:fu p U k) : MP (Option (Fin B.d)) (ZM p) :=
 let δ:=fV p (k+1)
 ∑ j:Fin δ,
  if 3*j.1≤m ∧ δ ∣ (m - 3*j.1) then
   kf B.d δ (B.sym ((m - 3*j.1) / δ) (ff B k x j))*MvPolynomial.X none^j.1
  else 0
lemma gL {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (x:fu p U k) : gO B k x = ⊤ ↔ x=0:=by
 have hδ : 0 < fV p (k+1):=ka p (k+1) hp.out
 refine ⟨fun h => ?_,fun h0=>by
  subst h0; unfold gO; rw [iInf_eq_top]; intro j
  have : ff B k 0=0:=by simpa using j6 B k 0
  rw [show ff B k 0 j=0 from congrFun this j,(B.qT 0).mpr rfl,ENat.mul_top (by exact_mod_cast hδ.ne'),top_add]⟩
 unfold gO at h; rw [iInf_eq_top] at h
 rw [je B k x]; refine sum_eq_zero fun j _ => ?_
 have hj:=h j
 have hv : B.val (ff B k x j) = ⊤:=by
  by_contra hne
  obtain ⟨v,hv⟩:=ne_top_iff_exists.mp hne
  rw [← hv] at hj
  exact ENat.natCast_ne_top (fV p (k+1)*v+3*j.1) (by exact_mod_cast hj)
 rw [(B.qT _).mp hv,map_zero,map_zero,zero_mul]
lemma km {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (x y : fu p U k) : min (gO B k x) (gO B k y)≤gO B k (x+y):=by
 refine le_iInf fun j => ?_
 rw [congrFun (kX B k x y) j]
 have hv:=B.qX (ff B k x j) (ff B k y j)
 rcases le_total (B.val (ff B k x j)) (B.val (ff B k y j)) with h | h
 ·
  rw [min_eq_left h] at hv
  exact le_trans (le_trans (min_le_left _ _) (iInf_le _ j))
   (add_le_add (mul_le_mul' le_rfl hv) le_rfl)
 ·
  rw [min_eq_right h] at hv
  exact le_trans (le_trans (min_le_right _ _) (iInf_le _ j))
   (add_le_add (mul_le_mul' le_rfl hv) le_rfl)
lemma qE {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (x:fu p U k) : gO B k (-x)=gO B k x:=by
 have hA : ∀ j,ff B k (-x) j = -(ff B k x j):=fun j=>by
  apply eq_neg_of_add_eq_zero_left
  have:=congrFun (kX B k (-x) x) j
  rw [neg_add_cancel] at this
  have h0 : ff B k 0 j=0:=congrFun (by simpa using j6 B k 0) j
  exact this.symm.trans h0
 unfold gO; congr 1; ext j; rw [hA j,B.v7]
lemma kR {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  {ι : Type*} (S:FS ι) (F : ι → fu p U k) (m:ℕ∞)
  (hF : ∀ i∈S,m≤gO B k (F i)) : m≤gO B k (∑ i∈S,F i):=by
 classical
 induction S using induction_on with
 | empty=>simp [(gL B k 0).mpr rfl]
 | insert i S hnot ih =>
  rw [sum_insert hnot]
  exact le_trans (le_min (hF i (by simp))
   (ih fun l hl=>hF l (Finset.mem_insert_of_mem hl))) (km B k _ _)
lemma j4 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (a:IA p U) (x:fu p U k) :
  ((fV p (k+1):ℕ):ℕ∞)*B.val a+gO B k x≤gO B k (f4 p U k (ft p U a)*x):=by
 refine le_iInf fun j => ?_
 rw [lF,B.val_mul,mul_add,add_assoc]
 exact add_le_add le_rfl (iInf_le _ j)
lemma kn {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ)
  (a:IA p U) (j:Fin (fV p (k+1))) :
  gO B k (f4 p U k (ft p U a)*f4 p U k (fy p U)^j.1)=((fV p (k+1):ℕ):ℕ∞)*B.val a+((3*j.1:ℕ):ℕ∞):=by
 have hδ : 0 < fV p (k+1):=ka p (k+1) hp.out
 apply le_antisymm
 · exact le_trans (iInf_le _ j) (by rw [jN,if_pos rfl])
 ·
  refine le_iInf fun l => ?_
  rw [jN]
  by_cases h : l=j
  · subst h; rw [if_pos rfl]
  ·
   rw [if_neg h,(B.qT 0).mpr rfl,ENat.mul_top (by exact_mod_cast hδ.ne'),top_add]; exact le_top
lemma lq {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ) :
  let δ:=fV p (k+1)
  let π:=f4 p U k (fy p U)
  (∃ err : fu p U k,π^δ = f4 p U k (ft p U (fa p U (-(p:ℤ_[p]))))+err∧(∀ t:ℕ,((3 * δ + 3*t+3:ℕ):ℕ∞)≤gO B k (err * π^t))) ∧
  (∀ t:ℕ,((3*t:ℕ):ℕ∞)≤gO B k (π^t)):=by
 set δ:=fV p (k+1)
 have hδ : 0 < δ:=ka p (k+1) hp.out
 set π:=f4 p U k (fy p U)
 have hf:=g4 p (k+1)
 have hc0:=lR p k
 have hA : fo p (k+1)=Polynomial.X^δ + Polynomial.C (p:ℤ_[p]) + ∑ j∈Finset.Ico 1 δ,Polynomial.C ((fo p (k+1)).coeff j)*Polynomial.X^j:=by
  conv_lhs=>rw [Polynomial.as_sum_range_C_mul_X_pow (fo p (k+1)),hf.2.1]
  rw [sum_range_succ]
  have hlc : (fo p (k+1)).coeff δ = 1:=by change (fo p (k+1)).coeff (fV p (k+1))=1; rw [← hf.2.1]; exact hf.1.leadingCoeff
  have hsp : ∑ j∈range δ,Polynomial.C ((fo p (k+1)).coeff j)*Polynomial.X^j=Polynomial.C (p:ℤ_[p]) + ∑ j∈Finset.Ico 1 δ,Polynomial.C ((fo p (k+1)).coeff j)*Polynomial.X^j:=by
   rw [← Finset.sum_range_add_sum_Ico _ hδ,Finset.sum_range_one,pow_zero,mul_one,hc0]
  rw [hlc,map_one,one_mul,hsp]; ring
 have hC : f4 p U k (fm p U (fo p (k+1)))=0:=(jK p U k _).mpr ( ⟨1,(one_mul _).symm⟩)
 let err : fu p U k:=∑ j∈Finset.Ico 1 δ,f4 p U k (ft p U (fa p U (-((fo p (k+1)).coeff j)))) * π^j
 have hπδ : π^δ = f4 p U k (ft p U (fa p U (-(p:ℤ_[p]))))+err:=by
  have h1:=hC
  conv_lhs at h1=>rw [hA]
  simp only [map_add,map_pow,map_sum,map_mul,qr,q8] at h1
  apply eq_of_sub_eq_zero
  have h2 : f4 p U k (ft p U (fa p U (-(p:ℤ_[p])))) =
    -(f4 p U k (fa p _ (p:ℤ_[p]))):=by
   rw [map_neg,map_neg,map_neg,jW]
  have h3 : err = -(∑ j∈Finset.Ico 1 δ,f4 p U k (fa p _ ((fo p (k+1)).coeff j)) * π^j):=by
   simp only [err,map_neg,neg_mul,Finset.sum_neg_distrib,jW]
  rw [h2,h3,← h1]; abel
 have hvp : ∀ z:ℤ_[p],(p:ℤ_[p]) ∣ z→((3:ℕ):ℕ∞)≤B.val (fa p U z):=by
  intro z hz
  have h1 : fa p U z=z•(1:IA p U):=by rw [fS p,mul_one]
  rw [h1,B.v3,B.val_one,add_zero]
  exact mul_le_mul' le_rfl ((fd p 1 z).mpr (by simpa using hz))
 have hB : ∀ t:ℕ,((3*t:ℕ):ℕ∞)≤gO B k (π^t):=fun t=>by
  induction t using Nat.strong_induction_on with
  | h t ih =>
   by_cases hlt : t < δ
   ·
    have : π^t=f4 p U k (ft p U 1) * π^(⟨t,hlt⟩:Fin δ).1:=by simp
    rw [this,kn,B.val_one,mul_zero,zero_add]
   ·
    have hle : δ ≤ t:=by omega
    have hsp : π^t = π^δ * π^(t - δ):=by rw [← pow_add,Nat.add_sub_of_le hle]
    rw [hsp,hπδ,add_mul]
    refine le_trans (le_min ?_ ?_) (km B k _ _)
    ·
     refine le_trans ?_ (j4 B k _ _)
     have h1:=hvp (-(p:ℤ_[p])) (dvd_neg.mpr (dvd_refl _))
     have h2:=ih (t - δ) (by omega)
     calc
      ((3*t:ℕ):ℕ∞)
       = (δ:ℕ∞)*3+((3*(t - δ):ℕ):ℕ∞):=by exact_mod_cast (by omega)
      _ ≤ _:=add_le_add (mul_le_mul' le_rfl h1) h2
    ·
     simp only [err,sum_mul,mul_assoc,← pow_add]
     refine kR B k _ _ _ fun j hj => ?_
     obtain ⟨hj1,hjδ⟩:=Finset.mem_Ico.mp hj
     refine le_trans ?_ (j4 B k _ _)
     have h1:=hvp _ (dvd_neg.mpr (hf.2.2 j hjδ))
     have h2:=ih (j+(t - δ)) (by omega)
     calc
      ((3*t:ℕ):ℕ∞)
       ≤ (δ:ℕ∞)*3+((3*(j+(t - δ)):ℕ):ℕ∞):=by exact_mod_cast (by omega)
      _ ≤ _:=add_le_add (mul_le_mul' le_rfl h1) h2
 refine ⟨⟨err,hπδ,fun t => ?_⟩,hB⟩
 simp only [err,sum_mul,mul_assoc,← pow_add]
 refine kR B k _ _ _ fun j hj => ?_
 obtain ⟨hj1,hjδ⟩:=Finset.mem_Ico.mp hj
 refine le_trans ?_ (j4 B k _ _)
 have h1:=hvp _ (dvd_neg.mpr (hf.2.2 j hjδ))
 have h2:=hB (j+t)
 calc
  ((3 * δ + 3*t+3:ℕ):ℕ∞)
   ≤ (δ:ℕ∞)*3+((3*(j+t):ℕ):ℕ∞):=by exact_mod_cast (by omega)
  _ ≤ _:=add_le_add (mul_le_mul' le_rfl h1) h2
lemma qn {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k m:ℕ)
  {x y : fu p U k} (hx : (m:ℕ∞)≤gO B k x) (hy : (m:ℕ∞)≤gO B k y) :
  jH B k m (x+y)=jH B k m x+jH B k m y:=by
 have hδ : 0 < fV p (k+1):=ka p (k+1) hp.out
 unfold jH; rw [← sum_add_distrib]
 refine sum_congr rfl fun j _ => ?_
 split_ifs with h
 ·
  have hbd : ∀ w : fu p U k,(m:ℕ∞)≤gO B k w→(((m - 3*j.1) / fV p (k+1):ℕ):ℕ∞)≤B.val (ff B k w j):=fun w hw=>by
   have hj:=le_trans hw (iInf_le _ j)
   by_cases hv : B.val (ff B k w j) = ⊤
   · rw [hv]; exact le_top
   ·
    obtain ⟨v,hve⟩:=ne_top_iff_exists.mp hv
    rw [← hve] at hj ⊢; norm_cast at hj ⊢
    obtain ⟨q,hq⟩:=h.2
    rw [hq,mul_div_cancel_left q hδ]
    have : fV p (k+1)*q≤fV p (k+1)*v:=by omega
    exact Nat.le_of_mul_le_mul_left this hδ
  rw [show ff B k (x+y) j=ff B k x j+ff B k y j from congrFun (kX B k x y) j,B.v8 _ (hbd x hx) (hbd y hy),map_add,add_mul]
 · simp
lemma jp {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k m:ℕ)
  {x:fu p U k} (hx : (m:ℕ∞)≤gO B k x) :
  jH B k m x=0↔((m+1:ℕ):ℕ∞)≤gO B k x:=by
 classical
 set δ:=fV p (k+1)
 have hδ : 0 < δ:=ka p (k+1) hp.out
 let shExp:Fin δ → (Option (Fin B.d) →₀ ℕ)→(Option (Fin B.d) →₀ ℕ):=fun j e =>
  equivFunOnFinite.symm fun o =>
   Option.casesOn o (δ * e none+j.1) fun l=>e (some l)
 have hB : ∀ (j:Fin δ) (e:Option (Fin B.d) →₀ ℕ) (r:ZM p),kf B.d δ (monomial e r)*MvPolynomial.X none^j.1=monomial (shExp j e) ((-1 : ZM p)^(e none)*r):=fun j e r=>by
  rw [kf,eval₂Hom_monomial]
  have hD : (e.prod fun o n =>
    (Option.casesOn o (-(MvPolynomial.X (none : Option (Fin B.d))^δ))
     (fun l=>MvPolynomial.X (some l)))^n) =
    MvPolynomial.C ((-1 : ZM p)^e none)*monomial (shExp ⟨0,hδ⟩ e) (1:ZM p):=by
   rw [prod_fintype _ _ (fun _ => pow_zero _),prod_option]
   have hH : (-(MvPolynomial.X (none : Option (Fin B.d))^δ :
     MP (Option (Fin B.d)) (ZM p)))^e none =
     MvPolynomial.C ((-1 : ZM p)^e none)*MvPolynomial.X none^(δ * e none):=by
    rw [neg_eq_neg_one_mul,mul_pow,← pow_mul]; simp [map_pow]
   have hC : (∏ l:Fin B.d,(MvPolynomial.X (some l) : MP (Option (Fin B.d)) (ZM p))^e (some l))=monomial (equivFunOnFinite.symm fun o =>
      Option.casesOn (motive:=fun _ => ℕ) o 0 fun l=>e (some l)) (1:ZM p):=by
    have : ∀ S : FS (Fin B.d),(∏ l∈S,(MvPolynomial.X (some l) : MP (Option (Fin B.d)) (ZM p)) ^
       e (some l)) =
      monomial (equivFunOnFinite.symm fun o =>
       Option.casesOn (motive:=fun _ => ℕ) o 0 fun l=>if l∈S then e (some l) else 0) 1:=fun S =>
     induction_on S (by
      have : (equivFunOnFinite.symm fun o : Option (Fin B.d) =>
       Option.casesOn (motive:=fun _ => ℕ) o 0 fun _ => 0)=0 :=
       Finsupp.ext fun o=>by cases o <;> rfl
      simp [this]) fun l₀ S hnot ih=>by
      rw [Finset.prod_insert hnot,ih,X_pow_eq_monomial,monomial_mul,mul_one]; refine congrArg (fun d=>monomial d (1:ZM p)) (Finsupp.ext fun o => ?_); cases o with
      | none=>simp [equivFunOnFinite]
      | some l =>
       simp only [Finsupp.add_apply,single_apply,mem_insert]
       change (if (some l₀ : Option (Fin B.d))=some l then e (some l₀) else 0)+(if l∈S then e (some l) else 0)=if l=l₀ ∨ l∈S then e (some l) else 0
       by_cases h : l=l₀
       · subst h; simp [hnot]
       ·
        have hne : (some l₀ : Option (Fin B.d))≠some l:=fun hc=>h (Option.some.inj hc).symm
        simp [h,hne]
    simpa using this univ
   rw [hH,hC,mul_assoc,X_pow_eq_monomial,monomial_mul,one_mul]
   refine congrArg (MvPolynomial.C ((-1 : ZM p)^e none) * ·)
    (congrArg (fun d=>monomial d (1:ZM p)) (Finsupp.ext fun o => ?_))
   cases o <;> simp [shExp,equivFunOnFinite]
  rw [hD,← mul_assoc,← map_mul,mul_comm r,mul_assoc,X_pow_eq_monomial,monomial_mul,one_mul,C_mul_monomial,mul_one]
  refine congrArg (fun d=>monomial d ((-1 : ZM p)^e none*r))
   (Finsupp.ext fun o => ?_)
  cases o <;> simp [shExp,equivFunOnFinite]
 have hA : ∀ (F:Fin δ → MP (Option (Fin B.d)) (ZM p))
   (j:Fin δ) (e:Option (Fin B.d) →₀ ℕ),
   MvPolynomial.coeff (shExp j e) (∑ l:Fin δ,kf B.d δ (F l)*MvPolynomial.X none^l.1)=(-1 : ZM p)^(e none)*MvPolynomial.coeff e (F j):=fun F j e=>by
  have hJ : ∀ (l:Fin δ) (g:MP (Option (Fin B.d)) (ZM p)),MvPolynomial.coeff (shExp j e) (kf B.d δ g*MvPolynomial.X none^l.1) =
     if l=j then (-1 : ZM p)^(e none)*MvPolynomial.coeff e g else 0:=fun l g=>by
   refine MvPolynomial.induction_on' g (fun e' r => ?_) fun a b ha hb=>by
    rw [map_add,add_mul,coeff_add,ha,hb,coeff_add]
    split_ifs <;> ring
   rw [hB,coeff_monomial,coeff_monomial]
   by_cases hlj : l=j
   ·
    subst hlj; rw [if_pos rfl]
    have hI : shExp l e'=shExp l e↔e'=e:=⟨fun h=>by
     ext o; cases o with
     | none =>
      have hn : δ * e' none+l.1 = δ * e none+l.1:=congrArg (fun f=>f none) h
      exact Nat.eq_of_mul_eq_mul_left hδ (by omega)
     | some i=>exact congrArg (fun f=>f (some i)) h,congrArg (shExp l)⟩
    by_cases he : e'=e
    · subst he; rw [if_pos rfl,if_pos rfl]
    · rw [if_neg (mt hI.mp he),if_neg he,mul_zero]
   ·
    rw [if_neg hlj]; refine if_neg fun h=>hlj (Fin.ext ?_)
    have hn : δ * e' none+l.1 = δ * e none+j.1:=congrArg (fun f=>f none) h
    have hm1 : (δ * e' none+l.1) % δ = l.1:=by
     rw [mul_comm,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt l.2]
    have hm2 : (δ * e none+j.1) % δ = j.1:=by
     rw [mul_comm,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.2]
    rw [← hm1,hn,hm2]
  rw [coeff_sum]; simp_rw [hJ]
  simp [sum_ite_eq']
 constructor
 ·
  intro h0
  refine le_iInf fun j => ?_
  have hj:=le_trans hx (iInf_le _ j)
  by_cases hv : B.val (ff B k x j) = ⊤
  · rw [hv,ENat.mul_top (by exact_mod_cast hδ.ne'),top_add]; exact le_top
  ·
   obtain ⟨v,hve⟩:=ne_top_iff_exists.mp hv
   rw [← hve] at hj ⊢
   have hj' : m ≤ δ * v+3*j.1:=by exact_mod_cast hj
   show ((m+1:ℕ):ℕ∞)≤((δ * v+3*j.1:ℕ):ℕ∞)
   norm_cast; by_contra hlt; have hL : m = δ * v+3*j.1:=by omega
   have hF : 3*j.1≤m ∧ δ ∣ (m - 3*j.1):=⟨by omega,⟨v,by omega⟩⟩
   have hE : B.sym ((m - 3*j.1) / δ) (ff B k x j)=0:=by
    ext e
    let F:Fin δ → MP (Option (Fin B.d)) (ZM p):=fun l =>
     if 3*l.1≤m ∧ δ ∣ (m - 3*l.1) then
      B.sym ((m - 3*l.1) / δ) (ff B k x l) else 0
    have hts : jH B k m x = ∑ l:Fin δ,kf B.d δ (F l)*MvPolynomial.X none^l.1:=sum_congr rfl fun l _ => by dsimp only [F,δ]; rcases Classical.em (3*l.1≤m ∧ fV p (k+1) ∣ (m - 3*l.1)) with hc | hc; exact (if_pos hc).trans (by rw [if_pos hc]); exact (if_neg hc).trans (by rw [if_neg hc,map_zero,zero_mul])
    have hc:=hA F j e
    rw [← hts,h0,coeff_zero] at hc
    have hG : (-1 : ZM p)^e none*((-1 : ZM p)^e none*MvPolynomial.coeff e (F j))=MvPolynomial.coeff e (F j):=by
     rw [← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
    have hf0 : MvPolynomial.coeff e (F j)=0:=by rw [← hG,← hc,mul_zero]
    simpa [F,hF] using hf0
   have hN : (m - 3*j.1) / δ = v:=by
    rw [show m - 3*j.1 = δ * v by omega,mul_div_cancel_left v hδ]
   rw [hN] at hE
   have hv1:=(B.qQ v (le_of_eq hve)).mp hE
   rw [← hve] at hv1; norm_cast at hv1; omega
 ·
  intro h1
  unfold jH; refine sum_eq_zero fun j _ => ?_
  split_ifs with h
  ·
   obtain ⟨v,hv⟩:=h.2
   have hN : (m - 3*j.1) / δ = v:=by rw [hv,mul_div_cancel_left v hδ]
   have hj:=le_trans h1 (iInf_le _ j)
   have hv1 : ((v+1:ℕ):ℕ∞)≤B.val (ff B k x j):=by
    by_cases hK : B.val (ff B k x j) = ⊤
    · rw [hK]; exact le_top
    ·
     obtain ⟨w,hw⟩:=ne_top_iff_exists.mp hK
     rw [← hw] at hj
     have hj' : m+1 ≤ δ * w+3*j.1:=by exact_mod_cast hj
     have hm' : m = δ * v+3*j.1:=by rw [← hv]; have:=h.1; omega
     have hM : δ * v < δ * w:=by omega
     rw [← hw]; exact_mod_cast succ_le_of_lt ((Nat.mul_lt_mul_left hδ).mp hM)
   rw [hN,(B.qQ v (le_trans (by exact_mod_cast le_succ v) hv1)).mpr hv1,map_zero,zero_mul]
  · rfl
lemma q3 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U) (k:ℕ) :
  ID (fu p U k):=by
 set δ:=fV p (k+1)
 have hδ : 0 < δ:=ka p (k+1) hp.out
 set π:=f4 p U k (fy p U)
 have hπ_comm : ∀ x : fu p U k,π * x=x * π:=fun x=>by
  obtain ⟨g,rfl⟩:=j2 p U k x
  exact congrArg fu.mk (congrArg Submodule.Quotient.mk (qc p g))
 obtain ⟨⟨err,hπδ,herr⟩,hπpow⟩:=lq B k
 have hL : ∀ (m:ℕ) {x y : fu p U k},(m:ℕ∞)≤gO B k x→(m:ℕ∞)≤gO B k y→((m+1:ℕ):ℕ∞)≤gO B k (x - y)→jH B k m x=jH B k m y:=by
  intro m x y hx hy hxy
  have h0:=(jp B k m (le_trans (by exact_mod_cast le_succ m) hxy)).mpr hxy
  have hT:=qn B k m (x:=x - y) (y:=y)
   (le_trans (by exact_mod_cast le_succ m) hxy) hy
  rw [sub_add_cancel,h0,zero_add] at hT; exact hT
 have hA : ∀ (a:IA p U) (v:ℕ) (ha : (v:ℕ∞)≤B.val a) (j:Fin δ),jH B k (δ * v+3*j.1) (f4 p U k (ft p U a) * π^j.1)=kf B.d δ (B.sym v a)*MvPolynomial.X none^j.1:=fun a v ha j=>by
  unfold jH
  refine (sum_eq_single j (fun l _ hne => ?_)
   (fun hnot=>absurd (mem_univ j) hnot)).trans ?_
  ·
   split_ifs
   · rw [jN,if_neg hne,B.v6,map_zero,zero_mul]
   · rfl
  ·
   have hR : 3*j.1 ≤ δ * v+3*j.1 ∧ δ ∣ (δ * v+3*j.1 - 3*j.1):=⟨by omega,⟨v,by omega⟩⟩
   rw [if_pos hR,Nat.add_sub_cancel,mul_div_cancel_left v hδ,jN,if_pos rfl]
 have hB : kf B.d δ (B.sym 3 (fa p U (-(p:ℤ_[p]))))=MvPolynomial.X none^δ:=by
  have heq : fa p U (-(p:ℤ_[p]))=((-1:ℤ_[p])*(p:ℤ_[p])^1)•fG p B.u 0:=by
   simp [fG,f1,fS p]
  have h3 : (3:ℕ)=3*1 + ∑ _j:Fin B.d,(0:ℕ):=by simp
  rw [heq,show (3:ℕ)=3*1 + ∑ j:Fin B.d,(0:Fin B.d→ℕ) j by simp,B.qU (-1) 1 (0:Fin B.d→ℕ),map_neg,map_one]
  have hle : ks 1 (0:Fin B.d→ℕ)=Finsupp.single none 1:=by
   ext o; cases o <;> simp [ks]
  have hH : monomial (Finsupp.single (none : Option (Fin B.d)) 1)
    (-1 : ZM p) = -(MvPolynomial.X none):=by
   rw [MvPolynomial.X,← map_neg (monomial (Finsupp.single none 1))]
  have hD : kf (p:=p) B.d δ (MvPolynomial.X none) = -(MvPolynomial.X none^δ):=by
   unfold kf; exact MvPolynomial.aeval_X _ none
  rw [hle,hH,map_neg,hD,neg_neg]
 have hC : ∀ (a b : IA p U) (v w:ℕ)
   (ha : (v:ℕ∞)≤B.val a) (hb : (w:ℕ∞)≤B.val b) (j₁ j₂:Fin δ),
   let z:=(f4 p U k (ft p U a) * π^j₁.1)*(f4 p U k (ft p U b) * π^j₂.1)
   let M:=(δ * v+3*j₁.1)+(δ * w+3*j₂.1)
   (M:ℕ∞)≤gO B k z ∧
   jH B k M z=(kf B.d δ (B.sym v a)*MvPolynomial.X none^j₁.1)*(kf B.d δ (B.sym w b)*MvPolynomial.X none^j₂.1):=by
  intro a b v w ha hb j₁ j₂
  have hP : (f4 p U k (ft p U a) * π^j₁.1)*(f4 p U k (ft p U b) * π^j₂.1)=f4 p U k (ft p U (a*b)) * π^(j₁.1+j₂.1):=by
   have hc:=((Commute.pow_left (hπ_comm (f4 p U k (ft p U b))) j₁.1).eq)
   calc
    _ = f4 p U k (ft p U a) *
       (π^j₁.1*f4 p U k (ft p U b)) * π^j₂.1:=by simp only [mul_assoc]
    _ = (f4 p U k (ft p U a)*f4 p U k (ft p U b)) *
       (π^j₁.1 * π^j₂.1):=by rw [hc]; simp only [mul_assoc]
    _ = _:=by rw [← map_mul,← map_mul,← pow_add]
  have hab : ((v+w:ℕ):ℕ∞)≤B.val (a*b):=by
   rw [B.val_mul]; exact_mod_cast add_le_add ha hb
  by_cases hlt : j₁.1+j₂.1 < δ
  ·
   let j:Fin δ:=⟨j₁.1+j₂.1,hlt⟩
   have hM : (δ * v+3*j₁.1)+(δ * w+3*j₂.1) = δ * (v+w)+3*j.1:=by
    dsimp [j]; ring
   refine ⟨?_,?_⟩
   ·
    rw [hP,hM]; change _ ≤ gO B k (_ * π^j.1)
    rw [kn]; push_cast; exact add_le_add (mul_le_mul' le_rfl hab) le_rfl
   ·
    rw [hP,hM]; change jH B k _ (_ * π^j.1) = _
    rw [hA (a*b) (v+w) hab j,B.va ha hb,map_mul]
    dsimp [j]; rw [pow_add]; ring
  ·
   let l:Fin δ:=⟨j₁.1+j₂.1 - δ,by have:=j₁.2; have:=j₂.2; omega⟩
   have hjl : j₁.1+j₂.1 = δ + l.1:=by dsimp [l]; omega
   have hM : (δ * v+3*j₁.1)+(δ * w+3*j₂.1) = δ * (3+(v+w))+3*l.1:=by
    calc
     (δ * v+3*j₁.1)+(δ * w+3*j₂.1) = δ * (v+w)+3*(j₁.1+j₂.1):=by ring
     _ = δ * (3+(v+w))+3*l.1:=by rw [hjl]; ring
   let c:=fa p U (-(p:ℤ_[p]))*(a*b)
   have hvc : ((3+(v+w):ℕ):ℕ∞)≤B.val c:=by
    have hv3 : ((3:ℕ):ℕ∞)≤B.val (fa p U (-(p:ℤ_[p]))):=by
     rw [show fa p U (-(p:ℤ_[p]))=(-(p:ℤ_[p]))•(1:IA p U) by
      rw [fS p,mul_one],B.v3,B.val_one,add_zero]
     exact mul_le_mul' le_rfl ((fd p 1 _).mpr (by simp))
    dsimp [c]; rw [B.val_mul]; exact_mod_cast add_le_add hv3 hab
   have hz2 : f4 p U k (ft p U (a*b)) * π^(j₁.1+j₂.1)=f4 p U k (ft p U c) * π^l.1+f4 p U k (ft p U (a*b))*(err * π^l.1):=by
    rw [hjl,pow_add,hπδ,add_mul,mul_add]
    congr 1
    have hzc : ft p U (a*b)*ft p U (fa p U (-(p:ℤ_[p])))=ft p U c:=by
     dsimp only [c]; rw [← map_mul,gk,map_mul]
    rw [← mul_assoc,← map_mul,hzc]
   have hJ : ((δ * (3+(v+w))+3*l.1:ℕ):ℕ∞)≤gO B k (f4 p U k (ft p U c) * π^l.1):=by
    rw [kn]; push_cast; exact add_le_add (mul_le_mul' le_rfl hvc) le_rfl
   have hK : ((δ * (3+(v+w))+3*l.1+1:ℕ):ℕ∞)≤gO B k (f4 p U k (ft p U (a*b))*(err * π^l.1)):=by
    refine le_trans ?_ (j4 B k (a*b) (err * π^l.1))
    calc
     ((δ * (3+(v+w))+3*l.1+1:ℕ):ℕ∞)
      ≤ (δ:ℕ∞)*((v+w:ℕ):ℕ∞)+((3 * δ + 3*l.1+3:ℕ):ℕ∞):=by
       exact_mod_cast (by nlinarith)
     _ ≤ _:=add_le_add (mul_le_mul' le_rfl hab) (herr l.1)
   have hN : ((δ * (3+(v+w))+3*l.1:ℕ):ℕ∞)≤gO B k (f4 p U k (ft p U c) * π^l.1+f4 p U k (ft p U (a*b))*(err * π^l.1)):=le_trans (le_min hJ (le_trans (by exact_mod_cast le_succ _) hK))
     (km B k _ _)
   refine ⟨by rw [hP,hz2,hM]; exact hN,?_⟩
   rw [hP,hz2,hM]
   rw [hL _ hN hJ (by rwa [add_sub_cancel_left]),hA c (3+(v+w)) hvc l]
   have hv3 : ((3:ℕ):ℕ∞)≤B.val (fa p U (-(p:ℤ_[p]))):=by
    rw [show fa p U (-(p:ℤ_[p]))=(-(p:ℤ_[p]))•(1:IA p U) by
     rw [fS p,mul_one],B.v3,B.val_one,add_zero]
    exact mul_le_mul' le_rfl ((fd p 1 _).mpr (by simp))
   dsimp only [c]
   rw [B.va hv3 hab,B.va ha hb,map_mul,map_mul,hB]
   have hW : (MvPolynomial.X (none : Option (Fin B.d)) :
     MP (Option (Fin B.d)) (ZM p))^δ * MvPolynomial.X none^l.1 =
     MvPolynomial.X none^j₁.1*MvPolynomial.X none^j₂.1:=by
    rw [← pow_add,← pow_add,hjl]
   calc
    MvPolynomial.X none^δ * (kf B.d δ (B.sym v a)*kf B.d δ (B.sym w b))*MvPolynomial.X none^l.1
     = kf B.d δ (B.sym v a)*kf B.d δ (B.sym w b)*(MvPolynomial.X none^δ * MvPolynomial.X none^l.1):=by ring
    _ = _:=by rw [hW]; ring
 have _ : Nontrivial (fu p U k):=⟨⟨1,0,fun h=>by
  have h1 : (1:fu p U k)=f4 p U k (ft p U 1) * π^(⟨0,hδ⟩:Fin δ).1:=by
   simp
  have hv:=congrArg (gO B k) h
  rw [h1,kn,B.val_one,mul_zero,zero_add,(gL B k 0).mpr rfl] at hv
  exact ENat.natCast_ne_top 0 hv⟩⟩
 suffices h : NoZeroDivisors (fu p U k) from @NoZeroDivisors.to_isDomain _ _ _ h
 refine ⟨fun {x y} hxy => ?_⟩
 by_contra hnot; push Not at hnot; obtain ⟨hx,hy⟩:=hnot
 obtain ⟨mx,hmx⟩:=ne_top_iff_exists.mp (mt (gL B k x).mp hx)
 obtain ⟨my,hmy⟩:=ne_top_iff_exists.mp (mt (gL B k y).mp hy)
 have hE : ∀ (S:FS (Fin δ)) (F:Fin δ → fu p U k) (m:ℕ),(∀ j∈S,(m:ℕ∞)≤gO B k (F j))→(m:ℕ∞)≤gO B k (∑ j∈S,F j)∧jH B k m (∑ j∈S,F j) = ∑ j∈S,jH B k m (F j):=fun S F m=>by
  classical
  refine induction_on S (fun _ => ⟨by
   simp [(gL B k 0).mpr rfl],
   by simp [jH,show ff B k 0=0 from by
    simpa using j6 B k 0,
    B.v6]⟩) fun j S hnot ih hF => ?_
  have ihS:=ih fun l hl=>hF l (Finset.mem_insert_of_mem hl)
  rw [sum_insert hnot]
  exact ⟨le_trans (le_min (hF j (by simp)) ihS.1) (km B k _ _),
   by rw [qn B k m (hF j (by simp)) ihS.1,ihS.2,sum_insert hnot]⟩
 have hO : ∀ (j₁ j₂:Fin δ),
   let t:=(f4 p U k (ft p U (ff B k x j₁)) * π^j₁.1)*(f4 p U k (ft p U (ff B k y j₂)) * π^j₂.1)
   ((mx+my:ℕ):ℕ∞)≤gO B k t ∧
   jH B k (mx+my) t=(if 3*j₁.1≤mx ∧ δ ∣ (mx - 3*j₁.1) then
     kf B.d δ (B.sym ((mx - 3*j₁.1) / δ) (ff B k x j₁))*MvPolynomial.X none^j₁.1 else 0) *
    (if 3*j₂.1≤my ∧ δ ∣ (my - 3*j₂.1) then
     kf B.d δ (B.sym ((my - 3*j₂.1) / δ) (ff B k y j₂))*MvPolynomial.X none^j₂.1 else 0):=fun j₁ j₂ => by
  by_cases h0 : ff B k x j₁ = 0 ∨ ff B k y j₂ = 0
  ·
   rcases h0 with h | h <;>
   ·
    simp only [h,map_zero,zero_mul,mul_zero,B.v6]
    exact ⟨by
     simp [(gL B k 0).mpr rfl],
     by split_ifs <;> simp [jH,show ff B k 0=0 from
      by simpa using j6 B k 0,B.v6]⟩
  ·
   push Not at h0
   obtain ⟨v,hv⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp h0.1)
   obtain ⟨w,hw⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp h0.2)
   have hvx : mx ≤ δ * v+3*j₁.1:=by
    have:=le_of_eq_of_le hmx (iInf_le (fun j:Fin δ =>
     (δ:ℕ∞)*B.val (ff B k x j)+((3*j.1:ℕ):ℕ∞)) j₁)
    rw [← hv] at this; exact_mod_cast this
   have hwy : my ≤ δ * w+3*j₂.1:=by
    have:=le_of_eq_of_le hmy (iInf_le (fun j:Fin δ =>
     (δ:ℕ∞)*B.val (ff B k y j)+((3*j.1:ℕ):ℕ∞)) j₂)
    rw [← hw] at this; exact_mod_cast this
   obtain ⟨htv,hts⟩:=hC _ _ v w (le_of_eq hv) (le_of_eq hw) j₁ j₂
   have hge : ((mx+my:ℕ):ℕ∞)≤gO B k _:=le_trans (by exact_mod_cast add_le_add hvx hwy) htv
   refine ⟨hge,?_⟩
   by_cases heq : mx = δ * v+3*j₁.1∧my = δ * w+3*j₂.1
   ·
    have hc1 : 3*j₁.1≤mx ∧ δ ∣ (mx - 3*j₁.1):=⟨by omega,⟨v,by omega⟩⟩
    have hc2 : 3*j₂.1≤my ∧ δ ∣ (my - 3*j₂.1):=⟨by omega,⟨w,by omega⟩⟩
    have hd1 : (mx - 3*j₁.1) / δ = v:=by
     rw [show mx - 3*j₁.1 = δ * v by omega,mul_div_cancel_left v hδ]
    have hd2 : (my - 3*j₂.1) / δ = w:=by
     rw [show my - 3*j₂.1 = δ * w by omega,mul_div_cancel_left w hδ]
    rw [if_pos hc1,if_pos hc2,hd1,hd2]
    convert hts using 2; omega
   ·
    have hgt : ((mx+my+1:ℕ):ℕ∞)≤gO B k _:=le_trans (by exact_mod_cast (by
      omega : mx+my+1 ≤
      (δ * v+3*j₁.1)+(δ * w+3*j₂.1))) htv
    rw [(jp B k (mx+my) hge).mpr hgt]; symm
    by_cases he1 : mx = δ * v+3*j₁.1
    ·
     have hV : my < δ * w+3*j₂.1:=by omega
     split_ifs with hc1 hc2
     ·
      obtain ⟨q,hq⟩:=hc2.2
      have hS : (my - 3*j₂.1) / δ = q:=by rw [hq,mul_div_cancel_left q hδ]
      have hqw : q+1≤w:=succ_le_of_lt ((Nat.mul_lt_mul_left hδ).mp (by omega))
      have hQ:=(B.qQ q (by rw [← hw]; exact_mod_cast (by omega : q≤w))).mpr
       (by rw [← hw]; exact_mod_cast hqw)
      rw [hS,hQ,map_zero,zero_mul,mul_zero]
     · exact mul_zero _
     · exact zero_mul _
     · exact zero_mul _
    ·
     have hX : mx < δ * v+3*j₁.1:=by omega
     have h10 : (if 3*j₁.1≤mx ∧ δ ∣ (mx - 3*j₁.1) then
       kf B.d δ (B.sym ((mx - 3*j₁.1) / δ) (ff B k x j₁))*MvPolynomial.X none^j₁.1 else 0)=0:=by
      split_ifs with hc1
      ·
       obtain ⟨q,hq⟩:=hc1.2
       have hS : (mx - 3*j₁.1) / δ = q:=by rw [hq,mul_div_cancel_left q hδ]
       have hqv : q+1≤v:=succ_le_of_lt ((Nat.mul_lt_mul_left hδ).mp (by omega))
       have hQ:=(B.qQ q (by rw [← hv]; exact_mod_cast (by omega : q≤v))).mpr
        (by rw [← hv]; exact_mod_cast hqv)
       rw [hS,hQ,map_zero,zero_mul]
      · rfl
     rw [h10,zero_mul]
 have hG : jH B k (mx+my) (x*y)=jH B k mx x*jH B k my y:=by
  have hI : x*y = ∑ j₁:Fin δ,∑ j₂:Fin δ,(f4 p U k (ft p U (ff B k x j₁)) * π^j₁.1)*(f4 p U k (ft p U (ff B k y j₂)) * π^j₂.1):=by
   conv_lhs=>rw [je B k x,je B k y]
   rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
  rw [hI,(hE univ _ (mx+my) fun j₁ _ =>
   (hE univ _ (mx+my) fun j₂ _ => (hO j₁ j₂).1).1).2]
  unfold jH; rw [sum_mul]
  refine sum_congr rfl fun j₁ _ => ?_
  have hs2:=(hE univ (fun j₂:Fin δ =>
   (f4 p U k (ft p U (ff B k x j₁)) * π^j₁.1)*(f4 p U k (ft p U (ff B k y j₂)) * π^j₂.1))
   (mx+my) fun j₂ _ => (hO j₁ j₂).1).2
  refine hs2.trans ?_
  rw [mul_sum]
  exact sum_congr rfl fun j₂ _ => (hO j₁ j₂).2
 have hsx : jH B k mx x≠0:=fun h0=>by
  have:=(jp B k mx (le_of_eq hmx)).mp h0
  rw [← hmx] at this; norm_cast at this; omega
 have hsy : jH B k my y≠0:=fun h0=>by
  have:=(jp B k my (le_of_eq hmy)).mp h0
  rw [← hmy] at this; norm_cast at this; omega
 have hU : jH B k (mx+my) (x*y)=0:=by
  rw [hxy]; exact (jp B k (mx+my) (by simp [(gL B k 0).mpr rfl])).mpr
   (by simp [(gL B k 0).mpr rfl])
 exact mul_ne_zero hsx hsy (hG.symm.trans hU)
lemma l7 {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  {g:IA p (ULift.{u} (ZG p)×U)} (hg : g≠0) :
  ∃ Ng:ℕ,∀ k:ℕ,Ng≤k+1→f4 p U k g≠0:=by
 classical
 have hD : ∃ t:ℕ,∃ i:ℕ,B.val (fE B g i)=(t:ℕ∞):=by
  have:=mt (kL B g).mpr hg; push Not at this
  obtain ⟨i,hi⟩:=this
  obtain ⟨t,ht⟩:=ne_top_iff_exists.mp (mt (B.qT _).mp hi)
  exact ⟨t,i,ht.symm⟩
 let t:=Nat.find hD
 have hA : ∃ i:ℕ,B.val (fE B g i)=(t:ℕ∞):=Nat.find_spec hD
 have hB : ∀ i:ℕ,(t:ℕ∞)≤B.val (fE B g i):=fun i=>by
  by_cases hv : B.val (fE B g i) = ⊤
  · rw [hv]; exact le_top
  ·
   obtain ⟨v,hve⟩:=ne_top_iff_exists.mp hv
   rw [← hve]; exact_mod_cast Nat.find_min' hD ⟨i,hve.symm⟩
 let i₀:=Nat.find hA
 have hi₀ : B.val (fE B g i₀)=(t:ℕ∞):=Nat.find_spec hA
 have hi₀_min : ∀ i < i₀,((t+1:ℕ):ℕ∞)≤B.val (fE B g i):=fun i hi=>by
  have hge:=hB i
  have hne : B.val (fE B g i)≠(t:ℕ∞):=fun he=>Nat.find_min hA hi he
  cases hb : B.val (fE B g i) with
  | top=>exact le_top
  | coe v =>
   rw [hb] at hge hne; norm_cast at hge hne ⊢; omega
 refine ⟨3*i₀ + 2,fun k hk => ?_⟩
 set δ:=fV p (k+1)
 have hδ_gt : 3*i₀ < δ:=by
  have h2k : k+1≤2^k:=succ_le_of_lt Nat.lt_two_pow_self
  have hpk : 2^k ≤ δ:=by
   change 2^k≤(p - 1)*p^k
   have h1 : 1≤p - 1:=Nat.sub_pos_of_lt hp.out.one_lt
   simpa using Nat.mul_le_mul h1 (Nat.pow_le_pow_left hp.out.two_le k)
  omega
 have hi₀_δ : i₀ < δ:=by omega
 set π:=f4 p U k (fy p U)
 obtain ⟨_,hπpow⟩:=lq B k
 let M:=δ * t+3*i₀
 let K:=M+1
 have hi₀_K : i₀ < K:=by omega
 have hC:=congrArg (f4 p U k) (qm B K g)
 simp only [map_add,map_mul,map_pow,map_sum] at hC
 let x₀:=f4 p U k (ft p U (fE B g i₀)) * π^i₀
 have hx₀ : gO B k x₀ = (M:ℕ∞):=by
  change gO B k (_ * π^(⟨i₀,hi₀_δ⟩:Fin δ).1) = _
  rw [kn,hi₀]; exact_mod_cast rfl
 let rest:=f4 p U k (lf B K g) * π^K + ∑ j∈(univ : FS (Fin K)).erase ⟨i₀,hi₀_K⟩,f4 p U k (ft p U (fE B g j.1)) * π^j.1
 have hE : f4 p U k g=x₀ + rest:=by
  rw [hC]
  have:=(Finset.add_sum_erase (univ : FS (Fin K))
   (fun j:Fin K=>f4 p U k (ft p U (fE B g j.1)) * π^j.1)
   (mem_univ ⟨i₀,hi₀_K⟩)).symm
  rw [this]; dsimp only [x₀,rest]; abel
 have hmul_πK : ((M+1:ℕ):ℕ∞)≤gO B k (f4 p U k (lf B K g) * π^K):=by
  conv_rhs=>rw [je B k (f4 p U k (lf B K g)),sum_mul]
  refine kR B k _ _ _ fun j _ => ?_
  rw [mul_assoc,← pow_add]
  refine le_trans ?_ (j4 B k _ _)
  calc
   ((M+1:ℕ):ℕ∞)≤0+((3*(j.1+K):ℕ):ℕ∞):=by exact_mod_cast (by omega)
   _ ≤ _:=add_le_add (OrderBot.bot_le _) (hπpow (j.1+K))
 have hrest : ((M+1:ℕ):ℕ∞)≤gO B k rest:=by
  refine le_trans (le_min hmul_πK ?_) (km B k _ _)
  refine kR B k _ _ _ fun j hj => ?_
  have hF : j.1≠i₀:=fun h=>(Finset.mem_erase.mp hj).1 (Fin.ext h)
  refine le_trans ?_ (j4 B k _ _)
  rcases lt_or_gt_of_ne hF with hlt | hgt
  ·
   calc
    ((M+1:ℕ):ℕ∞)
     ≤ (δ:ℕ∞)*((t+1:ℕ):ℕ∞)+((3*j.1:ℕ):ℕ∞):=by
      exact_mod_cast (by dsimp [M]; nlinarith)
    _ ≤ _:=add_le_add (mul_le_mul' le_rfl (hi₀_min j.1 hlt)) (hπpow j.1)
  ·
   calc
    ((M+1:ℕ):ℕ∞)
     ≤ (δ:ℕ∞)*(t:ℕ∞)+((3*j.1:ℕ):ℕ∞):=by
      exact_mod_cast (by dsimp [M]; omega)
    _ ≤ _:=add_le_add (mul_le_mul' le_rfl (hB j.1)) (hπpow j.1)
 intro hg0
 have hxr : x₀ = -rest:=eq_neg_of_add_eq_zero_left (hE.symm.trans hg0)
 have h1 : ((M+1:ℕ):ℕ∞)≤(M:ℕ∞):=by rwa [← qE B k rest,← hxr,hx₀] at hrest
 exact absurd (ENat.natCast_le_natCast.mp h1) (by omega)
lemma zL {p:ℕ} [Fact p.Prime] {U:Type u} [Gp U] [TS U] [TG U] (B:f0 p U)
  [ID (IA p U)] [OreSet (NZ (IA p U))] (k:ℕ) :
  ∀ g : IA p (ULift.{u} (ZG p)×U),f4 p U k g≠0→∀ h : IA p (ULift.{u} (ZG p)×U),
  ∃ (s:NZ (IA p U)) (y z : IA p (ULift.{u} (ZG p)×U)),ft p U s.1*h=y*g+z*fm p U (fo p (k+1)):=by
 classical
 let RU:=IA p U
 let RHU:=IA p (ULift.{u} (ZG p)×U)
 let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
 let _ : Md RHU (fu p U k):=compHom (fu p U k) (f4 p U k)
 let _ : Md RU (fu p U k):=restrictU p U (fu p U k)
 have hQ_RHU : MF RHU (fu p U k):=of_surjective
   ({ toFun:=f4 p U k,map_add':=map_add _,map_smul':=map_mul _ } :
     RHU →ₗ[RHU] fu p U k)
   (j2 p U k)
 have _ : MF RU (fu p U k):=jm B (g4 p (k+1)) hQ_RHU 1 fun x=>by
   obtain ⟨r,rfl⟩:=j2 p U k x
   rw [pow_one]; change f4 p U k (fm p U (fo p (k+1))*r)=0
   exact (jK p U k _).mpr ⟨r,gS p _ r⟩
 have _ : ID (fu p U k):=q3 B k
 have _ : MF (OL (NZ RU) RU)
   (OL (NZ RU) (fu p U k)):=fU
 have hD : ∀ (g:RHU),f4 p U k g≠0 → ∀ h : RHU,∃ (s:NZ RU) (y z : RHU),ft p U s.1*h=y*g+z*fm p U (fo p (k+1)):=fun g hg0 h=>by
  let rmul : fu p U k →ₗ[RU] fu p U k :=
   {
     toFun:=fun x=>x*f4 p U k g
     map_add':=fun x y=>add_mul x y _
     map_smul':=fun r x=>by
      change f4 p U k (ft p U r)*x * _ = f4 p U k (ft p U r)*(x * _)
      exact mul_assoc _ _ _ }
  have hJ : Injective (fX rmul):=fun z₁ z₂ hz=>by
   have h0 : fX (S:=NZ RU) rmul (z₁ - z₂)=0:=by rw [map_sub,hz,sub_self]
   refine sub_eq_zero.mp (ind (fun x s hxs => ?_) (z₁ - z₂) h0)
   obtain ⟨t,ht⟩:=(fD (fun s=>s.2) (rmul x) s).mp hxs
   have htx : rmul (t.1•x)=0:=by rw [map_smul]; exact ht
   have h0x : t.1•x=0:=(mul_eq_zero.mp htx).resolve_right hg0
   exact (fD (fun s=>s.2) x s).mpr ⟨t,h0x⟩
  have hF : Surjective (fX (R:=RU) (S:=NZ RU) rmul):=by
   let D:=OL (NZ RU) RU
   let _ : DR D:=divisionRingOreDomain RU
   let L:=LinearMap.range (fX (R:=RU) (S:=NZ RU) rmul)
   have _ : MF D (OL (NZ RU) (fu p U k)):=fU (R:=RU) (S:=NZ RU) (M:=fu p U k)
   have hfr:=finrank_range_of_inj hJ
   have hq:=finrank_quotient_add_finrank L
   have h0 : finrank D (OL (NZ RU) (fu p U k)⧸L)=0:=Nat.add_right_cancel (hq.trans (by rw [hfr,zero_add]))
   intro y
   have hm : Submodule.Quotient.mk (p:=L) y=0:=@Subsingleton.elim _ (finrank_zero_iff.mp h0) _ _
   exact LinearMap.mem_range.mp ((mk_eq_zero L).mp hm)
  obtain ⟨w,hw⟩:=hF (f4 p U k h /ₒ (1:NZ RU))
  refine ind (fun x s hws => ?_) w hw
  obtain ⟨y,rfl⟩:=j2 p U k x
  rw [gw] at hws
  have h1:=congrArg ((s.1 /ₒ (1:NZ RU) :
   OL (NZ RU) RU) • ·) hws
  have hB : (s.1 /ₒ (1:NZ RU))•(rmul (f4 p U k y) /ₒ s)=rmul (f4 p U k y) /ₒ 1:=by
   rw [oreDiv_smul_oreDiv]
   have he:=ore_eq s.1 s
   have hne:=mul_right_cancel₀ (ne_zero s.2) he.symm
   have hex:=(expand' (rmul (f4 p U k y)) (1:NZ RU)
     (oreDenom s.1 s)).symm
   rw [smul_def,← hne] at hex
   simpa only [mul_one] using hex
  have hI : (s.1 /ₒ (1:NZ RU)) •
     (f4 p U k h /ₒ (1:NZ RU)) =
     (s.1•f4 p U k h) /ₒ 1:=by
   rw [oreDiv_smul_oreDiv]
   have he:=ore_eq s.1 (1:NZ RU)
   simp only [coe_one,mul_one] at he
   have hex:=(expand' (s.1•f4 p U k h) (1:NZ RU)
     (oreDenom s.1 1)).symm
   rw [smul_def,← mul_smul,he] at hex
   simpa only [mul_one] using hex
  rw [hB,hI] at h1
  have hE : ((s.1•f4 p U k h - rmul (f4 p U k y)) /ₒ
     (1:NZ RU))=0:=by
   rw [sub_eq_add_neg,← add_oreDiv,← h1]
   change _ + (-(rmul (f4 p U k y))) /ₒ 1=0
   rw [add_oreDiv,add_neg_cancel,zero_oreDiv]
  obtain ⟨t,ht⟩:=(fD (fun u=>u.2) _ _).mp hE
  rw [smul_sub,← mul_smul,sub_eq_zero] at ht
  have hC : f4 p U k (ft p U (t*s).1*h)=f4 p U k (ft p U t.1*y*g):=by
   have hL : (t.1*s.1)•f4 p U k h=f4 p U k (ft p U (t*s).1*h):=by
     change f4 p U k (ft p U (t.1*s.1))*f4 p U k h = _
     rw [← map_mul]; rfl
   have hR : t.1•rmul (f4 p U k y)=f4 p U k (ft p U t.1*y*g):=by
     change f4 p U k (ft p U t.1)*(f4 p U k y*f4 p U k g) = _
     rw [← map_mul,← map_mul,mul_assoc]
   exact hL.symm.trans (ht.trans hR)
  obtain ⟨z,hz⟩:=(gX p k _).mp
   ((Submodule.Quotient.eq _).mp (congrArg fu.raw hC))
  exact ⟨t*s,ft p U t.1*y,z,eq_add_of_sub_eq' hz⟩
 exact hD
lemma ln {p:ℕ} [hp:Fact p.Prime] {U:Type u} [Gp U]
  [TS U] [TG U] (B:f0 p U)
  [ID (IA p U)] [OreSet (NZ (IA p U))]
  (Q:Type v) [AG Q] [Md (IA p (ULift.{u} (ZG p)×U)) Q]
  (hQ : MF (IA p (ULift.{u} (ZG p)×U)) Q)
  (htors : ∀ q : Q,∃ g : NZ (IA p (ULift.{u} (ZG p)×U)),g.1•q=0) :
  ∃ N₁:ℕ,∀ n:ℕ,N₁ ≤ n→(letI:=restrictU p U (fg p U Q (fo p n))
    j3 B (fg p U Q (fo p n))=0):=by
 classical
 let RU:=IA p U
 let RHU:=IA p (ULift.{u} (ZG p)×U)
 have _ : ID RHU:=gY p B.vb.hU
 let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
 obtain ⟨G,hG⟩:=hQ.fg_top
 have hNg : ∀ q : Q,∃ (g:RHU) (Ng:ℕ),g≠0∧g•q=0 ∧ ∀ k:ℕ,Ng≤k+1→f4 p U k g≠0:=fun q=>by
  obtain ⟨g,hg⟩:=htors q
  obtain ⟨Ng,hN⟩:=l7 B (ne_zero g.2)
  exact ⟨g.1,Ng,ne_zero g.2,hg,hN⟩
 choose gOf NgOf _ hgAnn hgNe using hNg
 let N₁:=G.sup NgOf+1
 refine ⟨N₁,fun n hn => ?_⟩
 obtain ⟨k,rfl⟩ : ∃ k,n=k+1:=⟨n - 1,by omega⟩
 let MQ:=fg p U Q (fo p (k+1))
 let _ : Md RU MQ:=restrictU p U MQ
 have hA : ∀ z : MQ,∃ s : NZ RU,ft p U s.1•z=0:=fun z=>by
  obtain ⟨q,rfl⟩:=sS _ z
  have hqm : q∈Submodule.span RHU (G:Set Q):=hG ▸ mem_top
  have hall : ∀ q'∈Submodule.span RHU (G:Set Q),∀ h : RHU,∃ s : NZ RU,ft p U s.1•Submodule.Quotient.mk (p:=gZ p U Q (fo p (k+1))) (h•q')=0 :=
   fun q' hq'=>span_induction
     (fun q₀ hq₀ h=>by
      have hle : NgOf q₀ ≤ k+1:=le_trans (Finset.le_sup hq₀) (le_trans (le_succ _) hn)
      obtain ⟨s,y,z,hsz⟩:=zL B k (gOf q₀) (hgNe q₀ k hle) h
      refine ⟨s,(mk_eq_zero _).mpr ⟨z•q₀,?_⟩⟩
      change fm p U (fo p (k+1))•(z•q₀)=(ft p U s.1)•(h•q₀)
      rw [← mul_smul (ft p U s.1) h q₀,hsz,add_smul,mul_smul,hgAnn q₀,smul_zero,zero_add,← mul_smul,gS,mul_smul])
     (fun _ => ⟨1,by simp⟩)
     (fun a b _ _ ha hb h=>by
      obtain ⟨s₁,hs₁⟩:=ha h; obtain ⟨s₂,hs₂⟩:=hb h
      let d:=oreDenom s₁.1 s₂
      let c:=oreNum s₁.1 s₂
      have he : d.1*s₁.1=c*s₂.1:=ore_eq s₁.1 s₂
      refine ⟨d*s₁,?_⟩
      change ft p U (d*s₁).1•Submodule.Quotient.mk (p:=gZ p U Q (fo p (k+1)))
       (h•(a+b))=0
      have ha0 : ft p U (d.1*s₁.1) •
        Submodule.Quotient.mk (p:=gZ p U Q (fo p (k+1))) (h•a)=0:=by
       rw [map_mul,mul_smul]; exact (congrArg (ft p U d.1 • ·) hs₁).trans (smul_zero _)
      have hb0 : ft p U (c*s₂.1) •
        Submodule.Quotient.mk (p:=gZ p U Q (fo p (k+1))) (h•b)=0:=by
       rw [map_mul,mul_smul]; exact (congrArg (ft p U c • ·) hs₂).trans (smul_zero _)
      rw [smul_add,mk_add,smul_add,coe_mul,ha0,zero_add,he,hb0])
     (fun a q' _ hq' h=>by rw [← mul_smul]; exact hq' (h*a)) hq'
  simpa using hall q hqm 1
 have hH : Subsingleton (OL (NZ RU)
   (fg p U Q (fo p (k+1)))) :=
  subsingleton_of_forall_eq 0 fun w=>ind (fun z s =>
   (fD (fun t=>t.2) z s).mpr (hA z)) w
 exact finrank_zero_of_subsingleton
lemma zC {p:ℕ} [Fact p.Prime] {K:Type u} [Gp K] [TS K] [TG K] (hK : PG p K)
  (U:SG K) [hUn : U.Normal] (hUo : IsOpen (U:Set K)) (B:f0 p U)
  [ID (IA p U)] [IsNoetherianRing (IA p U)] [OreSet (NZ (IA p U))]
  (hmax : ∀ g : K,g ∉ U → ∃ i:Fin B.d,(⟨g*(B.u i).1*g⁻¹ * (B.u i).1⁻¹,U.mul_mem (hUn.conj_mem _ (B.u i).2 g) (U.inv_mem (B.u i).2)⟩ : U) ∉
      lowerPSeries p U (gc p))
  (M:Type v) [AG M] [Md (IA p (ULift.{u} (ZG p)×K)) M]
  (hM_HU : letI : Md (IA p (ULift.{u} (ZG p)×U)) M:=compHom M (ku p U)
    MF (IA p (ULift.{u} (ZG p)×U)) M) (n t:ℕ) :
  (letI:=coinvariantsModule p K n M
   HasIwasawaRank p K (coinvariants p K n M) t) ↔
  (letI : Md (IA p (ULift.{u} (ZG p)×U)) M:=compHom M (ku p U)
   letI:=restrictU p U (fg p U M (fb p n))
   j3 B (fg p U M (fb p n))) = Nat.card (K⧸U)*t:=by
 let RU:=IA p U
 let RHU:=IA p (ULift.{u} (ZG p)×U)
 let _ : DR (OL (NZ RU) RU):=divisionRingOreDomain RU
 let _ : Md RHU M:=compHom M (ku p U)
 have _ : MF RHU M:=hM_HU
 let _ : Md (IA p K) (coinvariants p K n M):=coinvariantsModule p K n M
 obtain ⟨eqv⟩:=kW p hK U n M
 let _ : Md RU (coinvariants p K n M):=compHom (coinvariants p K n M) (fs p U)
 let _ : Md RU (fg p U M (fb p n)):=restrictU p U (fg p U M (fb p n))
 have _ : MF RU (fg p U M (fb p n)):=gG B (jI p n) hM_HU
 have hfc : MF RU (coinvariants p K n M):=equiv eqv.symm
 let locEqv : OL (NZ RU) (coinvariants p K n M) ≃ₗ[OL (NZ RU) RU] OL (NZ RU) (fg p U M (fb p n)):=jJ eqv
 rw [k9 p hK U hUo B hmax _ hfc t]
 exact Iff.of_eq (congrArg (· = Nat.card (K⧸U)*t) locEqv.finrank_eq)
end TorsionFreeLie
end
end MO353949

theorem OMA.solution : type_of% @OMA.S_mo_353949.main := by
  intro p hp K _ _ _ hK htf _hnc M _ _ hM r ⟨N₀, hN₀⟩
  open OMA.S_mo_353949 MO353949 in
  obtain ⟨U, hUn, hUo, B, hmax⟩ := lk p hK htf
  let _ : U.Normal := hUn
  let RU := IwasawaAlg p U
  let RHU := IwasawaAlg p (ULift (ZpGroup p) × U)
  have _ : IsDomain RU := gY p B.hU
  have _ : IsNoetherianRing RU := fT p B.hU
  let _ : OreLocalization.OreSet (nonZeroDivisors RU) := oreSetOfNoetherianDomain RU
  let _ : DivisionRing (OreLocalization (nonZeroDivisors RU) RU) := divisionRingOreDomain RU
  have _ : IsDomain RHU := gY p B.vb.hU
  have _ : IsNoetherianRing RHU := fT p B.vb.hU
  let _ : OreLocalization.OreSet (nonZeroDivisors RHU) := oreSetOfNoetherianDomain RHU
  let _ : DivisionRing (OreLocalization (nonZeroDivisors RHU) RHU) := divisionRingOreDomain RHU
  have hM_HU : (letI : Module RHU M := Module.compHom M (ku p U); Module.Finite RHU M) :=
    lC p hK.1 U hUo hM
  let _ : Module RHU M := Module.compHom M (ku p U)
  have _ : Module.Finite RHU M := hM_HU
  let idx:ℕ := Nat.card (K ⧸ U)
  let s:ℕ → ℕ := fun n =>
    letI := restrictU p U (fg p U M (fo p n))
    j3 B (fg p U M (fo p n))
  let w:ℕ → ℕ := fun n =>
    letI := restrictU p U (fg p U M (fb p n))
    j3 B (fg p U M (fb p n))
  have hcoinv_iff : ∀ (n t:ℕ),
      (letI := coinvariantsModule p K n M
       HasIwasawaRank p K (coinvariants p K n M) t) ↔ w n = idx * t :=
    zC hK.1 U hUo B hmax M hM_HU
  have hw_sum : ∀ n:ℕ, w n = ∑ k ∈ Finset.range (n + 1), s k :=
    ll B M hM_HU
  have hw_high : ∀ n:ℕ, N₀ ≤ n → w n = idx * (p ^ n * r) := fun n hn =>
    (hcoinv_iff n (p ^ n * r)).mp (hN₀ n hn)
  let r₀ := Module.finrank (OreLocalization (nonZeroDivisors RHU) RHU)
    (OreLocalization (nonZeroDivisors RHU) M)
  obtain ⟨φ, hφ, htors⟩ := kI (R := RHU) (M := M)
  let Q := M ⧸ LinearMap.range φ
  have hQfin : Module.Finite RHU Q :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hs_ge : ∀ k:ℕ, fV p k * r₀ ≤ s k := fun k =>
    (k7 B hM_HU φ hφ (g4 p k)).1
  obtain ⟨N₂, hN₂⟩ := lm B Q hQfin
  obtain ⟨N₁, hN₁⟩ := ln B Q hQfin htors
  let Nstar:ℕ := max (N₀ + 1) (max N₁ (N₂ + 1))
  have hs_star : s Nstar = fV p Nstar * r₀ :=
    (k7 B hM_HU φ hφ (g4 p Nstar)).2
      (hN₂ Nstar (by omega)) (hN₁ Nstar (by omega))
  have hs_star2 : s Nstar = fV p Nstar * (idx * r) := by
    obtain ⟨m, hm⟩ : ∃ m, Nstar = m + 1 := ⟨Nstar - 1, by omega⟩
    have h1 := hw_sum (m + 1)
    rw [Finset.sum_range_succ, ← hw_sum m, hw_high (m + 1) (by omega), hw_high m (by omega)] at h1
    rw [hm]
    have hdeg : p ^ (m + 1) = p ^ m + fV p (m + 1) := by
      have hcs := lQ p (m + 1) hp.out
      rw [Finset.sum_range_succ, lQ p m hp.out] at hcs; exact hcs.symm
    have : idx * (p ^ (m + 1) * r) = idx * (p ^ m * r) + fV p (m + 1) * (idx * r) := by
      rw [hdeg]; ring
    omega
  have hr₀ : r₀ = idx * r :=
    Nat.eq_of_mul_eq_mul_left (ka p Nstar hp.out) (hs_star.symm.trans hs_star2)
  have hsum_eq : ∑ k ∈ Finset.range (N₀ + 1), s k =
      ∑ k ∈ Finset.range (N₀ + 1), fV p k * r₀ := by
    rw [← hw_sum N₀, hw_high N₀ le_rfl, ← Finset.sum_mul, lQ p N₀ hp.out, hr₀]; ring
  have hs0 : s 0 = fV p 0 * r₀ := by
    by_contra hne
    have hgt : fV p 0 * r₀ < s 0 := lt_of_le_of_ne (hs_ge 0) (Ne.symm hne)
    have hrest : ∑ k ∈ (Finset.range (N₀ + 1)).erase 0, fV p k * r₀ ≤
        ∑ k ∈ (Finset.range (N₀ + 1)).erase 0, s k :=
      Finset.sum_le_sum fun k _ => hs_ge k
    have h0m : (0:ℕ) ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (Nat.succ_pos N₀)
    have hl := (Finset.add_sum_erase (Finset.range (N₀ + 1)) (fun k => fV p k * r₀) h0m).symm
    have hu := (Finset.add_sum_erase (Finset.range (N₀ + 1)) s h0m).symm
    omega
  refine (hcoinv_iff 0 r).mpr ?_
  have hw0 : w 0 = s 0 := by rw [hw_sum 0, Finset.sum_range_one]
  rw [hw0, hs0, hr₀]; simp [fV]

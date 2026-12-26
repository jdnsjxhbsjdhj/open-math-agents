import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1

namespace Sextuple
open Finset Filter Set
open scoped Topology
open Real (rpow_add rpow_mul rpow_natCast rpow_neg rpow_one one_le_rpow rpow_le_rpow rpow_le_rpow_of_exponent_le rpow_pos_of_pos rpow_nonneg mul_rpow div_rpow log_le_log log_pow log_rpow log_le_sub_one_of_pos log_two_gt_d9)
private abbrev E := ℝ
lemma card_dvd_in_Ioo_le (v H d:ℕ) (hd:0 < d) :
  (((Finset.Ioo 0 H).filter (fun j=>d∣v+j)).card:E)<=(H:E)/(d:E)+1:=by
 let S:=(Finset.Ioo 0 H).filter (fun j=>d∣v+j)
 by_cases hne:S.Nonempty
 ·
  let j0:=S.min' hne;have hj0_mem:j0∈S:=Finset.min'_mem S hne;have hj0_dvd:d∣v+j0:=(mem_filter.mp hj0_mem).2;let f:ℕ->ℕ:=fun j=>(j-j0)/d
  have hf_inj:Set.InjOn f S:=by
   intro a ha b hb heq;have ha_ge:j0<=a:=Finset.min'_le S a ha;have hb_ge:j0<=b:=Finset.min'_le S b hb
   have ha_dvd:d∣a-j0:=by
    have h1:d∣v+a:=(mem_filter.mp ha).2
    have:v+a=(v+j0)+(a-j0):=by omega
    exact (Nat.dvd_add_right hj0_dvd).mp (this ▸ h1)
   have hb_dvd:d∣b-j0:=by
    have h1:d∣v+b:=(mem_filter.mp hb).2
    have:v+b=(v+j0)+(b-j0):=by omega
    exact (Nat.dvd_add_right hj0_dvd).mp (this ▸ h1)
   have h1:d*f a=a-j0:=Nat.mul_div_cancel' ha_dvd;have h2:d*f b=b-j0:=Nat.mul_div_cancel' hb_dvd;rw [heq] at h1;omega
  have hf_sub:S.image f⊆Finset.range (H/d+1):=by
   intro y hy;rcases Finset.mem_image.mp hy with ⟨j,hj,rfl⟩;have hj_lt:j < H:=(Finset.mem_Ioo.mp (mem_filter.mp hj).1).2;rw [Finset.mem_range]
   have:(j-j0)/d<=H/d:=Nat.div_le_div_right (by omega)
   dsimp [f];omega
  have hcard:S.card<=H/d+1:=by
   calc
    S.card=(S.image f).card:=(Finset.card_image_iff.mpr hf_inj).symm
    _ <= (Finset.range (H/d+1)).card:=Finset.card_le_card hf_sub
    _ = H/d+1:=card_range _
  have hdR:(0:E) < (d:E):=by exact_mod_cast hd
  have hdiv:((H/d:ℕ):E)<=(H:E)/(d:E):=by
   rw [le_div_iff₀ hdR];exact_mod_cast Nat.div_mul_le_self H d
  have hcast:(S.card:E)<=((H/d:ℕ):E)+1:=by exact_mod_cast hcard
  linarith
 ·
  change (S.card:E)<=(H:E)/(d:E)+1;rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero];positivity
lemma exists_round_int_div (a b:ℤ) (hb:0 < b) :
  ∃ q:ℤ,|(q:E)*(b:E)-(a:E)| ≤ (b:E)/2:=by
 let r:ℤ:=a % b;let d:ℤ:=a/b;have hdiv:b*d+r=a:=Int.mul_ediv_add_emod a b;have hr0:0<=r:=Int.emod_nonneg a (ne_of_gt hb);have hrb:r < b:=Int.emod_lt_of_pos a hb
 by_cases hhalf:2*r<=b
 ·
  refine ⟨d,?_⟩
  have heq:(d:E)*(b:E)-(a:E)=-(r:E):=by
   have:(b:E)*(d:E)+(r:E)=(a:E):=by exact_mod_cast hdiv
   linarith
  rw [heq,abs_neg,abs_of_nonneg (by exact_mod_cast hr0)];have h2:2*(r:E)<=(b:E):=by exact_mod_cast hhalf
  linarith
 ·
  refine ⟨d+1,?_⟩
  have heq:((d+1:ℤ):E)*(b:E)-(a:E)=(b:E)-(r:E):=by
   have:(b:E)*(d:E)+(r:E)=(a:E):=by exact_mod_cast hdiv
   push_cast;linarith
  have hrbR:(r:E) < (b:E):=by exact_mod_cast hrb
  rw [heq,abs_of_nonneg (by linarith)];have h2:(b:E) < 2*(r:E):=by exact_mod_cast (lt_of_not_ge hhalf)
  linarith
lemma eq_of_nat_lt_of_dvd_sub {M i i':ℕ} (hi:i < M) (hi':i' < M)
  (hdvd:(M:ℤ)∣((i:ℤ)-(i':ℤ))):i=i':=by
 obtain ⟨k,hk⟩:=hdvd
 have hk0:k=0:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have:k<=-1:=by omega
   have:(M:ℤ)*k<=-(M:ℤ):=by nlinarith
   omega
  ·
   have:1<=k:=by omega
   have:(M:ℤ)<=(M:ℤ)*k:=by nlinarith
   omega
 rw [hk0,mul_zero] at hk;omega
lemma card_int_congr_interval (c r m:ℤ) (hm:0 < m) (hcop:IsCoprime c m)
  (lo hi:E) (hlo:lo<=hi) :
  (((Finset.Icc ⌊lo⌋ ⌈hi⌉).filter (fun z:ℤ=>m∣c*z-r)).card:E) ≤ (hi-lo)/(m:E)+3:=by
 let S:=(Finset.Icc ⌊lo⌋ ⌈hi⌉).filter (fun z:ℤ=>m∣c*z-r);change (S.card:E)<=(hi-lo)/(m:E)+3
 by_cases hne:S.Nonempty
 ·
  obtain ⟨z0,hz0⟩:=hne;have hz0_dvd:m∣c*z0-r:=(mem_filter.mp hz0).2
  have hstep:∀ z∈S,m∣z-z0:=by
   intro z hz;have hzd:m∣c*z-r:=(mem_filter.mp hz).2
   have hdiff:m∣c*(z-z0):=by
    have:c*(z-z0)=(c*z-r)-(c*z0-r):=by ring
    rw [this];exact dvd_sub hzd hz0_dvd
   exact hcop.symm.dvd_of_dvd_mul_left hdiff
  let zmin:=S.min' ⟨z0,hz0⟩;have hzmin_mem:zmin∈S:=Finset.min'_mem S _;have hlo_min:⌊lo⌋<=zmin:=(Finset.mem_Icc.mp (mem_filter.mp hzmin_mem).1).1;let g:ℤ->ℕ:=fun z=>((z-zmin)/m).toNat
  have hg_inj:Set.InjOn g (S:Set ℤ):=by
   intro x hx y hy hxy;have hxge:zmin<=x:=Finset.min'_le S x hx;have hyge:zmin<=y:=Finset.min'_le S y hy
   have hdx:m∣x-zmin:=by
    have:x-zmin=(x-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (hstep x hx) (hstep zmin hzmin_mem)
   have hdy:m∣y-zmin:=by
    have:y-zmin=(y-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (hstep y hy) (hstep zmin hzmin_mem)
   obtain ⟨kx,hkx⟩:=hdx;obtain ⟨ky,hky⟩:=hdy;have hkx0:0<=kx:=by nlinarith
   have hky0:0<=ky:=by nlinarith
   have hgx:g x=kx.toNat:=by dsimp [g];rw [hkx,Int.mul_ediv_cancel_left _ (ne_of_gt hm)]
   have hgy:g y=ky.toNat:=by dsimp [g];rw [hky,Int.mul_ediv_cancel_left _ (ne_of_gt hm)]
   rw [hgx,hgy] at hxy;have hkeq:kx=ky:=by omega
   rw [hkeq] at hkx;omega
  have hhi_max:∀ z∈S,(g z:E)<=(hi-lo)/(m:E)+2:=by
   intro z hz;have hzge:zmin<=z:=Finset.min'_le S z hz;have hzhi:z<=⌈hi⌉:=(Finset.mem_Icc.mp (mem_filter.mp hz).1).2
   have hdx:m∣z-zmin:=by
    have:z-zmin=(z-z0)-(zmin-z0):=by ring
    rw [this];exact dvd_sub (hstep z hz) (hstep zmin hzmin_mem)
   obtain ⟨k,hk⟩:=hdx;have hk0:0<=k:=by nlinarith
   have hgz:g z=k.toNat:=by dsimp [g];rw [hk,Int.mul_ediv_cancel_left _ (ne_of_gt hm)]
   rw [hgz];have hkR:((k.toNat:ℕ):E)=(k:E):=by exact_mod_cast Int.toNat_of_nonneg hk0
   rw [hkR];have hmR:(0:E) < (m:E):=by exact_mod_cast hm
   have h1:(z:E)<=hi+1:=by
    have:(z:E)<=(⌈hi⌉:E):=by exact_mod_cast hzhi
    linarith [Int.ceil_lt_add_one hi]
   have h2:lo-1 < (zmin:E):=by
    have:(⌊lo⌋:E)<=(zmin:E):=by exact_mod_cast hlo_min
    linarith [Int.sub_one_lt_floor lo]
   have hmk:(m:E)*(k:E)=(z:E)-(zmin:E):=by exact_mod_cast hk.symm
   have hm1:(1:E)<=(m:E):=by exact_mod_cast hm
   have hle_m:(k:E)*(m:E)<=(hi-lo)+2*(m:E):=by nlinarith
   have hdiv_le:(k:E)<=((hi-lo)+2*(m:E))/(m:E):=(le_div_iff₀ hmR).mpr hle_m;have hsimp:((hi-lo)+2*(m:E))/(m:E)=(hi-lo)/(m:E)+2:=by field_simp [hmR.ne']
   linarith
  let N:ℕ:=⌊(hi-lo)/(m:E)+2⌋₊+1
  have hsub:S.image g⊆Finset.range N:=by
   intro t ht;rcases Finset.mem_image.mp ht with ⟨z,hz,rfl⟩;rw [Finset.mem_range];have hle:=hhi_max z hz
   have hlt:(g z:E) < (N:E):=by
    dsimp [N];push_cast;linarith [Nat.lt_floor_add_one ((hi-lo)/(m:E)+2)]
   exact_mod_cast hlt
  have hcard:S.card<=N:=by
   calc
    S.card=(S.image g).card:=(Finset.card_image_iff.mpr hg_inj).symm
    _ <= (Finset.range N).card:=Finset.card_le_card hsub
    _ = N:=card_range N
  have hN:(N:E)<=(hi-lo)/(m:E)+3:=by
   dsimp [N];push_cast
   have hnn:0<=(hi-lo)/(m:E)+2:=by
    have hmR:(0:E) < (m:E):=by exact_mod_cast hm
    have:0<=(hi-lo)/(m:E):=div_nonneg (sub_nonneg.mpr hlo) hmR.le
    linarith
   linarith [Nat.floor_le hnn]
  exact (by exact_mod_cast hcard:(S.card:E)<=(N:E)).trans hN
 ·
  rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero];have hmR:(0:E) < (m:E):=by exact_mod_cast hm
  have:0<=(hi-lo)/(m:E):=div_nonneg (sub_nonneg.mpr hlo) hmR.le
  linarith
lemma card_int_interval (lo hi:E) (hlo:lo<=hi) :
  ((Finset.Icc ⌊lo⌋ ⌈hi⌉).card:E)<=(hi-lo)+3:=by
 have h:=card_int_congr_interval 1 0 1 (by decide) isCoprime_one_right lo hi hlo;simp only [one_mul,sub_zero,one_dvd,Finset.filter_true,Int.cast_one,div_one] at h;exact h
lemma exists_unimodular_basis_2d (N:E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2+v.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E),N (t*u.1,t*u.2) = |t| * N u)
  (w1 w2:ℤ × ℤ) (hdet:w1.1*w2.2-w1.2*w2.1≠0)
  (hw1:N (w1.1,w1.2)<=1) (hw2:N (w2.1,w2.2)<=1) :
  ∃ e1 e2:ℤ × ℤ,(e1.1*e2.2-e1.2*e2.1=1\/e1.1*e2.2-e1.2*e2.1=-1) ∧ N (e1.1,e1.2)<=1/\N (e2.1,e2.2)<=3/2:=by
 have hw1_ne:w1.1≠0\/w1.2≠0:=by
  by_contra h;push Not at h;rw [h.1,h.2] at hdet;simp at hdet
 let g:ℤ:=(Int.gcd w1.1 w1.2:ℤ)
 have hg_pos:0 < g:=by
  have hnat:0 < Int.gcd w1.1 w1.2:=by
   rcases hw1_ne with h1 | h2
   · exact Int.gcd_pos_of_ne_zero_left w1.2 h1
   · exact Int.gcd_pos_of_ne_zero_right w1.1 h2
  dsimp [g];exact_mod_cast hnat
 have hgd1:g∣w1.1:=Int.gcd_dvd_left w1.1 w1.2;have hgd2:g∣w1.2:=Int.gcd_dvd_right w1.1 w1.2;let e1:ℤ × ℤ:=(w1.1/g,w1.2/g);have he1_mul1:g*e1.1=w1.1:=Int.mul_ediv_cancel' hgd1;have he1_mul2:g*e1.2=w1.2:=Int.mul_ediv_cancel' hgd2
 have hcop:IsCoprime e1.1 e1.2:=by
  have hbez:=Int.gcd_eq_gcd_ab w1.1 w1.2;refine ⟨Int.gcdA w1.1 w1.2,Int.gcdB w1.1 w1.2,?_⟩
  have hmul:g*(Int.gcdA w1.1 w1.2*e1.1+Int.gcdB w1.1 w1.2*e1.2)=g*1:=by
   calc
    g*(Int.gcdA w1.1 w1.2*e1.1+Int.gcdB w1.1 w1.2*e1.2)
     = (g*e1.1)*Int.gcdA w1.1 w1.2+(g*e1.2)*Int.gcdB w1.1 w1.2:=by ring
    _ = w1.1*Int.gcdA w1.1 w1.2+w1.2*Int.gcdB w1.1 w1.2:=by rw [he1_mul1,he1_mul2]
    _ = g:=hbez.symm
    _ = g*1:=(mul_one g).symm
  exact mul_left_cancel₀ (ne_of_gt hg_pos) hmul
 obtain ⟨u,v,huv⟩:=hcop;let f2:ℤ × ℤ:=(-v,u);have hdet_f2:e1.1*f2.2-e1.2*f2.1=1:=by dsimp [f2];linarith
 let a:ℤ:=w2.1*f2.2-w2.2*f2.1;let b:ℤ:=e1.1*w2.2-e1.2*w2.1
 have hw2_1:w2.1=a*e1.1+b*f2.1:=by
  have:(e1.1*f2.2-e1.2*f2.1)*w2.1=a*e1.1+b*f2.1:=by dsimp [a,b];ring
  rw [hdet_f2,one_mul] at this;exact this
 have hw2_2:w2.2=a*e1.2+b*f2.2:=by
  have:(e1.1*f2.2-e1.2*f2.1)*w2.2=a*e1.2+b*f2.2:=by dsimp [a,b];ring
  rw [hdet_f2,one_mul] at this;exact this
 have hb_ne:b≠0:=by
  intro hb0;apply hdet;rw [← he1_mul1,← he1_mul2]
  have:(g*e1.1)*w2.2-(g*e1.2)*w2.1=g*b:=by dsimp [b];ring
  rw [this,hb0,mul_zero]
 let sgn:ℤ:=if 0 < b then 1 else -1;have hsgn_sq:sgn*sgn=1:=by dsimp [sgn];split_ifs <;> norm_num
 let f2':ℤ × ℤ:=(sgn*f2.1,sgn*f2.2);let b':ℤ:=sgn*b;have hb'_pos:0 < b':=by dsimp [b',sgn];split_ifs with h <;> omega
 have hw2_1':w2.1=a*e1.1+b'*f2'.1:=by dsimp [b',f2'];rw [hw2_1];linear_combination -b*f2.1*hsgn_sq
 have hw2_2':w2.2=a*e1.2+b'*f2'.2:=by dsimp [b',f2'];rw [hw2_2];linear_combination -b*f2.2*hsgn_sq
 obtain ⟨q,hq⟩:=exists_round_int_div a b' hb'_pos;let e2:ℤ × ℤ:=(f2'.1+q*e1.1,f2'.2+q*e1.2)
 have hN_nn:∀ p:E × E,0<=N p:=by
  intro p;have h0:=hsmul 0 p;have hneg:=hadd p (-p.1,-p.2);have hneg2:=hsmul (-1) p;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 hneg2;have hzero:(p.1+-p.1,p.2+-p.2)=(0,0):=by simp
  rw [hzero,hneg2] at hneg;linarith
 have hNe1:N (e1.1,e1.2)<=1:=by
  have hgR:(0:E) < (g:E):=by exact_mod_cast hg_pos
  have hg1:(1:E)<=(g:E):=by exact_mod_cast hg_pos
  have h1:N (w1.1,w1.2)=(g:E)*N (e1.1,e1.2):=by
   have hm1:(w1.1:E)=(g:E)*(e1.1:E):=by exact_mod_cast he1_mul1.symm
   have hm2:(w1.2:E)=(g:E)*(e1.2:E):=by exact_mod_cast he1_mul2.symm
   rw [hm1,hm2,hsmul (g:E) (e1.1,e1.2),abs_of_pos hgR]
  nlinarith [hN_nn (e1.1,e1.2)]
 have hNe2:N (e2.1,e2.2)<=3/2:=by
  have hbR:(0:E) < (b':E):=by exact_mod_cast hb'_pos
  have hb1:(1:E)<=(b':E):=by exact_mod_cast hb'_pos
  let t1:E:=((q:E)*(b':E)-(a:E))/(b':E);let t2:E:=1/(b':E)
  have he2_eq:((e2.1:E),(e2.2:E)) = (t1*(e1.1:E)+t2*(w2.1:E),t1*(e1.2:E)+t2*(w2.2:E)):=by
   have h1:(w2.1:E)=(a:E)*(e1.1:E)+(b':E)*(f2'.1:E):=by exact_mod_cast hw2_1'
   have h2:(w2.2:E)=(a:E)*(e1.2:E)+(b':E)*(f2'.2:E):=by exact_mod_cast hw2_2'
   ext <;> dsimp [e2,t1,t2] <;> push_cast <;> field_simp [hbR.ne'] <;> linarith
  rw [he2_eq];have htri:=hadd (t1*(e1.1:E),t1*(e1.2:E)) (t2*(w2.1:E),t2*(w2.2:E));have hs1:=hsmul t1 (e1.1,e1.2);have hs2:=hsmul t2 (w2.1,w2.2);have ht1:|t1| ≤ 1/2:=by dsimp [t1];rw [abs_div,abs_of_pos hbR,div_le_iff₀ hbR];linarith
  have ht2:|t2| ≤ 1:=by dsimp [t2];rw [abs_of_pos (by positivity),div_le_one hbR];exact hb1
  nlinarith [hN_nn (e1.1,e1.2),hN_nn (w2.1,w2.2)]
 refine ⟨e1,e2,?_,hNe1,hNe2⟩;have hd:e1.1*e2.2-e1.2*e2.1=sgn:=by dsimp [e2,f2'];linear_combination sgn*hdet_f2
 rw [hd];dsimp [sgn];split_ifs <;> simp
theorem card_rank2_box_le {p1 p2 A B:E} (hp1:0 < p1) (hp2:0 < p2)
  (hA:0 < A) (hB:0 < B)
  (S:Finset (ℤ × ℤ))
  (hS:∀ v∈S,|p1*(v.1:E)| ≤ A/\|p1*(v.1:E)-p2*(v.2:E)| ≤ B)
  (hrank:∃ w1∈S,∃ w2∈S,w1.1*w2.2-w1.2*w2.1≠0) :
  (S.card:E)<=100*A*B/(p1*p2):=by
 let N:E × E->E:=fun u=>max (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B)
 have hadd:∀ u v,N (u.1+v.1,u.2+v.2)<=N u+N v:=by
  intro u v;dsimp [N];apply max_le
  ·
    have h1:|p1*(u.1+v.1)| ≤ |p1*u.1| + |p1*v.1|:=by rw [mul_add];exact abs_add_le _ _
    have h2:|p1*(u.1+v.1)| / A ≤ |p1*u.1| / A + |p1*v.1| / A:=by rw [← add_div];exact div_le_div_of_nonneg_right h1 hA.le
    linarith [le_max_left (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B),le_max_left (|p1*v.1| / A) (|p1*v.1-p2*v.2| / B)]
  ·
    have h1:|p1*(u.1+v.1)-p2*(u.2+v.2)| ≤
      |p1*u.1-p2*u.2| + |p1*v.1-p2*v.2|:=by
     have:p1*(u.1+v.1)-p2*(u.2+v.2) = (p1*u.1-p2*u.2)+(p1*v.1-p2*v.2):=by ring
     rw [this];exact abs_add_le _ _
    have h2:|p1*(u.1+v.1)-p2*(u.2+v.2)| / B ≤
      |p1*u.1-p2*u.2| / B + |p1*v.1-p2*v.2| / B:=by
     rw [← add_div];exact div_le_div_of_nonneg_right h1 hB.le
    linarith [le_max_right (|p1*u.1| / A) (|p1*u.1-p2*u.2| / B),le_max_right (|p1*v.1| / A) (|p1*v.1-p2*v.2| / B)]
 have hsmul:∀ (t:E) (u:E × E),N (t*u.1,t*u.2) = |t| * N u:=by
  intro t u;dsimp [N];have h1:|p1*(t*u.1)| / A = |t| * (|p1*u.1| / A):=by rw [show p1*(t*u.1)=t*(p1*u.1) by ring,abs_mul,mul_div_assoc]
  have h2:|p1*(t*u.1)-p2*(t*u.2)| / B = |t| * (|p1*u.1-p2*u.2| / B):=by
    rw [show p1*(t*u.1)-p2*(t*u.2)=t*(p1*u.1-p2*u.2) by ring,abs_mul,mul_div_assoc]
  rw [h1,h2,mul_max_of_nonneg _ _ (abs_nonneg t)]
 have hNS:∀ v∈S,N (v.1,v.2)<=1:=by
  intro v hv;dsimp [N];exact max_le ((div_le_one hA).mpr (hS v hv).1) ((div_le_one hB).mpr (hS v hv).2)
 obtain ⟨w1,hw1,w2,hw2,hdet⟩:=hrank;obtain ⟨e1,e2,hedet,hNe1,hNe2⟩ :=exists_unimodular_basis_2d N hadd hsmul w1 w2 hdet (hNS w1 hw1) (hNS w2 hw2);let M:ℕ:=⌈max (2*p1/A) (2*p2/B)⌉₊+10;have hM_pos:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast hM_pos
 have hM1:2*p1/A<=(M:E):=by
  have h1:2*p1/A<=max (2*p1/A) (2*p2/B):=le_max_left _ _;have h2:=Nat.le_ceil (max (2*p1/A) (2*p2/B));dsimp [M];push_cast;linarith
 have hM2:2*p2/B<=(M:E):=by
  have h1:2*p2/B<=max (2*p1/A) (2*p2/B):=le_max_right _ _;have h2:=Nat.le_ceil (max (2*p1/A) (2*p2/B));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(Finset.range M×ˢFinset.range M)
 let φ:(ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2:ℤ)*e2.1,(M:ℤ)*t.1.2+(t.2.1:ℤ)*e1.2+(t.2.2:ℤ)*e2.2)
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j⟩ h1 ⟨v',i',j'⟩ h2 heq;simp only [dom,Finset.mem_coe,mem_product,Finset.mem_range] at h1 h2;have he1:=congrArg Prod.fst heq;have he2:=congrArg Prod.snd heq;dsimp [φ] at he1 he2
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have hlin:(e1.1*e2.2-e1.2*e2.1)*((i:ℤ)-(i':ℤ)) = (M:ℤ)*((v'.1-v.1)*e2.2-(v'.2-v.2)*e2.1):=by linear_combination e2.2*he1-e2.1*he2
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    ·
     rw [hd,neg_one_mul] at hlin
     exact ⟨-((v'.1-v.1)*e2.2-(v'.2-v.2)*e2.1),by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have hlin:(e1.1*e2.2-e1.2*e2.1)*((j:ℤ)-(j':ℤ)) = (M:ℤ)*(e1.1*(v'.2-v.2)-e1.2*(v'.1-v.1)):=by linear_combination e1.1*he2-e1.2*he1
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    ·
     rw [hd,neg_one_mul] at hlin
     exact ⟨-(e1.1*(v'.2-v.2)-e1.2*(v'.1-v.1)),by linarith⟩
  have hi_eq:i=i':=eq_of_nat_lt_of_dvd_sub h1.2.1 h2.2.1 hdi;have hj_eq:j=j':=eq_of_nat_lt_of_dvd_sub h1.2.2 h2.2.2 hdj;subst hi_eq;subst hj_eq;have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1)
  have hv2:v.2=v'.2:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2=(M:ℤ)*v'.2);exact Prod.ext (Prod.ext hv1 hv2) rfl
 have hφ_bd:∀ t∈dom,
    |p1*((φ t).1:E)| ≤ 4*(M:E)*A ∧
    |p1*((φ t).1:E)-p2*((φ t).2:E)| ≤ 4*(M:E)*B:=by
  rintro ⟨v,i,j⟩ ht;simp only [dom,mem_product,Finset.mem_range] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.le
  have hNφ:N ((φ (v,i,j)).1,(φ (v,i,j)).2)<=4*(M:E):=by
    have heq:(((φ (v,i,j)).1:E),((φ (v,i,j)).2:E)) = (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2:E)+(i:E)*(e1.2:E))+(j:E)*(e2.2:E)):=by ext <;> dsimp [φ] <;> push_cast <;> ring
    rw [heq]
    have h1:=hadd ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2:E)+(i:E)*(e1.2:E))
           ((j:E)*(e2.1:E),(j:E)*(e2.2:E))
    have h2:=hadd ((M:E)*(v.1:E),(M:E)*(v.2:E))
           ((i:E)*(e1.1:E),(i:E)*(e1.2:E))
    have hsM:=hsmul (M:E) (v.1,v.2);have hsi:=hsmul (i:E) (e1.1,e1.2);have hsj:=hsmul (j:E) (e2.1,e2.2);rw [abs_of_nonneg hMR.le] at hsM;rw [abs_of_nonneg (Nat.cast_nonneg i)] at hsi;rw [abs_of_nonneg (Nat.cast_nonneg j)] at hsj;have hvN:=hNS v ht.1
    have hNe1_nn:0<=N (e1.1,e1.2) :=le_trans (div_nonneg (abs_nonneg _) hA.le) (le_max_left _ _);have hNe2_nn:0<=N (e2.1,e2.2) :=le_trans (div_nonneg (abs_nonneg _) hA.le) (le_max_left _ _);nlinarith
  exact ⟨(div_le_iff₀ hA).mp ((le_max_left _ _).trans hNφ),(div_le_iff₀ hB).mp ((le_max_right _ _).trans hNφ)⟩
 let I1:=Finset.Icc ⌊-(4*(M:E)*A/p1)⌋ ⌈4*(M:E)*A/p1⌉
 let fiber:ℤ->Finset ℤ:=fun z1 =>
  Finset.Icc ⌊(p1*(z1:E)-4*(M:E)*B)/p2⌋
         ⌈(p1*(z1:E)+4*(M:E)*B)/p2⌉
 let box:=I1.sigma fiber
 have himg_sub:(dom.image φ)⊆box.image (fun p=>(p.1,p.2)):=by
  intro z hz;rcases Finset.mem_image.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine Finset.mem_image.mpr ⟨⟨(φ t).1,(φ t).2⟩,?_,rfl⟩;rw [Finset.mem_sigma];refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
  ·
    have hle:-(4*(M:E)*A/p1)<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp1];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).1:E)<=4*(M:E)*A/p1:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp1];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  ·
    have hle:(p1*((φ t).1:E)-4*(M:E)*B)/p2<=((φ t).2:E):=by
     have:=(abs_le.mp hbd.2).2;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).2:E)<=(p1*((φ t).1:E)+4*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2).1;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
 have hcard_dom:(dom.card:E)=(S.card:E)*(M:E)^2:=by
  simp only [dom,Finset.card_product,card_range];push_cast;ring
 have hcard_I1:(I1.card:E)<=10*(M:E)*A/p1:=by
  have hlo:-(4*(M:E)*A/p1)<=4*(M:E)*A/p1:=by
    have:0<=4*(M:E)*A/p1:=by positivity
    linarith
  have h:=card_int_interval (-(4*(M:E)*A/p1)) (4*(M:E)*A/p1) hlo
  have h2:(3:E)<=2*(M:E)*A/p1:=by
    rw [le_div_iff₀ hp1]
    have:2*p1<=(M:E)*A:=(div_le_iff₀ hA).mp hM1
    linarith
  have hsum:4*(M:E)*A/p1 - -(4*(M:E)*A/p1)+2*(M:E)*A/p1 = 10*(M:E)*A/p1:=by ring
  change ((Finset.Icc ⌊-(4*(M:E)*A/p1)⌋ ⌈4*(M:E)*A/p1⌉).card:E)<=_;linarith
 have hcard_fib:∀ z1:ℤ,((fiber z1).card:E)<=10*(M:E)*B/p2:=by
  intro z1;have hlo:(p1*(z1:E)-4*(M:E)*B)/p2<=(p1*(z1:E)+4*(M:E)*B)/p2 :=div_le_div_of_nonneg_right (by linarith [mul_nonneg hMR.le hB.le]) hp2.le;have h:=card_int_interval _ _ hlo
  have hdiff:(p1*(z1:E)+4*(M:E)*B)/p2-(p1*(z1:E)-4*(M:E)*B)/p2 = 8*(M:E)*B/p2:=by ring
  rw [hdiff] at h
  have h2:(3:E)<=2*(M:E)*B/p2:=by
    rw [le_div_iff₀ hp2]
    have:2*p2<=(M:E)*B:=(div_le_iff₀ hB).mp hM2
    linarith
  have hsum:8*(M:E)*B/p2+2*(M:E)*B/p2=10*(M:E)*B/p2:=by ring
  change ((Finset.Icc ⌊(p1*(z1:E)-4*(M:E)*B)/p2⌋
         ⌈(p1*(z1:E)+4*(M:E)*B)/p2⌉).card:E)<=_
  linarith
 have hcard_box:(box.card:E)<=100*(M:E)^2*A*B/(p1*p2):=by
  rw [Finset.card_sigma,Nat.cast_sum]
  calc
    (∑ z1∈I1,((fiber z1).card:E))<=∑ _z1∈I1,(10*(M:E)*B/p2) :=sum_le_sum (fun z1 _=>hcard_fib z1)
    _ = (I1.card:E)*(10*(M:E)*B/p2):=by simp
    _ <= (10*(M:E)*A/p1)*(10*(M:E)*B/p2) :=mul_le_mul_of_nonneg_right hcard_I1 (by positivity)
    _ = 100*(M:E)^2*A*B/(p1*p2):=by ring
 have hle:(S.card:E)*(M:E)^2<=(100*A*B/(p1*p2))*(M:E)^2:=by
  calc
    (S.card:E)*(M:E)^2=(dom.card:E):=hcard_dom.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (Finset.card_image_iff.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.1,p.2))).card:E):=by exact_mod_cast Finset.card_le_card himg_sub
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 100*(M:E)^2*A*B/(p1*p2):=hcard_box
    _ = (100*A*B/(p1*p2))*(M:E)^2:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 2)
def det3 (u v w:ℤ × ℤ × ℤ):ℤ := u.1*(v.2.1*w.2.2-v.2.2*w.2.1) -
 u.2.1*(v.1*w.2.2-v.2.2*w.1) +
 u.2.2*(v.1*w.2.1-v.2.1*w.1)
lemma exists_unimodular_ext_3d (e1:ℤ × ℤ × ℤ)
  (hprim:Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2=1) :
  ∃ u2 u3:ℤ × ℤ × ℤ,det3 e1 u2 u3=1\/det3 e1 u2 u3=-1:=by
 let g:ℤ:=(Int.gcd e1.1 e1.2.1:ℤ)
 by_cases hg0:g=0
 ·
  have hg_nat:Int.gcd e1.1 e1.2.1=0:=by dsimp [g] at hg0;exact_mod_cast hg0
  have ha0:e1.1=0:=(Int.gcd_eq_zero_iff.mp hg_nat).1;have hb0:e1.2.1=0:=(Int.gcd_eq_zero_iff.mp hg_nat).2;rw [hg_nat] at hprim;have hc_abs:e1.2.2.natAbs=1:=by simpa using hprim
  have hc:e1.2.2=1\/e1.2.2=-1:=Int.natAbs_eq_iff.mp hc_abs;refine ⟨(1,0,0),(0,1,0),?_⟩;dsimp [det3];rw [ha0,hb0];simp [hc]
 ·
  have hg_nat_pos:0 < Int.gcd e1.1 e1.2.1 :=Nat.pos_of_ne_zero (fun h=>hg0 (by dsimp [g];exact_mod_cast h));have hg_pos:0 < g:=by dsimp [g];exact_mod_cast hg_nat_pos
  let a':ℤ:=e1.1/g;let b':ℤ:=e1.2.1/g;have ha_eq:g*a'=e1.1:=Int.mul_ediv_cancel' (Int.gcd_dvd_left e1.1 e1.2.1);have hb_eq:g*b'=e1.2.1:=Int.mul_ediv_cancel' (Int.gcd_dvd_right e1.1 e1.2.1)
  have hcop_ab:IsCoprime a' b':=by
   have hbez:=Int.gcd_eq_gcd_ab e1.1 e1.2.1;refine ⟨Int.gcdA e1.1 e1.2.1,Int.gcdB e1.1 e1.2.1,?_⟩
   have hmul:g*(Int.gcdA e1.1 e1.2.1*a'+Int.gcdB e1.1 e1.2.1*b')=g*1:=by
    calc
     g*(Int.gcdA e1.1 e1.2.1*a'+Int.gcdB e1.1 e1.2.1*b')
       = (g*a')*Int.gcdA e1.1 e1.2.1+(g*b')*Int.gcdB e1.1 e1.2.1:=by ring
     _ = e1.1*Int.gcdA e1.1 e1.2.1+e1.2.1*Int.gcdB e1.1 e1.2.1:=by rw [ha_eq,hb_eq]
     _ = g:=hbez.symm
     _ = g*1:=(mul_one g).symm
   exact mul_left_cancel₀ (ne_of_gt hg_pos) hmul
  obtain ⟨y,x_neg,hxy⟩:=hcop_ab;let x:ℤ:=-x_neg;have hxy':a'*y-b'*x=1:=by dsimp [x];linarith
  have hcop_gc:IsCoprime g e1.2.2:=by
   have hbez:=Int.gcd_eq_gcd_ab g e1.2.2;have hgg:Int.gcd g e1.2.2=1:=hprim;rw [hgg] at hbez;refine ⟨Int.gcdA g e1.2.2,Int.gcdB g e1.2.2,?_⟩
   calc
    Int.gcdA g e1.2.2*g+Int.gcdB g e1.2.2*e1.2.2
      = g*Int.gcdA g e1.2.2+e1.2.2*Int.gcdB g e1.2.2:=by ring
    _ = 1:=by simpa using hbez.symm
  obtain ⟨s,r_neg,hrs⟩:=hcop_gc;let r:ℤ:=-r_neg;have hrs':g*s-e1.2.2*r=1:=by dsimp [r];linarith
  refine ⟨(x,y,0),(r*a',r*b',s),Or.inl ?_⟩;dsimp [det3];rw [← ha_eq,← hb_eq];have hident:g*a'*(y*s-0*(r*b'))-g*b'*(x*s-0*(r*a')) + e1.2.2*(x*(r*b')-y*(r*a'))=(g*s-e1.2.2*r)*(a'*y-b'*x):=by ring
  rw [hident,hrs',hxy',mul_one]
lemma exists_unimodular_basis_3d_rank2 (N:E × E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u)
  (w1 w2:ℤ × ℤ × ℤ)
  (hli:w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 ∨ w1.2.2*w2.1-w1.1*w2.2.2≠0 ∨ w1.1*w2.2.1-w1.2.1*w2.1≠0)
  (hw1:N (w1.1,w1.2.1,w1.2.2)<=1) (hw2:N (w2.1,w2.2.1,w2.2.2)<=1) :
  ∃ e1 e2 f3:ℤ × ℤ × ℤ,(det3 e1 e2 f3=1\/det3 e1 e2 f3=-1) ∧ (∃ g:ℤ,0 < g/\w1.1=g*e1.1/\w1.2.1=g*e1.2.1/\w1.2.2=g*e1.2.2) ∧ (∃ a b:ℤ,0 < b/\w2.1=a*e1.1+b*e2.1 ∧ w2.2.1=a*e1.2.1+b*e2.2.1/\w2.2.2=a*e1.2.2+b*e2.2.2) ∧ N (e1.1,e1.2.1,e1.2.2)<=1/\N (e2.1,e2.2.1,e2.2.2)<=3/2:=by
 have hw1_ne:w1.1≠0\/w1.2.1≠0\/w1.2.2≠0:=by
  by_contra h;push Not at h;rcases h with ⟨h1,h2,h3⟩
  rw [h1,h2,h3] at hli;simp at hli
 let g12:ℕ:=Int.gcd w1.1 w1.2.1;let g:ℕ:=Int.gcd (g12:ℤ) w1.2.2
 have hg_pos_nat:0 < g:=by
  dsimp [g,g12];rcases hw1_ne with h1 | h2 | h3
  ·
   have:(Int.gcd w1.1 w1.2.1:ℤ)≠0:=by exact_mod_cast (Int.gcd_pos_of_ne_zero_left w1.2.1 h1).ne'
   exact Int.gcd_pos_of_ne_zero_left w1.2.2 this
  ·
   have:(Int.gcd w1.1 w1.2.1:ℤ)≠0:=by exact_mod_cast (Int.gcd_pos_of_ne_zero_right w1.1 h2).ne'
   exact Int.gcd_pos_of_ne_zero_left w1.2.2 this
  · exact Int.gcd_pos_of_ne_zero_right _ h3
 let gZ:ℤ:=(g:ℤ);have hgZ_pos:0 < gZ:=by dsimp [gZ];exact_mod_cast hg_pos_nat
 have hgd12:gZ∣(g12:ℤ):=Int.gcd_dvd_left (g12:ℤ) w1.2.2;have hgd1:gZ∣w1.1:=dvd_trans hgd12 (Int.gcd_dvd_left w1.1 w1.2.1);have hgd2:gZ∣w1.2.1:=dvd_trans hgd12 (Int.gcd_dvd_right w1.1 w1.2.1);have hgd3:gZ∣w1.2.2:=Int.gcd_dvd_right (g12:ℤ) w1.2.2
 let e1:ℤ × ℤ × ℤ:=(w1.1/gZ,w1.2.1/gZ,w1.2.2/gZ);have he1_1:gZ*e1.1=w1.1:=Int.mul_ediv_cancel' hgd1;have he1_2:gZ*e1.2.1=w1.2.1:=Int.mul_ediv_cancel' hgd2;have he1_3:gZ*e1.2.2=w1.2.2:=Int.mul_ediv_cancel' hgd3
 have hprim:Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2=1:=by
  have hmul1:Int.gcd w1.1 w1.2.1=g*Int.gcd e1.1 e1.2.1:=by
   rw [← he1_1,← he1_2];dsimp [gZ];simpa using Int.gcd_mul_left (g:ℤ) e1.1 e1.2.1
  have hmul2:g=g*Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2:=by
   calc
    g=Int.gcd (Int.gcd w1.1 w1.2.1:ℤ) w1.2.2:=rfl
    _ = Int.gcd ((g:ℤ)*(Int.gcd e1.1 e1.2.1:ℤ)) ((g:ℤ)*e1.2.2):=by rw [hmul1,← he1_3];push_cast;rfl
    _ = g*Int.gcd (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2:=by simpa using Int.gcd_mul_left (g:ℤ) (Int.gcd e1.1 e1.2.1:ℤ) e1.2.2
  exact Nat.eq_of_mul_eq_mul_left hg_pos_nat (by omega)
 obtain ⟨u2,u3,hu_det⟩:=exists_unimodular_ext_3d e1 hprim;let D:ℤ:=det3 e1 u2 u3;have hD_sq:D*D=1:=by rcases hu_det with h | h <;> simp [D,h]
 let c1:ℤ:=D*det3 w2 u2 u3;let c2:ℤ:=D*det3 e1 w2 u3;let c3:ℤ:=D*det3 e1 u2 w2
 have hc_1:w2.1=c1*e1.1+c2*u2.1+c3*u3.1:=by
  have hcr:(det3 e1 u2 u3)*w2.1 = (det3 w2 u2 u3)*e1.1+(det3 e1 w2 u3)*u2.1+(det3 e1 u2 w2)*u3.1:=by dsimp [det3];ring
  dsimp [c1,c2,c3,D] at hD_sq ⊢
  linear_combination -w2.1*hD_sq+det3 e1 u2 u3*hcr
 have hc_2:w2.2.1=c1*e1.2.1+c2*u2.2.1+c3*u3.2.1:=by
  have hcr:(det3 e1 u2 u3)*w2.2.1 = (det3 w2 u2 u3)*e1.2.1+(det3 e1 w2 u3)*u2.2.1+(det3 e1 u2 w2)*u3.2.1:=by dsimp [det3];ring
  dsimp [c1,c2,c3,D] at hD_sq ⊢
  linear_combination -w2.2.1*hD_sq+det3 e1 u2 u3*hcr
 have hc_3:w2.2.2=c1*e1.2.2+c2*u2.2.2+c3*u3.2.2:=by
  have hcr:(det3 e1 u2 u3)*w2.2.2 = (det3 w2 u2 u3)*e1.2.2+(det3 e1 w2 u3)*u2.2.2+(det3 e1 u2 w2)*u3.2.2:=by dsimp [det3];ring
  dsimp [c1,c2,c3,D] at hD_sq ⊢
  linear_combination -w2.2.2*hD_sq+det3 e1 u2 u3*hcr
 have hc23_ne:c2≠0\/c3≠0:=by
  by_contra h;push Not at h
  rw [h.1,h.2] at hc_1 hc_2 hc_3;simp only [zero_mul,add_zero] at hc_1 hc_2 hc_3;rw [← he1_1,← he1_2,← he1_3,hc_1,hc_2,hc_3] at hli;rcases hli with h1 | h2 | h3 <;> apply ‹_› <;> ring
 let b:ℤ:=(Int.gcd c2 c3:ℤ)
 have hb_pos:0 < b:=by
  have hnat:0 < Int.gcd c2 c3:=by
   rcases hc23_ne with h2 | h3
   · exact Int.gcd_pos_of_ne_zero_left c3 h2
   · exact Int.gcd_pos_of_ne_zero_right c2 h3
  dsimp [b];exact_mod_cast hnat
 let p2:ℤ:=c2/b;let p3:ℤ:=c3/b;have hp2_mul:b*p2=c2:=Int.mul_ediv_cancel' (Int.gcd_dvd_left c2 c3);have hp3_mul:b*p3=c3:=Int.mul_ediv_cancel' (Int.gcd_dvd_right c2 c3)
 have hcop_p:IsCoprime p2 p3:=by
  have hbez:=Int.gcd_eq_gcd_ab c2 c3;refine ⟨Int.gcdA c2 c3,Int.gcdB c2 c3,?_⟩
  have hmul:b*(Int.gcdA c2 c3*p2+Int.gcdB c2 c3*p3)=b*1:=by
   calc
    b*(Int.gcdA c2 c3*p2+Int.gcdB c2 c3*p3)
        = (b*p2)*Int.gcdA c2 c3+(b*p3)*Int.gcdB c2 c3:=by ring
    _ = c2*Int.gcdA c2 c3+c3*Int.gcdB c2 c3:=by rw [hp2_mul,hp3_mul]
    _ = b:=hbez.symm
    _ = b*1:=(mul_one b).symm
  exact mul_left_cancel₀ (ne_of_gt hb_pos) hmul
 obtain ⟨q3,q2_neg,hqp⟩:=hcop_p;let q2:ℤ:=-q2_neg;have hdet2:p2*q3-p3*q2=1:=by dsimp [q2];linarith
 let f2:ℤ × ℤ × ℤ:=(p2*u2.1+p3*u3.1,p2*u2.2.1+p3*u3.2.1,p2*u2.2.2+p3*u3.2.2);let f3:ℤ × ℤ × ℤ:=(q2*u2.1+q3*u3.1,q2*u2.2.1+q3*u3.2.1,q2*u2.2.2+q3*u3.2.2);have hw2_f2_1:w2.1=c1*e1.1+b*f2.1:=by dsimp [f2];rw [hc_1,← hp2_mul,← hp3_mul];ring
 have hw2_f2_2:w2.2.1=c1*e1.2.1+b*f2.2.1:=by dsimp [f2];rw [hc_2,← hp2_mul,← hp3_mul];ring
 have hw2_f2_3:w2.2.2=c1*e1.2.2+b*f2.2.2:=by dsimp [f2];rw [hc_3,← hp2_mul,← hp3_mul];ring
 obtain ⟨q,hq⟩:=exists_round_int_div c1 b hb_pos;let e2:ℤ × ℤ × ℤ:=(f2.1+q*e1.1,f2.2.1+q*e1.2.1,f2.2.2+q*e1.2.2)
 have hdet_e:det3 e1 e2 f3=D:=by
  have hmul:det3 e1 e2 f3=(det3 e1 u2 u3)*(p2*q3-p3*q2):=by dsimp [det3,e2,f2,f3];ring
  rw [hmul,hdet2,mul_one]
 have hN_nn:∀ u:E × E × E,0<=N u:=by
  intro u;have h0:=hsmul 0 u;have hneg:=hadd u (-u.1,-u.2.1,-u.2.2);have hneg2:=hsmul (-1) u;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 hneg2;have hzero:(u.1+-u.1,u.2.1+-u.2.1,u.2.2+-u.2.2)=(0,0,0):=by simp
  rw [hzero,hneg2] at hneg;linarith
 have hNe1:N (e1.1,e1.2.1,e1.2.2)<=1:=by
  have hgR:(0:E) < (gZ:E):=by exact_mod_cast hgZ_pos
  have hg1:(1:E)<=(gZ:E):=by exact_mod_cast hgZ_pos
  have h1:N (w1.1,w1.2.1,w1.2.2)=(gZ:E)*N (e1.1,e1.2.1,e1.2.2):=by
   have hm1:(w1.1:E)=(gZ:E)*(e1.1:E):=by exact_mod_cast he1_1.symm
   have hm2:(w1.2.1:E)=(gZ:E)*(e1.2.1:E):=by exact_mod_cast he1_2.symm
   have hm3:(w1.2.2:E)=(gZ:E)*(e1.2.2:E):=by exact_mod_cast he1_3.symm
   rw [hm1,hm2,hm3,hsmul (gZ:E) (e1.1,e1.2.1,e1.2.2),abs_of_pos hgR]
  nlinarith [hN_nn (e1.1,e1.2.1,e1.2.2)]
 have hNe2:N (e2.1,e2.2.1,e2.2.2)<=3/2:=by
  have hbR:(0:E) < (b:E):=by exact_mod_cast hb_pos
  have hb1:(1:E)<=(b:E):=by exact_mod_cast hb_pos
  let t1:E:=((q:E)*(b:E)-(c1:E))/(b:E);let t2:E:=1/(b:E)
  have he2_eq:((e2.1:E),(e2.2.1:E),(e2.2.2:E)) = (t1*(e1.1:E)+t2*(w2.1:E),t1*(e1.2.1:E)+t2*(w2.2.1:E),t1*(e1.2.2:E)+t2*(w2.2.2:E)):=by
   have h1:(w2.1:E)=(c1:E)*(e1.1:E)+(b:E)*(f2.1:E):=by exact_mod_cast hw2_f2_1
   have h2:(w2.2.1:E)=(c1:E)*(e1.2.1:E)+(b:E)*(f2.2.1:E):=by exact_mod_cast hw2_f2_2
   have h3:(w2.2.2:E)=(c1:E)*(e1.2.2:E)+(b:E)*(f2.2.2:E):=by exact_mod_cast hw2_f2_3
   refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    dsimp [e2,t1,t2] <;> push_cast <;> field_simp [hbR.ne'] <;> linarith
  rw [he2_eq]
  have htri:=hadd (t1*(e1.1:E),t1*(e1.2.1:E),t1*(e1.2.2:E))
         (t2*(w2.1:E),t2*(w2.2.1:E),t2*(w2.2.2:E))
  have hs1:=hsmul t1 (e1.1,e1.2.1,e1.2.2);have hs2:=hsmul t2 (w2.1,w2.2.1,w2.2.2);have ht1:|t1| ≤ 1/2:=by dsimp [t1];rw [abs_div,abs_of_pos hbR,div_le_iff₀ hbR];linarith
  have ht2:|t2| ≤ 1:=by dsimp [t2];rw [abs_of_pos (by positivity),div_le_one hbR];exact hb1
  nlinarith [hN_nn (e1.1,e1.2.1,e1.2.2),hN_nn (w2.1,w2.2.1,w2.2.2)]
 refine ⟨e1,e2,f3,?_,⟨gZ,hgZ_pos,he1_1.symm,he1_2.symm,he1_3.symm⟩,⟨c1-b*q,b,hb_pos,?_,?_,?_⟩,hNe1,hNe2⟩
 · rw [hdet_e];exact hu_det
 · dsimp [e2];rw [hw2_f2_1];ring
 · dsimp [e2];rw [hw2_f2_2];ring
 · dsimp [e2];rw [hw2_f2_3];ring

private lemma sheared_norm3_props {p1 p2 p3 A B:E} (hA:0 < A) (hB:0 < B) :
  let N:E × E × E->E:=fun u =>
   max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
  (∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v) ∧
  (∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u):=by
 refine ⟨?_,?_⟩
 ·
  intro u v;refine max_le ?_ (max_le ?_ ?_)
  ·
   have h1:|p3*(u.2.2+v.2.2)| ≤ |p3*u.2.2| + |p3*v.2.2|:=by rw [mul_add];exact abs_add_le _ _
   have h2:=div_le_div_of_nonneg_right h1 hA.le;rw [add_div] at h2;have hu:=le_max_left (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B));have hv:=le_max_left (|p3*v.2.2| / A) (max (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
   linarith
  ·
   have h1:|p2*(u.2.1+v.2.1)-p3*(u.2.2+v.2.2)| ≤
     |p2*u.2.1-p3*u.2.2| + |p2*v.2.1-p3*v.2.2|:=by
    have:p2*(u.2.1+v.2.1)-p3*(u.2.2+v.2.2) = (p2*u.2.1-p3*u.2.2)+(p2*v.2.1-p3*v.2.2):=by ring
    rw [this];exact abs_add_le _ _
   have h2:=div_le_div_of_nonneg_right h1 hB.le;rw [add_div] at h2
   have hu:=le_trans (le_max_left (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
    (le_max_right (|p3*u.2.2| / A) _)
   have hv:=le_trans (le_max_left (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
    (le_max_right (|p3*v.2.2| / A) _)
   linarith
  ·
   have h1:|p1*(u.1+v.1)-p3*(u.2.2+v.2.2)| ≤
     |p1*u.1-p3*u.2.2| + |p1*v.1-p3*v.2.2|:=by
    have:p1*(u.1+v.1)-p3*(u.2.2+v.2.2) = (p1*u.1-p3*u.2.2)+(p1*v.1-p3*v.2.2):=by ring
    rw [this];exact abs_add_le _ _
   have h2:=div_le_div_of_nonneg_right h1 hB.le;rw [add_div] at h2
   have hu:=le_trans (le_max_right (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
    (le_max_right (|p3*u.2.2| / A) _)
   have hv:=le_trans (le_max_right (|p2*v.2.1-p3*v.2.2| / B) (|p1*v.1-p3*v.2.2| / B))
    (le_max_right (|p3*v.2.2| / A) _)
   linarith
 ·
  intro t u;have h1:|p3*(t*u.2.2)| / A = |t| * (|p3*u.2.2| / A):=by rw [show p3*(t*u.2.2)=t*(p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  have h2:|p2*(t*u.2.1)-p3*(t*u.2.2)| / B = |t| * (|p2*u.2.1-p3*u.2.2| / B):=by
   rw [show p2*(t*u.2.1)-p3*(t*u.2.2)=t*(p2*u.2.1-p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  have h3:|p1*(t*u.1)-p3*(t*u.2.2)| / B = |t| * (|p1*u.1-p3*u.2.2| / B):=by
   rw [show p1*(t*u.1)-p3*(t*u.2.2)=t*(p1*u.1-p3*u.2.2) by ring,abs_mul,mul_div_assoc]
  dsimp only;rw [h1,h2,h3,mul_max_of_nonneg _ _ (abs_nonneg t),mul_max_of_nonneg _ _ (abs_nonneg t)]

theorem card_rank2_plane_le {p1 p2 p3 A B:E}
  (_hp1:0 < p1) (hp2:0 < p2) (hp3:0 < p3) (hA:0 < A) (hB:0 < B)
  (a1 a2 a3:ℤ) (ha1:a1≠0) (hprim:Int.gcd (Int.gcd a1 a2:ℤ) a3=1)
  (S:Finset (ℤ × ℤ × ℤ))
  (hplane:∀ v∈S,a1*v.1+a2*v.2.1+a3*v.2.2=0)
  (hS:∀ v∈S,|p3*(v.2.2:E)| ≤ A ∧
           |p2*(v.2.1:E)-p3*(v.2.2:E)| ≤ B ∧
           |p1*(v.1:E)-p3*(v.2.2:E)| ≤ B)
  (hrank:∃ w1∈S,∃ w2∈S,w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 ∨ w1.2.2*w2.1-w1.1*w2.2.2≠0 ∨ w1.1*w2.2.1-w1.2.1*w2.1≠0) :
  (S.card:E)<=100*A*B/(p2*p3 * |(a1:E)|):=by
 let N:E × E × E->E:=fun u =>
  max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
 obtain ⟨hadd,hsmul⟩:=sheared_norm3_props (p1:=p1) (p2:=p2) (p3:=p3) hA hB
 have hNS:∀ v∈S,N (v.1,v.2.1,v.2.2)<=1:=by
  intro v hv;dsimp [N]
  exact max_le ((div_le_one hA).mpr (hS v hv).1)
    (max_le ((div_le_one hB).mpr (hS v hv).2.1) ((div_le_one hB).mpr (hS v hv).2.2))
 obtain ⟨w1,hw1,w2,hw2,hli⟩:=hrank;obtain ⟨e1,e2,f3,hdet_f,⟨g,hg_pos,hw1_1,hw1_2,hw1_3⟩,⟨ca,cb,hcb_pos,hw2_1,hw2_2,hw2_3⟩,hNe1,hNe2⟩ :=exists_unimodular_basis_3d_rank2 N hadd hsmul w1 w2 hli (hNS w1 hw1) (hNS w2 hw2)
 have he1_plane:a1*e1.1+a2*e1.2.1+a3*e1.2.2=0:=by
  have hp:=hplane w1 hw1;rw [hw1_1,hw1_2,hw1_3] at hp
  have:g*(a1*e1.1+a2*e1.2.1+a3*e1.2.2)=0:=by linarith
  exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hg_pos)
 have he2_plane:a1*e2.1+a2*e2.2.1+a3*e2.2.2=0:=by
  have hp:=hplane w2 hw2;rw [hw2_1,hw2_2,hw2_3] at hp
  have:cb*(a1*e2.1+a2*e2.2.1+a3*e2.2.2)=0:=by linear_combination hp-ca*he1_plane
  exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hcb_pos)
 let g12:ℤ:=(Int.gcd a1 a2:ℤ);have hg12_pos:0 < g12:=by dsimp [g12];exact_mod_cast Int.gcd_pos_of_ne_zero_left a2 ha1
 let a1abs:ℤ:=|a1|;have ha1abs_pos:0 < a1abs:=abs_pos.mpr ha1
 have hg12_dvd_a1abs:g12∣a1abs:=by
  dsimp [a1abs,g12];rcases le_or_gt 0 a1 with h | h
  · rw [abs_of_nonneg h];exact Int.gcd_dvd_left a1 a2
  · rw [abs_of_neg h];exact (Int.gcd_dvd_left a1 a2).neg_right
 let m2:ℤ:=a1abs/g12;have hm2_mul:g12*m2=a1abs:=Int.mul_ediv_cancel' hg12_dvd_a1abs;have hm2_pos:0 < m2:=by nlinarith
 let a2':ℤ:=a2/g12;have ha2'_mul:g12*a2'=a2:=Int.mul_ediv_cancel' (Int.gcd_dvd_right a1 a2)
 have hcop_a2m2:IsCoprime a2' m2:=by
  have hbez:=Int.gcd_eq_gcd_ab a1 a2;let sgn1:ℤ:=if 0<=a1 then 1 else -1
  have hsgn1_mul:sgn1*a1abs=a1:=by
    dsimp [sgn1,a1abs];split_ifs with h
    · rw [abs_of_nonneg h];ring
    · rw [abs_of_neg (lt_of_not_ge h)];ring
  refine ⟨Int.gcdB a1 a2,sgn1*Int.gcdA a1 a2,?_⟩
  have hmul:g12*(Int.gcdB a1 a2*a2'+sgn1*Int.gcdA a1 a2*m2)=g12*1:=by
    calc
     g12*(Int.gcdB a1 a2*a2'+sgn1*Int.gcdA a1 a2*m2)
        = (g12*a2')*Int.gcdB a1 a2+(sgn1*(g12*m2))*Int.gcdA a1 a2:=by ring
     _ = a2*Int.gcdB a1 a2+a1*Int.gcdA a1 a2:=by rw [ha2'_mul,hm2_mul,hsgn1_mul]
     _ = g12:=by linarith [hbez]
     _ = g12*1:=(mul_one g12).symm
  exact mul_left_cancel₀ (ne_of_gt hg12_pos) hmul
 have hcop_g12_a3:IsCoprime g12 a3:=by
  have hbez:=Int.gcd_eq_gcd_ab g12 a3;have hgg:Int.gcd g12 a3=1:=hprim;rw [hgg] at hbez;refine ⟨Int.gcdA g12 a3,Int.gcdB g12 a3,?_⟩
  calc
    Int.gcdA g12 a3*g12+Int.gcdB g12 a3*a3
      = g12*Int.gcdA g12 a3+a3*Int.gcdB g12 a3:=by ring
    _ = 1:=by simpa using hbez.symm
 let M:ℕ:=⌈max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B)⌉₊+10;have hM_pos:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast hM_pos
 have hM3:2*p3*(g12:E)/A<=(M:E):=by
  have h1:=le_max_left (2*p3*(g12:E)/A) (2*p2*(m2:E)/B);have h2:=Nat.le_ceil (max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B));dsimp [M];push_cast;linarith
 have hM2:2*p2*(m2:E)/B<=(M:E):=by
  have h1:=le_max_right (2*p3*(g12:E)/A) (2*p2*(m2:E)/B);have h2:=Nat.le_ceil (max (2*p3*(g12:E)/A) (2*p2*(m2:E)/B));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(Finset.range M×ˢFinset.range M)
 let φ3:(ℤ × ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2:ℤ)*e2.1,(M:ℤ)*t.1.2.1+(t.2.1:ℤ)*e1.2.1+(t.2.2:ℤ)*e2.2.1,(M:ℤ)*t.1.2.2+(t.2.1:ℤ)*e1.2.2+(t.2.2:ℤ)*e2.2.2)
 let φ:(ℤ × ℤ × ℤ) × (ℕ × ℕ)->ℤ × ℤ:=fun t=>((φ3 t).2.1,(φ3 t).2.2)
 have hφ3_plane:∀ t∈dom,a1*(φ3 t).1+a2*(φ3 t).2.1+a3*(φ3 t).2.2=0:=by
  rintro ⟨v,i,j⟩ ht;have hv:=hplane v (mem_product.mp ht).1;dsimp [φ3]
  linear_combination (M:ℤ)*hv+(i:ℤ)*he1_plane+(j:ℤ)*he2_plane
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j⟩ h1 ⟨v',i',j'⟩ h2 heq;have h1':=h1;have h2':=h2;simp only [dom,Finset.mem_coe,mem_product,Finset.mem_range] at h1 h2;have he2:=congrArg Prod.fst heq;have he3:=congrArg Prod.snd heq;dsimp [φ] at he2 he3;have hpl1:=hφ3_plane (v,i,j) h1'
  have hpl2:=hφ3_plane (v',i',j') h2'
  have he1:(φ3 (v,i,j)).1=(φ3 (v',i',j')).1:=by
    have:a1*((φ3 (v,i,j)).1-(φ3 (v',i',j')).1)=0:=by linear_combination hpl1-hpl2-a2*he2-a3*he3
    have hsub:=(mul_eq_zero.mp this).resolve_left ha1;linarith
  dsimp [φ3] at he1 he2 he3;let dv:ℤ × ℤ × ℤ:=(v'.1-v.1,v'.2.1-v.2.1,v'.2.2-v.2.2)
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have hlin:det3 e1 e2 f3*((i:ℤ)-(i':ℤ))=(M:ℤ)*det3 dv e2 f3:=by
     dsimp [det3,dv]
     linear_combination (e2.2.1*f3.2.2-e2.2.2*f3.2.1)*he1 -
      (e2.1*f3.2.2-e2.2.2*f3.1)*he2+(e2.1*f3.2.1-e2.2.1*f3.1)*he3
    rcases hdet_f with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 dv e2 f3,by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have hlin:det3 e1 e2 f3*((j:ℤ)-(j':ℤ))=(M:ℤ)*det3 e1 dv f3:=by
     dsimp [det3,dv]
     linear_combination -(e1.2.1*f3.2.2-e1.2.2*f3.2.1)*he1 + (e1.1*f3.2.2-e1.2.2*f3.1)*he2-(e1.1*f3.2.1-e1.2.1*f3.1)*he3
    rcases hdet_f with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 e1 dv f3,by linarith⟩
  have hi_eq:i=i':=eq_of_nat_lt_of_dvd_sub h1.2.1 h2.2.1 hdi;have hj_eq:j=j':=eq_of_nat_lt_of_dvd_sub h1.2.2 h2.2.2 hdj;subst hi_eq;subst hj_eq;have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1)
  have hv2:v.2.1=v'.2.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2.1=(M:ℤ)*v'.2.1);have hv3:v.2.2=v'.2.2:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2.2=(M:ℤ)*v'.2.2)
  exact Prod.ext (Prod.ext hv1 (Prod.ext hv2 hv3)) rfl
 have hφ_bd:∀ t∈dom,
    |p3*((φ t).2:E)| ≤ 4*(M:E)*A ∧
    |p2*((φ t).1:E)-p3*((φ t).2:E)| ≤ 4*(M:E)*B ∧
    g12∣(φ t).2/\m2∣a2'*(φ t).1+a3*((φ t).2/g12):=by
  rintro ⟨v,i,j⟩ ht;have hpl:=hφ3_plane (v,i,j) ht;simp only [dom,mem_product,Finset.mem_range] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.le
  have hNφ:N ((φ3 (v,i,j)).1,(φ3 (v,i,j)).2.1,(φ3 (v,i,j)).2.2)<=4*(M:E):=by
    have heq:(((φ3 (v,i,j)).1:E),((φ3 (v,i,j)).2.1:E),((φ3 (v,i,j)).2.2:E)) = (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E),((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E)):=by
     refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [φ3] <;> push_cast <;> ring
    rw [heq]
    have h1:=hadd ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E),(M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))
            ((j:E)*(e2.1:E),(j:E)*(e2.2.1:E),(j:E)*(e2.2.2:E))
    have h2:=hadd ((M:E)*(v.1:E),(M:E)*(v.2.1:E),(M:E)*(v.2.2:E))
            ((i:E)*(e1.1:E),(i:E)*(e1.2.1:E),(i:E)*(e1.2.2:E))
    have hsM:=hsmul (M:E) (v.1,v.2.1,v.2.2);have hsi:=hsmul (i:E) (e1.1,e1.2.1,e1.2.2);have hsj:=hsmul (j:E) (e2.1,e2.2.1,e2.2.2);rw [abs_of_nonneg hMR.le] at hsM;rw [abs_of_nonneg (Nat.cast_nonneg i)] at hsi;rw [abs_of_nonneg (Nat.cast_nonneg j)] at hsj
    have hnn:∀ u,0<=N u:=fun u=>le_trans (div_nonneg (abs_nonneg _) hA.le) (le_max_left _ _);nlinarith [hNS v ht.1,hnn (e1.1,e1.2.1,e1.2.2),hnn (e2.1,e2.2.1,e2.2.2)]
  have hdv_a1:a1abs∣a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2:=by
    dsimp [a1abs];rw [abs_dvd];exact ⟨-(φ3 (v,i,j)).1,by linarith⟩
  have hdv_g12_prod:g12∣a3*(φ3 (v,i,j)).2.2:=by
    have h1:g12∣a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2 :=dvd_trans hg12_dvd_a1abs hdv_a1;have h2:g12∣a2*(φ3 (v,i,j)).2.1 :=dvd_mul_of_dvd_left (Int.gcd_dvd_right a1 a2) _
    have:=dvd_sub h1 h2
    simpa using this
  have hdv_z3:g12∣(φ3 (v,i,j)).2.2:=hcop_g12_a3.dvd_of_dvd_mul_left hdv_g12_prod
  have hdv_m2:m2∣a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12):=by
    obtain ⟨q,hq⟩:=hdv_a1;refine ⟨q,?_⟩;have hz3_mul:g12*((φ3 (v,i,j)).2.2/g12)=(φ3 (v,i,j)).2.2 :=Int.mul_ediv_cancel' hdv_z3
    have hmul:g12*(a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12)) = g12*(m2*q):=by
     calc
      g12*(a2'*(φ3 (v,i,j)).2.1+a3*((φ3 (v,i,j)).2.2/g12))
         = (g12*a2')*(φ3 (v,i,j)).2.1+a3*(g12*((φ3 (v,i,j)).2.2/g12)):=by ring
      _ = a2*(φ3 (v,i,j)).2.1+a3*(φ3 (v,i,j)).2.2:=by rw [ha2'_mul,hz3_mul]
      _ = a1abs*q:=hq
      _ = (g12*m2)*q:=by rw [hm2_mul]
      _ = g12*(m2*q):=by ring
    exact mul_left_cancel₀ (ne_of_gt hg12_pos) hmul
  exact ⟨(div_le_iff₀ hA).mp ((le_max_left _ _).trans hNφ),(div_le_iff₀ hB).mp ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hNφ),hdv_z3,hdv_m2⟩
 let I3:=(Finset.Icc ⌊-(4*(M:E)*A/p3)⌋ ⌈4*(M:E)*A/p3⌉).filter (fun z3=>g12∣1*z3-0)
 let F2:ℤ->Finset ℤ:=fun z3 =>
  (Finset.Icc ⌊(p3*(z3:E)-4*(M:E)*B)/p2⌋
          ⌈(p3*(z3:E)+4*(M:E)*B)/p2⌉).filter
    (fun z2=>m2∣a2'*z2-(-(a3*(z3/g12))))
 let box:=I3.sigma F2
 have himg_sub:(dom.image φ)⊆box.image (fun p=>(p.2,p.1)):=by
  intro z hz;rcases Finset.mem_image.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine Finset.mem_image.mpr ⟨⟨(φ t).2,(φ t).1⟩,?_,rfl⟩;rw [Finset.mem_sigma];refine ⟨mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩,mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩⟩
  ·
    have hle:-(4*(M:E)*A/p3)<=((φ t).2:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp3];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).2:E)<=4*(M:E)*A/p3:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp3];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  · simpa using hbd.2.2.1
  ·
    have hle:(p3*((φ t).2:E)-4*(M:E)*B)/p2<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.2.1).1;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).1:E)<=(p3*((φ t).2:E)+4*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2.1).2;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  · simpa [sub_neg_eq_add] using hbd.2.2.2
 have hg12R:(0:E) < (g12:E):=by exact_mod_cast hg12_pos
 have hm2R:(0:E) < (m2:E):=by exact_mod_cast hm2_pos
 have hcard_I3:(I3.card:E)<=10*(M:E)*A/(p3*(g12:E)):=by
  have hlo:-(4*(M:E)*A/p3)<=4*(M:E)*A/p3:=by
    have:0<=4*(M:E)*A/p3:=by positivity
    linarith
  have h:=card_int_congr_interval 1 0 g12 hg12_pos isCoprime_one_left
    (-(4*(M:E)*A/p3)) (4*(M:E)*A/p3) hlo
  have hd:(4*(M:E)*A/p3 - -(4*(M:E)*A/p3))/(g12:E) = 8*(M:E)*A/(p3*(g12:E)):=by ring
  rw [hd] at h
  have h2:(3:E)<=2*(M:E)*A/(p3*(g12:E)):=by
    rw [le_div_iff₀ (by positivity)];have hpos:0 < p3*(g12:E):=by positivity
    have:=(div_le_iff₀ hA).mp hM3
    linarith
  have hsum:8*(M:E)*A/(p3*(g12:E))+2*(M:E)*A/(p3*(g12:E)) = 10*(M:E)*A/(p3*(g12:E)):=by ring
  change (((Finset.Icc ⌊-(4*(M:E)*A/p3)⌋ ⌈4*(M:E)*A/p3⌉).filter _).card:E)<=_;linarith
 have hcard_F2:∀ z3:ℤ,((F2 z3).card:E)<=10*(M:E)*B/(p2*(m2:E)):=by
  intro z3;have hlo:(p3*(z3:E)-4*(M:E)*B)/p2<=(p3*(z3:E)+4*(M:E)*B)/p2 :=div_le_div_of_nonneg_right (by linarith [mul_nonneg hMR.le hB.le]) hp2.le;have h:=card_int_congr_interval a2' (-(a3*(z3/g12))) m2 hm2_pos hcop_a2m2 _ _ hlo
  have hd:((p3*(z3:E)+4*(M:E)*B)/p2-(p3*(z3:E)-4*(M:E)*B)/p2)/(m2:E) = 8*(M:E)*B/(p2*(m2:E)):=by ring
  rw [hd] at h
  have h2:(3:E)<=2*(M:E)*B/(p2*(m2:E)):=by
    rw [le_div_iff₀ (by positivity)];have hpos:0 < p2*(m2:E):=by positivity
    have:=(div_le_iff₀ hB).mp hM2
    linarith
  have hsum:8*(M:E)*B/(p2*(m2:E))+2*(M:E)*B/(p2*(m2:E)) = 10*(M:E)*B/(p2*(m2:E)):=by ring
  change (((Finset.Icc ⌊(p3*(z3:E)-4*(M:E)*B)/p2⌋
          ⌈(p3*(z3:E)+4*(M:E)*B)/p2⌉).filter _).card:E)<=_
  linarith
 have hprod_a1:(g12:E)*(m2:E) = |(a1:E)|:=by
  have:(g12:E)*(m2:E)=(a1abs:E):=by exact_mod_cast hm2_mul
  rw [this];dsimp [a1abs];exact Int.cast_abs
 have hcard_box:(box.card:E)<=100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=by
  rw [Finset.card_sigma,Nat.cast_sum]
  calc
    (∑ z3∈I3,((F2 z3).card:E))
      ≤ ∑ _z3∈I3,(10*(M:E)*B/(p2*(m2:E))) :=
     sum_le_sum (fun z3 _=>hcard_F2 z3)
    _ = (I3.card:E)*(10*(M:E)*B/(p2*(m2:E))):=by simp
    _ <= (10*(M:E)*A/(p3*(g12:E)))*(10*(M:E)*B/(p2*(m2:E))) :=mul_le_mul_of_nonneg_right hcard_I3 (by positivity)
    _ = 100*(M:E)^2*A*B/(p2*p3*((g12:E)*(m2:E))):=by ring
    _ = 100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=by rw [hprod_a1]
 have hcard_dom:(dom.card:E)=(S.card:E)*(M:E)^2:=by
  simp only [dom,Finset.card_product,card_range];push_cast;ring
 have hle:(S.card:E)*(M:E)^2 ≤ (100*A*B/(p2*p3 * |(a1:E)|))*(M:E)^2:=by
  calc
    (S.card:E)*(M:E)^2=(dom.card:E):=hcard_dom.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (Finset.card_image_iff.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.2,p.1))).card:E) := by exact_mod_cast Finset.card_le_card himg_sub
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 100*(M:E)^2*A*B/(p2*p3 * |(a1:E)|):=hcard_box
    _ = (100*A*B/(p2*p3 * |(a1:E)|))*(M:E)^2:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 2)
lemma int_dvd_abs {a b:ℤ} (h:a∣b):a∣|b|:=by
 rcases le_or_gt 0 b with hb | hb
 · rwa [abs_of_nonneg hb]
 · rw [abs_of_neg hb];exact h.neg_right
lemma min_le_weighted_rpow {A B θ:E} (hA:0<=A) (hB:0<=B) (hθ0:0<=θ) (hθ1:θ<=1) :
  min A B<=A^θ*B^(1-θ):=by
 by_cases hA0:A=0
 ·
  subst hA0;have hmin:min 0 B<=0:=min_le_left 0 B;exact hmin.trans (by positivity)
 ·
  by_cases hB0:B=0
  ·
   subst hB0;have hmin:min A 0<=0:=min_le_right A 0;exact hmin.trans (by positivity)
  ·
   have hAp:0 < A:=lt_of_le_of_ne hA (Ne.symm hA0);have hBp:0 < B:=lt_of_le_of_ne hB (Ne.symm hB0);rcases le_total A B with hAB | hBA
   ·
    rw [min_eq_left hAB];have h1:A^(1-θ)<=B^(1-θ):=rpow_le_rpow hA hAB (by linarith)
    calc
     A=A^(θ+(1-θ)):=by simp
     _ = A^θ*A^(1-θ):=rpow_add hAp θ (1-θ)
     _ <= A^θ*B^(1-θ):=mul_le_mul_of_nonneg_left h1 (rpow_nonneg hA θ)
   ·
    rw [min_eq_right hBA];have h1:B^θ<=A^θ:=rpow_le_rpow hB hBA hθ0
    calc
     B=B^(θ+(1-θ)):=by simp
     _ = B^θ*B^(1-θ):=rpow_add hBp θ (1-θ)
     _ <= A^θ*B^(1-θ):=mul_le_mul_of_nonneg_right h1 (rpow_nonneg hB (1-θ))
lemma sum_dyadic_min_le (T:ℕ) {U V:E} (hU:0<=U) (hV:0<=V) :
  ∑ t∈Finset.range T,min ((2:E)^t*U) (V/(2:E)^t) ≤ 4*(U*V)^(1/2:E):=by
 classical
 by_cases hUV:U*V=0
 ·
  rcases mul_eq_zero.mp hUV with rfl | rfl
  ·
   have h0:∀ t∈Finset.range T,min ((2:E)^t*0) (V/(2:E)^t)=0:=by
    intro t _;rw [mul_zero];exact min_eq_left (by positivity)
   rw [Finset.sum_eq_zero h0];positivity
  ·
   have h0:∀ t∈Finset.range T,min ((2:E)^t*U) (0/(2:E)^t)=0:=by
    intro t _;rw [zero_div];exact min_eq_right (by positivity)
   rw [Finset.sum_eq_zero h0];positivity
 ·
  have hU_pos:0 < U:=lt_of_le_of_ne hU (fun h=>hUV (by rw [← h,zero_mul]));have hV_pos:0 < V:=lt_of_le_of_ne hV (fun h=>hUV (by rw [← h,mul_zero]));let M:E:=(U*V)^(1/2:E);have hM_sq:M*M=U*V:=by dsimp [M];rw [← rpow_add (by positivity)];norm_num
  let Slo:=(Finset.range T).filter (fun t=>(2:E)^t*U<=M);let Shi:=(Finset.range T).filter (fun t=>¬ ((2:E)^t*U<=M));rw [← Finset.sum_filter_add_sum_filter_not (Finset.range T) (fun t=>(2:E)^t*U<=M)]
  have hlo:∑ t∈Slo,min ((2:E)^t*U) (V/(2:E)^t)<=2*M:=by
   by_cases hne:Slo.Nonempty
   ·
    let tm:=Slo.max' hne;have htm_mem:tm∈Slo:=Finset.max'_mem Slo hne;have htm_le:(2:E)^tm*U<=M:=(mem_filter.mp htm_mem).2
    have hsub:Slo⊆Finset.range (tm+1):=fun t ht =>
     Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' Slo t ht))
    have hgeom:∑ t∈Finset.range (tm+1),(2:E)^t=(2:E)^(tm+1)-1:=by
     induction tm with
     | zero=>norm_num
     | succ n ih=>rw [sum_range_succ,ih,pow_succ];ring
    calc
     ∑ t∈Slo,min ((2:E)^t*U) (V/(2:E)^t)
       ≤ ∑ t∈Slo,((2:E)^t*U):=sum_le_sum (fun t _=>min_le_left _ _)
     _ <= ∑ t∈Finset.range (tm+1),((2:E)^t*U) :=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
     _ = (∑ t∈Finset.range (tm+1),(2:E)^t)*U:=(Finset.sum_mul _ _ _).symm
     _ = ((2:E)^(tm+1)-1)*U:=by rw [hgeom]
     _ <= 2*((2:E)^tm*U):=by rw [pow_succ];nlinarith
     _ <= 2*M:=by linarith
   · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty];positivity
  have hhi:∑ t∈Shi,min ((2:E)^t*U) (V/(2:E)^t)<=2*M:=by
   by_cases hne:Shi.Nonempty
   ·
    let t0:=Shi.min' hne;have ht0_mem:t0∈Shi:=Finset.min'_mem Shi hne;have ht0_gt:M < (2:E)^t0*U:=lt_of_not_ge (mem_filter.mp ht0_mem).2
    have hV_le:V/(2:E)^t0<=M:=by
     rw [div_le_iff₀ (by positivity)]
     have:M*M < (2:E)^t0*U*M:=by nlinarith [rpow_pos_of_pos (mul_pos hU_pos hV_pos) (1/2:E)]
     nlinarith
    have hgeom_half:∀ n:ℕ,∑ k∈Finset.range n,((1/2:E)^k)<=2:=by
     intro n
     have h:∑ k∈Finset.range n,((1/2:E)^k)=2-2*(1/2:E)^n:=by
      induction n with
      | zero=>norm_num
      | succ k ih=>rw [sum_range_succ,ih,pow_succ];ring
     rw [h];linarith [pow_nonneg (by norm_num:(0:E)<=1/2) n]
    have himg:∑ t∈Shi,(V/(2:E)^t) ≤ (V/(2:E)^t0)*∑ k∈Finset.range T,((1/2:E)^k):=by
     let shift:ℕ->ℕ:=fun t=>t-t0
     have hinj:Set.InjOn shift Shi:=by
      intro a ha b hb heq;have ha_ge:t0<=a:=Finset.min'_le Shi a ha;have hb_ge:t0<=b:=Finset.min'_le Shi b hb;dsimp [shift] at heq;omega
     have hsub:Shi.image shift⊆Finset.range T:=by
      intro k hk;rcases Finset.mem_image.mp hk with ⟨t,ht,rfl⟩;have htT:t < T:=Finset.mem_range.mp (mem_filter.mp ht).1;exact Finset.mem_range.mpr (by dsimp [shift];omega)
     calc
      ∑ t∈Shi,(V/(2:E)^t)
        = ∑ t∈Shi,((V/(2:E)^t0)*(1/2:E)^(t-t0)):=by
       apply sum_congr rfl;intro t ht;have ht_ge:t0<=t:=Finset.min'_le Shi t ht;have hpow:(2:E)^t=(2:E)^t0*(2:E)^(t-t0):=by rw [← pow_add,Nat.add_sub_cancel' ht_ge]
       rw [hpow,one_div,inv_pow];field_simp [pow_ne_zero t0 (by norm_num:(2:E)≠0),pow_ne_zero (t-t0) (by norm_num:(2:E)≠0)]
      _ = (V/(2:E)^t0)*∑ t∈Shi,((1/2:E)^(shift t)):=by rw [← Finset.mul_sum]
      _ = (V/(2:E)^t0)*∑ k∈Shi.image shift,((1/2:E)^k):=by rw [Finset.sum_image (fun a ha b hb h=>hinj ha hb h)]
      _ <= (V/(2:E)^t0)*∑ k∈Finset.range T,((1/2:E)^k) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)) (by positivity)
    calc
     ∑ t∈Shi,min ((2:E)^t*U) (V/(2:E)^t)
       ≤ ∑ t∈Shi,(V/(2:E)^t):=sum_le_sum (fun t _=>min_le_right _ _)
     _ <= (V/(2:E)^t0)*∑ k∈Finset.range T,((1/2:E)^k):=himg
     _ <= (V/(2:E)^t0)*2:=mul_le_mul_of_nonneg_left (hgeom_half T) (by positivity)
     _ <= 2*M:=by linarith
   · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty];positivity
  linarith
lemma sum_dyadic_inv_rpow_le (T:ℕ) {α:E} (hα:0 < α) :
  ∑ t∈Finset.range T,((2:E)^t)^(-α)<=1/(1-(2:E)^(-α)):=by
 let r:E:=(2:E)^(-α);have hr_pos:0 < r:=rpow_pos_of_pos (by norm_num) _
 have hr_lt1:r < 1:=by
  dsimp [r];rw [rpow_neg (by norm_num)];exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
 have h1r_pos:0 < 1-r:=by linarith
 have hterm:∀ t:ℕ,((2:E)^t)^(-α)=r^t:=by
  intro t;dsimp [r];rw [← rpow_natCast (2:E) t,← rpow_mul (by norm_num),← rpow_natCast ((2:E)^(-α)) t,← rpow_mul (by norm_num)];congr 1;ring
 have hsum:∑ t∈Finset.range T,r^t=(1-r^T)/(1-r):=by
  induction T with
  | zero=>simp
  | succ n ih =>
   rw [sum_range_succ,ih,pow_succ];field_simp [h1r_pos.ne'];ring
 calc
  ∑ t∈Finset.range T,((2:E)^t)^(-α)=∑ t∈Finset.range T,r^t :=sum_congr rfl (fun t _=>hterm t)
  _ = (1-r^T)/(1-r):=hsum
  _ <= 1/(1-r):=div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le T]) h1r_pos.le
lemma sum_dyadic_rpow_le {S:Finset ℕ} {X α:E} (hX:0 < X) (hα:0 < α)
  (hS:∀ t∈S,(2:E)^t<=X) :
  ∑ t∈S,((2:E)^t)^α<=(1/(1-(2:E)^(-α)))*X^α:=by
 by_cases hne:S.Nonempty
 ·
  let tm:=S.max' hne;have htm_le:(2:E)^tm<=X:=hS tm (Finset.max'_mem S hne)
  have hsub:S⊆Finset.range (tm+1):=fun t ht =>
   Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S t ht))
  have h1:∑ t∈S,((2:E)^t)^α<=∑ t∈Finset.range (tm+1),((2:E)^t)^α :=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
  have hrev:∑ t∈Finset.range (tm+1),((2:E)^t)^α = ((2:E)^tm)^α*∑ k∈Finset.range (tm+1),((2:E)^k)^(-α):=by
   rw [Finset.mul_sum];rw [← Finset.sum_range_reflect (fun t=>((2:E)^t)^α) (tm+1)];apply sum_congr rfl;intro k hk;have hk_le:k<=tm:=by have:=Finset.mem_range.mp hk;omega
   have hidx:tm+1-1-k=tm-k:=by omega
   rw [hidx]
   have hpow:(2:E)^(tm-k)=(2:E)^tm*((2:E)^k)⁻¹:=by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k (by norm_num:(2:E)≠0)),← pow_add,Nat.sub_add_cancel hk_le]
   rw [hpow,mul_rpow (by positivity) (by positivity),Real.inv_rpow (by positivity),← rpow_neg (by positivity)]
  have hgeom:=sum_dyadic_inv_rpow_le (tm+1) hα;have hpow_le:((2:E)^tm)^α<=X^α:=rpow_le_rpow (by positivity) htm_le hα.le
  calc
   ∑ t∈S,((2:E)^t)^α<=((2:E)^tm)^α*∑ k∈Finset.range (tm+1),((2:E)^k)^(-α) :=hrev ▸ h1
   _ <= X^α*(1/(1-(2:E)^(-α))) :=mul_le_mul hpow_le hgeom (by positivity) (by positivity)
   _ = (1/(1-(2:E)^(-α)))*X^α:=mul_comm _ _
 ·
  rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
  have hr_lt1:(2:E)^(-α) < 1:=by
   rw [rpow_neg (by norm_num)];exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have:0 < 1-(2:E)^(-α):=by linarith
  positivity
lemma card_separated_interval_le {ι:Type*} (S:Finset ι) (f:ι->E) {α0 R s:E}
  (hR:0<=R) (hs:0 < s)
  (hbd:∀ x∈S,|f x-α0| ≤ R)
  (hsep:∀ x∈S,∀ y∈S,x≠y->s ≤ |f x-f y|) :
  (S.card:E)<=1+2*R/s:=by
 classical
 by_cases hcard:S.card<=1
 ·
  have:(S.card:E)<=1:=by exact_mod_cast hcard
  linarith [show 0<=2*R/s by positivity]
 ·
  have hf_inj:Set.InjOn f S:=by
   intro x hx y hy heq
   by_contra hne
   have:=hsep x hx y hy hne
   rw [heq,sub_self,abs_zero] at this;linarith
  let img:=S.image f;have himg_card:img.card=S.card:=Finset.card_image_iff.mpr hf_inj;let t:=img.card;let emb:=img.orderEmbOfFin rfl
  have hstep:∀ i:ℕ,(hi:i+1 < t)->s<=emb ⟨i+1,hi⟩-emb ⟨i,by omega⟩:=by
   intro i hi;rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem img rfl ⟨i,by omega⟩) with ⟨x,hx,hfx⟩;rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem img rfl ⟨i+1,hi⟩) with ⟨y,hy,hfy⟩
   have hlt:emb ⟨i,by omega⟩ < emb ⟨i+1,hi⟩:=emb.strictMono (by show i < i+1;omega);have hne:x≠y:=fun h=>by subst h;linarith
   have hs_le:=hsep y hy x hx hne.symm;rw [hfx,hfy,abs_of_pos (sub_pos.mpr hlt)] at hs_le;exact hs_le
  let term:ℕ->E:=fun i =>
   if hi:i+1 < t then emb ⟨i+1,hi⟩-emb ⟨i,by omega⟩ else 0
  have htele:∀ k:ℕ,(hk:k<=t-1) → ∑ i∈Finset.range k,term i=emb ⟨k,by omega⟩-emb ⟨0,by omega⟩:=by
   intro k hk;induction k with
   | zero=>simp
   | succ k ih =>
    rw [sum_range_succ,ih (by omega)];have hlt:k+1 < t:=by omega
    simp only [term,hlt,↓reduceDIte];ring
  have hspan:emb ⟨t-1,by omega⟩-emb ⟨0,by omega⟩<=2*R:=by
   rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem img rfl ⟨0,by omega⟩) with ⟨x0,hx0,hfx0⟩;rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem img rfl ⟨t-1,by omega⟩) with ⟨x1,hx1,hfx1⟩;have h0:=abs_le.mp (hbd x0 hx0);have h1:=abs_le.mp (hbd x1 hx1)
   linarith
  have hprod:((t-1:ℕ):E)*s<=2*R:=by
   calc
    ((t-1:ℕ):E)*s=∑ _i∈Finset.range (t-1),s:=by simp
    _ <= ∑ i∈Finset.range (t-1),term i:=by
     apply sum_le_sum;intro i hi;have hlt:i+1 < t:=by have:=Finset.mem_range.mp hi;omega
     simp only [term,hlt,↓reduceDIte];exact hstep i hlt
    _ = emb ⟨t-1,by omega⟩-emb ⟨0,by omega⟩:=htele (t-1) le_rfl
    _ <= 2*R:=hspan
  have ht1:((t-1:ℕ):E)<=2*R/s:=(le_div_iff₀ hs).mpr hprod
  have ht_eq:(S.card:E)=((t-1:ℕ):E)+1:=by
   rw [← himg_card];change (t:E)=((t-1:ℕ):E)+1;rw [Nat.cast_sub (by omega:1<=t),Nat.cast_one];ring
  linarith
lemma card_filter_sq_congr_prime_sq_le_two {P p1 p2:ℕ} {a1 A:ℤ}
  (_hP:2<=P) (hp1_ico:p1∈Finset.Ico P (2*P)) (hp1:Nat.Prime p1)
  (hp2:Nat.Prime p2) (h12:p1≠p2) (ha1_ne:a1≠0) (ha1_lt:|a1| < (P:ℤ)^2) :
  ((Finset.Ico P (2*P)).filter (fun p3 =>
   Nat.Prime p3/\p3≠p1/\((p1:ℤ)^2∣a1*(p2:ℤ)^2*(p3:ℤ)^2-A))).card<=2:=by
 let F:=(Finset.Ico P (2*P)).filter (fun p3 =>
  Nat.Prime p3/\p3≠p1/\((p1:ℤ)^2∣a1*(p2:ℤ)^2*(p3:ℤ)^2-A))
 change F.card<=2
 by_contra hgt
 have hge3:3<=F.card:=by omega
 let emb:=F.orderEmbOfFin rfl;let x:=emb ⟨0,by omega⟩;let y:=emb ⟨1,by omega⟩;let z:=emb ⟨2,by omega⟩;have hx_mem:x∈F:=Finset.orderEmbOfFin_mem F rfl _;have hy_mem:y∈F:=Finset.orderEmbOfFin_mem F rfl _;have hz_mem:z∈F:=Finset.orderEmbOfFin_mem F rfl _
 have hxy:x < y:=emb.strictMono (show (⟨0,by omega⟩:Fin F.card) < ⟨1,by omega⟩ by show 0 < 1;omega);have hyz:y < z:=emb.strictMono (show (⟨1,by omega⟩:Fin F.card) < ⟨2,by omega⟩ by show 1 < 2;omega);have hp1_ge:P<=p1:=(Finset.mem_Ico.mp hp1_ico).1
 have hnot_p1sq_a1:¬ ((p1:ℤ)^2∣a1):=by
  intro hdvd;have hle:(p1:ℤ)^2 ≤ |a1|:=Int.le_of_dvd (abs_pos.mpr ha1_ne) (int_dvd_abs hdvd);have hp1sq:(P:ℤ)^2<=(p1:ℤ)^2:=by nlinarith
  linarith
 have hdvd_sum:∀ u v:ℕ,u∈F->v∈F->u < v->(p1:ℤ)∣(u:ℤ)+(v:ℤ):=by
  intro u v hu hv huv;have hu_fl:=mem_filter.mp hu;have hv_fl:=mem_filter.mp hv
  have hsub:(p1:ℤ)^2∣a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2):=by
   have h1:=hv_fl.2.2.2;have h2:=hu_fl.2.2.2;have hdiff:a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2) = (a1*(p2:ℤ)^2*(v:ℤ)^2-A)-(a1*(p2:ℤ)^2*(u:ℤ)^2-A):=by ring
   rw [hdiff];exact dvd_sub h1 h2
  have hcop_p2:IsCoprime ((p1:ℤ)^2) ((p2:ℤ)^2):=by
   have hcopN:Nat.Coprime p1 p2:=(Nat.coprime_primes hp1 hp2).mpr h12;exact ((Nat.isCoprime_iff_coprime.mpr hcopN).pow_left).pow_right
  have hdiv1:(p1:ℤ)^2∣a1*((v:ℤ)^2-(u:ℤ)^2):=by
   have hrew:a1*(p2:ℤ)^2*((v:ℤ)^2-(u:ℤ)^2) = (p2:ℤ)^2*(a1*((v:ℤ)^2-(u:ℤ)^2)):=by ring
   rw [hrew] at hsub;exact hcop_p2.dvd_of_dvd_mul_left hsub
  have hp1_int:Prime (p1:ℤ):=Nat.prime_iff_prime_int.mp hp1
  have hp1_dvd_sq:(p1:ℤ)∣(v:ℤ)^2-(u:ℤ)^2:=by
   by_cases hpa:(p1:ℤ)∣a1
   ·
    rcases hpa with ⟨a1',ha1'⟩
    have hnot_p1_a1':¬ ((p1:ℤ)∣a1'):=by
     intro h;rcases h with ⟨k,rfl⟩;exact hnot_p1sq_a1 ⟨k,by rw [ha1'];ring⟩
    have hd2:(p1:ℤ)∣a1'*((v:ℤ)^2-(u:ℤ)^2):=by
     rcases hdiv1 with ⟨k,hk⟩;refine ⟨k,?_⟩;have hmul:(p1:ℤ)*(a1'*((v:ℤ)^2-(u:ℤ)^2))=(p1:ℤ)*((p1:ℤ)*k):=by rw [ha1'] at hk;linarith
     exact mul_left_cancel₀ (by exact_mod_cast hp1.ne_zero) hmul
    exact (hp1_int.dvd_or_dvd hd2).resolve_left hnot_p1_a1'
   ·
    have h1:(p1:ℤ)∣a1*((v:ℤ)^2-(u:ℤ)^2) :=(dvd_pow_self (p1:ℤ) (by norm_num:2≠0)).trans hdiv1;exact (hp1_int.dvd_or_dvd h1).resolve_left hpa
  have hfac:(v:ℤ)^2-(u:ℤ)^2=((v:ℤ)-(u:ℤ))*((u:ℤ)+(v:ℤ)):=by ring
  rw [hfac] at hp1_dvd_sq;rcases hp1_int.dvd_or_dvd hp1_dvd_sq with hsub_d | hadd_d
  ·
   exfalso
   have hle:(p1:ℤ)<=(v:ℤ)-(u:ℤ):=Int.le_of_dvd (by omega) hsub_d;have hu_ge:P<=u:=(Finset.mem_Ico.mp hu_fl.1).1;have hv_lt:v < 2*P:=(Finset.mem_Ico.mp hv_fl.1).2;omega
  · exact hadd_d
 have h1:(p1:ℤ)∣(x:ℤ)+(y:ℤ):=hdvd_sum x y hx_mem hy_mem hxy;have h2:(p1:ℤ)∣(x:ℤ)+(z:ℤ):=hdvd_sum x z hx_mem hz_mem (hxy.trans hyz)
 have h3:(p1:ℤ)∣(z:ℤ)-(y:ℤ):=by
  have:(z:ℤ)-(y:ℤ)=((x:ℤ)+(z:ℤ))-((x:ℤ)+(y:ℤ)):=by ring
  rw [this];exact dvd_sub h2 h1
 have hle:(p1:ℤ)<=(z:ℤ)-(y:ℤ):=Int.le_of_dvd (by omega) h3;have hy_ge:P<=y:=(Finset.mem_Ico.mp (mem_filter.mp hy_mem).1).1;have hz_lt:z < 2*P:=(Finset.mem_Ico.mp (mem_filter.mp hz_mem).1).2;omega
def IsMinPrimeSqDiv (P p n:ℕ):Prop := p∈Finset.Ico P (2*P)/\Nat.Prime p/\p^2∣n ∧ ∀ q∈Finset.Ico P (2*P),Nat.Prime q->q^2∣n->p<=q
lemma isMinPrimeSqDiv_unique {P p p' n:ℕ} (h1:IsMinPrimeSqDiv P p n) (h2:IsMinPrimeSqDiv P p' n) :
  p=p' :=
 le_antisymm (h1.2.2.2 p' h2.1 h2.2.1 h2.2.2.1) (h2.2.2.2 p h1.1 h1.2.1 h1.2.2.1)
lemma isMinPrimeSqDiv_of_mul_dvd {P p r d:ℕ} (h:IsMinPrimeSqDiv P p (p^2*(d*r))) :
  IsMinPrimeSqDiv P p (p^2*r):=by
 refine ⟨h.1,h.2.1,dvd_mul_right _ _,?_⟩;intro q hq_ico hq_pr hq_dvd;apply h.2.2.2 q hq_ico hq_pr;have hmul:p^2*r∣p^2*(d*r):=⟨d,by ring⟩;exact hq_dvd.trans hmul
def PrimeTriples (P:ℕ):Finset (ℕ × ℕ × ℕ) := ((Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))).filter (fun t =>
  Nat.Prime t.1/\Nat.Prime t.2.1/\Nat.Prime t.2.2 ∧
  t.1≠t.2.1/\t.1≠t.2.2/\t.2.1≠t.2.2)
lemma card_primeTriples_le (P:ℕ):((PrimeTriples P).card:E)<=(P:E)^3:=by
 have h1:(PrimeTriples P).card ≤ ((Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))).card :=Finset.card_filter_le _ _;simp only [Finset.card_product,Nat.card_Ico] at h1;have h2:2*P-P=P:=by omega
 rw [h2] at h1;have hcast:((PrimeTriples P).card:E)<=(P:E)*((P:E)*(P:E)):=by exact_mod_cast h1
 linarith

def toIntTriple (q:ℕ × ℕ × ℕ):ℤ × ℤ × ℤ:=((q.1:ℤ),(q.2.1:ℤ),(q.2.2:ℤ))
lemma toIntTriple_injective:Function.Injective toIntTriple:=by
 intro a b h;simp only [toIntTriple,Prod.mk.injEq,Nat.cast_inj] at h;rcases a with ⟨a1,a2,a3⟩;rcases b with ⟨b1,b2,b3⟩;simp only [Prod.mk.injEq] at h ⊢;exact h
def FiberRank3 (Q:Finset (ℕ × ℕ × ℕ)):Prop :=∃ w1∈Q,∃ w2∈Q,∃ w3∈Q,det3 (toIntTriple w1) (toIntTriple w2) (toIntTriple w3)≠0
def FiberRank2 (Q:Finset (ℕ × ℕ × ℕ)):Prop := ¬ FiberRank3 Q ∧ ∃ w1∈Q,∃ w2∈Q,
  let u:=toIntTriple w1;let v:=toIntTriple w2
  u.2.1*v.2.2-u.2.2*v.2.1≠0 ∨
  u.2.2*v.1-u.1*v.2.2≠0 ∨
  u.1*v.2.1-u.2.1*v.1≠0
def FiberRank1 (Q:Finset (ℕ × ℕ × ℕ)):Prop :=Q.Nonempty/\¬ FiberRank3 Q/\¬ FiberRank2 Q
section
open Classical

set_option maxHeartbeats 800000 in
lemma rank2_fiber_normal_and_bounds_gen {N H P:ℕ} (hN:1<=N) (hH:1<=H) (hP:1<=P)
  {t:ℕ × ℕ × ℕ} (ht:t∈PrimeTriples P)
  (Q:Finset (ℕ × ℕ × ℕ))
  (hQ_box:∀ q∈Q, t.1^2*q.1<=2*N ∧ t.2.1^2*q.2.1<=2*N ∧ t.2.2^2*q.2.2<=2*N ∧
    |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ) ∧
    |((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ) ∧
    |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| <= (H:ℤ))
  (hrk2:FiberRank2 Q) :
  ∃ a1 a2 a3:ℤ,Int.gcd (Int.gcd a1 a2:ℤ) a3=1 ∧ (∀ q∈Q,a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ)=0) ∧ (Q.card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a1:E)| (max |(a2:E)| |(a3:E)|)) ∧ (let A:ℤ:=a1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a2*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a3*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->(Q.card:E)<=3200*(H:E)^2 / |(A:E)|):=by
 rcases hrk2 with ⟨hno3,w1,hw1,w2,hw2,hcross⟩;let u:=toIntTriple w1;let v:=toIntTriple w2;let c1:ℤ:=u.2.1*v.2.2-u.2.2*v.2.1;let c2:ℤ:=u.2.2*v.1-u.1*v.2.2;let c3:ℤ:=u.1*v.2.1-u.2.1*v.1;have hc_ne:c1≠0\/c2≠0\/c3≠0:=hcross
 let g12:ℕ:=Int.gcd c1 c2;let gN:ℕ:=Int.gcd (g12:ℤ) c3;let g:ℤ:=(gN:ℤ)
 have hg_pos:0 < g:=by
  have:gN≠0:=by
   intro h0;have h3:c3=0:=(Int.gcd_eq_zero_iff.mp h0).2;have h12:(g12:ℤ)=0:=(Int.gcd_eq_zero_iff.mp h0).1;have hg12_0:g12=0:=by omega
   have h1:=(Int.gcd_eq_zero_iff.mp hg12_0).1;have h2:=(Int.gcd_eq_zero_iff.mp hg12_0).2;rcases hc_ne with h | h | h <;> contradiction
  dsimp [g];exact_mod_cast Nat.pos_of_ne_zero this
 have hg_dvd1:g∣c1:=(Int.gcd_dvd_left (g12:ℤ) c3).trans (Int.gcd_dvd_left c1 c2);have hg_dvd2:g∣c2:=(Int.gcd_dvd_left (g12:ℤ) c3).trans (Int.gcd_dvd_right c1 c2);have hg_dvd3:g∣c3:=Int.gcd_dvd_right (g12:ℤ) c3;let a1:ℤ:=c1/g;let a2:ℤ:=c2/g;let a3:ℤ:=c3/g
 have ha1_mul:g*a1=c1:=Int.mul_ediv_cancel' hg_dvd1;have ha2_mul:g*a2=c2:=Int.mul_ediv_cancel' hg_dvd2;have ha3_mul:g*a3=c3:=Int.mul_ediv_cancel' hg_dvd3
 have hprim:Int.gcd (Int.gcd a1 a2:ℤ) a3=1:=by
  set d:=Int.gcd (Int.gcd a1 a2:ℤ) a3
  have hd_pos:0 < d:=by
   apply Nat.pos_of_ne_zero;intro h0;have h3:a3=0:=(Int.gcd_eq_zero_iff.mp h0).2;have h12Z:(Int.gcd a1 a2:ℤ)=0:=(Int.gcd_eq_zero_iff.mp h0).1;have h12N:Int.gcd a1 a2=0:=by exact_mod_cast h12Z
   have h1:a1=0:=(Int.gcd_eq_zero_iff.mp h12N).1;have h2:a2=0:=(Int.gcd_eq_zero_iff.mp h12N).2;rw [h1,mul_zero] at ha1_mul;rw [h2,mul_zero] at ha2_mul;rw [h3,mul_zero] at ha3_mul;rcases hc_ne with h | h | h <;> exact h (by omega)
  have hd_dvd_a1:(d:ℤ)∣a1:=(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left a1 a2);have hd_dvd_a2:(d:ℤ)∣a2:=(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right a1 a2);have hd_dvd_a3:(d:ℤ)∣a3:=Int.gcd_dvd_right _ _
  have hgd_dvd_c1:((gN*d:ℕ):ℤ)∣c1:=by push_cast;exact ha1_mul ▸ mul_dvd_mul_left g hd_dvd_a1
  have hgd_dvd_c2:((gN*d:ℕ):ℤ)∣c2:=by push_cast;exact ha2_mul ▸ mul_dvd_mul_left g hd_dvd_a2
  have hgd_dvd_c3:((gN*d:ℕ):ℤ)∣c3:=by push_cast;exact ha3_mul ▸ mul_dvd_mul_left g hd_dvd_a3
  have hgd_dvd_g12:((gN*d:ℕ):ℤ)∣(g12:ℤ):=Int.ofNat_dvd.mpr (Int.dvd_gcd hgd_dvd_c1 hgd_dvd_c2);have hgd_dvd_gN:gN*d∣gN:=Int.dvd_gcd hgd_dvd_g12 hgd_dvd_c3;have hle:gN*d<=gN:=Nat.le_of_dvd (by dsimp [g] at hg_pos;omega) hgd_dvd_gN
  have hgN_pos:0 < gN:=by dsimp [g] at hg_pos;omega
  nlinarith
 have hplane:∀ q∈Q,a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ)=0:=by
  intro q hq
  have hdet0:det3 u v (toIntTriple q)=0:=by
   by_contra hne;exact hno3 ⟨w1,hw1,w2,hw2,q,hq,hne⟩
  have hdot:c1*(q.1:ℤ)+c2*(q.2.1:ℤ)+c3*(q.2.2:ℤ)=0:=by dsimp [det3,toIntTriple,c1,c2,c3] at hdet0 ⊢;linarith
  have hmul:g*(a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ))=0:=by linear_combination (q.1:ℤ)*ha1_mul+(q.2.1:ℤ)*ha2_mul+(q.2.2:ℤ)*ha3_mul+hdot
  exact (mul_eq_zero.mp hmul).resolve_left hg_pos.ne'
 have ht_fl:=mem_filter.mp ht;have ht_prod:=mem_product.mp ht_fl.1;have ht_prod2:=mem_product.mp ht_prod.2;have hp1_ico:=Finset.mem_Ico.mp ht_prod.1;have hp2_ico:=Finset.mem_Ico.mp ht_prod2.1;have hp3_ico:=Finset.mem_Ico.mp ht_prod2.2
 have hP_pos:(0:E) < (P:E):=by exact_mod_cast hP
 let Ma:E:=max |(a1:E)| (max |(a2:E)| |(a3:E)|)
 have hsym_bound:∀ A_bd:E,0 < A_bd → (∀ q∈Q,((t.1:E)^2*(q.1:E)<=A_bd) ∧ ((t.2.1:E)^2*(q.2.1:E)<=A_bd) ∧ ((t.2.2:E)^2*(q.2.2:E)<=A_bd)) → (Q.card:E)<=100*A_bd*(H:E)/((P:E)^4*Ma):=by
  intro A_bd hAbd hQbd
  have ha_ne:a1≠0\/a2≠0\/a3≠0:=by
   rcases hc_ne with h | h | h
   · left;intro h0;rw [h0,mul_zero] at ha1_mul;exact h ha1_mul.symm
   · right;left;intro h0;rw [h0,mul_zero] at ha2_mul;exact h ha2_mul.symm
   · right;right;intro h0;rw [h0,mul_zero] at ha3_mul;exact h ha3_mul.symm
  have hperm:∀ (p1 p2 p3:ℕ) (b1 b2 b3:ℤ) (perm:ℕ × ℕ × ℕ->ℤ × ℤ × ℤ),P<=p1->P<=p2->P<=p3 → Function.Injective perm → b1≠0->|(b1:E)| = Ma → Int.gcd (Int.gcd b1 b2:ℤ) b3=1 → (∀ q∈Q,b1*(perm q).1+b2*(perm q).2.1+b3*(perm q).2.2=0) → (∀ q∈Q,|((p3:E)^2)*((perm q).2.2:E)| ≤ A_bd ∧
            |((p2:E)^2)*((perm q).2.1:E)-((p3:E)^2)*((perm q).2.2:E)| ≤ (H:E) ∧
            |((p1:E)^2)*((perm q).1:E)-((p3:E)^2)*((perm q).2.2:E)| ≤ (H:E)) →
     (let pu:=perm w1;let pv:=perm w2
      pu.2.1*pv.2.2-pu.2.2*pv.2.1≠0 ∨
      pu.2.2*pv.1-pu.1*pv.2.2≠0 ∨
      pu.1*pv.2.1-pu.2.1*pv.1≠0) →
     (Q.card:E)<=100*A_bd*(H:E)/((P:E)^4*Ma):=by
   intro p1 p2 p3 b1 b2 b3 perm hp1 hp2 hp3 hinj hb1 hMa hpr hpl hbox hli;let S:=Q.image perm;have hcard:(Q.card:E)=(S.card:E):=by exact_mod_cast (Finset.card_image_of_injective Q hinj).symm
   have hres:=card_rank2_plane_le
     (p1:=(p1:E)^2) (p2:=(p2:E)^2) (p3:=(p3:E)^2)
     (A:=A_bd) (B:=(H:E))
     (pow_pos (by exact_mod_cast (show 0 < p1 by omega)) 2)
     (pow_pos (by exact_mod_cast (show 0 < p2 by omega)) 2)
     (pow_pos (by exact_mod_cast (show 0 < p3 by omega)) 2)
     hAbd (by positivity) b1 b2 b3 hb1 hpr S
     (by intro z hz;rcases Finset.mem_image.mp hz with ⟨q,hq,rfl⟩;exact hpl q hq)
     (by intro z hz;rcases Finset.mem_image.mp hz with ⟨q,hq,rfl⟩;exact hbox q hq)
     ⟨perm w1,Finset.mem_image_of_mem _ hw1,perm w2,Finset.mem_image_of_mem _ hw2,hli⟩
   rw [hMa] at hres;rw [hcard]
   have hden:(P:E)^4<=(p2:E)^2*(p3:E)^2:=by
     have h2:(P:E)^2<=(p2:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2) 2;have h3:(P:E)^2<=(p3:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp3) 2
     calc
       (P:E)^4=(P:E)^2*(P:E)^2:=by ring
       _ <= (p2:E)^2*(p3:E)^2:=mul_le_mul h2 h3 (by positivity) (by positivity)
   have hMa_pos:0 < Ma:=by rw [← hMa];exact abs_pos.mpr (by exact_mod_cast hb1)
   have hden2:(P:E)^4*Ma<=(p2:E)^2*(p3:E)^2*Ma :=mul_le_mul_of_nonneg_right hden hMa_pos.le
   calc
     (S.card:E)<=100*A_bd*(H:E)/((p2:E)^2*(p3:E)^2*Ma):=hres
     _ <= 100*A_bd*(H:E)/((P:E)^4*Ma) :=div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
  have hgcd_sym12:Int.gcd (Int.gcd a2 a1:ℤ) a3=1:=by rw [Int.gcd_comm a2 a1];exact hprim
  have hgcd_cyc:Int.gcd (Int.gcd a3 a1:ℤ) a2=1:=by
   set d:=Int.gcd (Int.gcd a3 a1:ℤ) a2;have hd_dvd3:(d:ℤ)∣a3:=(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left a3 a1);have hd_dvd1:(d:ℤ)∣a1:=(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right a3 a1);have hd_dvd2:(d:ℤ)∣a2:=Int.gcd_dvd_right _ _
   have hd_dvd12:(d:ℤ)∣(Int.gcd a1 a2:ℤ):=Int.ofNat_dvd.mpr (Int.dvd_gcd hd_dvd1 hd_dvd2)
   have hd_dvd_1:d∣1:=by
     have:=Int.dvd_gcd hd_dvd12 hd_dvd3;rwa [hprim] at this
   exact Nat.eq_one_of_dvd_one hd_dvd_1
  have hMa_pos:0 < Ma:=by
   dsimp [Ma];rcases ha_ne with h | h | h
   · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_max_left _ _)
   · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_trans (le_max_left _ _) (le_max_right _ _))
   · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_trans (le_max_right _ _) (le_max_right _ _))
  rcases le_total |(a1:E)| (max |(a2:E)| |(a3:E)|) with h1_le | h1_ge
  ·
   rcases le_total |(a2:E)| |(a3:E)| with h2_le | h2_ge
   ·
     have hMa3:|(a3:E)| = Ma:=by dsimp [Ma];rw [max_eq_right h1_le,max_eq_right h2_le]
     have ha3_ne:a3≠0:=by intro h;rw [h,Int.cast_zero,abs_zero] at hMa3;linarith
     refine hperm t.2.2 t.1 t.2.1 a3 a1 a2 (fun q=>((q.2.2:ℤ),(q.1:ℤ),(q.2.1:ℤ)))
       hp3_ico.1 hp1_ico.1 hp2_ico.1 ?_ ha3_ne hMa3 hgcd_cyc ?_ ?_ ?_
     ·
       intro x y h;simp only [Prod.mk.injEq,Nat.cast_inj] at h;rcases x with ⟨x1,x2,x3⟩;rcases y with ⟨y1,y2,y3⟩;simp only [Prod.mk.injEq] at h ⊢;exact ⟨h.2.1,h.2.2,h.1⟩
     · intro q hq;have:=hplane q hq;linarith
     ·
       intro q hq;have hfl:=hQ_box q hq;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
       · dsimp only;rw [abs_of_nonneg (by positivity)];exact hqb.2.1
       ·
        dsimp only;have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.2;exact_mod_cast h
       ·
        dsimp only;have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1;rw [abs_sub_comm];exact_mod_cast h
     ·
       dsimp [u,v,toIntTriple] at hcross ⊢;rcases hcross with h | h | h
       · right;left;exact h
       · right;right;exact h
       · left;exact h
   ·
     have hMa2:|(a2:E)| = Ma:=by dsimp [Ma];rw [max_eq_right h1_le,max_eq_left h2_ge]
     have ha2_ne:a2≠0:=by intro h;rw [h,Int.cast_zero,abs_zero] at hMa2;linarith
     refine hperm t.2.1 t.1 t.2.2 a2 a1 a3 (fun q=>((q.2.1:ℤ),(q.1:ℤ),(q.2.2:ℤ)))
       hp2_ico.1 hp1_ico.1 hp3_ico.1 ?_ ha2_ne hMa2 hgcd_sym12 ?_ ?_ ?_
     ·
       intro x y h;simp only [Prod.mk.injEq,Nat.cast_inj] at h;rcases x with ⟨x1,x2,x3⟩;rcases y with ⟨y1,y2,y3⟩;simp only [Prod.mk.injEq] at h ⊢;exact ⟨h.2.1,h.1,h.2.2⟩
     · intro q hq;have:=hplane q hq;linarith
     ·
       intro q hq;have hfl:=hQ_box q hq;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
       · dsimp only;rw [abs_of_nonneg (by positivity)];exact hqb.2.2
       ·
        dsimp only;have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.1;exact_mod_cast h
       ·
        dsimp only;have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1;exact_mod_cast h
     ·
       dsimp [u,v,toIntTriple] at hcross ⊢;rcases hcross with h | h | h
       · right;left;intro h0;exact h (by linarith)
       · left;intro h0;exact h (by linarith)
       · right;right;intro h0;exact h (by linarith)
  ·
   have hMa1:|(a1:E)| = Ma:=by dsimp [Ma];rw [max_eq_left h1_ge]
   have ha1_ne:a1≠0:=by intro h;rw [h,Int.cast_zero,abs_zero] at hMa1;linarith
   refine hperm t.1 t.2.1 t.2.2 a1 a2 a3 toIntTriple
     hp1_ico.1 hp2_ico.1 hp3_ico.1 toIntTriple_injective ha1_ne hMa1 hprim hplane ?_ hcross
   intro q hq;have hfl:=hQ_box q hq;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
   · dsimp [toIntTriple];rw [abs_of_nonneg (by positivity)];exact hqb.2.2
   ·
     dsimp [toIntTriple];have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1;exact_mod_cast h
   ·
     dsimp [toIntTriple];have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.1;exact_mod_cast h
 have hbd1:(Q.card:E)<=200*(N:E)*(H:E)/((P:E)^4*Ma):=by
  have h:=hsym_bound (2*(N:E)) (by positivity) (by
   intro q hq;have hfl:=hQ_box q hq
   exact ⟨by exact_mod_cast hfl.1,by exact_mod_cast hfl.2.1,by exact_mod_cast hfl.2.2.1⟩)
  have hrew:100*(2*(N:E))*(H:E)/((P:E)^4*Ma) = 200*(N:E)*(H:E)/((P:E)^4*Ma):=by ring
  linarith
 refine ⟨a1,a2,a3,hprim,hplane,hbd1,?_⟩;dsimp only;intro hAne;set A:ℤ:=a1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a2*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a3*(t.1:ℤ)^2*(t.2.1:ℤ)^2;have hAR_pos:0 < |(A:E)|:=abs_pos.mpr (by exact_mod_cast hAne)
 have hMa_pos:0 < Ma:=by
  dsimp [Ma]
  have ha_ne:a1≠0\/a2≠0\/a3≠0:=by
   by_contra hall;push Not at hall
   have h0:A=0:=by dsimp [A];rw [hall.1,hall.2.1,hall.2.2];ring
   exact hAne h0
  rcases ha_ne with h | h | h
  · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_max_left _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h)) (le_trans (le_max_right _ _) (le_max_right _ _))
 have ha1_le:|(a1:E)| ≤ Ma:=le_max_left _ _;have ha2_le:|(a2:E)| ≤ Ma:=le_trans (le_max_left _ _) (le_max_right _ _);have ha3_le:|(a3:E)| ≤ Ma:=le_trans (le_max_right _ _) (le_max_right _ _)
 have hp1_sq:(t.1:E)^2<=4*(P:E)^2:=by
  have:(t.1:E)<=2*(P:E):=by exact_mod_cast hp1_ico.2.le
  nlinarith
 have hp2_sq:(t.2.1:E)^2<=4*(P:E)^2:=by
  have:(t.2.1:E)<=2*(P:E):=by exact_mod_cast hp2_ico.2.le
  nlinarith
 have hp3_sq:(t.2.2:E)^2<=4*(P:E)^2:=by
  have:(t.2.2:E)<=2*(P:E):=by exact_mod_cast hp3_ico.2.le
  nlinarith
 have hQ_Abd:∀ q∈Q,((t.1:E)^2*(q.1:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|) ∧ ((t.2.1:E)^2*(q.2.1:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|) ∧ ((t.2.2:E)^2*(q.2.2:E)<=32*(P:E)^4*Ma*(H:E) / |(A:E)|):=by
  intro q hq;have hfl:=hQ_box q hq;have hplR:(a1:E)*(q.1:E)+(a2:E)*(q.2.1:E)+(a3:E)*(q.2.2:E)=0:=by exact_mod_cast hplane q hq
  have hd13:|(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.1
  have hd23:|(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.2.1
  have hd12:|(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.2.2
  have hA_cast:(A:E)=(a1:E)*(t.2.1:E)^2*(t.2.2:E)^2 + (a2:E)*(t.1:E)^2*(t.2.2:E)^2+(a3:E)*(t.1:E)^2*(t.2.1:E)^2:=by dsimp [A];push_cast;ring
  have hstep_coord:∀ (p_k q_k:E),0<=q_k->p_k^2<=4*(P:E)^2 →
     |(A:E)*q_k| ≤ 8*(P:E)^2*Ma*(H:E) →
     p_k^2*q_k<=32*(P:E)^4*Ma*(H:E) / |(A:E)|:=by
   intro pk qk hqk hpk hAq;rw [abs_mul,abs_of_nonneg hqk] at hAq;rw [le_div_iff₀ hAR_pos]
   calc
     pk^2*qk * |(A:E)| = pk^2*(|(A:E)| * qk):=by ring
     _ <= (4*(P:E)^2)*(8*(P:E)^2*Ma*(H:E)) :=mul_le_mul hpk hAq (by positivity) (by positivity)
     _ = 32*(P:E)^4*Ma*(H:E):=by ring
  refine ⟨hstep_coord (t.1:E) (q.1:E) (Nat.cast_nonneg _) hp1_sq ?_,hstep_coord (t.2.1:E) (q.2.1:E) (Nat.cast_nonneg _) hp2_sq ?_,hstep_coord (t.2.2:E) (q.2.2:E) (Nat.cast_nonneg _) hp3_sq ?_⟩
  ·
   have hid:(A:E)*(q.1:E) = (a2:E)*(t.2.2:E)^2*((t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)) + (a3:E)*(t.2.1:E)^2*((t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)):=by rw [hA_cast];linear_combination (t.2.1:E)^2*(t.2.2:E)^2*hplR
   rw [hid]
   calc
     _ <= |(a2:E)*(t.2.2:E)^2*((t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E))| +
        |(a3:E)*(t.2.1:E)^2*((t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E))|:=abs_add_le _ _
     _ = |(a2:E)| * (t.2.2:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| +
        |(a3:E)| * (t.2.1:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (t.2.2:E)),abs_of_nonneg (sq_nonneg (t.2.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
  ·
   have hid:(A:E)*(q.2.1:E) = (a1:E)*(t.2.2:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.1:E)^2*(q.1:E)) + (a3:E)*(t.1:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)):=by rw [hA_cast];linear_combination (t.1:E)^2*(t.2.2:E)^2*hplR
   rw [hid]
   calc
     _ <= |(a1:E)*(t.2.2:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.1:E)^2*(q.1:E))| +
        |(a3:E)*(t.1:E)^2*((t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E))|:=abs_add_le _ _
     _ = |(a1:E)| * (t.2.2:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| +
        |(a3:E)| * (t.1:E)^2 * |(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (t.2.2:E)),abs_of_nonneg (sq_nonneg (t.1:E)),abs_sub_comm ((t.2.1:E)^2*(q.2.1:E)) ((t.1:E)^2*(q.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
  ·
   have hid:(A:E)*(q.2.2:E) = (a1:E)*(t.2.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.1:E)^2*(q.1:E)) + (a2:E)*(t.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.2.1:E)^2*(q.2.1:E)):=by rw [hA_cast];linear_combination (t.1:E)^2*(t.2.1:E)^2*hplR
   rw [hid]
   calc
     _ <= |(a1:E)*(t.2.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.1:E)^2*(q.1:E))| +
        |(a2:E)*(t.1:E)^2*((t.2.2:E)^2*(q.2.2:E)-(t.2.1:E)^2*(q.2.1:E))|:=abs_add_le _ _
     _ = |(a1:E)| * (t.2.1:E)^2 * |(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)| +
        |(a2:E)| * (t.1:E)^2 * |(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)|:=by
       rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (t.2.1:E)),abs_of_nonneg (sq_nonneg (t.1:E)),abs_sub_comm ((t.2.2:E)^2*(q.2.2:E)) ((t.1:E)^2*(q.1:E)),abs_sub_comm ((t.2.2:E)^2*(q.2.2:E)) ((t.2.1:E)^2*(q.2.1:E))]
     _ <= Ma*(4*(P:E)^2)*(H:E)+Ma*(4*(P:E)^2)*(H:E):=by gcongr
     _ = 8*(P:E)^2*Ma*(H:E):=by ring
 have hbd2:=hsym_bound (32*(P:E)^4*Ma*(H:E) / |(A:E)|) (by positivity) hQ_Abd;have hsimp:100*(32*(P:E)^4*Ma*(H:E) / |(A:E)|)*(H:E)/((P:E)^4*Ma) = 3200*(H:E)^2 / |(A:E)|:=by field_simp [hP_pos.ne',hMa_pos.ne',hAR_pos.ne'];ring
 rw [hsimp] at hbd2;exact hbd2
set_option maxHeartbeats 800000 in
lemma sum_rank2_fibers_le_gen {N H P:ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P) (hHP:H<=4*P)
  (Q:(ℕ × ℕ × ℕ)->Finset (ℕ × ℕ × ℕ))
  (hQ_box:∀ t∈PrimeTriples P, ∀ q∈Q t, t.1^2*q.1<=2*N ∧ t.2.1^2*q.2.1<=2*N ∧ t.2.2^2*q.2.2<=2*N ∧
    |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ) ∧
    |((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| <= (H:ℤ) ∧
    |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| <= (H:ℤ)) :
  (∑ t∈(PrimeTriples P).filter (fun t=>FiberRank2 (Q t)),((Q t).card:E)) ≤ 200*(N:E)*(H:E)/(P:E)^3 + 200000*(H:E)^3 + min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
      (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)):=by
 classical
 let R2:=(PrimeTriples P).filter (fun t=>FiberRank2 (Q t));have hP_pos:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
 have hN_pos:(0:E) < (N:E):=by exact_mod_cast hN
 have hH_pos:(0:E) < (H:E):=by exact_mod_cast hH
 have hex:∀ t∈R2,∃ a:ℤ × ℤ × ℤ,Int.gcd (Int.gcd a.1 a.2.1:ℤ) a.2.2=1 ∧ (∀ q∈Q t,a.1*(q.1:ℤ)+a.2.1*(q.2.1:ℤ)+a.2.2*(q.2.2:ℤ)=0) ∧ ((Q t).card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a.1:E)| (max |(a.2.1:E)| |(a.2.2:E)|)) ∧ (let A:ℤ:=a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((Q t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
  intro t ht;rcases mem_filter.mp ht with ⟨ht_pr,hrk2⟩;obtain ⟨a1,a2,a3,h1,h2,h3,h4⟩:=rank2_fiber_normal_and_bounds_gen hN hH (by omega) ht_pr (Q t) (hQ_box t ht_pr) hrk2;exact ⟨(a1,a2,a3),h1,h2,h3,h4⟩
 let normOf:(ℕ × ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t=>if h:t∈R2 then Classical.choose (hex t h) else (0,0,0)
 have hnorm_spec:∀ t∈R2,
   let a:=normOf t
   Int.gcd (Int.gcd a.1 a.2.1:ℤ) a.2.2=1 ∧
   (∀ q∈Q t,a.1*(q.1:ℤ)+a.2.1*(q.2.1:ℤ)+a.2.2*(q.2.2:ℤ)=0) ∧
   ((Q t).card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a.1:E)| (max |(a.2.1:E)| |(a.2.2:E)|)) ∧
   (let A:ℤ:=a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((Q t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
  intro t ht;simp only [normOf,ht,↓reduceDIte];exact Classical.choose_spec (hex t ht)
 let A_of:(ℕ × ℕ × ℕ)->ℤ:=fun t =>
  let a:=normOf t
  a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 +
  a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 +
  a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
 let M_of:(ℕ × ℕ × ℕ)->ℤ:=fun t =>
  let a:=normOf t
  max |a.1| (max |a.2.1| |a.2.2|)
 let R2_big:=R2.filter (fun t=>(P:ℤ)^2<=M_of t);let R2_small:=R2.filter (fun t=>¬ ((P:ℤ)^2<=M_of t));let R2_zero:=R2_small.filter (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2=0)
 let R2_main:=R2_small.filter (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2≠0)
 have hsplit:∑ t∈R2,((Q t).card:E) = (∑ t∈R2_big,((Q t).card:E)) + (∑ t∈R2_zero,((Q t).card:E)) + (∑ t∈R2_main,((Q t).card:E)):=by
  rw [← Finset.sum_filter_add_sum_filter_not R2 (fun t=>(P:ℤ)^2<=M_of t)];rw [← Finset.sum_filter_add_sum_filter_not R2_small (fun t=>(normOf t).1*(normOf t).2.1*(normOf t).2.2=0)];ring
 have hA_ne_of_small:∀ t∈R2_small,A_of t≠0:=by
  intro t ht hA0;rcases mem_filter.mp ht with ⟨htR2,hMlt⟩
  push Not at hMlt
  have ht_pr:=(mem_filter.mp htR2).1;have ht_fl:=mem_filter.mp ht_pr;have ht_prod:=mem_product.mp ht_fl.1;have ht_prod2:=mem_product.mp ht_prod.2;have hsp:=hnorm_spec t htR2;set a:=normOf t
  have ha_ne:a.1≠0\/a.2.1≠0\/a.2.2≠0:=by
   by_contra hall;push Not at hall
   have:=hsp.1;rw [hall.1,hall.2.1,hall.2.2] at this;simp at this
  have hdvd_i:∀ (pi pj pk:ℕ) (ai aj ak:ℤ),Nat.Prime pi->Nat.Prime pj->Nat.Prime pk->pi≠pj->pi≠pk → ai*(pj:ℤ)^2*(pk:ℤ)^2+aj*(pi:ℤ)^2*(pk:ℤ)^2+ak*(pi:ℤ)^2*(pj:ℤ)^2=0 → (pi:ℤ)^2∣ai:=by
   intro pi pj pk ai aj ak hpi hpj hpk hij hik hsum0;have h1:(pi:ℤ)^2∣ai*((pj:ℤ)^2*(pk:ℤ)^2) :=⟨-(aj*(pk:ℤ)^2+ak*(pj:ℤ)^2),by linarith⟩
   have hcopj:IsCoprime ((pi:ℤ)^2) ((pj:ℤ)^2) :=((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hpi hpj).mpr hij)).pow_left).pow_right
   have hcopk:IsCoprime ((pi:ℤ)^2) ((pk:ℤ)^2) :=((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hpi hpk).mpr hik)).pow_left).pow_right;exact (hcopj.mul_right hcopk).dvd_of_dvd_mul_right h1
  rcases ha_ne with h1 | h2 | h3
  ·
   have hd:=hdvd_i t.1 t.2.1 t.2.2 a.1 a.2.1 a.2.2 ht_fl.2.1 ht_fl.2.2.1 ht_fl.2.2.2.1
     ht_fl.2.2.2.2.1 ht_fl.2.2.2.2.2.1 hA0
   have hle:(t.1:ℤ)^2 ≤ |a.1|:=Int.le_of_dvd (abs_pos.mpr h1) (int_dvd_abs hd);have hp1:P<=t.1:=(Finset.mem_Ico.mp ht_prod.1).1;have hPsq:(P:ℤ)^2<=(t.1:ℤ)^2:=by nlinarith
   have hM:|a.1| ≤ M_of t:=le_max_left _ _;omega
  ·
   have hd:=hdvd_i t.2.1 t.1 t.2.2 a.2.1 a.1 a.2.2 ht_fl.2.2.1 ht_fl.2.1 ht_fl.2.2.2.1
     ht_fl.2.2.2.2.1.symm ht_fl.2.2.2.2.2.2 (by dsimp [A_of] at hA0;linarith)
   have hle:(t.2.1:ℤ)^2 ≤ |a.2.1|:=Int.le_of_dvd (abs_pos.mpr h2) (int_dvd_abs hd);have hp2:P<=t.2.1:=(Finset.mem_Ico.mp ht_prod2.1).1;have hPsq:(P:ℤ)^2<=(t.2.1:ℤ)^2:=by nlinarith
   have hM:|a.2.1| ≤ M_of t:=le_trans (le_max_left _ _) (le_max_right _ _);omega
  ·
   have hd:=hdvd_i t.2.2 t.1 t.2.1 a.2.2 a.1 a.2.1 ht_fl.2.2.2.1 ht_fl.2.1 ht_fl.2.2.1
     ht_fl.2.2.2.2.2.1.symm ht_fl.2.2.2.2.2.2.symm (by dsimp [A_of] at hA0;linarith)
   have hle:(t.2.2:ℤ)^2 ≤ |a.2.2|:=Int.le_of_dvd (abs_pos.mpr h3) (int_dvd_abs hd);have hp3:P<=t.2.2:=(Finset.mem_Ico.mp ht_prod2.2).1;have hPsq:(P:ℤ)^2<=(t.2.2:ℤ)^2:=by nlinarith
   have hM:|a.2.2| ≤ M_of t:=le_trans (le_max_right _ _) (le_max_right _ _);omega
 have hbig:∑ t∈R2_big,((Q t).card:E) ≤ 200*(N:E)*(H:E)/(P:E)^3:=by
  have hterm:∀ t∈R2_big,((Q t).card:E) ≤ 200*(N:E)*(H:E)/(P:E)^6:=by
   intro t ht;rcases mem_filter.mp ht with ⟨htR2,hMge⟩;have hsp:=hnorm_spec t htR2
   have hMR:(P:E)^2<=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by
     have h1:(P:E)^2<=(M_of t:E):=by exact_mod_cast hMge
     have h2:(M_of t:E)=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by dsimp [M_of];push_cast;rfl
     linarith
   have hden:(P:E)^6<=(P:E)^4*max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by
     calc
      (P:E)^6=(P:E)^4*(P:E)^2:=by ring
      _ <= _:=mul_le_mul_of_nonneg_left hMR (by positivity)
   exact hsp.2.2.1.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos 6) hden)
  calc
   _ <= ∑ _t∈R2_big,(200*(N:E)*(H:E)/(P:E)^6):=sum_le_sum hterm
   _ = (R2_big.card:E)*(200*(N:E)*(H:E)/(P:E)^6):=by simp
   _ <= (P:E)^3*(200*(N:E)*(H:E)/(P:E)^6):=by
     have h1:(R2_big.card:E)<=((PrimeTriples P).card:E):=by exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
     exact mul_le_mul_of_nonneg_right (h1.trans (card_primeTriples_le P)) (by positivity)
   _ = 200*(N:E)*(H:E)/(P:E)^3:=by field_simp [hP_pos.ne']
 have hzero:∑ t∈R2_zero,((Q t).card:E)<=200000*(H:E)^3:=by
  by_cases hne:R2_zero.Nonempty
  ·
   have hterm:∀ t∈R2_zero,((Q t).card:E)<=3200*(H:E)^2/(P:E)^2:=by
     intro t ht;rcases mem_filter.mp ht with ⟨ht_sm,hprod0⟩;have htR2:t∈R2:=(mem_filter.mp ht_sm).1;have hAne:A_of t≠0:=hA_ne_of_small t ht_sm;have hsp:=hnorm_spec t htR2;have ht_prod:=mem_product.mp (mem_filter.mp (mem_filter.mp htR2).1).1
     have ht_prod2:=mem_product.mp ht_prod.2
     have hA_ge:(P:E)^2 ≤ |(A_of t:E)|:=by
      rcases mul_eq_zero.mp hprod0 with h12 | h3
      ·
       rcases mul_eq_zero.mp h12 with h1 | h2
       ·
        have hd:(t.1:ℤ)^2∣A_of t :=⟨(normOf t).2.1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.2.1:ℤ)^2,by dsimp [A_of];rw [h1];ring⟩;have hle:(t.1:ℤ)^2 ≤ |A_of t|:=Int.le_of_dvd (abs_pos.mpr hAne) (int_dvd_abs hd);have hp:P<=t.1:=(Finset.mem_Ico.mp ht_prod.1).1
        have:(P:ℤ)^2 ≤ |A_of t|:=by nlinarith
        exact_mod_cast this
       ·
        have hd:(t.2.1:ℤ)^2∣A_of t :=⟨(normOf t).1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.1:ℤ)^2,by dsimp [A_of];rw [h2];ring⟩;have hle:(t.2.1:ℤ)^2 ≤ |A_of t|:=Int.le_of_dvd (abs_pos.mpr hAne) (int_dvd_abs hd);have hp:P<=t.2.1:=(Finset.mem_Ico.mp ht_prod2.1).1
        have:(P:ℤ)^2 ≤ |A_of t|:=by nlinarith
        exact_mod_cast this
      ·
       have hd:(t.2.2:ℤ)^2∣A_of t :=⟨(normOf t).1*(t.2.1:ℤ)^2+(normOf t).2.1*(t.1:ℤ)^2,by dsimp [A_of];rw [h3];ring⟩;have hle:(t.2.2:ℤ)^2 ≤ |A_of t|:=Int.le_of_dvd (abs_pos.mpr hAne) (int_dvd_abs hd);have hp:P<=t.2.2:=(Finset.mem_Ico.mp ht_prod2.2).1
       have:(P:ℤ)^2 ≤ |A_of t|:=by nlinarith
       exact_mod_cast this
     exact (hsp.2.2.2 hAne).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hP_pos) hA_ge)
   have hP_le:(P:E)<=60*(H:E):=by
     rcases hne with ⟨t0,ht0⟩;have h1:=hterm t0 ht0;have hrk2:=(mem_filter.mp (mem_filter.mp (mem_filter.mp ht0).1).1).2;rcases hrk2 with ⟨_,w1,hw1,_⟩;have hge1:(1:E)<=((Q t0).card:E):=by exact_mod_cast Finset.card_pos.mpr ⟨w1,hw1⟩
     have hsq:(P:E)^2<=3200*(H:E)^2:=by
      have:=(le_div_iff₀ (sq_pos_of_pos hP_pos)).mp (hge1.trans h1);linarith
     nlinarith [sq_nonneg ((P:E)-60*(H:E))]
   calc
     _ <= ∑ _t∈R2_zero,(3200*(H:E)^2/(P:E)^2):=sum_le_sum hterm
     _ = (R2_zero.card:E)*(3200*(H:E)^2/(P:E)^2):=by simp
     _ <= (P:E)^3*(3200*(H:E)^2/(P:E)^2):=by
      have h1:(R2_zero.card:E)<=((PrimeTriples P).card:E):=by exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (Finset.card_filter_le _ _)
      exact mul_le_mul_of_nonneg_right (h1.trans (card_primeTriples_le P)) (by positivity)
     _ = 3200*(H:E)^2*(P:E):=by field_simp [hP_pos.ne']
     _ <= 3200*(H:E)^2*(60*(H:E)):=mul_le_mul_of_nonneg_left hP_le (by positivity)
     _ <= 200000*(H:E)^3:=by nlinarith [pow_pos hH_pos 3]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty];positivity
 let Kmax:ℕ:=3200*H^2+1;let B_log:ℕ:=Nat.log 2 Kmax+2
 let layer:ℕ->Finset (ℕ × ℕ × ℕ):=fun k =>
  R2_main.filter (fun t=>2^k<=(Q t).card ∧ (Q t).card < 2^(k+1))
 have hmain_layers:∑ t∈R2_main,((Q t).card:E) ≤ ∑ k∈Finset.range B_log,(2*(2:E)^k*((layer k).card:E)):=by
  have hcov:R2_main=(Finset.range B_log).biUnion layer:=by
   ext t;simp only [Finset.mem_biUnion,Finset.mem_range,layer,mem_filter];constructor
   ·
     intro ht;have hrk2:=(mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2;rcases hrk2 with ⟨_,w1,hw1,_⟩;have hpos:1<=(Q t).card:=Finset.card_pos.mpr ⟨w1,hw1⟩;have hA_ne:A_of t≠0:=hA_ne_of_small t (mem_filter.mp ht).1
     have hA_ge1:(1:E) ≤ |(A_of t:E)|:=by exact_mod_cast Int.one_le_abs hA_ne
     have hsp:=hnorm_spec t (mem_filter.mp (mem_filter.mp ht).1).1;have hcard_le:((Q t).card:E)<=3200*(H:E)^2 :=(hsp.2.2.2 hA_ne).trans (div_le_self (by positivity) hA_ge1)
     have hcard_nat:(Q t).card<=Kmax:=by
      have:(Q t).card<=3200*H^2:=by exact_mod_cast hcard_le
      dsimp [Kmax];omega
     let k:=Nat.log 2 (Q t).card;refine ⟨k,?_,ht,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) _⟩
     have:=Nat.log_mono_right (b:=2) hcard_nat
     dsimp [B_log];omega
   · rintro ⟨_,_,ht,_,_⟩;exact ht
  have hdisj:Set.PairwiseDisjoint (↑(Finset.range B_log):Set ℕ) layer:=by
   intro k1 _ k2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro t ht1 ht2;have h1:=(mem_filter.mp ht1).2;have h2:=(mem_filter.mp ht2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
   ·
     have:2^(k1+1)<=2^k2:=Nat.pow_le_pow_right (by norm_num) (by omega)
     omega
   ·
     have:2^(k2+1)<=2^k1:=Nat.pow_le_pow_right (by norm_num) (by omega)
     omega
  rw [hcov,Finset.sum_biUnion hdisj];apply sum_le_sum;intro k _
  calc
   ∑ t∈layer k,((Q t).card:E)
      ≤ ∑ _t∈layer k,(2*(2:E)^k):=by
     apply sum_le_sum;intro t ht;have hlt:(Q t).card<=2^(k+1):=(mem_filter.mp ht).2.2.le
     have:((Q t).card:E)<=(2:E)^(k+1):=by exact_mod_cast hlt
     rw [pow_succ'] at this;linarith
   _ = 2*(2:E)^k*((layer k).card:E):=by simp;ring
 have hlayer_triv:∀ k,((layer k).card:E)<=(P:E)^3:=fun k =>
  (by exact_mod_cast (((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans
   (Finset.card_filter_le _ _)).trans (Finset.card_filter_le _ _):((layer k).card:E)<=((PrimeTriples P).card:E)).trans
   (card_primeTriples_le P)
 have hlayer_MA:∀ k,∀ t∈layer k,(M_of t:E)<=200*(N:E)*(H:E)/((P:E)^4*(2:E)^k) ∧
   |(A_of t:E)| ≤ 3200*(H:E)^2/(2:E)^k:=by
  intro k t ht;rcases mem_filter.mp ht with ⟨ht_m,hge,_⟩;have ht_sm:t∈R2_small:=(mem_filter.mp ht_m).1;have htR2:t∈R2:=(mem_filter.mp ht_sm).1;have hsp:=hnorm_spec t htR2;have hK_le:(2:E)^k<=((Q t).card:E):=by exact_mod_cast hge
  have hAne:A_of t≠0:=hA_ne_of_small t ht_sm;have hAR_pos:0 < |(A_of t:E)|:=abs_pos.mpr (by exact_mod_cast hAne);have hMR_eq:(M_of t:E)=max |((normOf t).1:E)| (max |((normOf t).2.1:E)| |((normOf t).2.2:E)|):=by dsimp [M_of];push_cast;rfl
  have hMR_pos:0 < (M_of t:E):=by
   have h1:(normOf t).1≠0:=by
     have:=(mem_filter.mp ht_m).2
     intro h0;exact this (by rw [h0];simp)
   rw [hMR_eq];exact lt_of_lt_of_le (abs_pos.mpr (by exact_mod_cast h1)) (le_max_left _ _)
  refine ⟨?_,?_⟩
  ·
   have h1:=hK_le.trans hsp.2.2.1;rw [← hMR_eq,le_div_iff₀ (by positivity)] at h1;rw [le_div_iff₀ (by positivity)];linarith
  ·
   have h1:=hK_le.trans (hsp.2.2.2 hAne);rw [le_div_iff₀ hAR_pos] at h1;rw [le_div_iff₀ (by positivity)];linarith
 have hlayer_2A:∀ k,((layer k).card:E) ≤ 4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*((2:E)^k)^2):=by
  intro k;let K:E:=(2:E)^k;let Mmax:ℕ:=⌊200*(N:E)*(H:E)/((P:E)^4*K)⌋₊;let key:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℤ × ℤ:=fun t=>(t.1,t.2.1,(normOf t).1,(normOf t).2.1)
  let Kset:=(Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P)) ×ˢ
     ((Finset.Icc (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0)×ˢ((Finset.Icc (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0)
  by_cases hM0:Mmax=0
  ·
   have hemp:layer k=∅:=by
     rw [Finset.eq_empty_iff_forall_notMem];intro t ht;have hM:=(hlayer_MA k t ht).1
     have hlt1:200*(N:E)*(H:E)/((P:E)^4*K) < 1:=by
      have:=Nat.floor_eq_zero.mp hM0;exact this
     have ha1_ne:(normOf t).1≠0:=by
      have:=(mem_filter.mp (mem_filter.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have hge1:(1:E)<=(M_of t:E):=by
      have:(1:ℤ) ≤ |(normOf t).1|:=Int.one_le_abs ha1_ne
      have:(1:ℤ)<=M_of t:=le_trans this (le_max_left _ _)
      exact_mod_cast this
     linarith
   rw [hemp,Finset.card_empty,Nat.cast_zero];positivity
  ·
   have hMmax_pos:1<=Mmax:=Nat.pos_of_ne_zero hM0;have hMmax_le:(Mmax:E)<=200*(N:E)*(H:E)/((P:E)^4*K) :=Nat.floor_le (by positivity)
   have hkey_in:∀ t∈layer k,key t∈Kset:=by
     intro t ht;have ht_pr:=(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1).1;have ht_prod:=mem_product.mp (mem_filter.mp ht_pr).1;have ht_prod2:=mem_product.mp ht_prod.2;have hM:=(hlayer_MA k t ht).1
     have hM_nat:M_of t<=(Mmax:ℤ):=by
      have h1:(M_of t:E)<=200*(N:E)*(H:E)/((P:E)^4*K):=hM;have hnn:(0:ℤ)<=M_of t:=le_trans (abs_nonneg _) (le_max_left _ _);have hcast_tn:((M_of t).toNat:E)=(M_of t:E):=by exact_mod_cast Int.toNat_of_nonneg hnn
      have h2:(M_of t).toNat<=Mmax:=Nat.le_floor (by rw [hcast_tn];exact h1);omega
     have ha1_bd:|(normOf t).1| ≤ (Mmax:ℤ):=le_trans (le_max_left _ _) hM_nat;have ha2_bd:|(normOf t).2.1| ≤ (Mmax:ℤ):=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_nat
     have ha1_ne:(normOf t).1≠0:=by
      have:=(mem_filter.mp (mem_filter.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have ha2_ne:(normOf t).2.1≠0:=by
      have:=(mem_filter.mp (mem_filter.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     simp only [Kset,key,mem_product,mem_erase,Finset.mem_Icc];exact ⟨ht_prod.1,ht_prod2.1,⟨ha1_ne,abs_le.mp ha1_bd⟩,⟨ha2_ne,abs_le.mp ha2_bd⟩⟩
   have hfib_2A:∀ w∈Kset,((layer k).filter (fun t=>key t=w)).card<=2*10^6:=by
     intro w _;let F:=(layer k).filter (fun t=>key t=w);let α0:E:=-((w.2.2.1:E)/(w.1:E)^2+(w.2.2.2:E)/(w.2.1:E)^2)
     have hF_bd:∀ t∈F,|((normOf t).2.2:E)/(t.2.2:E)^2-α0| ≤ 3200*(H:E)^2/(K*(P:E)^6):=by
      intro t ht;rcases mem_filter.mp ht with ⟨ht_lk,hkw⟩;have ht_pr:=(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht_lk).1).1).1).1;have ht_prod:=mem_product.mp (mem_filter.mp ht_pr).1;have ht_prod2:=mem_product.mp ht_prod.2
      have hp1:(P:E)<=(t.1:E):=by exact_mod_cast (Finset.mem_Ico.mp ht_prod.1).1
      have hp2:(P:E)<=(t.2.1:E):=by exact_mod_cast (Finset.mem_Ico.mp ht_prod2.1).1
      have hp3:(P:E)<=(t.2.2:E):=by exact_mod_cast (Finset.mem_Ico.mp ht_prod2.2).1
      have hp1_pos:(0:E) < (t.1:E):=lt_of_lt_of_le hP_pos hp1;have hp2_pos:(0:E) < (t.2.1:E):=lt_of_lt_of_le hP_pos hp2;have hp3_pos:(0:E) < (t.2.2:E):=lt_of_lt_of_le hP_pos hp3
      have heq:((normOf t).2.2:E)/(t.2.2:E)^2-α0 = (A_of t:E)/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=by
       have hw1:w.1=t.1:=congrArg Prod.fst hkw.symm;have hw2:w.2.1=t.2.1:=congrArg (fun x=>x.2.1) hkw.symm;have hw3:w.2.2.1=(normOf t).1:=congrArg (fun x=>x.2.2.1) hkw.symm;have hw4:w.2.2.2=(normOf t).2.1:=congrArg (fun x=>x.2.2.2) hkw.symm
       dsimp [α0,A_of];rw [hw1,hw2,hw3,hw4];push_cast;field_simp [hp1_pos.ne',hp2_pos.ne',hp3_pos.ne'];ring
      have hden_pos:0 < (t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2 :=mul_pos (mul_pos (sq_pos_of_pos hp1_pos) (sq_pos_of_pos hp2_pos)) (sq_pos_of_pos hp3_pos);rw [heq,abs_div,abs_of_pos hden_pos];have hA:=(hlayer_MA k t ht_lk).2
      have hden:(P:E)^6<=(t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=by
       have h12:(P:E)^4<=(t.1:E)^2*(t.2.1:E)^2:=by
        calc
          (P:E)^4=(P:E)^2*(P:E)^2:=by ring
          _ <= (t.1:E)^2*(t.2.1:E)^2 :=mul_le_mul (pow_le_pow_left₀ hP_pos.le hp1 2) (pow_le_pow_left₀ hP_pos.le hp2 2) (by positivity) (by positivity)
       calc
        (P:E)^6=(P:E)^4*(P:E)^2:=by ring
        _ <= _:=mul_le_mul h12 (pow_le_pow_left₀ hP_pos.le hp3 2) (by positivity) (by positivity)
      calc
       |(A_of t:E)| / ((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2)
          ≤ (3200*(H:E)^2/K)/(P:E)^6 :=
        div_le_div₀ (by positivity) hA (pow_pos hP_pos 6) hden
       _ = 3200*(H:E)^2/(K*(P:E)^6):=by ring
     have hF_sep:∀ t1∈F,∀ t2∈F,t1≠t2 → 1/(16*(P:E)^4) ≤ |((normOf t1).2.2:E)/(t1.2.2:E)^2 -
        ((normOf t2).2.2:E)/(t2.2.2:E)^2|:=by
      intro t1 ht1 t2 ht2 hne;rcases mem_filter.mp ht1 with ⟨ht1_lk,hkw1⟩;rcases mem_filter.mp ht2 with ⟨ht2_lk,hkw2⟩;have ht1_pr:=(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht1_lk).1).1).1).1
      have ht2_pr:=(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht2_lk).1).1).1).1;have hfl1:=mem_filter.mp ht1_pr;have hfl2:=mem_filter.mp ht2_pr;have hp3_1_ico:=Finset.mem_Ico.mp (mem_product.mp (mem_product.mp hfl1.1).2).2
      have hp3_2_ico:=Finset.mem_Ico.mp (mem_product.mp (mem_product.mp hfl2.1).2).2
      have hp3_ne:t1.2.2≠t2.2.2:=by
       intro heq;apply hne;have hkw:key t1=key t2:=hkw1.trans hkw2.symm;rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [key,Prod.mk.injEq] at hkw heq ⊢;exact ⟨hkw.1,hkw.2.1,heq⟩
      have ha3_1_ne:(normOf t1).2.2≠0:=by
       have:=(mem_filter.mp (mem_filter.mp ht1_lk).1).2
       intro h0;exact this (by rw [h0];simp)
      have ha3_1_lt:|(normOf t1).2.2| < (P:ℤ)^2:=by
       have hlt:M_of t1 < (P:ℤ)^2:=lt_of_not_ge (mem_filter.mp (mem_filter.mp (mem_filter.mp ht1_lk).1).1).2
       have:|(normOf t1).2.2| ≤ M_of t1:=le_trans (le_max_right _ _) (le_max_right _ _)
       omega
      have hnum_ne:(normOf t1).2.2*(t2.2.2:ℤ)^2-(normOf t2).2.2*(t1.2.2:ℤ)^2≠0:=by
       intro h0;have hd:(t1.2.2:ℤ)^2∣(normOf t1).2.2*(t2.2.2:ℤ)^2:=⟨(normOf t2).2.2,by linarith⟩
       have hcop:IsCoprime ((t1.2.2:ℤ)^2) ((t2.2.2:ℤ)^2) :=((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hfl1.2.2.2.1 hfl2.2.2.2.1).mpr hp3_ne)).pow_left).pow_right;have hd1:(t1.2.2:ℤ)^2∣(normOf t1).2.2:=hcop.dvd_of_dvd_mul_right hd
       have hle:(t1.2.2:ℤ)^2 ≤ |(normOf t1).2.2|:=Int.le_of_dvd (abs_pos.mpr ha3_1_ne) (int_dvd_abs hd1);have hPsq:(P:ℤ)^2<=(t1.2.2:ℤ)^2:=by have:=hp3_1_ico.1;nlinarith
       omega
      have hnum_ge1:(1:E) ≤ |((normOf t1).2.2:E)*(t2.2.2:E)^2-((normOf t2).2.2:E)*(t1.2.2:E)^2|:=by
       have:(1:ℤ) ≤ |(normOf t1).2.2*(t2.2.2:ℤ)^2-(normOf t2).2.2*(t1.2.2:ℤ)^2| :=Int.one_le_abs hnum_ne
       exact_mod_cast this
      have hp3_1_pos:(0:E) < (t1.2.2:E):=by exact_mod_cast (show 0 < t1.2.2 by have:=hp3_1_ico.1;omega)
      have hp3_2_pos:(0:E) < (t2.2.2:E):=by exact_mod_cast (show 0 < t2.2.2 by have:=hp3_2_ico.1;omega)
      have hdiff_eq:((normOf t1).2.2:E)/(t1.2.2:E)^2-((normOf t2).2.2:E)/(t2.2.2:E)^2 = (((normOf t1).2.2:E)*(t2.2.2:E)^2-((normOf t2).2.2:E)*(t1.2.2:E)^2) / ((t1.2.2:E)^2*(t2.2.2:E)^2):=by field_simp [hp3_1_pos.ne',hp3_2_pos.ne']
      have hden2_pos:0 < (t1.2.2:E)^2*(t2.2.2:E)^2 :=mul_pos (sq_pos_of_pos hp3_1_pos) (sq_pos_of_pos hp3_2_pos);rw [hdiff_eq,abs_div,abs_of_pos hden2_pos]
      have hden:(t1.2.2:E)^2*(t2.2.2:E)^2<=16*(P:E)^4:=by
       have h1:(t1.2.2:E)^2<=4*(P:E)^2:=by
        have:(t1.2.2:E)<=2*(P:E):=by exact_mod_cast hp3_1_ico.2.le
        nlinarith
       have h2:(t2.2.2:E)^2<=4*(P:E)^2:=by
        have:(t2.2.2:E)<=2*(P:E):=by exact_mod_cast hp3_2_ico.2.le
        nlinarith
       calc
        _ <= (4*(P:E)^2)*(4*(P:E)^2):=mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 16*(P:E)^4:=by ring
      exact div_le_div₀ (by norm_num) hnum_ge1 hden2_pos hden
     have hsep_res:=card_separated_interval_le F (fun t=>((normOf t).2.2:E)/(t.2.2:E)^2)
      (by positivity) (by positivity) hF_bd hF_sep
     have hbound:1+2*(3200*(H:E)^2/(K*(P:E)^6))/(1/(16*(P:E)^4))<=2*10^6:=by
      have hK_ge1:(1:E)<=K:=one_le_pow₀ (by norm_num:(1:E)<=2);have hHP_R:(H:E)<=4*(P:E):=by exact_mod_cast hHP
      have hHP2:(H:E)^2/(P:E)^2<=16:=by rw [div_le_iff₀ (sq_pos_of_pos hP_pos)];nlinarith
      have hrew:2*(3200*(H:E)^2/(K*(P:E)^6))/(1/(16*(P:E)^4)) = 102400*((H:E)^2/(P:E)^2)/K:=by field_simp [hP_pos.ne',(by positivity:K≠0)];ring
      rw [hrew]
      have hdiv:102400*((H:E)^2/(P:E)^2)/K<=102400*16:=by
       calc
        _ <= 102400*((H:E)^2/(P:E)^2):=div_le_self (by positivity) hK_ge1
        _ <= 102400*16:=by linarith
      linarith
     have hF_le:(F.card:E)<=2*10^6:=hsep_res.trans hbound;exact_mod_cast hF_le
   have hpart:(layer k).card=∑ w∈Kset,((layer k).filter (fun t=>key t=w)).card:=by
     rw [← card_biUnion]
     ·
      congr 1;ext t;simp only [Finset.mem_biUnion,mem_filter];constructor
      · intro ht;exact ⟨key t,hkey_in t ht,ht,rfl⟩
      · rintro ⟨_,_,ht,_⟩;exact ht
     ·
      intro w1 _ w2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro t h1 h2;exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   have hKset_card:(Kset.card:E)<=4*(P:E)^2*(Mmax:E)^2:=by
     have herase:((Finset.Icc (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0).card=2*Mmax:=by
      rw [card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc];omega
     have h1:Kset.card=P*(P*((2*Mmax)*(2*Mmax))):=by
      simp only [Kset,Finset.card_product,Nat.card_Ico,herase];have h2P:2*P-P=P:=by omega
      rw [h2P]
     have h2:Kset.card=4*P^2*Mmax^2:=by rw [h1];ring
     exact_mod_cast h2.le
   have htot:((layer k).card:E)<=(Kset.card:E)*(2*10^6:E):=by
     rw [hpart,Nat.cast_sum]
     calc
      _ <= ∑ _w∈Kset,(2*10^6:E):=sum_le_sum (fun w hw=>by exact_mod_cast hfib_2A w hw)
      _ = _:=by simp
   calc
     ((layer k).card:E)<=4*(P:E)^2*(Mmax:E)^2*(2*10^6):=by
      have:=mul_le_mul_of_nonneg_right hKset_card (by norm_num:(0:E)<=2*10^6)
      linarith
     _ <= 4*(P:E)^2*(200*(N:E)*(H:E)/((P:E)^4*K))^2*(2*10^6):=by
      have:=pow_le_pow_left₀ (Nat.cast_nonneg Mmax) hMmax_le 2
      gcongr
     _ = (32*10^10:E)*((N:E)^2*(H:E)^2/((P:E)^6*K^2)):=by field_simp [hP_pos.ne',(by positivity:K≠0)];ring
     _ <= (4*10^11:E)*((N:E)^2*(H:E)^2/((P:E)^6*K^2)) :=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
     _ = 4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*K^2):=by ring
 have hlayer_2B:∀ k,((layer k).card:E) ≤ 2*10^7*(N:E)*(H:E)^3/((P:E)^2*((2:E)^k)^2):=by
  intro k;let K:E:=(2:E)^k;let Mmax:ℕ:=⌊200*(N:E)*(H:E)/((P:E)^4*K)⌋₊;let Amax:ℕ:=⌊3200*(H:E)^2/K⌋₊
  by_cases hMA0:Mmax=0\/Amax=0
  ·
   have hemp:layer k=∅:=by
     rw [Finset.eq_empty_iff_forall_notMem];intro t ht;have hMA:=hlayer_MA k t ht;rcases hMA0 with hM0 | hA0
     ·
      have hlt1:200*(N:E)*(H:E)/((P:E)^4*K) < 1:=Nat.floor_eq_zero.mp hM0
      have ha1_ne:(normOf t).1≠0:=by
       have:=(mem_filter.mp (mem_filter.mp ht).1).2
       intro h0;exact this (by rw [h0];simp)
      have hge1:(1:E)<=(M_of t:E):=by
       have:(1:ℤ)<=M_of t:=le_trans (Int.one_le_abs ha1_ne) (le_max_left _ _)
       exact_mod_cast this
      linarith
     ·
      have hlt1:3200*(H:E)^2/K < 1:=Nat.floor_eq_zero.mp hA0;have hAne:A_of t≠0:=hA_ne_of_small t (mem_filter.mp (mem_filter.mp ht).1).1;have hge1:(1:E) ≤ |(A_of t:E)|:=by exact_mod_cast Int.one_le_abs hAne
      linarith
   rw [hemp,Finset.card_empty,Nat.cast_zero];positivity
  ·
   push Not at hMA0
   have hMmax_pos:1<=Mmax:=Nat.pos_of_ne_zero hMA0.1;have hAmax_pos:1<=Amax:=Nat.pos_of_ne_zero hMA0.2;have hMmax_le:(Mmax:E)<=200*(N:E)*(H:E)/((P:E)^4*K):=Nat.floor_le (by positivity);have hAmax_le:(Amax:E)<=3200*(H:E)^2/K:=Nat.floor_le (by positivity)
   let key:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℤ × ℤ:=fun t=>(t.1,t.2.1,(normOf t).1,A_of t)
   let Kset:=(Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P)) ×ˢ
      ((Finset.Icc (-(Mmax:ℤ)) (Mmax:ℤ)).erase 0) ×ˢ
      ((Finset.Icc (-(Amax:ℤ)) (Amax:ℤ)).erase 0)
   have hkey_in:∀ t∈layer k,key t∈Kset:=by
     intro t ht;have ht_pr:=(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1).1;have ht_prod:=mem_product.mp (mem_filter.mp ht_pr).1;have ht_prod2:=mem_product.mp ht_prod.2;have hMA:=hlayer_MA k t ht
     have hM_nat:M_of t<=(Mmax:ℤ):=by
      have hnn:(0:ℤ)<=M_of t:=le_trans (abs_nonneg _) (le_max_left _ _);have hcast_tn:((M_of t).toNat:E)=(M_of t:E):=by exact_mod_cast Int.toNat_of_nonneg hnn
      have h2:(M_of t).toNat<=Mmax:=Nat.le_floor (by rw [hcast_tn];exact hMA.1);omega
     have hA_nat:|A_of t| ≤ (Amax:ℤ):=by
      have hnn:(0:ℤ) ≤ |A_of t|:=abs_nonneg _
      have hcast_tn:((|A_of t|).toNat:E) = |(A_of t:E)|:=by
       have h1:((|A_of t|).toNat:E)=((|A_of t|:ℤ):E):=by exact_mod_cast Int.toNat_of_nonneg hnn
       rw [h1];exact Int.cast_abs
      have h2:(|A_of t|).toNat<=Amax:=Nat.le_floor (by rw [hcast_tn];exact hMA.2);omega
     have ha1_ne:(normOf t).1≠0:=by
      have:=(mem_filter.mp (mem_filter.mp ht).1).2
      intro h0;exact this (by rw [h0];simp)
     have hA_ne:A_of t≠0:=hA_ne_of_small t (mem_filter.mp (mem_filter.mp ht).1).1;simp only [Kset,key,mem_product,mem_erase,Finset.mem_Icc];exact ⟨ht_prod.1,ht_prod2.1,⟨ha1_ne,abs_le.mp (le_trans (le_max_left _ _) hM_nat)⟩,⟨hA_ne,abs_le.mp hA_nat⟩⟩
   have hfib_2B:∀ w∈Kset,((layer k).filter (fun t=>key t=w)).card<=2:=by
     intro w hw;let F:=(layer k).filter (fun t=>key t=w)
     by_cases hne:F.Nonempty
     ·
      rcases hne with ⟨t0,ht0⟩;have ht0_lk:=(mem_filter.mp ht0).1;have hkw0:=(mem_filter.mp ht0).2;have ht0_pr:=(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht0_lk).1).1).1).1;have hfl0:=mem_filter.mp ht0_pr
      have hw1:w.1=t0.1:=congrArg Prod.fst hkw0.symm;have hw2:w.2.1=t0.2.1:=congrArg (fun x=>x.2.1) hkw0.symm;have hw3:w.2.2.1=(normOf t0).1:=congrArg (fun x=>x.2.2.1) hkw0.symm;have hp1_ico:w.1∈Finset.Ico P (2*P):=(mem_product.mp hw).1
      have hp1_pr:Nat.Prime w.1:=hw1 ▸ hfl0.2.1;have hp2_pr:Nat.Prime w.2.1:=hw2 ▸ hfl0.2.2.1;have h12:w.1≠w.2.1:=by rw [hw1,hw2];exact hfl0.2.2.2.2.1
      have ha1_ne:w.2.2.1≠0:=(mem_erase.mp (mem_product.mp (mem_product.mp (mem_product.mp hw).2).2).1).1
      have ha1_lt:|w.2.2.1| < (P:ℤ)^2:=by
       rw [hw3];have hlt:M_of t0 < (P:ℤ)^2:=lt_of_not_ge (mem_filter.mp (mem_filter.mp (mem_filter.mp ht0_lk).1).1).2;exact lt_of_le_of_lt (le_max_left _ _) hlt
      have hinj:Set.InjOn (fun t:ℕ × ℕ × ℕ=>t.2.2) F:=by
       intro t1 ht1 t2 ht2 heq;have hk1:=(mem_filter.mp ht1).2;have hk2:=(mem_filter.mp ht2).2;have hk:key t1=key t2:=hk1.trans hk2.symm;rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [key,Prod.mk.injEq] at hk heq ⊢;exact ⟨hk.1,hk.2.1,heq⟩
      have hsub:F.image (fun t=>t.2.2) ⊆
        (Finset.Ico P (2*P)).filter (fun p3 =>
          Nat.Prime p3/\p3≠w.1/\((w.1:ℤ)^2∣w.2.2.1*(w.2.1:ℤ)^2*(p3:ℤ)^2-w.2.2.2)):=by
       intro p3 hp3;rcases Finset.mem_image.mp hp3 with ⟨t,htF,rfl⟩;rcases mem_filter.mp htF with ⟨ht_lk,hkw⟩;have ht_pr:=(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht_lk).1).1).1).1;have hfl:=mem_filter.mp ht_pr
       have h1:t.1=w.1:=congrArg Prod.fst hkw;have h2:t.2.1=w.2.1:=congrArg (fun x=>x.2.1) hkw;have h3:(normOf t).1=w.2.2.1:=congrArg (fun x=>x.2.2.1) hkw;have h4:A_of t=w.2.2.2:=congrArg (fun x=>x.2.2.2) hkw
       refine mem_filter.mpr ⟨(mem_product.mp (mem_product.mp hfl.1).2).2,hfl.2.2.2.1,by rw [← h1];exact hfl.2.2.2.2.2.1.symm,?_⟩;refine ⟨-((normOf t).2.1*(t.2.2:ℤ)^2+(normOf t).2.2*(t.2.1:ℤ)^2),?_⟩;rw [← h1,← h2,← h3,← h4];dsimp [A_of];ring
      calc
       F.card=(F.image (fun t=>t.2.2)).card:=(Finset.card_image_iff.mpr hinj).symm
       _ <= _:=Finset.card_le_card hsub
       _ <= 2:=card_filter_sq_congr_prime_sq_le_two (by omega) hp1_ico hp1_pr hp2_pr h12 ha1_ne ha1_lt
     · change F.card<=2;rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty];omega
   have hpart:(layer k).card=∑ w∈Kset,((layer k).filter (fun t=>key t=w)).card:=by
     rw [← card_biUnion]
     ·
      congr 1;ext t;simp only [Finset.mem_biUnion,mem_filter];constructor
      · intro ht;exact ⟨key t,hkey_in t ht,ht,rfl⟩
      · rintro ⟨_,_,ht,_⟩;exact ht
     ·
      intro w1 _ w2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro t h1 h2;exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   have hKset_card:(Kset.card:E)<=4*(P:E)^2*(Mmax:E)*(Amax:E):=by
     have herase:∀ m:ℕ,((Finset.Icc (-(m:ℤ)) (m:ℤ)).erase 0).card=2*m:=by
      intro m;rw [card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc];omega
     have h1:Kset.card=P*(P*((2*Mmax)*(2*Amax))):=by
      simp only [Kset,Finset.card_product,Nat.card_Ico,herase];have h2P:2*P-P=P:=by omega
      rw [h2P]
     have h2:Kset.card=4*P^2*Mmax*Amax:=by rw [h1];ring
     exact_mod_cast h2.le
   have htot:((layer k).card:E)<=(Kset.card:E)*2:=by
     rw [hpart,Nat.cast_sum]
     calc
      _ <= ∑ _w∈Kset,(2:E):=sum_le_sum (fun w hw=>by exact_mod_cast hfib_2B w hw)
      _ = _:=by simp
   calc
     ((layer k).card:E)<=8*(P:E)^2*(Mmax:E)*(Amax:E):=by linarith
     _ <= 8*(P:E)^2*(200*(N:E)*(H:E)/((P:E)^4*K))*(3200*(H:E)^2/K):=by gcongr
     _ = (5120000:E)*((N:E)*(H:E)^3/((P:E)^2*K^2)):=by field_simp [hP_pos.ne',(by positivity:K≠0)];ring
     _ <= (2*10^7:E)*((N:E)*(H:E)^3/((P:E)^2*K^2)) :=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
     _ = 2*10^7*(N:E)*(H:E)^3/((P:E)^2*K^2):=by ring
 have hmain_2A:∑ t∈R2_main,((Q t).card:E) ≤ 10^7*(N:E)*(H:E)/(P:E)^(3/2:E):=by
  have hsum:=sum_dyadic_min_le B_log (U:=(P:E)^3)
   (V:=4*10^11*(N:E)^2*(H:E)^2/(P:E)^6) (by positivity) (by positivity)
  have hterm:∀ k∈Finset.range B_log,2*(2:E)^k*((layer k).card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
           (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k):=by
   intro k _;have h1:(2:E)^k*((layer k).card:E)<=(2:E)^k*(P:E)^3 :=mul_le_mul_of_nonneg_left (hlayer_triv k) (by positivity)
   have h2:(2:E)^k*((layer k).card:E) ≤ 4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k:=by
     have h:=mul_le_mul_of_nonneg_left (hlayer_2A k) (by positivity:(0:E)<=(2:E)^k);have hrew:(2:E)^k*(4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*((2:E)^k)^2)) = 4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k:=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
     linarith
   linarith [le_min h1 h2]
  have hle1:∑ t∈R2_main,((Q t).card:E) ≤ 8*((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E):=by
   calc
     _ <= ∑ k∈Finset.range B_log,(2*(2:E)^k*((layer k).card:E)):=hmain_layers
     _ <= ∑ k∈Finset.range B_log,(2*min ((2:E)^k*(P:E)^3)
        (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k)):=sum_le_sum hterm
     _ = 2*∑ k∈Finset.range B_log,min ((2:E)^k*(P:E)^3)
        (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k):=(Finset.mul_sum _ _ _).symm
     _ <= 2*(4*((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E)) :=mul_le_mul_of_nonneg_left hsum (by norm_num)
     _ = _:=by ring
  have hsimp:((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E) ≤ 10^6*((N:E)*(H:E)/(P:E)^(3/2:E)):=by
   have hrew:(P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6) = (4*10^11:E)*(((N:E)*(H:E))^2/(P:E)^3):=by field_simp [hP_pos.ne']
   rw [hrew,mul_rpow (by positivity) (by positivity),div_rpow (by positivity) (by positivity),← rpow_natCast ((N:E)*(H:E)) 2,← rpow_mul (by positivity),← rpow_natCast (P:E) 3,← rpow_mul hP_pos.le];have h2half:(2:E)*(1/2:E)=1:=by norm_num
   have h3half:(3:E)*(1/2:E)=3/2:=by norm_num
   push_cast;rw [h2half,rpow_one,h3half]
   have hc:(4*10^11:E)^(1/2:E)<=10^6:=by
     have hle:(4*10^11:E)<=(10^6:E)^2:=by norm_num
     have hrp:=rpow_le_rpow (by positivity) hle (by norm_num:(0:E)<=1/2);rw [← rpow_natCast (10^6:E) 2,← rpow_mul (by positivity)] at hrp;push_cast at hrp;rw [h2half,rpow_one] at hrp;exact hrp
   exact mul_le_mul_of_nonneg_right hc (by positivity)
  calc
   ∑ t∈R2_main,((Q t).card:E)
      ≤ 8*(10^6*((N:E)*(H:E)/(P:E)^(3/2:E))) :=
     hle1.trans (mul_le_mul_of_nonneg_left hsimp (by norm_num))
   _ = (8*10^6:E)*((N:E)*(H:E)/(P:E)^(3/2:E)):=by ring
   _ <= (10^7:E)*((N:E)*(H:E)/(P:E)^(3/2:E)) :=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
   _ = 10^7*(N:E)*(H:E)/(P:E)^(3/2:E):=by ring
 have hmain_2B:∑ t∈R2_main,((Q t).card:E) ≤ 4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E):=by
  have hsum:=sum_dyadic_min_le B_log (U:=(P:E)^3)
   (V:=2*10^7*(N:E)*(H:E)^3/(P:E)^2) (by positivity) (by positivity)
  have hterm:∀ k∈Finset.range B_log,2*(2:E)^k*((layer k).card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
           (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k):=by
   intro k _;have h1:(2:E)^k*((layer k).card:E)<=(2:E)^k*(P:E)^3 :=mul_le_mul_of_nonneg_left (hlayer_triv k) (by positivity)
   have h2:(2:E)^k*((layer k).card:E) ≤ 2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k:=by
     have h:=mul_le_mul_of_nonneg_left (hlayer_2B k) (by positivity:(0:E)<=(2:E)^k);have hrew:(2:E)^k*(2*10^7*(N:E)*(H:E)^3/((P:E)^2*((2:E)^k)^2)) = 2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k:=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
     linarith
   linarith [le_min h1 h2]
  have hle1:∑ t∈R2_main,((Q t).card:E) ≤ 8*((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E):=by
   calc
     _ <= ∑ k∈Finset.range B_log,(2*(2:E)^k*((layer k).card:E)):=hmain_layers
     _ <= ∑ k∈Finset.range B_log,(2*min ((2:E)^k*(P:E)^3)
        (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k)):=sum_le_sum hterm
     _ = 2*∑ k∈Finset.range B_log,min ((2:E)^k*(P:E)^3)
        (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k):=(Finset.mul_sum _ _ _).symm
     _ <= 2*(4*((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E)) :=mul_le_mul_of_nonneg_left hsum (by norm_num)
     _ = _:=by ring
  have hsimp:((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E) ≤ 5000*((N:E)^(1/2:E)*((H:E)^(3/2:E)*(P:E)^(1/2:E))):=by
   have hrew:(P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2) = (2*10^7:E)*((N:E)*((H:E)^3*(P:E))):=by field_simp [hP_pos.ne']
   rw [hrew,mul_rpow (by positivity) (by positivity),mul_rpow hN_pos.le (by positivity),mul_rpow (by positivity) hP_pos.le,← rpow_natCast (H:E) 3,← rpow_mul hH_pos.le];have h2half:(2:E)*(1/2:E)=1:=by norm_num
   have h3half:(3:E)*(1/2:E)=3/2:=by norm_num
   push_cast;rw [h3half]
   have hc:(2*10^7:E)^(1/2:E)<=5000:=by
     have hle:(2*10^7:E)<=(5000:E)^2:=by norm_num
     have hrp:=rpow_le_rpow (by positivity) hle (by norm_num:(0:E)<=1/2);rw [← rpow_natCast (5000:E) 2,← rpow_mul (by positivity)] at hrp;push_cast at hrp;rw [h2half,rpow_one] at hrp;exact hrp
   exact mul_le_mul_of_nonneg_right hc (by positivity)
  calc
   ∑ t∈R2_main,((Q t).card:E)
      ≤ 8*(5000*((N:E)^(1/2:E)*((H:E)^(3/2:E)*(P:E)^(1/2:E)))) :=
     hle1.trans (mul_le_mul_of_nonneg_left hsimp (by norm_num))
   _ = 4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E):=by ring
 have hmain_min:=le_min hmain_2A hmain_2B;linarith

lemma sum_inv_sq_Icc_le (a b:ℕ) (ha:2<=a) :
  ∑ n∈Finset.Icc a b,(1:E)/(n:E)^2<=1/((a:E)-1):=by
 have ha1_pos:(0:E) < (a:E)-1:=by
  have:(2:E)<=(a:E):=by exact_mod_cast ha
  linarith
 by_cases hab:a<=b
 ·
  have hstep:∀ n∈Finset.Icc a b,(1:E)/(n:E)^2<=1/((n:E)-1)-1/(n:E):=by
   intro n hn;have hn_ge:a<=n:=(Finset.mem_Icc.mp hn).1;have hn2:(2:E)<=(n:E):=by exact_mod_cast (le_trans ha hn_ge)
   have hn_pos:(0:E) < (n:E):=by linarith
   have hn1_pos:(0:E) < (n:E)-1:=by linarith
   have hrhs:1/((n:E)-1)-1/(n:E)=1/(((n:E)-1)*(n:E)):=by field_simp [hn1_pos.ne',hn_pos.ne'];ring
   rw [hrhs];exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have htele:∀ m:ℕ,a<=m → ∑ n∈Finset.Icc a m,(1/((n:E)-1)-1/(n:E)) = 1/((a:E)-1)-1/(m:E):=by
   intro m hm
   induction m,hm using Nat.le_induction with
   | base=>simp
   | succ k hk ih =>
    have hIcc:Finset.Icc a (k+1)=insert (k+1) (Finset.Icc a k):=by ext x;simp only [Finset.mem_Icc,Finset.mem_insert];omega
    rw [hIcc,Finset.sum_insert (by simp),ih];push_cast;ring
  calc
   ∑ n∈Finset.Icc a b,(1:E)/(n:E)^2
     ≤ ∑ n∈Finset.Icc a b,(1/((n:E)-1)-1/(n:E)):=sum_le_sum hstep
   _ = 1/((a:E)-1)-1/(b:E):=htele b hab
   _ <= 1/((a:E)-1):=by linarith [show (0:E)<=1/(b:E) by positivity]
 ·
  have hemp:Finset.Icc a b=∅:=Finset.Icc_eq_empty hab;rw [hemp,Finset.sum_empty];positivity
lemma sum_inv_cube_Icc_le (a b:ℕ) (ha:2<=a) :
  ∑ n∈Finset.Icc a b,(1:E)/(n:E)^3<=1/((a:E)-1)^2:=by
 have ha1_pos:(0:E) < (a:E)-1:=by
  have:(2:E)<=(a:E):=by exact_mod_cast ha
  linarith
 calc
  ∑ n∈Finset.Icc a b,(1:E)/(n:E)^3
    ≤ ∑ n∈Finset.Icc a b,(1/((a:E)-1))*((1:E)/(n:E)^2):=by
   apply sum_le_sum;intro n hn;have hn_ge:(a:E)<=(n:E):=by exact_mod_cast (Finset.mem_Icc.mp hn).1
   have hn_pos:(0:E) < (n:E):=by linarith
   have h1:(1:E)/(n:E)<=1/((a:E)-1) :=div_le_div_of_nonneg_left (by norm_num) ha1_pos (by linarith);have h2:(1:E)/(n:E)^3=(1/(n:E))*(1/(n:E)^2):=by ring
   rw [h2];exact mul_le_mul_of_nonneg_right h1 (by positivity)
  _ = (1/((a:E)-1))*∑ n∈Finset.Icc a b,(1:E)/(n:E)^2:=(Finset.mul_sum _ _ _).symm
  _ <= (1/((a:E)-1))*(1/((a:E)-1)) :=mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le a b ha) (by positivity)
  _ = 1/((a:E)-1)^2:=by rw [one_div_mul_one_div,sq]
noncomputable def badDyadicPrime (N H P L₀:ℕ):Finset ℕ := (Finset.Ico (N/2) N).filter (fun v =>
  L₀<=((Finset.Ioo 0 H).filter (fun j =>
   ∃ p∈Finset.Ico P (2*P),Nat.Prime p/\p^2∣v+j)).card)

end
end Sextuple

namespace Octuple

open Finset Filter Set Sextuple Classical
open scoped Topology
open Real (rpow_add rpow_mul rpow_natCast rpow_neg rpow_one one_le_rpow rpow_le_rpow
  rpow_le_rpow_of_exponent_le rpow_pos_of_pos rpow_nonneg mul_rpow div_rpow)

private abbrev E := ℝ
abbrev V4Z := ℤ × ℤ × ℤ × ℤ
abbrev V4E := E × E × E × E
abbrev QuadN := ℕ × ℕ × ℕ × ℕ

def det4 (u v w z : V4Z) : ℤ :=
  u.1 * det3 (v.2.1, v.2.2.1, v.2.2.2) (w.2.1, w.2.2.1, w.2.2.2) (z.2.1, z.2.2.1, z.2.2.2)
  - u.2.1 * det3 (v.1, v.2.2.1, v.2.2.2) (w.1, w.2.2.1, w.2.2.2) (z.1, z.2.2.1, z.2.2.2)
  + u.2.2.1 * det3 (v.1, v.2.1, v.2.2.2) (w.1, w.2.1, w.2.2.2) (z.1, z.2.1, z.2.2.2)
  - u.2.2.2 * det3 (v.1, v.2.1, v.2.2.1) (w.1, w.2.1, w.2.2.1) (z.1, z.2.1, z.2.2.1)

def cross4 (v w z : V4Z) : V4Z :=
  (det3 (v.2.1, v.2.2.1, v.2.2.2) (w.2.1, w.2.2.1, w.2.2.2) (z.2.1, z.2.2.1, z.2.2.2),
   -det3 (v.1, v.2.2.1, v.2.2.2) (w.1, w.2.2.1, w.2.2.2) (z.1, z.2.2.1, z.2.2.2),
   det3 (v.1, v.2.1, v.2.2.2) (w.1, w.2.1, w.2.2.2) (z.1, z.2.1, z.2.2.2),
   -det3 (v.1, v.2.1, v.2.2.1) (w.1, w.2.1, w.2.2.1) (z.1, z.2.1, z.2.2.1))

lemma det4_eq_dot_cross4 (u v w z : V4Z) :
    det4 u v w z = u.1 * (cross4 v w z).1 + u.2.1 * (cross4 v w z).2.1 +
      u.2.2.1 * (cross4 v w z).2.2.1 + u.2.2.2 * (cross4 v w z).2.2.2 := by
  dsimp [det4, cross4]; ring

lemma det4_cramer_1 (e1 e2 e3 e4 w : V4Z) :
    det4 e1 e2 e3 e4 * w.1 =
      det4 w e2 e3 e4 * e1.1 + det4 e1 w e3 e4 * e2.1 +
      det4 e1 e2 w e4 * e3.1 + det4 e1 e2 e3 w * e4.1 := by
  dsimp [det4, det3]; ring

lemma det4_cramer_2 (e1 e2 e3 e4 w : V4Z) :
    det4 e1 e2 e3 e4 * w.2.1 =
      det4 w e2 e3 e4 * e1.2.1 + det4 e1 w e3 e4 * e2.2.1 +
      det4 e1 e2 w e4 * e3.2.1 + det4 e1 e2 e3 w * e4.2.1 := by
  dsimp [det4, det3]; ring

lemma det4_cramer_3 (e1 e2 e3 e4 w : V4Z) :
    det4 e1 e2 e3 e4 * w.2.2.1 =
      det4 w e2 e3 e4 * e1.2.2.1 + det4 e1 w e3 e4 * e2.2.2.1 +
      det4 e1 e2 w e4 * e3.2.2.1 + det4 e1 e2 e3 w * e4.2.2.1 := by
  dsimp [det4, det3]; ring

lemma det4_cramer_4 (e1 e2 e3 e4 w : V4Z) :
    det4 e1 e2 e3 e4 * w.2.2.2 =
      det4 w e2 e3 e4 * e1.2.2.2 + det4 e1 w e3 e4 * e2.2.2.2 +
      det4 e1 e2 w e4 * e3.2.2.2 + det4 e1 e2 e3 w * e4.2.2.2 := by
  dsimp [det4, det3]; ring

lemma det4_lincomb_1 (e1 e2 e3 e4 : V4Z) (c1 c2 c3 c4 : ℤ) :
    det4
      (c1 * e1.1 + c2 * e2.1 + c3 * e3.1 + c4 * e4.1,
       c1 * e1.2.1 + c2 * e2.2.1 + c3 * e3.2.1 + c4 * e4.2.1,
       c1 * e1.2.2.1 + c2 * e2.2.2.1 + c3 * e3.2.2.1 + c4 * e4.2.2.1,
       c1 * e1.2.2.2 + c2 * e2.2.2.2 + c3 * e3.2.2.2 + c4 * e4.2.2.2) e2 e3 e4 =
    det4 e1 e2 e3 e4 * c1 := by
  dsimp [det4, det3]; ring

lemma det4_lincomb_2 (e1 e2 e3 e4 : V4Z) (c1 c2 c3 c4 : ℤ) :
    det4 e1
      (c1 * e1.1 + c2 * e2.1 + c3 * e3.1 + c4 * e4.1,
       c1 * e1.2.1 + c2 * e2.2.1 + c3 * e3.2.1 + c4 * e4.2.1,
       c1 * e1.2.2.1 + c2 * e2.2.2.1 + c3 * e3.2.2.1 + c4 * e4.2.2.1,
       c1 * e1.2.2.2 + c2 * e2.2.2.2 + c3 * e3.2.2.2 + c4 * e4.2.2.2) e3 e4 =
    det4 e1 e2 e3 e4 * c2 := by
  dsimp [det4, det3]; ring

lemma det4_lincomb_3 (e1 e2 e3 e4 : V4Z) (c1 c2 c3 c4 : ℤ) :
    det4 e1 e2
      (c1 * e1.1 + c2 * e2.1 + c3 * e3.1 + c4 * e4.1,
       c1 * e1.2.1 + c2 * e2.2.1 + c3 * e3.2.1 + c4 * e4.2.1,
       c1 * e1.2.2.1 + c2 * e2.2.2.1 + c3 * e3.2.2.1 + c4 * e4.2.2.1,
       c1 * e1.2.2.2 + c2 * e2.2.2.2 + c3 * e3.2.2.2 + c4 * e4.2.2.2) e4 =
    det4 e1 e2 e3 e4 * c3 := by
  dsimp [det4, det3]; ring

lemma det4_lincomb_4 (e1 e2 e3 e4 : V4Z) (c1 c2 c3 c4 : ℤ) :
    det4 e1 e2 e3
      (c1 * e1.1 + c2 * e2.1 + c3 * e3.1 + c4 * e4.1,
       c1 * e1.2.1 + c2 * e2.2.1 + c3 * e3.2.1 + c4 * e4.2.1,
       c1 * e1.2.2.1 + c2 * e2.2.2.1 + c3 * e3.2.2.1 + c4 * e4.2.2.1,
       c1 * e1.2.2.2 + c2 * e2.2.2.2 + c3 * e3.2.2.2 + c4 * e4.2.2.2) =
    det4 e1 e2 e3 e4 * c4 := by
  dsimp [det4, det3]; ring

lemma det4_smul_1 (c : ℤ) (v1 v2 v3 v4 : V4Z) :
    det4 (c * v1.1, c * v1.2.1, c * v1.2.2.1, c * v1.2.2.2) v2 v3 v4 = c * det4 v1 v2 v3 v4 := by
  dsimp [det4, det3]; ring

lemma det4_smul_2 (c : ℤ) (v1 v2 v3 v4 : V4Z) :
    det4 v1 (c * v2.1, c * v2.2.1, c * v2.2.2.1, c * v2.2.2.2) v3 v4 = c * det4 v1 v2 v3 v4 := by
  dsimp [det4, det3]; ring

lemma det4_smul_3 (c : ℤ) (v1 v2 v3 v4 : V4Z) :
    det4 v1 v2 (c * v3.1, c * v3.2.1, c * v3.2.2.1, c * v3.2.2.2) v4 = c * det4 v1 v2 v3 v4 := by
  dsimp [det4, det3]; ring

lemma det4_smul_4 (c : ℤ) (v1 v2 v3 v4 : V4Z) :
    det4 v1 v2 v3 (c * v4.1, c * v4.2.1, c * v4.2.2.1, c * v4.2.2.2) = c * det4 v1 v2 v3 v4 := by
  dsimp [det4, det3]; ring

lemma det4_lincomb_234 (e1 u2 u3 u4 : V4Z) (p q r : ℤ × ℤ × ℤ) :
    det4 e1
      (p.1 * u2.1 + p.2.1 * u3.1 + p.2.2 * u4.1,
       p.1 * u2.2.1 + p.2.1 * u3.2.1 + p.2.2 * u4.2.1,
       p.1 * u2.2.2.1 + p.2.1 * u3.2.2.1 + p.2.2 * u4.2.2.1,
       p.1 * u2.2.2.2 + p.2.1 * u3.2.2.2 + p.2.2 * u4.2.2.2)
      (q.1 * u2.1 + q.2.1 * u3.1 + q.2.2 * u4.1,
       q.1 * u2.2.1 + q.2.1 * u3.2.1 + q.2.2 * u4.2.1,
       q.1 * u2.2.2.1 + q.2.1 * u3.2.2.1 + q.2.2 * u4.2.2.1,
       q.1 * u2.2.2.2 + q.2.1 * u3.2.2.2 + q.2.2 * u4.2.2.2)
      (r.1 * u2.1 + r.2.1 * u3.1 + r.2.2 * u4.1,
       r.1 * u2.2.1 + r.2.1 * u3.2.1 + r.2.2 * u4.2.1,
       r.1 * u2.2.2.1 + r.2.1 * u3.2.2.1 + r.2.2 * u4.2.2.1,
       r.1 * u2.2.2.2 + r.2.1 * u3.2.2.2 + r.2.2 * u4.2.2.2) =
    det4 e1 u2 u3 u4 * det3 p q r := by
  dsimp [det4, det3]; ring

lemma det4_add_mul_1_to_2 (e1 f2 f3 f4 : V4Z) (k : ℤ) :
    det4 e1 (f2.1 + k * e1.1, f2.2.1 + k * e1.2.1, f2.2.2.1 + k * e1.2.2.1, f2.2.2.2 + k * e1.2.2.2)
      f3 f4 = det4 e1 f2 f3 f4 := by
  dsimp [det4, det3]; ring

lemma det4_lincomb_34 (e1 e2 f3 f4 : V4Z) (p3 p4 q3 q4 : ℤ) :
    det4 e1 e2
      (p3 * f3.1 + p4 * f4.1, p3 * f3.2.1 + p4 * f4.2.1,
       p3 * f3.2.2.1 + p4 * f4.2.2.1, p3 * f3.2.2.2 + p4 * f4.2.2.2)
      (q3 * f3.1 + q4 * f4.1, q3 * f3.2.1 + q4 * f4.2.1,
       q3 * f3.2.2.1 + q4 * f4.2.2.1, q3 * f3.2.2.2 + q4 * f4.2.2.2) =
    det4 e1 e2 f3 f4 * (p3 * q4 - p4 * q3) := by
  dsimp [det4, det3]; ring

lemma det4_add_mul_12_to_3 (e1 e2 g3 g4 : V4Z) (k1 k2 : ℤ) :
    det4 e1 e2
      (g3.1 + k1 * e1.1 + k2 * e2.1, g3.2.1 + k1 * e1.2.1 + k2 * e2.2.1,
       g3.2.2.1 + k1 * e1.2.2.1 + k2 * e2.2.2.1, g3.2.2.2 + k1 * e1.2.2.2 + k2 * e2.2.2.2)
      g4 = det4 e1 e2 g3 g4 := by
  dsimp [det4, det3]; ring

lemma det4_add_mul_123_to_4 (e1 e2 e3 g4 : V4Z) (k1 k2 k3 : ℤ) :
    det4 e1 e2 e3
      (g4.1 + k1 * e1.1 + k2 * e2.1 + k3 * e3.1,
       g4.2.1 + k1 * e1.2.1 + k2 * e2.2.1 + k3 * e3.2.1,
       g4.2.2.1 + k1 * e1.2.2.1 + k2 * e2.2.2.1 + k3 * e3.2.2.1,
       g4.2.2.2 + k1 * e1.2.2.2 + k2 * e2.2.2.2 + k3 * e3.2.2.2) =
    det4 e1 e2 e3 g4 := by
  dsimp [det4, det3]; ring

lemma exists_unimodular_ext_4d (e1 : V4Z)
    (hprim : Int.gcd (Int.gcd (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1 : ℤ) e1.2.2.2 = 1) :
    ∃ u2 u3 u4 : V4Z, det4 e1 u2 u3 u4 = 1 ∨ det4 e1 u2 u3 u4 = -1 := by
  let g12 : ℕ := Int.gcd e1.1 e1.2.1
  let g : ℤ := (Int.gcd (g12 : ℤ) e1.2.2.1 : ℤ)
  by_cases hg0 : g = 0
  · have hg_nat : Int.gcd (g12 : ℤ) e1.2.2.1 = 0 := by dsimp [g] at hg0; exact_mod_cast hg0
    have hg12_0 : g12 = 0 := by
      have := (Int.gcd_eq_zero_iff.mp hg_nat).1
      exact_mod_cast this
    have ha0 : e1.1 = 0 := (Int.gcd_eq_zero_iff.mp hg12_0).1
    have hb0 : e1.2.1 = 0 := (Int.gcd_eq_zero_iff.mp hg12_0).2
    have hc0 : e1.2.2.1 = 0 := (Int.gcd_eq_zero_iff.mp hg_nat).2
    rw [show Int.gcd (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1 = 0 from hg_nat] at hprim
    have hd_abs : e1.2.2.2.natAbs = 1 := by simpa using hprim
    have hd : e1.2.2.2 = 1 ∨ e1.2.2.2 = -1 := Int.natAbs_eq_iff.mp hd_abs
    refine ⟨(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), ?_⟩
    dsimp [det4, det3]; rw [ha0, hb0, hc0]; rcases hd with h | h <;> rw [h] <;> norm_num
  · have hg_nat_pos : 0 < Int.gcd (g12 : ℤ) e1.2.2.1 :=
      Nat.pos_of_ne_zero (fun h => hg0 (by dsimp [g]; exact_mod_cast h))
    have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast hg_nat_pos
    have hgd12 : g ∣ (g12 : ℤ) := Int.gcd_dvd_left (g12 : ℤ) e1.2.2.1
    have hgd1 : g ∣ e1.1 := dvd_trans hgd12 (Int.gcd_dvd_left e1.1 e1.2.1)
    have hgd2 : g ∣ e1.2.1 := dvd_trans hgd12 (Int.gcd_dvd_right e1.1 e1.2.1)
    have hgd3 : g ∣ e1.2.2.1 := Int.gcd_dvd_right (g12 : ℤ) e1.2.2.1
    let a' : ℤ × ℤ × ℤ := (e1.1 / g, e1.2.1 / g, e1.2.2.1 / g)
    have ha1 : g * a'.1 = e1.1 := Int.mul_ediv_cancel' hgd1
    have ha2 : g * a'.2.1 = e1.2.1 := Int.mul_ediv_cancel' hgd2
    have ha3 : g * a'.2.2 = e1.2.2.1 := Int.mul_ediv_cancel' hgd3
    have ha'_prim : Int.gcd (Int.gcd a'.1 a'.2.1 : ℤ) a'.2.2 = 1 := by
      have hgN : g.natAbs = Int.gcd (g12 : ℤ) e1.2.2.1 := Int.natAbs_natCast _
      have hmul1 : Int.gcd e1.1 e1.2.1 = g.natAbs * Int.gcd a'.1 a'.2.1 := by
        rw [← ha1, ← ha2]; exact Int.gcd_mul_left g a'.1 a'.2.1
      have hmul2 : Int.gcd (g12 : ℤ) e1.2.2.1 =
          g.natAbs * Int.gcd (Int.gcd a'.1 a'.2.1 : ℤ) a'.2.2 := by
        calc
          Int.gcd (g12 : ℤ) e1.2.2.1
              = Int.gcd (g * (Int.gcd a'.1 a'.2.1 : ℤ)) (g * a'.2.2) := by
                rw [show (g12 : ℤ) = g * (Int.gcd a'.1 a'.2.1 : ℤ) by
                  dsimp [g12]; rw [hmul1]; push_cast; rw [abs_of_pos hg_pos]]
                rw [ha3]
          _ = g.natAbs * Int.gcd (Int.gcd a'.1 a'.2.1 : ℤ) a'.2.2 :=
                Int.gcd_mul_left g (Int.gcd a'.1 a'.2.1 : ℤ) a'.2.2
      rw [hgN] at hmul2
      exact Nat.eq_of_mul_eq_mul_left hg_nat_pos (by omega)
    obtain ⟨b', c', hdet3⟩ := exists_unimodular_ext_3d a' ha'_prim
    have hcop_gd : IsCoprime g e1.2.2.2 := by
      have hbez := Int.gcd_eq_gcd_ab g e1.2.2.2
      have hgg : Int.gcd g e1.2.2.2 = 1 := hprim
      rw [hgg] at hbez
      refine ⟨Int.gcdA g e1.2.2.2, Int.gcdB g e1.2.2.2, ?_⟩
      calc
        Int.gcdA g e1.2.2.2 * g + Int.gcdB g e1.2.2.2 * e1.2.2.2
            = g * Int.gcdA g e1.2.2.2 + e1.2.2.2 * Int.gcdB g e1.2.2.2 := by ring
        _ = 1 := by simpa using hbez.symm
    obtain ⟨s, r_neg, hrs⟩ := hcop_gd
    let r : ℤ := -r_neg
    have hrs' : g * s - e1.2.2.2 * r = 1 := by dsimp [r]; linarith
    refine ⟨(b'.1, b'.2.1, b'.2.2, 0), (c'.1, c'.2.1, c'.2.2, 0),
      (r * a'.1, r * a'.2.1, r * a'.2.2, s), ?_⟩
    have hident : det4 e1 (b'.1, b'.2.1, b'.2.2, 0) (c'.1, c'.2.1, c'.2.2, 0)
        (r * a'.1, r * a'.2.1, r * a'.2.2, s) =
        (g * s - e1.2.2.2 * r) * det3 a' b' c' := by
      dsimp [det4, det3]
      rw [← ha1, ← ha2, ← ha3]
      ring
    rw [hident, hrs', one_mul]
    exact hdet3

def PairLI4 (w1 w2 : V4Z) : Prop :=
  w1.1 * w2.2.1 - w1.2.1 * w2.1 ≠ 0 ∨
  w1.1 * w2.2.2.1 - w1.2.2.1 * w2.1 ≠ 0 ∨
  w1.1 * w2.2.2.2 - w1.2.2.2 * w2.1 ≠ 0 ∨
  w1.2.1 * w2.2.2.1 - w1.2.2.1 * w2.2.1 ≠ 0 ∨
  w1.2.1 * w2.2.2.2 - w1.2.2.2 * w2.2.1 ≠ 0 ∨
  w1.2.2.1 * w2.2.2.2 - w1.2.2.2 * w2.2.2.1 ≠ 0

lemma pairLI4_of_cross4_ne {w1 w2 w3 : V4Z} (h : cross4 w1 w2 w3 ≠ (0, 0, 0, 0)) :
    PairLI4 w1 w2 := by
  by_contra hnot
  simp only [PairLI4, not_or, not_not] at hnot
  rcases hnot with ⟨h12, h13, h14, h23, h24, h34⟩
  apply h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp [cross4, det3]
  · linear_combination w3.2.1 * h34 - w3.2.2.1 * h24 + w3.2.2.2 * h23
  · linear_combination -(w3.1 * h34 - w3.2.2.1 * h14 + w3.2.2.2 * h13)
  · linear_combination w3.1 * h24 - w3.2.1 * h14 + w3.2.2.2 * h12
  · linear_combination -(w3.1 * h23 - w3.2.1 * h13 + w3.2.2.1 * h12)

lemma cross4_ne_of_det4_ne {w1 w2 w3 w4 : V4Z} (h : det4 w1 w2 w3 w4 ≠ 0) :
    cross4 w1 w2 w3 ≠ (0, 0, 0, 0) := by
  intro hc
  apply h
  have h1 : (cross4 w1 w2 w3).1 = 0 := congrArg Prod.fst hc
  have h2 : (cross4 w1 w2 w3).2.1 = 0 := congrArg (fun x => x.2.1) hc
  have h3 : (cross4 w1 w2 w3).2.2.1 = 0 := congrArg (fun x => x.2.2.1) hc
  have h4 : (cross4 w1 w2 w3).2.2.2 = 0 := congrArg (fun x => x.2.2.2) hc
  have hrel : det4 w1 w2 w3 w4 = -det4 w4 w1 w2 w3 := by dsimp [det4, det3]; ring
  rw [hrel, det4_eq_dot_cross4, h1, h2, h3, h4]; ring

lemma exists_unimodular_basis_4d_rank2 (N : V4E → E)
    (hadd : ∀ u v, N (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2) ≤ N u + N v)
    (hsmul : ∀ (t : E) (u : V4E), N (t * u.1, t * u.2.1, t * u.2.2.1, t * u.2.2.2) = |t| * N u)
    (w1 w2 : V4Z) (hli : PairLI4 w1 w2)
    (hw1 : N (w1.1, w1.2.1, w1.2.2.1, w1.2.2.2) ≤ 1)
    (hw2 : N (w2.1, w2.2.1, w2.2.2.1, w2.2.2.2) ≤ 1) :
    ∃ e1 e2 f3 f4 : V4Z,
      (det4 e1 e2 f3 f4 = 1 ∨ det4 e1 e2 f3 f4 = -1) ∧
      (∃ g : ℤ, 0 < g ∧ w1.1 = g * e1.1 ∧ w1.2.1 = g * e1.2.1 ∧
        w1.2.2.1 = g * e1.2.2.1 ∧ w1.2.2.2 = g * e1.2.2.2) ∧
      (∃ a b : ℤ, 0 < b ∧ w2.1 = a * e1.1 + b * e2.1 ∧ w2.2.1 = a * e1.2.1 + b * e2.2.1 ∧
        w2.2.2.1 = a * e1.2.2.1 + b * e2.2.2.1 ∧ w2.2.2.2 = a * e1.2.2.2 + b * e2.2.2.2) ∧
      N (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2) ≤ 1 ∧
      N (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2) ≤ 3 / 2 := by
  have hw1_ne : w1.1 ≠ 0 ∨ w1.2.1 ≠ 0 ∨ w1.2.2.1 ≠ 0 ∨ w1.2.2.2 ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨h1, h2, h3, h4⟩
    simp only [PairLI4, h1, h2, h3, h4, zero_mul, sub_self, ne_eq, not_true_eq_false,
      or_self] at hli
  let g12 : ℕ := Int.gcd w1.1 w1.2.1
  let g123 : ℕ := Int.gcd (g12 : ℤ) w1.2.2.1
  let g : ℕ := Int.gcd (g123 : ℤ) w1.2.2.2
  have hg_pos_nat : 0 < g := by
    dsimp [g, g123, g12]
    rcases hw1_ne with h1 | h2 | h3 | h4
    · have ha : (Int.gcd w1.1 w1.2.1 : ℤ) ≠ 0 := by
        exact_mod_cast (Int.gcd_pos_of_ne_zero_left w1.2.1 h1).ne'
      have hb : (Int.gcd (Int.gcd w1.1 w1.2.1 : ℤ) w1.2.2.1 : ℤ) ≠ 0 := by
        exact_mod_cast (Int.gcd_pos_of_ne_zero_left w1.2.2.1 ha).ne'
      exact Int.gcd_pos_of_ne_zero_left w1.2.2.2 hb
    · have ha : (Int.gcd w1.1 w1.2.1 : ℤ) ≠ 0 := by
        exact_mod_cast (Int.gcd_pos_of_ne_zero_right w1.1 h2).ne'
      have hb : (Int.gcd (Int.gcd w1.1 w1.2.1 : ℤ) w1.2.2.1 : ℤ) ≠ 0 := by
        exact_mod_cast (Int.gcd_pos_of_ne_zero_left w1.2.2.1 ha).ne'
      exact Int.gcd_pos_of_ne_zero_left w1.2.2.2 hb
    · have hb : (Int.gcd (Int.gcd w1.1 w1.2.1 : ℤ) w1.2.2.1 : ℤ) ≠ 0 := by
        exact_mod_cast (Int.gcd_pos_of_ne_zero_right _ h3).ne'
      exact Int.gcd_pos_of_ne_zero_left w1.2.2.2 hb
    · exact Int.gcd_pos_of_ne_zero_right _ h4
  let gZ : ℤ := (g : ℤ)
  have hgZ_pos : 0 < gZ := by dsimp [gZ]; exact_mod_cast hg_pos_nat
  have hgd123 : gZ ∣ (g123 : ℤ) := Int.gcd_dvd_left (g123 : ℤ) w1.2.2.2
  have hgd12 : gZ ∣ (g12 : ℤ) := dvd_trans hgd123 (Int.gcd_dvd_left (g12 : ℤ) w1.2.2.1)
  have hgd1 : gZ ∣ w1.1 := dvd_trans hgd12 (Int.gcd_dvd_left w1.1 w1.2.1)
  have hgd2 : gZ ∣ w1.2.1 := dvd_trans hgd12 (Int.gcd_dvd_right w1.1 w1.2.1)
  have hgd3 : gZ ∣ w1.2.2.1 := dvd_trans hgd123 (Int.gcd_dvd_right (g12 : ℤ) w1.2.2.1)
  have hgd4 : gZ ∣ w1.2.2.2 := Int.gcd_dvd_right (g123 : ℤ) w1.2.2.2
  let e1 : V4Z := (w1.1 / gZ, w1.2.1 / gZ, w1.2.2.1 / gZ, w1.2.2.2 / gZ)
  have he1_1 : gZ * e1.1 = w1.1 := Int.mul_ediv_cancel' hgd1
  have he1_2 : gZ * e1.2.1 = w1.2.1 := Int.mul_ediv_cancel' hgd2
  have he1_3 : gZ * e1.2.2.1 = w1.2.2.1 := Int.mul_ediv_cancel' hgd3
  have he1_4 : gZ * e1.2.2.2 = w1.2.2.2 := Int.mul_ediv_cancel' hgd4
  have hprim : Int.gcd (Int.gcd (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1 : ℤ) e1.2.2.2 = 1 := by
    have hmul1 : g12 = g * Int.gcd e1.1 e1.2.1 := by
      dsimp [g12]; rw [← he1_1, ← he1_2]; simpa [gZ] using Int.gcd_mul_left (g : ℤ) e1.1 e1.2.1
    have hmul2 : g123 = g * Int.gcd (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1 := by
      dsimp [g123]; rw [hmul1, ← he1_3]; push_cast
      simpa [gZ] using Int.gcd_mul_left (g : ℤ) (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1
    have hmul3 : g = g * Int.gcd (Int.gcd (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1 : ℤ) e1.2.2.2 := by
      calc
        g = Int.gcd (g123 : ℤ) w1.2.2.2 := rfl
        _ = Int.gcd ((g : ℤ) * (Int.gcd (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1 : ℤ))
              ((g : ℤ) * e1.2.2.2) := by rw [hmul2, ← he1_4]; push_cast; rfl
        _ = g * Int.gcd (Int.gcd (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1 : ℤ) e1.2.2.2 := by
              simpa using Int.gcd_mul_left (g : ℤ) (Int.gcd (Int.gcd e1.1 e1.2.1 : ℤ) e1.2.2.1 : ℤ)
                e1.2.2.2
    exact Nat.eq_of_mul_eq_mul_left hg_pos_nat (by omega)
  obtain ⟨u2, u3, u4, hu_det⟩ := exists_unimodular_ext_4d e1 hprim
  let D : ℤ := det4 e1 u2 u3 u4
  have hD_sq : D * D = 1 := by rcases hu_det with h | h <;> simp [D, h]
  let c1 : ℤ := D * det4 w2 u2 u3 u4
  let c2 : ℤ := D * det4 e1 w2 u3 u4
  let c3 : ℤ := D * det4 e1 u2 w2 u4
  let c4 : ℤ := D * det4 e1 u2 u3 w2
  have hc_1 : w2.1 = c1 * e1.1 + c2 * u2.1 + c3 * u3.1 + c4 * u4.1 := by
    have hcr := det4_cramer_1 e1 u2 u3 u4 w2
    dsimp [c1, c2, c3, c4, D] at hD_sq ⊢
    linear_combination -w2.1 * hD_sq + det4 e1 u2 u3 u4 * hcr
  have hc_2 : w2.2.1 = c1 * e1.2.1 + c2 * u2.2.1 + c3 * u3.2.1 + c4 * u4.2.1 := by
    have hcr := det4_cramer_2 e1 u2 u3 u4 w2
    dsimp [c1, c2, c3, c4, D] at hD_sq ⊢
    linear_combination -w2.2.1 * hD_sq + det4 e1 u2 u3 u4 * hcr
  have hc_3 : w2.2.2.1 = c1 * e1.2.2.1 + c2 * u2.2.2.1 + c3 * u3.2.2.1 + c4 * u4.2.2.1 := by
    have hcr := det4_cramer_3 e1 u2 u3 u4 w2
    dsimp [c1, c2, c3, c4, D] at hD_sq ⊢
    linear_combination -w2.2.2.1 * hD_sq + det4 e1 u2 u3 u4 * hcr
  have hc_4 : w2.2.2.2 = c1 * e1.2.2.2 + c2 * u2.2.2.2 + c3 * u3.2.2.2 + c4 * u4.2.2.2 := by
    have hcr := det4_cramer_4 e1 u2 u3 u4 w2
    dsimp [c1, c2, c3, c4, D] at hD_sq ⊢
    linear_combination -w2.2.2.2 * hD_sq + det4 e1 u2 u3 u4 * hcr
  have hc234_ne : c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0 := by
    by_contra h; push Not at h
    rw [h.1, h.2.1, h.2.2] at hc_1 hc_2 hc_3 hc_4
    simp only [zero_mul, add_zero] at hc_1 hc_2 hc_3 hc_4
    dsimp [PairLI4] at hli
    rw [← he1_1, ← he1_2, ← he1_3, ← he1_4, hc_1, hc_2, hc_3, hc_4] at hli
    rcases hli with h1 | h2 | h3 | h4 | h5 | h6 <;> apply ‹_› <;> ring
  let b23 : ℕ := Int.gcd c2 c3
  let bN : ℕ := Int.gcd (b23 : ℤ) c4
  have hb_nat_pos : 0 < bN := by
    dsimp [bN, b23]
    rcases hc234_ne with h2 | h3 | h4
    · have : (Int.gcd c2 c3 : ℤ) ≠ 0 := by
        exact_mod_cast (Int.gcd_pos_of_ne_zero_left c3 h2).ne'
      exact Int.gcd_pos_of_ne_zero_left c4 this
    · have : (Int.gcd c2 c3 : ℤ) ≠ 0 := by
        exact_mod_cast (Int.gcd_pos_of_ne_zero_right c2 h3).ne'
      exact Int.gcd_pos_of_ne_zero_left c4 this
    · exact Int.gcd_pos_of_ne_zero_right _ h4
  let b : ℤ := (bN : ℤ)
  have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast hb_nat_pos
  have hbd23 : b ∣ (b23 : ℤ) := Int.gcd_dvd_left (b23 : ℤ) c4
  have hbd2 : b ∣ c2 := dvd_trans hbd23 (Int.gcd_dvd_left c2 c3)
  have hbd3 : b ∣ c3 := dvd_trans hbd23 (Int.gcd_dvd_right c2 c3)
  have hbd4 : b ∣ c4 := Int.gcd_dvd_right (b23 : ℤ) c4
  let p : ℤ × ℤ × ℤ := (c2 / b, c3 / b, c4 / b)
  have hp2 : b * p.1 = c2 := Int.mul_ediv_cancel' hbd2
  have hp3 : b * p.2.1 = c3 := Int.mul_ediv_cancel' hbd3
  have hp4 : b * p.2.2 = c4 := Int.mul_ediv_cancel' hbd4
  have hp_prim : Int.gcd (Int.gcd p.1 p.2.1 : ℤ) p.2.2 = 1 := by
    have hmul1 : b23 = bN * Int.gcd p.1 p.2.1 := by
      dsimp [b23]; rw [← hp2, ← hp3]; simpa [b] using Int.gcd_mul_left (bN : ℤ) p.1 p.2.1
    have hmul2 : bN = bN * Int.gcd (Int.gcd p.1 p.2.1 : ℤ) p.2.2 := by
      calc
        bN = Int.gcd (b23 : ℤ) c4 := rfl
        _ = Int.gcd ((bN : ℤ) * (Int.gcd p.1 p.2.1 : ℤ)) ((bN : ℤ) * p.2.2) := by
              rw [hmul1, ← hp4]; push_cast; rfl
        _ = bN * Int.gcd (Int.gcd p.1 p.2.1 : ℤ) p.2.2 := by
              simpa using Int.gcd_mul_left (bN : ℤ) (Int.gcd p.1 p.2.1 : ℤ) p.2.2
    exact Nat.eq_of_mul_eq_mul_left hb_nat_pos (by omega)
  obtain ⟨q3, r3, hdet3⟩ := exists_unimodular_ext_3d p hp_prim
  let f2 : V4Z := (p.1 * u2.1 + p.2.1 * u3.1 + p.2.2 * u4.1,
    p.1 * u2.2.1 + p.2.1 * u3.2.1 + p.2.2 * u4.2.1,
    p.1 * u2.2.2.1 + p.2.1 * u3.2.2.1 + p.2.2 * u4.2.2.1,
    p.1 * u2.2.2.2 + p.2.1 * u3.2.2.2 + p.2.2 * u4.2.2.2)
  let f3 : V4Z := (q3.1 * u2.1 + q3.2.1 * u3.1 + q3.2.2 * u4.1,
    q3.1 * u2.2.1 + q3.2.1 * u3.2.1 + q3.2.2 * u4.2.1,
    q3.1 * u2.2.2.1 + q3.2.1 * u3.2.2.1 + q3.2.2 * u4.2.2.1,
    q3.1 * u2.2.2.2 + q3.2.1 * u3.2.2.2 + q3.2.2 * u4.2.2.2)
  let f4 : V4Z := (r3.1 * u2.1 + r3.2.1 * u3.1 + r3.2.2 * u4.1,
    r3.1 * u2.2.1 + r3.2.1 * u3.2.1 + r3.2.2 * u4.2.1,
    r3.1 * u2.2.2.1 + r3.2.1 * u3.2.2.1 + r3.2.2 * u4.2.2.1,
    r3.1 * u2.2.2.2 + r3.2.1 * u3.2.2.2 + r3.2.2 * u4.2.2.2)
  have hw2_f2_1 : w2.1 = c1 * e1.1 + b * f2.1 := by dsimp [f2]; rw [hc_1, ← hp2, ← hp3, ← hp4]; ring
  have hw2_f2_2 : w2.2.1 = c1 * e1.2.1 + b * f2.2.1 := by dsimp [f2]; rw [hc_2, ← hp2, ← hp3, ← hp4]; ring
  have hw2_f2_3 : w2.2.2.1 = c1 * e1.2.2.1 + b * f2.2.2.1 := by dsimp [f2]; rw [hc_3, ← hp2, ← hp3, ← hp4]; ring
  have hw2_f2_4 : w2.2.2.2 = c1 * e1.2.2.2 + b * f2.2.2.2 := by dsimp [f2]; rw [hc_4, ← hp2, ← hp3, ← hp4]; ring
  obtain ⟨q, hq⟩ := exists_round_int_div c1 b hb_pos
  let e2 : V4Z := (f2.1 + q * e1.1, f2.2.1 + q * e1.2.1, f2.2.2.1 + q * e1.2.2.1, f2.2.2.2 + q * e1.2.2.2)
  have hdet_e : det4 e1 e2 f3 f4 = D * det3 p q3 r3 := by
    rw [det4_add_mul_1_to_2]
    exact det4_lincomb_234 e1 u2 u3 u4 p q3 r3
  have hN_nn : ∀ u : V4E, 0 ≤ N u := by
    intro u
    have h0 := hsmul 0 u
    have hneg := hadd u (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2)
    have hneg2 := hsmul (-1) u
    simp only [zero_mul, abs_zero, neg_one_mul, abs_neg, abs_one, one_mul] at h0 hneg2
    have hzero : (u.1 + -u.1, u.2.1 + -u.2.1, u.2.2.1 + -u.2.2.1, u.2.2.2 + -u.2.2.2) =
        (0, 0, 0, 0) := by simp
    rw [hzero, hneg2] at hneg
    linarith
  have hNe1 : N (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2) ≤ 1 := by
    have hgR : (0 : E) < (gZ : E) := by exact_mod_cast hgZ_pos
    have hg1 : (1 : E) ≤ (gZ : E) := by exact_mod_cast hgZ_pos
    have h1 : N (w1.1, w1.2.1, w1.2.2.1, w1.2.2.2) =
        (gZ : E) * N (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2) := by
      have hm1 : (w1.1 : E) = (gZ : E) * (e1.1 : E) := by exact_mod_cast he1_1.symm
      have hm2 : (w1.2.1 : E) = (gZ : E) * (e1.2.1 : E) := by exact_mod_cast he1_2.symm
      have hm3 : (w1.2.2.1 : E) = (gZ : E) * (e1.2.2.1 : E) := by exact_mod_cast he1_3.symm
      have hm4 : (w1.2.2.2 : E) = (gZ : E) * (e1.2.2.2 : E) := by exact_mod_cast he1_4.symm
      rw [hm1, hm2, hm3, hm4, hsmul (gZ : E) (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2), abs_of_pos hgR]
    nlinarith [hN_nn (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2)]
  have hNe2 : N (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2) ≤ 3 / 2 := by
    have hbR : (0 : E) < (b : E) := by exact_mod_cast hb_pos
    have hb1 : (1 : E) ≤ (b : E) := by exact_mod_cast hb_pos
    let t1 : E := ((q : E) * (b : E) - (c1 : E)) / (b : E)
    let t2 : E := 1 / (b : E)
    have he2_eq : ((e2.1 : E), (e2.2.1 : E), (e2.2.2.1 : E), (e2.2.2.2 : E)) =
        (t1 * (e1.1 : E) + t2 * (w2.1 : E), t1 * (e1.2.1 : E) + t2 * (w2.2.1 : E),
         t1 * (e1.2.2.1 : E) + t2 * (w2.2.2.1 : E), t1 * (e1.2.2.2 : E) + t2 * (w2.2.2.2 : E)) := by
      have h1 : (w2.1 : E) = (c1 : E) * (e1.1 : E) + (b : E) * (f2.1 : E) := by exact_mod_cast hw2_f2_1
      have h2 : (w2.2.1 : E) = (c1 : E) * (e1.2.1 : E) + (b : E) * (f2.2.1 : E) := by exact_mod_cast hw2_f2_2
      have h3 : (w2.2.2.1 : E) = (c1 : E) * (e1.2.2.1 : E) + (b : E) * (f2.2.2.1 : E) := by exact_mod_cast hw2_f2_3
      have h4 : (w2.2.2.2 : E) = (c1 : E) * (e1.2.2.2 : E) + (b : E) * (f2.2.2.2 : E) := by exact_mod_cast hw2_f2_4
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        dsimp [e2, t1, t2] <;> push_cast <;> field_simp [hbR.ne'] <;> linarith
    rw [he2_eq]
    have htri := hadd (t1 * (e1.1 : E), t1 * (e1.2.1 : E), t1 * (e1.2.2.1 : E), t1 * (e1.2.2.2 : E))
      (t2 * (w2.1 : E), t2 * (w2.2.1 : E), t2 * (w2.2.2.1 : E), t2 * (w2.2.2.2 : E))
    have hs1 := hsmul t1 (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2)
    have hs2 := hsmul t2 (w2.1, w2.2.1, w2.2.2.1, w2.2.2.2)
    have ht1 : |t1| ≤ 1 / 2 := by dsimp [t1]; rw [abs_div, abs_of_pos hbR, div_le_iff₀ hbR]; linarith
    have ht2 : |t2| ≤ 1 := by dsimp [t2]; rw [abs_of_pos (by positivity), div_le_one hbR]; exact hb1
    nlinarith [hN_nn (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2), hN_nn (w2.1, w2.2.1, w2.2.2.1, w2.2.2.2)]
  refine ⟨e1, e2, f3, f4, ?_,
    ⟨gZ, hgZ_pos, he1_1.symm, he1_2.symm, he1_3.symm, he1_4.symm⟩,
    ⟨c1 - b * q, b, hb_pos, ?_, ?_, ?_, ?_⟩, hNe1, hNe2⟩
  · rw [hdet_e]
    rcases hu_det with hD | hD <;> rcases hdet3 with hp | hp <;> simp [D, hD, hp]
  · dsimp [e2]; rw [hw2_f2_1]; ring
  · dsimp [e2]; rw [hw2_f2_2]; ring
  · dsimp [e2]; rw [hw2_f2_3]; ring
  · dsimp [e2]; rw [hw2_f2_4]; ring

lemma exists_unimodular_basis_4d_rank3 (N : V4E → E)
    (hadd : ∀ u v, N (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2) ≤ N u + N v)
    (hsmul : ∀ (t : E) (u : V4E), N (t * u.1, t * u.2.1, t * u.2.2.1, t * u.2.2.2) = |t| * N u)
    (w1 w2 w3 : V4Z) (hli : cross4 w1 w2 w3 ≠ (0, 0, 0, 0))
    (hw1 : N (w1.1, w1.2.1, w1.2.2.1, w1.2.2.2) ≤ 1)
    (hw2 : N (w2.1, w2.2.1, w2.2.2.1, w2.2.2.2) ≤ 1)
    (hw3 : N (w3.1, w3.2.1, w3.2.2.1, w3.2.2.2) ≤ 1) :
    ∃ e1 e2 e3 g4 : V4Z,
      (det4 e1 e2 e3 g4 = 1 ∨ det4 e1 e2 e3 g4 = -1) ∧
      (∃ g : ℤ, 0 < g ∧ w1.1 = g * e1.1 ∧ w1.2.1 = g * e1.2.1 ∧
        w1.2.2.1 = g * e1.2.2.1 ∧ w1.2.2.2 = g * e1.2.2.2) ∧
      (∃ a b : ℤ, 0 < b ∧ w2.1 = a * e1.1 + b * e2.1 ∧ w2.2.1 = a * e1.2.1 + b * e2.2.1 ∧
        w2.2.2.1 = a * e1.2.2.1 + b * e2.2.2.1 ∧ w2.2.2.2 = a * e1.2.2.2 + b * e2.2.2.2) ∧
      (∃ d1 d2 c : ℤ, 0 < c ∧
        w3.1 = d1 * e1.1 + d2 * e2.1 + c * e3.1 ∧
        w3.2.1 = d1 * e1.2.1 + d2 * e2.2.1 + c * e3.2.1 ∧
        w3.2.2.1 = d1 * e1.2.2.1 + d2 * e2.2.2.1 + c * e3.2.2.1 ∧
        w3.2.2.2 = d1 * e1.2.2.2 + d2 * e2.2.2.2 + c * e3.2.2.2) ∧
      N (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2) ≤ 1 ∧
      N (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2) ≤ 3 / 2 ∧
      N (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2) ≤ 9 / 4 := by
  have hli2 : PairLI4 w1 w2 := pairLI4_of_cross4_ne hli
  obtain ⟨e1, e2, f3, f4, hdet_f, hw1_rep, hw2_rep, hNe1, hNe2⟩ :=
    exists_unimodular_basis_4d_rank2 N hadd hsmul w1 w2 hli2 hw1 hw2
  let D : ℤ := det4 e1 e2 f3 f4
  have hD_sq : D * D = 1 := by rcases hdet_f with h | h <;> simp [D, h]
  let d1 : ℤ := D * det4 w3 e2 f3 f4
  let d2 : ℤ := D * det4 e1 w3 f3 f4
  let d3 : ℤ := D * det4 e1 e2 w3 f4
  let d4 : ℤ := D * det4 e1 e2 f3 w3
  have hw3_1 : w3.1 = d1 * e1.1 + d2 * e2.1 + d3 * f3.1 + d4 * f4.1 := by
    have hcr := det4_cramer_1 e1 e2 f3 f4 w3
    dsimp [d1, d2, d3, d4, D] at hD_sq ⊢
    linear_combination -w3.1 * hD_sq + det4 e1 e2 f3 f4 * hcr
  have hw3_2 : w3.2.1 = d1 * e1.2.1 + d2 * e2.2.1 + d3 * f3.2.1 + d4 * f4.2.1 := by
    have hcr := det4_cramer_2 e1 e2 f3 f4 w3
    dsimp [d1, d2, d3, d4, D] at hD_sq ⊢
    linear_combination -w3.2.1 * hD_sq + det4 e1 e2 f3 f4 * hcr
  have hw3_3 : w3.2.2.1 = d1 * e1.2.2.1 + d2 * e2.2.2.1 + d3 * f3.2.2.1 + d4 * f4.2.2.1 := by
    have hcr := det4_cramer_3 e1 e2 f3 f4 w3
    dsimp [d1, d2, d3, d4, D] at hD_sq ⊢
    linear_combination -w3.2.2.1 * hD_sq + det4 e1 e2 f3 f4 * hcr
  have hw3_4 : w3.2.2.2 = d1 * e1.2.2.2 + d2 * e2.2.2.2 + d3 * f3.2.2.2 + d4 * f4.2.2.2 := by
    have hcr := det4_cramer_4 e1 e2 f3 f4 w3
    dsimp [d1, d2, d3, d4, D] at hD_sq ⊢
    linear_combination -w3.2.2.2 * hD_sq + det4 e1 e2 f3 f4 * hcr
  have hd34_ne : d3 ≠ 0 ∨ d4 ≠ 0 := by
    by_contra h; push Not at h
    rw [h.1, h.2] at hw3_1 hw3_2 hw3_3 hw3_4
    simp only [zero_mul, add_zero] at hw3_1 hw3_2 hw3_3 hw3_4
    obtain ⟨g, _, h11, h12, h13, h14⟩ := hw1_rep
    obtain ⟨a, b, _, h21, h22, h23, h24⟩ := hw2_rep
    apply hli
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (dsimp [cross4, det3];
       simp only [h11, h12, h13, h14, h21, h22, h23, h24, hw3_1, hw3_2, hw3_3, hw3_4]; ring)
  let c : ℤ := (Int.gcd d3 d4 : ℤ)
  have hc_pos : 0 < c := by
    have hnat : 0 < Int.gcd d3 d4 := by
      rcases hd34_ne with h3 | h4
      · exact Int.gcd_pos_of_ne_zero_left d4 h3
      · exact Int.gcd_pos_of_ne_zero_right d3 h4
    dsimp [c]; exact_mod_cast hnat
  let p3 : ℤ := d3 / c
  let p4 : ℤ := d4 / c
  have hp3 : c * p3 = d3 := Int.mul_ediv_cancel' (Int.gcd_dvd_left d3 d4)
  have hp4 : c * p4 = d4 := Int.mul_ediv_cancel' (Int.gcd_dvd_right d3 d4)
  have hcop_p : IsCoprime p3 p4 := by
    have hbez := Int.gcd_eq_gcd_ab d3 d4
    refine ⟨Int.gcdA d3 d4, Int.gcdB d3 d4, ?_⟩
    have hmul : c * (Int.gcdA d3 d4 * p3 + Int.gcdB d3 d4 * p4) = c * 1 := by
      calc
        c * (Int.gcdA d3 d4 * p3 + Int.gcdB d3 d4 * p4)
            = (c * p3) * Int.gcdA d3 d4 + (c * p4) * Int.gcdB d3 d4 := by ring
        _ = d3 * Int.gcdA d3 d4 + d4 * Int.gcdB d3 d4 := by rw [hp3, hp4]
        _ = c := hbez.symm
        _ = c * 1 := (mul_one c).symm
    exact mul_left_cancel₀ (ne_of_gt hc_pos) hmul
  obtain ⟨q4, q3_neg, hqp⟩ := hcop_p
  let q3 : ℤ := -q3_neg
  have hdet2 : p3 * q4 - p4 * q3 = 1 := by dsimp [q3]; linarith
  let g3 : V4Z := (p3 * f3.1 + p4 * f4.1, p3 * f3.2.1 + p4 * f4.2.1,
    p3 * f3.2.2.1 + p4 * f4.2.2.1, p3 * f3.2.2.2 + p4 * f4.2.2.2)
  let g4 : V4Z := (q3 * f3.1 + q4 * f4.1, q3 * f3.2.1 + q4 * f4.2.1,
    q3 * f3.2.2.1 + q4 * f4.2.2.1, q3 * f3.2.2.2 + q4 * f4.2.2.2)
  have hw3_g1 : w3.1 = d1 * e1.1 + d2 * e2.1 + c * g3.1 := by dsimp [g3]; rw [hw3_1, ← hp3, ← hp4]; ring
  have hw3_g2 : w3.2.1 = d1 * e1.2.1 + d2 * e2.2.1 + c * g3.2.1 := by dsimp [g3]; rw [hw3_2, ← hp3, ← hp4]; ring
  have hw3_g3 : w3.2.2.1 = d1 * e1.2.2.1 + d2 * e2.2.2.1 + c * g3.2.2.1 := by dsimp [g3]; rw [hw3_3, ← hp3, ← hp4]; ring
  have hw3_g4 : w3.2.2.2 = d1 * e1.2.2.2 + d2 * e2.2.2.2 + c * g3.2.2.2 := by dsimp [g3]; rw [hw3_4, ← hp3, ← hp4]; ring
  obtain ⟨k1, hk1⟩ := exists_round_int_div d1 c hc_pos
  obtain ⟨k2, hk2⟩ := exists_round_int_div d2 c hc_pos
  let e3 : V4Z := (g3.1 + k1 * e1.1 + k2 * e2.1, g3.2.1 + k1 * e1.2.1 + k2 * e2.2.1,
    g3.2.2.1 + k1 * e1.2.2.1 + k2 * e2.2.2.1, g3.2.2.2 + k1 * e1.2.2.2 + k2 * e2.2.2.2)
  have hdet_e : det4 e1 e2 e3 g4 = D := by
    rw [det4_add_mul_12_to_3, det4_lincomb_34, hdet2, mul_one]
  have hN_nn : ∀ u : V4E, 0 ≤ N u := by
    intro u
    have h0 := hsmul 0 u
    have hneg := hadd u (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2)
    have hneg2 := hsmul (-1) u
    simp only [zero_mul, abs_zero, neg_one_mul, abs_neg, abs_one, one_mul] at h0 hneg2
    have hzero : (u.1 + -u.1, u.2.1 + -u.2.1, u.2.2.1 + -u.2.2.1, u.2.2.2 + -u.2.2.2) =
        (0, 0, 0, 0) := by simp
    rw [hzero, hneg2] at hneg
    linarith
  have hNe3 : N (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2) ≤ 9 / 4 := by
    have hcR : (0 : E) < (c : E) := by exact_mod_cast hc_pos
    have hc1 : (1 : E) ≤ (c : E) := by exact_mod_cast hc_pos
    let t1 : E := ((k1 : E) * (c : E) - (d1 : E)) / (c : E)
    let t2 : E := ((k2 : E) * (c : E) - (d2 : E)) / (c : E)
    let t3 : E := 1 / (c : E)
    have he3_eq : ((e3.1 : E), (e3.2.1 : E), (e3.2.2.1 : E), (e3.2.2.2 : E)) =
        ((t1 * (e1.1 : E) + t2 * (e2.1 : E)) + t3 * (w3.1 : E),
         (t1 * (e1.2.1 : E) + t2 * (e2.2.1 : E)) + t3 * (w3.2.1 : E),
         (t1 * (e1.2.2.1 : E) + t2 * (e2.2.2.1 : E)) + t3 * (w3.2.2.1 : E),
         (t1 * (e1.2.2.2 : E) + t2 * (e2.2.2.2 : E)) + t3 * (w3.2.2.2 : E)) := by
      have h1 : (w3.1 : E) = (d1 : E) * (e1.1 : E) + (d2 : E) * (e2.1 : E) + (c : E) * (g3.1 : E) := by exact_mod_cast hw3_g1
      have h2 : (w3.2.1 : E) = (d1 : E) * (e1.2.1 : E) + (d2 : E) * (e2.2.1 : E) + (c : E) * (g3.2.1 : E) := by exact_mod_cast hw3_g2
      have h3 : (w3.2.2.1 : E) = (d1 : E) * (e1.2.2.1 : E) + (d2 : E) * (e2.2.2.1 : E) + (c : E) * (g3.2.2.1 : E) := by exact_mod_cast hw3_g3
      have h4 : (w3.2.2.2 : E) = (d1 : E) * (e1.2.2.2 : E) + (d2 : E) * (e2.2.2.2 : E) + (c : E) * (g3.2.2.2 : E) := by exact_mod_cast hw3_g4
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        dsimp [e3, t1, t2, t3] <;> push_cast <;> field_simp [hcR.ne'] <;> linarith
    rw [he3_eq]
    have htri1 := hadd
      (t1 * (e1.1 : E) + t2 * (e2.1 : E), t1 * (e1.2.1 : E) + t2 * (e2.2.1 : E),
       t1 * (e1.2.2.1 : E) + t2 * (e2.2.2.1 : E), t1 * (e1.2.2.2 : E) + t2 * (e2.2.2.2 : E))
      (t3 * (w3.1 : E), t3 * (w3.2.1 : E), t3 * (w3.2.2.1 : E), t3 * (w3.2.2.2 : E))
    have htri2 := hadd
      (t1 * (e1.1 : E), t1 * (e1.2.1 : E), t1 * (e1.2.2.1 : E), t1 * (e1.2.2.2 : E))
      (t2 * (e2.1 : E), t2 * (e2.2.1 : E), t2 * (e2.2.2.1 : E), t2 * (e2.2.2.2 : E))
    have hs1 := hsmul t1 (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2)
    have hs2 := hsmul t2 (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2)
    have hs3 := hsmul t3 (w3.1, w3.2.1, w3.2.2.1, w3.2.2.2)
    have ht1 : |t1| ≤ 1 / 2 := by dsimp [t1]; rw [abs_div, abs_of_pos hcR, div_le_iff₀ hcR]; linarith
    have ht2 : |t2| ≤ 1 / 2 := by dsimp [t2]; rw [abs_div, abs_of_pos hcR, div_le_iff₀ hcR]; linarith
    have ht3 : |t3| ≤ 1 := by dsimp [t3]; rw [abs_of_pos (by positivity), div_le_one hcR]; exact hc1
    nlinarith [hN_nn (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2),
      hN_nn (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2), hN_nn (w3.1, w3.2.1, w3.2.2.1, w3.2.2.2)]
  refine ⟨e1, e2, e3, g4, ?_, hw1_rep, hw2_rep,
    ⟨d1 - c * k1, d2 - c * k2, c, hc_pos, ?_, ?_, ?_, ?_⟩, hNe1, hNe2, hNe3⟩
  · rw [hdet_e]; exact hdet_f
  · dsimp [e3]; rw [hw3_g1]; ring
  · dsimp [e3]; rw [hw3_g2]; ring
  · dsimp [e3]; rw [hw3_g3]; ring
  · dsimp [e3]; rw [hw3_g4]; ring

lemma exists_unimodular_basis_4d (N : V4E → E)
    (hadd : ∀ u v, N (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2) ≤ N u + N v)
    (hsmul : ∀ (t : E) (u : V4E), N (t * u.1, t * u.2.1, t * u.2.2.1, t * u.2.2.2) = |t| * N u)
    (w1 w2 w3 w4 : V4Z) (hdet : det4 w1 w2 w3 w4 ≠ 0)
    (hw1 : N (w1.1, w1.2.1, w1.2.2.1, w1.2.2.2) ≤ 1)
    (hw2 : N (w2.1, w2.2.1, w2.2.2.1, w2.2.2.2) ≤ 1)
    (hw3 : N (w3.1, w3.2.1, w3.2.2.1, w3.2.2.2) ≤ 1)
    (hw4 : N (w4.1, w4.2.1, w4.2.2.1, w4.2.2.2) ≤ 1) :
    ∃ e1 e2 e3 e4 : V4Z,
      (det4 e1 e2 e3 e4 = 1 ∨ det4 e1 e2 e3 e4 = -1) ∧
      N (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2) ≤ 1 ∧
      N (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2) ≤ 3 / 2 ∧
      N (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2) ≤ 9 / 4 ∧
      N (e4.1, e4.2.1, e4.2.2.1, e4.2.2.2) ≤ 27 / 8 := by
  have hli : cross4 w1 w2 w3 ≠ (0, 0, 0, 0) := cross4_ne_of_det4_ne hdet
  obtain ⟨e1, e2, e3, g4, hdet_g, hw1_rep, hw2_rep, hw3_rep, hNe1, hNe2, hNe3⟩ :=
    exists_unimodular_basis_4d_rank3 N hadd hsmul w1 w2 w3 hli hw1 hw2 hw3
  let D : ℤ := det4 e1 e2 e3 g4
  have hD_sq : D * D = 1 := by rcases hdet_g with h | h <;> simp [D, h]
  let r1 : ℤ := D * det4 w4 e2 e3 g4
  let r2 : ℤ := D * det4 e1 w4 e3 g4
  let r3 : ℤ := D * det4 e1 e2 w4 g4
  let r4 : ℤ := D * det4 e1 e2 e3 w4
  have hw4_1 : w4.1 = r1 * e1.1 + r2 * e2.1 + r3 * e3.1 + r4 * g4.1 := by
    have hcr := det4_cramer_1 e1 e2 e3 g4 w4
    dsimp [r1, r2, r3, r4, D] at hD_sq ⊢
    linear_combination -w4.1 * hD_sq + det4 e1 e2 e3 g4 * hcr
  have hw4_2 : w4.2.1 = r1 * e1.2.1 + r2 * e2.2.1 + r3 * e3.2.1 + r4 * g4.2.1 := by
    have hcr := det4_cramer_2 e1 e2 e3 g4 w4
    dsimp [r1, r2, r3, r4, D] at hD_sq ⊢
    linear_combination -w4.2.1 * hD_sq + det4 e1 e2 e3 g4 * hcr
  have hw4_3 : w4.2.2.1 = r1 * e1.2.2.1 + r2 * e2.2.2.1 + r3 * e3.2.2.1 + r4 * g4.2.2.1 := by
    have hcr := det4_cramer_3 e1 e2 e3 g4 w4
    dsimp [r1, r2, r3, r4, D] at hD_sq ⊢
    linear_combination -w4.2.2.1 * hD_sq + det4 e1 e2 e3 g4 * hcr
  have hw4_4 : w4.2.2.2 = r1 * e1.2.2.2 + r2 * e2.2.2.2 + r3 * e3.2.2.2 + r4 * g4.2.2.2 := by
    have hcr := det4_cramer_4 e1 e2 e3 g4 w4
    dsimp [r1, r2, r3, r4, D] at hD_sq ⊢
    linear_combination -w4.2.2.2 * hD_sq + det4 e1 e2 e3 g4 * hcr
  have hr4_ne : r4 ≠ 0 := by
    intro hr0; apply hdet
    obtain ⟨g, _, h11, h12, h13, h14⟩ := hw1_rep
    obtain ⟨a, b, _, h21, h22, h23, h24⟩ := hw2_rep
    obtain ⟨d1, d2, c, _, h31, h32, h33, h34⟩ := hw3_rep
    have hd_e : det4 e1 e2 e3 w4 = 0 := by
      have : D * r4 = det4 e1 e2 e3 w4 := by dsimp [r4]; linear_combination det4 e1 e2 e3 w4 * hD_sq
      rw [hr0, mul_zero] at this; exact this.symm
    have hrel : det4 w1 w2 w3 w4 = g * b * c * det4 e1 e2 e3 w4 := by
      dsimp [det4, det3]
      rw [h11, h12, h13, h14, h21, h22, h23, h24, h31, h32, h33, h34]
      ring
    rw [hrel, hd_e, mul_zero]
  let sgn : ℤ := if 0 < r4 then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let g4' : V4Z := (sgn * g4.1, sgn * g4.2.1, sgn * g4.2.2.1, sgn * g4.2.2.2)
  let c : ℤ := sgn * r4
  have hc_pos : 0 < c := by dsimp [c, sgn]; split_ifs with h <;> omega
  have hw4_1' : w4.1 = r1 * e1.1 + r2 * e2.1 + r3 * e3.1 + c * g4'.1 := by
    dsimp [c, g4']; rw [hw4_1]; linear_combination -r4 * g4.1 * hsgn_sq
  have hw4_2' : w4.2.1 = r1 * e1.2.1 + r2 * e2.2.1 + r3 * e3.2.1 + c * g4'.2.1 := by
    dsimp [c, g4']; rw [hw4_2]; linear_combination -r4 * g4.2.1 * hsgn_sq
  have hw4_3' : w4.2.2.1 = r1 * e1.2.2.1 + r2 * e2.2.2.1 + r3 * e3.2.2.1 + c * g4'.2.2.1 := by
    dsimp [c, g4']; rw [hw4_3]; linear_combination -r4 * g4.2.2.1 * hsgn_sq
  have hw4_4' : w4.2.2.2 = r1 * e1.2.2.2 + r2 * e2.2.2.2 + r3 * e3.2.2.2 + c * g4'.2.2.2 := by
    dsimp [c, g4']; rw [hw4_4]; linear_combination -r4 * g4.2.2.2 * hsgn_sq
  obtain ⟨k1, hk1⟩ := exists_round_int_div r1 c hc_pos
  obtain ⟨k2, hk2⟩ := exists_round_int_div r2 c hc_pos
  obtain ⟨k3, hk3⟩ := exists_round_int_div r3 c hc_pos
  let e4 : V4Z :=
    (g4'.1 + k1 * e1.1 + k2 * e2.1 + k3 * e3.1,
     g4'.2.1 + k1 * e1.2.1 + k2 * e2.2.1 + k3 * e3.2.1,
     g4'.2.2.1 + k1 * e1.2.2.1 + k2 * e2.2.2.1 + k3 * e3.2.2.1,
     g4'.2.2.2 + k1 * e1.2.2.2 + k2 * e2.2.2.2 + k3 * e3.2.2.2)
  have hdet_e4 : det4 e1 e2 e3 e4 = sgn * D := by
    rw [det4_add_mul_123_to_4]
    exact det4_smul_4 sgn e1 e2 e3 g4
  have hN_nn : ∀ u : V4E, 0 ≤ N u := by
    intro u
    have h0 := hsmul 0 u
    have hneg := hadd u (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2)
    have hneg2 := hsmul (-1) u
    simp only [zero_mul, abs_zero, neg_one_mul, abs_neg, abs_one, one_mul] at h0 hneg2
    have hzero : (u.1 + -u.1, u.2.1 + -u.2.1, u.2.2.1 + -u.2.2.1, u.2.2.2 + -u.2.2.2) =
        (0, 0, 0, 0) := by simp
    rw [hzero, hneg2] at hneg
    linarith
  have hNe4 : N (e4.1, e4.2.1, e4.2.2.1, e4.2.2.2) ≤ 27 / 8 := by
    have hcR : (0 : E) < (c : E) := by exact_mod_cast hc_pos
    have hc1 : (1 : E) ≤ (c : E) := by exact_mod_cast hc_pos
    let t1 : E := ((k1 : E) * (c : E) - (r1 : E)) / (c : E)
    let t2 : E := ((k2 : E) * (c : E) - (r2 : E)) / (c : E)
    let t3 : E := ((k3 : E) * (c : E) - (r3 : E)) / (c : E)
    let t4 : E := 1 / (c : E)
    have he4_eq : ((e4.1 : E), (e4.2.1 : E), (e4.2.2.1 : E), (e4.2.2.2 : E)) =
        (((t1 * (e1.1 : E) + t2 * (e2.1 : E)) + t3 * (e3.1 : E)) + t4 * (w4.1 : E),
         ((t1 * (e1.2.1 : E) + t2 * (e2.2.1 : E)) + t3 * (e3.2.1 : E)) + t4 * (w4.2.1 : E),
         ((t1 * (e1.2.2.1 : E) + t2 * (e2.2.2.1 : E)) + t3 * (e3.2.2.1 : E)) + t4 * (w4.2.2.1 : E),
         ((t1 * (e1.2.2.2 : E) + t2 * (e2.2.2.2 : E)) + t3 * (e3.2.2.2 : E)) + t4 * (w4.2.2.2 : E)) := by
      have h1 : (w4.1 : E) = (r1 : E) * (e1.1 : E) + (r2 : E) * (e2.1 : E) + (r3 : E) * (e3.1 : E) + (c : E) * (g4'.1 : E) := by exact_mod_cast hw4_1'
      have h2 : (w4.2.1 : E) = (r1 : E) * (e1.2.1 : E) + (r2 : E) * (e2.2.1 : E) + (r3 : E) * (e3.2.1 : E) + (c : E) * (g4'.2.1 : E) := by exact_mod_cast hw4_2'
      have h3 : (w4.2.2.1 : E) = (r1 : E) * (e1.2.2.1 : E) + (r2 : E) * (e2.2.2.1 : E) + (r3 : E) * (e3.2.2.1 : E) + (c : E) * (g4'.2.2.1 : E) := by exact_mod_cast hw4_3'
      have h4 : (w4.2.2.2 : E) = (r1 : E) * (e1.2.2.2 : E) + (r2 : E) * (e2.2.2.2 : E) + (r3 : E) * (e3.2.2.2 : E) + (c : E) * (g4'.2.2.2 : E) := by exact_mod_cast hw4_4'
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        dsimp [e4, t1, t2, t3, t4] <;> push_cast <;> field_simp [hcR.ne'] <;> linarith
    rw [he4_eq]
    have htri1 := hadd
      ((t1 * (e1.1 : E) + t2 * (e2.1 : E)) + t3 * (e3.1 : E),
       (t1 * (e1.2.1 : E) + t2 * (e2.2.1 : E)) + t3 * (e3.2.1 : E),
       (t1 * (e1.2.2.1 : E) + t2 * (e2.2.2.1 : E)) + t3 * (e3.2.2.1 : E),
       (t1 * (e1.2.2.2 : E) + t2 * (e2.2.2.2 : E)) + t3 * (e3.2.2.2 : E))
      (t4 * (w4.1 : E), t4 * (w4.2.1 : E), t4 * (w4.2.2.1 : E), t4 * (w4.2.2.2 : E))
    have htri2 := hadd
      (t1 * (e1.1 : E) + t2 * (e2.1 : E), t1 * (e1.2.1 : E) + t2 * (e2.2.1 : E),
       t1 * (e1.2.2.1 : E) + t2 * (e2.2.2.1 : E), t1 * (e1.2.2.2 : E) + t2 * (e2.2.2.2 : E))
      (t3 * (e3.1 : E), t3 * (e3.2.1 : E), t3 * (e3.2.2.1 : E), t3 * (e3.2.2.2 : E))
    have htri3 := hadd
      (t1 * (e1.1 : E), t1 * (e1.2.1 : E), t1 * (e1.2.2.1 : E), t1 * (e1.2.2.2 : E))
      (t2 * (e2.1 : E), t2 * (e2.2.1 : E), t2 * (e2.2.2.1 : E), t2 * (e2.2.2.2 : E))
    have hs1 := hsmul t1 (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2)
    have hs2 := hsmul t2 (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2)
    have hs3 := hsmul t3 (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2)
    have hs4 := hsmul t4 (w4.1, w4.2.1, w4.2.2.1, w4.2.2.2)
    have ht1 : |t1| ≤ 1 / 2 := by dsimp [t1]; rw [abs_div, abs_of_pos hcR, div_le_iff₀ hcR]; linarith
    have ht2 : |t2| ≤ 1 / 2 := by dsimp [t2]; rw [abs_div, abs_of_pos hcR, div_le_iff₀ hcR]; linarith
    have ht3 : |t3| ≤ 1 / 2 := by dsimp [t3]; rw [abs_div, abs_of_pos hcR, div_le_iff₀ hcR]; linarith
    have ht4 : |t4| ≤ 1 := by dsimp [t4]; rw [abs_of_pos (by positivity), div_le_one hcR]; exact hc1
    nlinarith [hN_nn (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2),
      hN_nn (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2),
      hN_nn (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2),
      hN_nn (w4.1, w4.2.1, w4.2.2.1, w4.2.2.2)]
  refine ⟨e1, e2, e3, e4, ?_, hNe1, hNe2, hNe3, hNe4⟩
  rw [hdet_e4]
  rcases hdet_g with hD | hD <;> dsimp [sgn, D] at hD ⊢ <;> rw [hD] <;> split_ifs <;> simp

private lemma sheared_norm4_props {p1 p2 p3 p4 A B : E} (hA : 0 < A) (hB : 0 < B) :
    let N : V4E → E := fun u =>
      max (|p4 * u.2.2.2| / A)
        (max (|p3 * u.2.2.1 - p4 * u.2.2.2| / B)
          (max (|p2 * u.2.1 - p4 * u.2.2.2| / B)
            (|p1 * u.1 - p4 * u.2.2.2| / B)))
    (∀ u v, N (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2) ≤ N u + N v) ∧
    (∀ (t : E) (u : V4E), N (t * u.1, t * u.2.1, t * u.2.2.1, t * u.2.2.2) = |t| * N u) := by
  intro N
  refine ⟨?_, ?_⟩
  · intro u v
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have h1 : |p4 * (u.2.2.2 + v.2.2.2)| ≤ |p4 * u.2.2.2| + |p4 * v.2.2.2| := by
        rw [mul_add]; exact abs_add_le _ _
      have h2 := div_le_div_of_nonneg_right h1 hA.le; rw [add_div] at h2
      have hu : |p4 * u.2.2.2| / A ≤ N u := le_max_left _ _
      have hv : |p4 * v.2.2.2| / A ≤ N v := le_max_left _ _
      linarith
    · have h1 : |p3 * (u.2.2.1 + v.2.2.1) - p4 * (u.2.2.2 + v.2.2.2)| ≤
          |p3 * u.2.2.1 - p4 * u.2.2.2| + |p3 * v.2.2.1 - p4 * v.2.2.2| := by
        rw [show p3 * (u.2.2.1 + v.2.2.1) - p4 * (u.2.2.2 + v.2.2.2) =
          (p3 * u.2.2.1 - p4 * u.2.2.2) + (p3 * v.2.2.1 - p4 * v.2.2.2) by ring]
        exact abs_add_le _ _
      have h2 := div_le_div_of_nonneg_right h1 hB.le; rw [add_div] at h2
      have hu : |p3 * u.2.2.1 - p4 * u.2.2.2| / B ≤ N u :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hv : |p3 * v.2.2.1 - p4 * v.2.2.2| / B ≤ N v :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    · have h1 : |p2 * (u.2.1 + v.2.1) - p4 * (u.2.2.2 + v.2.2.2)| ≤
          |p2 * u.2.1 - p4 * u.2.2.2| + |p2 * v.2.1 - p4 * v.2.2.2| := by
        rw [show p2 * (u.2.1 + v.2.1) - p4 * (u.2.2.2 + v.2.2.2) =
          (p2 * u.2.1 - p4 * u.2.2.2) + (p2 * v.2.1 - p4 * v.2.2.2) by ring]
        exact abs_add_le _ _
      have h2 := div_le_div_of_nonneg_right h1 hB.le; rw [add_div] at h2
      have hu : |p2 * u.2.1 - p4 * u.2.2.2| / B ≤ N u :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hv : |p2 * v.2.1 - p4 * v.2.2.2| / B ≤ N v :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith
    · have h1 : |p1 * (u.1 + v.1) - p4 * (u.2.2.2 + v.2.2.2)| ≤
          |p1 * u.1 - p4 * u.2.2.2| + |p1 * v.1 - p4 * v.2.2.2| := by
        rw [show p1 * (u.1 + v.1) - p4 * (u.2.2.2 + v.2.2.2) =
          (p1 * u.1 - p4 * u.2.2.2) + (p1 * v.1 - p4 * v.2.2.2) by ring]
        exact abs_add_le _ _
      have h2 := div_le_div_of_nonneg_right h1 hB.le; rw [add_div] at h2
      have hu : |p1 * u.1 - p4 * u.2.2.2| / B ≤ N u :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hv : |p1 * v.1 - p4 * v.2.2.2| / B ≤ N v :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith
  · intro t u
    have h1 : |p4 * (t * u.2.2.2)| / A = |t| * (|p4 * u.2.2.2| / A) := by
      rw [show p4 * (t * u.2.2.2) = t * (p4 * u.2.2.2) by ring, abs_mul, mul_div_assoc]
    have h2 : |p3 * (t * u.2.2.1) - p4 * (t * u.2.2.2)| / B =
        |t| * (|p3 * u.2.2.1 - p4 * u.2.2.2| / B) := by
      rw [show p3 * (t * u.2.2.1) - p4 * (t * u.2.2.2) = t * (p3 * u.2.2.1 - p4 * u.2.2.2) by ring,
        abs_mul, mul_div_assoc]
    have h3 : |p2 * (t * u.2.1) - p4 * (t * u.2.2.2)| / B =
        |t| * (|p2 * u.2.1 - p4 * u.2.2.2| / B) := by
      rw [show p2 * (t * u.2.1) - p4 * (t * u.2.2.2) = t * (p2 * u.2.1 - p4 * u.2.2.2) by ring,
        abs_mul, mul_div_assoc]
    have h4 : |p1 * (t * u.1) - p4 * (t * u.2.2.2)| / B =
        |t| * (|p1 * u.1 - p4 * u.2.2.2| / B) := by
      rw [show p1 * (t * u.1) - p4 * (t * u.2.2.2) = t * (p1 * u.1 - p4 * u.2.2.2) by ring,
        abs_mul, mul_div_assoc]
    dsimp [N]
    rw [h1, h2, h3, h4, mul_max_of_nonneg _ _ (abs_nonneg t),
      mul_max_of_nonneg _ _ (abs_nonneg t), mul_max_of_nonneg _ _ (abs_nonneg t)]

set_option maxHeartbeats 800000 in
theorem card_rank4_box_le {p1 p2 p3 p4 A B : E}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4)
    (hA : 0 < A) (hB : 0 < B)
    (S : Finset V4Z)
    (hS : ∀ v ∈ S, |p4 * (v.2.2.2 : E)| ≤ A ∧
      |p3 * (v.2.2.1 : E) - p4 * (v.2.2.2 : E)| ≤ B ∧
      |p2 * (v.2.1 : E) - p4 * (v.2.2.2 : E)| ≤ B ∧
      |p1 * (v.1 : E) - p4 * (v.2.2.2 : E)| ≤ B)
    (hrank : ∃ w1 ∈ S, ∃ w2 ∈ S, ∃ w3 ∈ S, ∃ w4 ∈ S, det4 w1 w2 w3 w4 ≠ 0) :
    (S.card : E) ≤ 250000 * A * B ^ 3 / (p1 * p2 * p3 * p4) := by
  let N : V4E → E := fun u =>
    max (|p4 * u.2.2.2| / A)
      (max (|p3 * u.2.2.1 - p4 * u.2.2.2| / B)
        (max (|p2 * u.2.1 - p4 * u.2.2.2| / B)
          (|p1 * u.1 - p4 * u.2.2.2| / B)))
  obtain ⟨hadd, hsmul⟩ := sheared_norm4_props (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) hA hB
  have hNS : ∀ v ∈ S, N (v.1, v.2.1, v.2.2.1, v.2.2.2) ≤ 1 := by
    intro v hv; dsimp [N]
    exact max_le ((div_le_one hA).mpr (hS v hv).1)
      (max_le ((div_le_one hB).mpr (hS v hv).2.1)
        (max_le ((div_le_one hB).mpr (hS v hv).2.2.1) ((div_le_one hB).mpr (hS v hv).2.2.2)))
  obtain ⟨w1, hw1, w2, hw2, w3, hw3, w4, hw4, hdet⟩ := hrank
  obtain ⟨e1, e2, e3, e4, hedet, hNe1, hNe2, hNe3, hNe4⟩ :=
    exists_unimodular_basis_4d N hadd hsmul w1 w2 w3 w4 hdet
      (hNS w1 hw1) (hNS w2 hw2) (hNS w3 hw3) (hNS w4 hw4)
  let Mtop : E := max (2 * p4 / A) (max (2 * p3 / B) (max (2 * p2 / B) (2 * p1 / B)))
  let M : ℕ := ⌈Mtop⌉₊ + 10
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hMR : (0 : E) < (M : E) := by exact_mod_cast hM_pos
  have hMtop_le : Mtop ≤ (M : E) := by
    have := Nat.le_ceil Mtop; dsimp [M]; push_cast; linarith
  have hM4 : 2 * p4 / A ≤ (M : E) := le_trans (le_max_left _ _) hMtop_le
  have hM3 : 2 * p3 / B ≤ (M : E) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMtop_le
  have hM2 : 2 * p2 / B ≤ (M : E) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMtop_le
  have hM1 : 2 * p1 / B ≤ (M : E) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMtop_le
  let dom := S ×ˢ (Finset.range M ×ˢ (Finset.range M ×ˢ (Finset.range M ×ˢ Finset.range M)))
  let φ : V4Z × (ℕ × ℕ × ℕ × ℕ) → V4Z := fun t =>
    ((M : ℤ) * t.1.1 + (t.2.1 : ℤ) * e1.1 + (t.2.2.1 : ℤ) * e2.1 +
      (t.2.2.2.1 : ℤ) * e3.1 + (t.2.2.2.2 : ℤ) * e4.1,
     (M : ℤ) * t.1.2.1 + (t.2.1 : ℤ) * e1.2.1 + (t.2.2.1 : ℤ) * e2.2.1 +
      (t.2.2.2.1 : ℤ) * e3.2.1 + (t.2.2.2.2 : ℤ) * e4.2.1,
     (M : ℤ) * t.1.2.2.1 + (t.2.1 : ℤ) * e1.2.2.1 + (t.2.2.1 : ℤ) * e2.2.2.1 +
      (t.2.2.2.1 : ℤ) * e3.2.2.1 + (t.2.2.2.2 : ℤ) * e4.2.2.1,
     (M : ℤ) * t.1.2.2.2 + (t.2.1 : ℤ) * e1.2.2.2 + (t.2.2.1 : ℤ) * e2.2.2.2 +
      (t.2.2.2.1 : ℤ) * e3.2.2.2 + (t.2.2.2.2 : ℤ) * e4.2.2.2)
  have hφ_inj : Set.InjOn φ (dom : Set _) := by
    rintro ⟨v, i1, i2, i3, i4⟩ h1 ⟨v', j1, j2, j3, j4⟩ h2 heq
    simp only [dom, Finset.mem_coe, mem_product, Finset.mem_range] at h1 h2
    have he1 := congrArg Prod.fst heq
    have he2 := congrArg (fun x => x.2.1) heq
    have he3 := congrArg (fun x => x.2.2.1) heq
    have he4 := congrArg (fun x => x.2.2.2) heq
    dsimp [φ] at he1 he2 he3 he4
    let dv : V4Z := (v'.1 - v.1, v'.2.1 - v.2.1, v'.2.2.1 - v.2.2.1, v'.2.2.2 - v.2.2.2)
    have hdv_eq : ((M : ℤ) * dv.1, (M : ℤ) * dv.2.1, (M : ℤ) * dv.2.2.1, (M : ℤ) * dv.2.2.2) =
        (((i1 : ℤ) - (j1 : ℤ)) * e1.1 + ((i2 : ℤ) - (j2 : ℤ)) * e2.1 +
          ((i3 : ℤ) - (j3 : ℤ)) * e3.1 + ((i4 : ℤ) - (j4 : ℤ)) * e4.1,
         ((i1 : ℤ) - (j1 : ℤ)) * e1.2.1 + ((i2 : ℤ) - (j2 : ℤ)) * e2.2.1 +
          ((i3 : ℤ) - (j3 : ℤ)) * e3.2.1 + ((i4 : ℤ) - (j4 : ℤ)) * e4.2.1,
         ((i1 : ℤ) - (j1 : ℤ)) * e1.2.2.1 + ((i2 : ℤ) - (j2 : ℤ)) * e2.2.2.1 +
          ((i3 : ℤ) - (j3 : ℤ)) * e3.2.2.1 + ((i4 : ℤ) - (j4 : ℤ)) * e4.2.2.1,
         ((i1 : ℤ) - (j1 : ℤ)) * e1.2.2.2 + ((i2 : ℤ) - (j2 : ℤ)) * e2.2.2.2 +
          ((i3 : ℤ) - (j3 : ℤ)) * e3.2.2.2 + ((i4 : ℤ) - (j4 : ℤ)) * e4.2.2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp [dv] <;> linarith
    have hlin1 : det4 e1 e2 e3 e4 * ((i1 : ℤ) - (j1 : ℤ)) = (M : ℤ) * det4 dv e2 e3 e4 := by
      rw [← det4_smul_1, hdv_eq, det4_lincomb_1]
    have hlin2 : det4 e1 e2 e3 e4 * ((i2 : ℤ) - (j2 : ℤ)) = (M : ℤ) * det4 e1 dv e3 e4 := by
      rw [← det4_smul_2, hdv_eq, det4_lincomb_2]
    have hlin3 : det4 e1 e2 e3 e4 * ((i3 : ℤ) - (j3 : ℤ)) = (M : ℤ) * det4 e1 e2 dv e4 := by
      rw [← det4_smul_3, hdv_eq, det4_lincomb_3]
    have hlin4 : det4 e1 e2 e3 e4 * ((i4 : ℤ) - (j4 : ℤ)) = (M : ℤ) * det4 e1 e2 e3 dv := by
      rw [← det4_smul_4, hdv_eq, det4_lincomb_4]
    have hd1 : (M : ℤ) ∣ ((i1 : ℤ) - (j1 : ℤ)) := by
      rcases hedet with hd | hd
      · rw [hd, one_mul] at hlin1; exact ⟨_, hlin1⟩
      · rw [hd, neg_one_mul] at hlin1; exact ⟨-det4 dv e2 e3 e4, by linarith⟩
    have hd2 : (M : ℤ) ∣ ((i2 : ℤ) - (j2 : ℤ)) := by
      rcases hedet with hd | hd
      · rw [hd, one_mul] at hlin2; exact ⟨_, hlin2⟩
      · rw [hd, neg_one_mul] at hlin2; exact ⟨-det4 e1 dv e3 e4, by linarith⟩
    have hd3 : (M : ℤ) ∣ ((i3 : ℤ) - (j3 : ℤ)) := by
      rcases hedet with hd | hd
      · rw [hd, one_mul] at hlin3; exact ⟨_, hlin3⟩
      · rw [hd, neg_one_mul] at hlin3; exact ⟨-det4 e1 e2 dv e4, by linarith⟩
    have hd4 : (M : ℤ) ∣ ((i4 : ℤ) - (j4 : ℤ)) := by
      rcases hedet with hd | hd
      · rw [hd, one_mul] at hlin4; exact ⟨_, hlin4⟩
      · rw [hd, neg_one_mul] at hlin4; exact ⟨-det4 e1 e2 e3 dv, by linarith⟩
    have hi1 : i1 = j1 := eq_of_nat_lt_of_dvd_sub h1.2.1 h2.2.1 hd1
    have hi2 : i2 = j2 := eq_of_nat_lt_of_dvd_sub h1.2.2.1 h2.2.2.1 hd2
    have hi3 : i3 = j3 := eq_of_nat_lt_of_dvd_sub h1.2.2.2.1 h2.2.2.2.1 hd3
    have hi4 : i4 = j4 := eq_of_nat_lt_of_dvd_sub h1.2.2.2.2 h2.2.2.2.2 hd4
    subst hi1; subst hi2; subst hi3; subst hi4
    have hv1 : v.1 = v'.1 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith : (M : ℤ) * v.1 = (M : ℤ) * v'.1)
    have hv2 : v.2.1 = v'.2.1 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith : (M : ℤ) * v.2.1 = (M : ℤ) * v'.2.1)
    have hv3 : v.2.2.1 = v'.2.2.1 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith : (M : ℤ) * v.2.2.1 = (M : ℤ) * v'.2.2.1)
    have hv4 : v.2.2.2 = v'.2.2.2 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith : (M : ℤ) * v.2.2.2 = (M : ℤ) * v'.2.2.2)
    exact Prod.ext (Prod.ext hv1 (Prod.ext hv2 (Prod.ext hv3 hv4))) rfl
  have hN_nn : ∀ u : V4E, 0 ≤ N u := fun u =>
    le_trans (div_nonneg (abs_nonneg _) hA.le) (le_max_left _ _)
  have hφ_bd : ∀ t ∈ dom,
      |p4 * ((φ t).2.2.2 : E)| ≤ 10 * (M : E) * A ∧
      |p3 * ((φ t).2.2.1 : E) - p4 * ((φ t).2.2.2 : E)| ≤ 10 * (M : E) * B ∧
      |p2 * ((φ t).2.1 : E) - p4 * ((φ t).2.2.2 : E)| ≤ 10 * (M : E) * B ∧
      |p1 * ((φ t).1 : E) - p4 * ((φ t).2.2.2 : E)| ≤ 10 * (M : E) * B := by
    rintro ⟨v, i1, i2, i3, i4⟩ ht
    simp only [dom, mem_product, Finset.mem_range] at ht
    have hi1M : (i1 : E) ≤ (M : E) := by exact_mod_cast ht.2.1.le
    have hi2M : (i2 : E) ≤ (M : E) := by exact_mod_cast ht.2.2.1.le
    have hi3M : (i3 : E) ≤ (M : E) := by exact_mod_cast ht.2.2.2.1.le
    have hi4M : (i4 : E) ≤ (M : E) := by exact_mod_cast ht.2.2.2.2.le
    have hNφ : N ((φ (v, i1, i2, i3, i4)).1, (φ (v, i1, i2, i3, i4)).2.1,
        (φ (v, i1, i2, i3, i4)).2.2.1, (φ (v, i1, i2, i3, i4)).2.2.2) ≤ 10 * (M : E) := by
      have heq : (((φ (v, i1, i2, i3, i4)).1 : E), ((φ (v, i1, i2, i3, i4)).2.1 : E),
          ((φ (v, i1, i2, i3, i4)).2.2.1 : E), ((φ (v, i1, i2, i3, i4)).2.2.2 : E)) =
          (((((M : E) * (v.1 : E) + (i1 : E) * (e1.1 : E)) + (i2 : E) * (e2.1 : E)) +
            (i3 : E) * (e3.1 : E)) + (i4 : E) * (e4.1 : E),
           ((((M : E) * (v.2.1 : E) + (i1 : E) * (e1.2.1 : E)) + (i2 : E) * (e2.2.1 : E)) +
            (i3 : E) * (e3.2.1 : E)) + (i4 : E) * (e4.2.1 : E),
           ((((M : E) * (v.2.2.1 : E) + (i1 : E) * (e1.2.2.1 : E)) + (i2 : E) * (e2.2.2.1 : E)) +
            (i3 : E) * (e3.2.2.1 : E)) + (i4 : E) * (e4.2.2.1 : E),
           ((((M : E) * (v.2.2.2 : E) + (i1 : E) * (e1.2.2.2 : E)) + (i2 : E) * (e2.2.2.2 : E)) +
            (i3 : E) * (e3.2.2.2 : E)) + (i4 : E) * (e4.2.2.2 : E)) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp [φ] <;> push_cast <;> ring
      rw [heq]
      have h1 := hadd
        ((((M : E) * (v.1 : E) + (i1 : E) * (e1.1 : E)) + (i2 : E) * (e2.1 : E)) + (i3 : E) * (e3.1 : E),
         (((M : E) * (v.2.1 : E) + (i1 : E) * (e1.2.1 : E)) + (i2 : E) * (e2.2.1 : E)) + (i3 : E) * (e3.2.1 : E),
         (((M : E) * (v.2.2.1 : E) + (i1 : E) * (e1.2.2.1 : E)) + (i2 : E) * (e2.2.2.1 : E)) + (i3 : E) * (e3.2.2.1 : E),
         (((M : E) * (v.2.2.2 : E) + (i1 : E) * (e1.2.2.2 : E)) + (i2 : E) * (e2.2.2.2 : E)) + (i3 : E) * (e3.2.2.2 : E))
        ((i4 : E) * (e4.1 : E), (i4 : E) * (e4.2.1 : E), (i4 : E) * (e4.2.2.1 : E), (i4 : E) * (e4.2.2.2 : E))
      have h2 := hadd
        (((M : E) * (v.1 : E) + (i1 : E) * (e1.1 : E)) + (i2 : E) * (e2.1 : E),
         ((M : E) * (v.2.1 : E) + (i1 : E) * (e1.2.1 : E)) + (i2 : E) * (e2.2.1 : E),
         ((M : E) * (v.2.2.1 : E) + (i1 : E) * (e1.2.2.1 : E)) + (i2 : E) * (e2.2.2.1 : E),
         ((M : E) * (v.2.2.2 : E) + (i1 : E) * (e1.2.2.2 : E)) + (i2 : E) * (e2.2.2.2 : E))
        ((i3 : E) * (e3.1 : E), (i3 : E) * (e3.2.1 : E), (i3 : E) * (e3.2.2.1 : E), (i3 : E) * (e3.2.2.2 : E))
      have h3 := hadd
        ((M : E) * (v.1 : E) + (i1 : E) * (e1.1 : E), (M : E) * (v.2.1 : E) + (i1 : E) * (e1.2.1 : E),
         (M : E) * (v.2.2.1 : E) + (i1 : E) * (e1.2.2.1 : E), (M : E) * (v.2.2.2 : E) + (i1 : E) * (e1.2.2.2 : E))
        ((i2 : E) * (e2.1 : E), (i2 : E) * (e2.2.1 : E), (i2 : E) * (e2.2.2.1 : E), (i2 : E) * (e2.2.2.2 : E))
      have h4 := hadd
        ((M : E) * (v.1 : E), (M : E) * (v.2.1 : E), (M : E) * (v.2.2.1 : E), (M : E) * (v.2.2.2 : E))
        ((i1 : E) * (e1.1 : E), (i1 : E) * (e1.2.1 : E), (i1 : E) * (e1.2.2.1 : E), (i1 : E) * (e1.2.2.2 : E))
      have hsM := hsmul (M : E) (v.1, v.2.1, v.2.2.1, v.2.2.2)
      have hs1 := hsmul (i1 : E) (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2)
      have hs2 := hsmul (i2 : E) (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2)
      have hs3 := hsmul (i3 : E) (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2)
      have hs4 := hsmul (i4 : E) (e4.1, e4.2.1, e4.2.2.1, e4.2.2.2)
      rw [abs_of_nonneg hMR.le] at hsM
      rw [abs_of_nonneg (Nat.cast_nonneg i1)] at hs1
      rw [abs_of_nonneg (Nat.cast_nonneg i2)] at hs2
      rw [abs_of_nonneg (Nat.cast_nonneg i3)] at hs3
      rw [abs_of_nonneg (Nat.cast_nonneg i4)] at hs4
      have hvN := hNS v ht.1
      nlinarith [hN_nn (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2),
        hN_nn (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2),
        hN_nn (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2),
        hN_nn (e4.1, e4.2.1, e4.2.2.1, e4.2.2.2)]
    refine ⟨(div_le_iff₀ hA).mp ((le_max_left _ _).trans hNφ),
      (div_le_iff₀ hB).mp ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hNφ),
      (div_le_iff₀ hB).mp ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hNφ),
      (div_le_iff₀ hB).mp ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hNφ)⟩
  let I4 := Finset.Icc ⌊-(10 * (M : E) * A / p4)⌋ ⌈10 * (M : E) * A / p4⌉
  let F3 : ℤ → Finset ℤ := fun z4 =>
    Finset.Icc ⌊(p4 * (z4 : E) - 10 * (M : E) * B) / p3⌋ ⌈(p4 * (z4 : E) + 10 * (M : E) * B) / p3⌉
  let F2 : ℤ → Finset ℤ := fun z4 =>
    Finset.Icc ⌊(p4 * (z4 : E) - 10 * (M : E) * B) / p2⌋ ⌈(p4 * (z4 : E) + 10 * (M : E) * B) / p2⌉
  let F1 : ℤ → Finset ℤ := fun z4 =>
    Finset.Icc ⌊(p4 * (z4 : E) - 10 * (M : E) * B) / p1⌋ ⌈(p4 * (z4 : E) + 10 * (M : E) * B) / p1⌉
  let box := I4.sigma (fun z4 => F1 z4 ×ˢ (F2 z4 ×ˢ F3 z4))
  have himg_sub : (dom.image φ) ⊆ box.image (fun t => (t.2.1, t.2.2.1, t.2.2.2, t.1)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    have hbd := hφ_bd t ht
    refine Finset.mem_image.mpr ⟨⟨(φ t).2.2.2, (φ t).1, (φ t).2.1, (φ t).2.2.1⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩⟩⟩
    · have hle : -(10 * (M : E) * A / p4) ≤ ((φ t).2.2.2 : E) := by
        have := (abs_le.mp hbd.1).1; rw [← neg_div, div_le_iff₀ hp4]; linarith
      exact_mod_cast (Int.floor_le _).trans hle
    · have hle : ((φ t).2.2.2 : E) ≤ 10 * (M : E) * A / p4 := by
        have := (abs_le.mp hbd.1).2; rw [le_div_iff₀ hp4]; linarith
      exact_mod_cast hle.trans (Int.le_ceil _)
    · have hle : (p4 * ((φ t).2.2.2 : E) - 10 * (M : E) * B) / p1 ≤ ((φ t).1 : E) := by
        have := (abs_le.mp hbd.2.2.2).1; rw [div_le_iff₀ hp1]; linarith
      exact_mod_cast (Int.floor_le _).trans hle
    · have hle : ((φ t).1 : E) ≤ (p4 * ((φ t).2.2.2 : E) + 10 * (M : E) * B) / p1 := by
        have := (abs_le.mp hbd.2.2.2).2; rw [le_div_iff₀ hp1]; linarith
      exact_mod_cast hle.trans (Int.le_ceil _)
    · have hle : (p4 * ((φ t).2.2.2 : E) - 10 * (M : E) * B) / p2 ≤ ((φ t).2.1 : E) := by
        have := (abs_le.mp hbd.2.2.1).1; rw [div_le_iff₀ hp2]; linarith
      exact_mod_cast (Int.floor_le _).trans hle
    · have hle : ((φ t).2.1 : E) ≤ (p4 * ((φ t).2.2.2 : E) + 10 * (M : E) * B) / p2 := by
        have := (abs_le.mp hbd.2.2.1).2; rw [le_div_iff₀ hp2]; linarith
      exact_mod_cast hle.trans (Int.le_ceil _)
    · have hle : (p4 * ((φ t).2.2.2 : E) - 10 * (M : E) * B) / p3 ≤ ((φ t).2.2.1 : E) := by
        have := (abs_le.mp hbd.2.1).1; rw [div_le_iff₀ hp3]; linarith
      exact_mod_cast (Int.floor_le _).trans hle
    · have hle : ((φ t).2.2.1 : E) ≤ (p4 * ((φ t).2.2.2 : E) + 10 * (M : E) * B) / p3 := by
        have := (abs_le.mp hbd.2.1).2; rw [le_div_iff₀ hp3]; linarith
      exact_mod_cast hle.trans (Int.le_ceil _)
  have hcard_I4 : (I4.card : E) ≤ 22 * (M : E) * A / p4 := by
    have hlo : -(10 * (M : E) * A / p4) ≤ 10 * (M : E) * A / p4 := by
      have : 0 ≤ 10 * (M : E) * A / p4 := by positivity
      linarith
    have h := card_int_interval (-(10 * (M : E) * A / p4)) (10 * (M : E) * A / p4) hlo
    have h2 : (3 : E) ≤ 2 * (M : E) * A / p4 := by
      rw [le_div_iff₀ hp4]; have := (div_le_iff₀ hA).mp hM4; linarith
    have hsum : 10 * (M : E) * A / p4 - -(10 * (M : E) * A / p4) + 2 * (M : E) * A / p4 =
        22 * (M : E) * A / p4 := by ring
    change ((Finset.Icc ⌊-(10 * (M : E) * A / p4)⌋ ⌈10 * (M : E) * A / p4⌉).card : E) ≤ _
    linarith
  have hcard_F : ∀ (q : E) (hq : 0 < q) (hMq : 2 * q / B ≤ (M : E)) (z4 : ℤ),
      ((Finset.Icc ⌊(p4 * (z4 : E) - 10 * (M : E) * B) / q⌋
        ⌈(p4 * (z4 : E) + 10 * (M : E) * B) / q⌉).card : E) ≤ 22 * (M : E) * B / q := by
    intro q hq hMq z4
    have hlo : (p4 * (z4 : E) - 10 * (M : E) * B) / q ≤ (p4 * (z4 : E) + 10 * (M : E) * B) / q :=
      div_le_div_of_nonneg_right (by linarith [mul_nonneg hMR.le hB.le]) hq.le
    have h := card_int_interval _ _ hlo
    have hdiff : (p4 * (z4 : E) + 10 * (M : E) * B) / q - (p4 * (z4 : E) - 10 * (M : E) * B) / q =
        20 * (M : E) * B / q := by ring
    rw [hdiff] at h
    have h2 : (3 : E) ≤ 2 * (M : E) * B / q := by
      rw [le_div_iff₀ hq]; have := (div_le_iff₀ hB).mp hMq; linarith
    have hsum : 20 * (M : E) * B / q + 2 * (M : E) * B / q = 22 * (M : E) * B / q := by ring
    linarith
  have hcard_box : (box.card : E) ≤ 250000 * (M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    have hterm : ∀ z4 ∈ I4, ((F1 z4 ×ˢ (F2 z4 ×ˢ F3 z4)).card : E) ≤
        (22 * (M : E) * B / p1) * (22 * (M : E) * B / p2) * (22 * (M : E) * B / p3) := by
      intro z4 _
      simp only [Finset.card_product, Nat.cast_mul]
      have h1 := hcard_F p1 hp1 hM1 z4
      have h2 := hcard_F p2 hp2 hM2 z4
      have h3 := hcard_F p3 hp3 hM3 z4
      have h23 := mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
      have h123 := mul_le_mul h1 h23 (by positivity) (by positivity)
      linarith
    calc
      ∑ z4 ∈ I4, ((F1 z4 ×ˢ (F2 z4 ×ˢ F3 z4)).card : E)
          ≤ ∑ _z4 ∈ I4, ((22 * (M : E) * B / p1) * (22 * (M : E) * B / p2) * (22 * (M : E) * B / p3)) :=
        sum_le_sum hterm
      _ = (I4.card : E) * ((22 * (M : E) * B / p1) * (22 * (M : E) * B / p2) * (22 * (M : E) * B / p3)) := by
        simp
      _ ≤ (22 * (M : E) * A / p4) *
          ((22 * (M : E) * B / p1) * (22 * (M : E) * B / p2) * (22 * (M : E) * B / p3)) :=
        mul_le_mul_of_nonneg_right hcard_I4 (by positivity)
      _ = 234256 * (M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4) := by ring
      _ ≤ 250000 * (M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4) := by
        have hnn : 0 ≤ (M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4) := by positivity
        calc 234256 * (M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4)
            = 234256 * ((M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4)) := by ring
          _ ≤ 250000 * ((M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4)) :=
              mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = 250000 * (M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4) := by ring
  have hcard_dom : (dom.card : E) = (S.card : E) * (M : E) ^ 4 := by
    simp only [dom, Finset.card_product, card_range]; push_cast; ring
  have hle : (S.card : E) * (M : E) ^ 4 ≤ (250000 * A * B ^ 3 / (p1 * p2 * p3 * p4)) * (M : E) ^ 4 := by
    calc
      (S.card : E) * (M : E) ^ 4 = (dom.card : E) := hcard_dom.symm
      _ = ((dom.image φ).card : E) := by exact_mod_cast (Finset.card_image_iff.mpr hφ_inj).symm
      _ ≤ ((box.image (fun t => (t.2.1, t.2.2.1, t.2.2.2, t.1))).card : E) := by
        exact_mod_cast Finset.card_le_card himg_sub
      _ ≤ (box.card : E) := by exact_mod_cast card_image_le
      _ ≤ 250000 * (M : E) ^ 4 * A * B ^ 3 / (p1 * p2 * p3 * p4) := hcard_box
      _ = (250000 * A * B ^ 3 / (p1 * p2 * p3 * p4)) * (M : E) ^ 4 := by ring
  exact le_of_mul_le_mul_right hle (pow_pos hMR 4)

set_option maxHeartbeats 800000 in
theorem card_rank3_hyperplane_le {p1 p2 p3 p4 A B : E}
    (_hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp4 : 0 < p4)
    (hA : 0 < A) (hB : 0 < B)
    (a1 a2 a3 a4 : ℤ) (ha1 : a1 ≠ 0)
    (hprim : Int.gcd (Int.gcd (Int.gcd a1 a2 : ℤ) a3 : ℤ) a4 = 1)
    (S : Finset V4Z)
    (hplane : ∀ v ∈ S, a1 * v.1 + a2 * v.2.1 + a3 * v.2.2.1 + a4 * v.2.2.2 = 0)
    (hS : ∀ v ∈ S, |p4 * (v.2.2.2 : E)| ≤ A ∧
      |p3 * (v.2.2.1 : E) - p4 * (v.2.2.2 : E)| ≤ B ∧
      |p2 * (v.2.1 : E) - p4 * (v.2.2.2 : E)| ≤ B ∧
      |p1 * (v.1 : E) - p4 * (v.2.2.2 : E)| ≤ B)
    (hrank : ∃ w1 ∈ S, ∃ w2 ∈ S, ∃ w3 ∈ S, cross4 w1 w2 w3 ≠ (0, 0, 0, 0)) :
    (S.card : E) ≤ 3000 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|) := by
  let N : V4E → E := fun u =>
    max (|p4 * u.2.2.2| / A)
      (max (|p3 * u.2.2.1 - p4 * u.2.2.2| / B)
        (max (|p2 * u.2.1 - p4 * u.2.2.2| / B)
          (|p1 * u.1 - p4 * u.2.2.2| / B)))
  obtain ⟨hadd, hsmul⟩ := sheared_norm4_props (p1 := p1) (p2 := p2) (p3 := p3) (p4 := p4) hA hB
  have hNS : ∀ v ∈ S, N (v.1, v.2.1, v.2.2.1, v.2.2.2) ≤ 1 := by
    intro v hv; dsimp [N]
    exact max_le ((div_le_one hA).mpr (hS v hv).1)
      (max_le ((div_le_one hB).mpr (hS v hv).2.1)
        (max_le ((div_le_one hB).mpr (hS v hv).2.2.1) ((div_le_one hB).mpr (hS v hv).2.2.2)))
  obtain ⟨w1, hw1, w2, hw2, w3, hw3, hli⟩ := hrank
  obtain ⟨e1, e2, e3, g4, hdet_g, ⟨g, hg_pos, hw1_1, hw1_2, hw1_3, hw1_4⟩,
    ⟨ca, cb, hcb_pos, hw2_1, hw2_2, hw2_3, hw2_4⟩,
    ⟨cd1, cd2, cc, hcc_pos, hw3_1, hw3_2, hw3_3, hw3_4⟩, hNe1, hNe2, hNe3⟩ :=
    exists_unimodular_basis_4d_rank3 N hadd hsmul w1 w2 w3 hli
      (hNS w1 hw1) (hNS w2 hw2) (hNS w3 hw3)
  have he1_plane : a1 * e1.1 + a2 * e1.2.1 + a3 * e1.2.2.1 + a4 * e1.2.2.2 = 0 := by
    have hp := hplane w1 hw1; rw [hw1_1, hw1_2, hw1_3, hw1_4] at hp
    have : g * (a1 * e1.1 + a2 * e1.2.1 + a3 * e1.2.2.1 + a4 * e1.2.2.2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hg_pos)
  have he2_plane : a1 * e2.1 + a2 * e2.2.1 + a3 * e2.2.2.1 + a4 * e2.2.2.2 = 0 := by
    have hp := hplane w2 hw2; rw [hw2_1, hw2_2, hw2_3, hw2_4] at hp
    have : cb * (a1 * e2.1 + a2 * e2.2.1 + a3 * e2.2.2.1 + a4 * e2.2.2.2) = 0 := by
      linear_combination hp - ca * he1_plane
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hcb_pos)
  have he3_plane : a1 * e3.1 + a2 * e3.2.1 + a3 * e3.2.2.1 + a4 * e3.2.2.2 = 0 := by
    have hp := hplane w3 hw3; rw [hw3_1, hw3_2, hw3_3, hw3_4] at hp
    have : cc * (a1 * e3.1 + a2 * e3.2.1 + a3 * e3.2.2.1 + a4 * e3.2.2.2) = 0 := by
      linear_combination hp - cd1 * he1_plane - cd2 * he2_plane
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hcc_pos)
  let a1abs : ℤ := |a1|
  have ha1abs_pos : 0 < a1abs := abs_pos.mpr ha1
  let g12 : ℤ := (Int.gcd a1 a2 : ℤ)
  have hg12_pos : 0 < g12 := by dsimp [g12]; exact_mod_cast Int.gcd_pos_of_ne_zero_left a2 ha1
  let g123 : ℤ := (Int.gcd g12 a3 : ℤ)
  have hg123_pos : 0 < g123 := by dsimp [g123]; exact_mod_cast Int.gcd_pos_of_ne_zero_left a3 (ne_of_gt hg12_pos)
  have hg12_dvd_a1abs : g12 ∣ a1abs := by
    dsimp [a1abs, g12]; rcases le_or_gt 0 a1 with h | h
    · rw [abs_of_nonneg h]; exact Int.gcd_dvd_left a1 a2
    · rw [abs_of_neg h]; exact (Int.gcd_dvd_left a1 a2).neg_right
  have hg123_dvd_g12 : g123 ∣ g12 := Int.gcd_dvd_left g12 a3
  let m2 : ℤ := a1abs / g12
  let m3 : ℤ := g12 / g123
  have hm2_mul : g12 * m2 = a1abs := Int.mul_ediv_cancel' hg12_dvd_a1abs
  have hm3_mul : g123 * m3 = g12 := Int.mul_ediv_cancel' hg123_dvd_g12
  have hm2_pos : 0 < m2 := by nlinarith
  have hm3_pos : 0 < m3 := by nlinarith
  let a2' : ℤ := a2 / g12
  let a3' : ℤ := a3 / g123
  have ha2'_mul : g12 * a2' = a2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right a1 a2)
  have ha3'_mul : g123 * a3' = a3 := Int.mul_ediv_cancel' (Int.gcd_dvd_right g12 a3)
  have hcop_a2m2 : IsCoprime a2' m2 := by
    have hbez := Int.gcd_eq_gcd_ab a1 a2
    let sgn1 : ℤ := if 0 ≤ a1 then 1 else -1
    have hsgn1_mul : sgn1 * a1abs = a1 := by
      dsimp [sgn1, a1abs]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    refine ⟨Int.gcdB a1 a2, sgn1 * Int.gcdA a1 a2, ?_⟩
    have hmul : g12 * (Int.gcdB a1 a2 * a2' + sgn1 * Int.gcdA a1 a2 * m2) = g12 * 1 := by
      calc
        g12 * (Int.gcdB a1 a2 * a2' + sgn1 * Int.gcdA a1 a2 * m2)
            = (g12 * a2') * Int.gcdB a1 a2 + (sgn1 * (g12 * m2)) * Int.gcdA a1 a2 := by ring
        _ = a2 * Int.gcdB a1 a2 + a1 * Int.gcdA a1 a2 := by rw [ha2'_mul, hm2_mul, hsgn1_mul]
        _ = g12 := by linarith [hbez]
        _ = g12 * 1 := (mul_one g12).symm
    exact mul_left_cancel₀ (ne_of_gt hg12_pos) hmul
  have hcop_a3m3 : IsCoprime a3' m3 := by
    have hbez := Int.gcd_eq_gcd_ab g12 a3
    refine ⟨Int.gcdB g12 a3, Int.gcdA g12 a3, ?_⟩
    have hmul : g123 * (Int.gcdB g12 a3 * a3' + Int.gcdA g12 a3 * m3) = g123 * 1 := by
      calc
        g123 * (Int.gcdB g12 a3 * a3' + Int.gcdA g12 a3 * m3)
            = (g123 * a3') * Int.gcdB g12 a3 + (g123 * m3) * Int.gcdA g12 a3 := by ring
        _ = a3 * Int.gcdB g12 a3 + g12 * Int.gcdA g12 a3 := by rw [ha3'_mul, hm3_mul]
        _ = g123 := by linarith [hbez]
        _ = g123 * 1 := (mul_one g123).symm
    exact mul_left_cancel₀ (ne_of_gt hg123_pos) hmul
  have hcop_g123_a4 : IsCoprime g123 a4 := by
    have hbez := Int.gcd_eq_gcd_ab g123 a4
    have hgg : Int.gcd g123 a4 = 1 := hprim
    rw [hgg] at hbez
    refine ⟨Int.gcdA g123 a4, Int.gcdB g123 a4, ?_⟩
    calc
      Int.gcdA g123 a4 * g123 + Int.gcdB g123 a4 * a4
          = g123 * Int.gcdA g123 a4 + a4 * Int.gcdB g123 a4 := by ring
      _ = 1 := by simpa using hbez.symm
  have hg123R : (0 : E) < (g123 : E) := by exact_mod_cast hg123_pos
  have hm3R : (0 : E) < (m3 : E) := by exact_mod_cast hm3_pos
  have hm2R : (0 : E) < (m2 : E) := by exact_mod_cast hm2_pos
  let Mtop : E := max (2 * p4 * (g123 : E) / A)
    (max (2 * p3 * (m3 : E) / B) (2 * p2 * (m2 : E) / B))
  let M : ℕ := ⌈Mtop⌉₊ + 10
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hMR : (0 : E) < (M : E) := by exact_mod_cast hM_pos
  have hMtop_le : Mtop ≤ (M : E) := by
    have := Nat.le_ceil Mtop; dsimp [M]; push_cast; linarith
  have hM4 : 2 * p4 * (g123 : E) / A ≤ (M : E) := le_trans (le_max_left _ _) hMtop_le
  have hM3 : 2 * p3 * (m3 : E) / B ≤ (M : E) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMtop_le
  have hM2 : 2 * p2 * (m2 : E) / B ≤ (M : E) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMtop_le
  let dom := S ×ˢ (Finset.range M ×ˢ (Finset.range M ×ˢ Finset.range M))
  let φ : V4Z × (ℕ × ℕ × ℕ) → V4Z := fun t =>
    ((M : ℤ) * t.1.1 + (t.2.1 : ℤ) * e1.1 + (t.2.2.1 : ℤ) * e2.1 + (t.2.2.2 : ℤ) * e3.1,
     (M : ℤ) * t.1.2.1 + (t.2.1 : ℤ) * e1.2.1 + (t.2.2.1 : ℤ) * e2.2.1 + (t.2.2.2 : ℤ) * e3.2.1,
     (M : ℤ) * t.1.2.2.1 + (t.2.1 : ℤ) * e1.2.2.1 + (t.2.2.1 : ℤ) * e2.2.2.1 + (t.2.2.2 : ℤ) * e3.2.2.1,
     (M : ℤ) * t.1.2.2.2 + (t.2.1 : ℤ) * e1.2.2.2 + (t.2.2.1 : ℤ) * e2.2.2.2 + (t.2.2.2 : ℤ) * e3.2.2.2)
  have hφ_inj : Set.InjOn φ (dom : Set _) := by
    rintro ⟨v, i1, i2, i3⟩ h1 ⟨v', j1, j2, j3⟩ h2 heq
    simp only [dom, Finset.mem_coe, mem_product, Finset.mem_range] at h1 h2
    have he1 := congrArg Prod.fst heq
    have he2 := congrArg (fun x => x.2.1) heq
    have he3 := congrArg (fun x => x.2.2.1) heq
    have he4 := congrArg (fun x => x.2.2.2) heq
    dsimp [φ] at he1 he2 he3 he4
    let dv : V4Z := (v'.1 - v.1, v'.2.1 - v.2.1, v'.2.2.1 - v.2.2.1, v'.2.2.2 - v.2.2.2)
    have hdv_eq : ((M : ℤ) * dv.1, (M : ℤ) * dv.2.1, (M : ℤ) * dv.2.2.1, (M : ℤ) * dv.2.2.2) =
        (((i1 : ℤ) - (j1 : ℤ)) * e1.1 + ((i2 : ℤ) - (j2 : ℤ)) * e2.1 +
          ((i3 : ℤ) - (j3 : ℤ)) * e3.1 + 0 * g4.1,
         ((i1 : ℤ) - (j1 : ℤ)) * e1.2.1 + ((i2 : ℤ) - (j2 : ℤ)) * e2.2.1 +
          ((i3 : ℤ) - (j3 : ℤ)) * e3.2.1 + 0 * g4.2.1,
         ((i1 : ℤ) - (j1 : ℤ)) * e1.2.2.1 + ((i2 : ℤ) - (j2 : ℤ)) * e2.2.2.1 +
          ((i3 : ℤ) - (j3 : ℤ)) * e3.2.2.1 + 0 * g4.2.2.1,
         ((i1 : ℤ) - (j1 : ℤ)) * e1.2.2.2 + ((i2 : ℤ) - (j2 : ℤ)) * e2.2.2.2 +
          ((i3 : ℤ) - (j3 : ℤ)) * e3.2.2.2 + 0 * g4.2.2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp [dv] <;> linarith
    have hlin1 : det4 e1 e2 e3 g4 * ((i1 : ℤ) - (j1 : ℤ)) = (M : ℤ) * det4 dv e2 e3 g4 := by
      rw [← det4_smul_1, hdv_eq, det4_lincomb_1]
    have hlin2 : det4 e1 e2 e3 g4 * ((i2 : ℤ) - (j2 : ℤ)) = (M : ℤ) * det4 e1 dv e3 g4 := by
      rw [← det4_smul_2, hdv_eq, det4_lincomb_2]
    have hlin3 : det4 e1 e2 e3 g4 * ((i3 : ℤ) - (j3 : ℤ)) = (M : ℤ) * det4 e1 e2 dv g4 := by
      rw [← det4_smul_3, hdv_eq, det4_lincomb_3]
    have hd1 : (M : ℤ) ∣ ((i1 : ℤ) - (j1 : ℤ)) := by
      rcases hdet_g with hd | hd
      · rw [hd, one_mul] at hlin1; exact ⟨_, hlin1⟩
      · rw [hd, neg_one_mul] at hlin1; exact ⟨-det4 dv e2 e3 g4, by linarith⟩
    have hd2 : (M : ℤ) ∣ ((i2 : ℤ) - (j2 : ℤ)) := by
      rcases hdet_g with hd | hd
      · rw [hd, one_mul] at hlin2; exact ⟨_, hlin2⟩
      · rw [hd, neg_one_mul] at hlin2; exact ⟨-det4 e1 dv e3 g4, by linarith⟩
    have hd3 : (M : ℤ) ∣ ((i3 : ℤ) - (j3 : ℤ)) := by
      rcases hdet_g with hd | hd
      · rw [hd, one_mul] at hlin3; exact ⟨_, hlin3⟩
      · rw [hd, neg_one_mul] at hlin3; exact ⟨-det4 e1 e2 dv g4, by linarith⟩
    have hi1 : i1 = j1 := eq_of_nat_lt_of_dvd_sub h1.2.1 h2.2.1 hd1
    have hi2 : i2 = j2 := eq_of_nat_lt_of_dvd_sub h1.2.2.1 h2.2.2.1 hd2
    have hi3 : i3 = j3 := eq_of_nat_lt_of_dvd_sub h1.2.2.2 h2.2.2.2 hd3
    subst hi1; subst hi2; subst hi3
    have hv1 : v.1 = v'.1 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith : (M : ℤ) * v.1 = (M : ℤ) * v'.1)
    have hv2 : v.2.1 = v'.2.1 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith : (M : ℤ) * v.2.1 = (M : ℤ) * v'.2.1)
    have hv3 : v.2.2.1 = v'.2.2.1 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith : (M : ℤ) * v.2.2.1 = (M : ℤ) * v'.2.2.1)
    have hv4 : v.2.2.2 = v'.2.2.2 := mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith : (M : ℤ) * v.2.2.2 = (M : ℤ) * v'.2.2.2)
    exact Prod.ext (Prod.ext hv1 (Prod.ext hv2 (Prod.ext hv3 hv4))) rfl
  have hφ_plane : ∀ t ∈ dom,
      a1 * (φ t).1 + a2 * (φ t).2.1 + a3 * (φ t).2.2.1 + a4 * (φ t).2.2.2 = 0 := by
    rintro ⟨v, i1, i2, i3⟩ ht
    simp only [dom, mem_product] at ht
    have hv := hplane v ht.1
    dsimp [φ]
    linear_combination (M : ℤ) * hv + (i1 : ℤ) * he1_plane + (i2 : ℤ) * he2_plane + (i3 : ℤ) * he3_plane
  have hN_nn : ∀ u : V4E, 0 ≤ N u := fun u =>
    le_trans (div_nonneg (abs_nonneg _) hA.le) (le_max_left _ _)
  have hφ_bd : ∀ t ∈ dom,
      |p4 * ((φ t).2.2.2 : E)| ≤ 6 * (M : E) * A ∧
      |p3 * ((φ t).2.2.1 : E) - p4 * ((φ t).2.2.2 : E)| ≤ 6 * (M : E) * B ∧
      |p2 * ((φ t).2.1 : E) - p4 * ((φ t).2.2.2 : E)| ≤ 6 * (M : E) * B := by
    rintro ⟨v, i1, i2, i3⟩ ht
    simp only [dom, mem_product, Finset.mem_range] at ht
    have hi1M : (i1 : E) ≤ (M : E) := by exact_mod_cast ht.2.1.le
    have hi2M : (i2 : E) ≤ (M : E) := by exact_mod_cast ht.2.2.1.le
    have hi3M : (i3 : E) ≤ (M : E) := by exact_mod_cast ht.2.2.2.le
    have hNφ : N ((φ (v, i1, i2, i3)).1, (φ (v, i1, i2, i3)).2.1,
        (φ (v, i1, i2, i3)).2.2.1, (φ (v, i1, i2, i3)).2.2.2) ≤ 6 * (M : E) := by
      have heq : (((φ (v, i1, i2, i3)).1 : E), ((φ (v, i1, i2, i3)).2.1 : E),
          ((φ (v, i1, i2, i3)).2.2.1 : E), ((φ (v, i1, i2, i3)).2.2.2 : E)) =
          ((((M : E) * (v.1 : E) + (i1 : E) * (e1.1 : E)) + (i2 : E) * (e2.1 : E)) + (i3 : E) * (e3.1 : E),
           (((M : E) * (v.2.1 : E) + (i1 : E) * (e1.2.1 : E)) + (i2 : E) * (e2.2.1 : E)) + (i3 : E) * (e3.2.1 : E),
           (((M : E) * (v.2.2.1 : E) + (i1 : E) * (e1.2.2.1 : E)) + (i2 : E) * (e2.2.2.1 : E)) + (i3 : E) * (e3.2.2.1 : E),
           (((M : E) * (v.2.2.2 : E) + (i1 : E) * (e1.2.2.2 : E)) + (i2 : E) * (e2.2.2.2 : E)) + (i3 : E) * (e3.2.2.2 : E)) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp [φ] <;> push_cast <;> ring
      rw [heq]
      have h1 := hadd
        (((M : E) * (v.1 : E) + (i1 : E) * (e1.1 : E)) + (i2 : E) * (e2.1 : E),
         ((M : E) * (v.2.1 : E) + (i1 : E) * (e1.2.1 : E)) + (i2 : E) * (e2.2.1 : E),
         ((M : E) * (v.2.2.1 : E) + (i1 : E) * (e1.2.2.1 : E)) + (i2 : E) * (e2.2.2.1 : E),
         ((M : E) * (v.2.2.2 : E) + (i1 : E) * (e1.2.2.2 : E)) + (i2 : E) * (e2.2.2.2 : E))
        ((i3 : E) * (e3.1 : E), (i3 : E) * (e3.2.1 : E), (i3 : E) * (e3.2.2.1 : E), (i3 : E) * (e3.2.2.2 : E))
      have h2 := hadd
        ((M : E) * (v.1 : E) + (i1 : E) * (e1.1 : E), (M : E) * (v.2.1 : E) + (i1 : E) * (e1.2.1 : E),
         (M : E) * (v.2.2.1 : E) + (i1 : E) * (e1.2.2.1 : E), (M : E) * (v.2.2.2 : E) + (i1 : E) * (e1.2.2.2 : E))
        ((i2 : E) * (e2.1 : E), (i2 : E) * (e2.2.1 : E), (i2 : E) * (e2.2.2.1 : E), (i2 : E) * (e2.2.2.2 : E))
      have h3 := hadd
        ((M : E) * (v.1 : E), (M : E) * (v.2.1 : E), (M : E) * (v.2.2.1 : E), (M : E) * (v.2.2.2 : E))
        ((i1 : E) * (e1.1 : E), (i1 : E) * (e1.2.1 : E), (i1 : E) * (e1.2.2.1 : E), (i1 : E) * (e1.2.2.2 : E))
      have hsM := hsmul (M : E) (v.1, v.2.1, v.2.2.1, v.2.2.2)
      have hs1 := hsmul (i1 : E) (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2)
      have hs2 := hsmul (i2 : E) (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2)
      have hs3 := hsmul (i3 : E) (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2)
      rw [abs_of_nonneg hMR.le] at hsM
      rw [abs_of_nonneg (Nat.cast_nonneg i1)] at hs1
      rw [abs_of_nonneg (Nat.cast_nonneg i2)] at hs2
      rw [abs_of_nonneg (Nat.cast_nonneg i3)] at hs3
      have hvN := hNS v ht.1
      nlinarith [hN_nn (e1.1, e1.2.1, e1.2.2.1, e1.2.2.2),
        hN_nn (e2.1, e2.2.1, e2.2.2.1, e2.2.2.2),
        hN_nn (e3.1, e3.2.1, e3.2.2.1, e3.2.2.2)]
    refine ⟨(div_le_iff₀ hA).mp ((le_max_left _ _).trans hNφ),
      (div_le_iff₀ hB).mp ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hNφ),
      (div_le_iff₀ hB).mp ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hNφ)⟩
  let ψ : V4Z → ℤ × ℤ × ℤ := fun z => (z.2.2.2, z.2.2.1, z.2.1)
  have hψ_inj : Set.InjOn ψ ((dom.image φ) : Set V4Z) := by
    intro u hu v hv heq
    rcases Finset.mem_image.mp hu with ⟨tu, htu, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨tv, htv, rfl⟩
    have h4 : (φ tu).2.2.2 = (φ tv).2.2.2 := congrArg Prod.fst heq
    have h3 : (φ tu).2.2.1 = (φ tv).2.2.1 := congrArg (fun x => x.2.1) heq
    have h2 : (φ tu).2.1 = (φ tv).2.1 := congrArg (fun x => x.2.2) heq
    have hpu := hφ_plane tu htu
    have hpv := hφ_plane tv htv
    have h1 : (φ tu).1 = (φ tv).1 := by
      have : a1 * ((φ tu).1 - (φ tv).1) = 0 := by rw [h2, h3, h4] at hpu; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha1)
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  let I4 := (Finset.Icc ⌊-(6 * (M : E) * A / p4)⌋ ⌈6 * (M : E) * A / p4⌉).filter (fun z4 => g123 ∣ 1 * z4 - 0)
  let F3 : ℤ → Finset ℤ := fun z4 =>
    (Finset.Icc ⌊(p4 * (z4 : E) - 6 * (M : E) * B) / p3⌋ ⌈(p4 * (z4 : E) + 6 * (M : E) * B) / p3⌉).filter
      (fun z3 => m3 ∣ a3' * z3 - (-(a4 * (z4 / g123))))
  let F2 : ℤ → ℤ → Finset ℤ := fun z4 z3 =>
    (Finset.Icc ⌊(p4 * (z4 : E) - 6 * (M : E) * B) / p2⌋ ⌈(p4 * (z4 : E) + 6 * (M : E) * B) / p2⌉).filter
      (fun z2 => m2 ∣ a2' * z2 - (-((a3 * z3 + a4 * z4) / g12)))
  let box := I4.sigma (fun z4 => (F3 z4).sigma (fun z3 => F2 z4 z3))
  have himg_sub : ((dom.image φ).image ψ) ⊆ box.image (fun t => (t.1, t.2.1, t.2.2)) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    have hbd := hφ_bd t ht
    have hpl := hφ_plane t ht
    let z1 := (φ t).1; let z2 := (φ t).2.1; let z3 := (φ t).2.2.1; let z4 := (φ t).2.2.2
    have hd_a1 : a1abs ∣ a2 * z2 + a3 * z3 + a4 * z4 := by
      have : a1 ∣ a2 * z2 + a3 * z3 + a4 * z4 := ⟨-z1, by dsimp [z1, z2, z3, z4]; linarith⟩
      dsimp [a1abs]; rcases le_or_gt 0 a1 with h | h
      · rw [abs_of_nonneg h]; exact this
      · rw [abs_of_neg h]; exact this.neg_left
    have hd_g12 : g12 ∣ a3 * z3 + a4 * z4 := by
      have h1 : g12 ∣ a2 * z2 + a3 * z3 + a4 * z4 := dvd_trans hg12_dvd_a1abs hd_a1
      have h2 : g12 ∣ a2 * z2 := dvd_mul_of_dvd_left (Int.gcd_dvd_right a1 a2) z2
      have h3 : a3 * z3 + a4 * z4 = (a2 * z2 + a3 * z3 + a4 * z4) - a2 * z2 := by ring
      rw [h3]; exact dvd_sub h1 h2
    have hd_g123_z4 : g123 ∣ z4 := by
      have h1 : g123 ∣ a3 * z3 + a4 * z4 := dvd_trans hg123_dvd_g12 hd_g12
      have h2 : g123 ∣ a3 * z3 := dvd_mul_of_dvd_left (Int.gcd_dvd_right g12 a3) z3
      have h3 : g123 ∣ a4 * z4 := by
        have : a4 * z4 = (a3 * z3 + a4 * z4) - a3 * z3 := by ring
        rw [this]; exact dvd_sub h1 h2
      exact hcop_g123_a4.dvd_of_dvd_mul_left h3
    have hd_m3 : m3 ∣ a3' * z3 - (-(a4 * (z4 / g123))) := by
      have hdiv_z4 : g123 * (z4 / g123) = z4 := Int.mul_ediv_cancel' hd_g123_z4
      obtain ⟨k, hk⟩ := hd_g12
      refine ⟨k, ?_⟩
      have hmul : g123 * (a3' * z3 - (-(a4 * (z4 / g123)))) = g123 * (m3 * k) := by
        calc
          g123 * (a3' * z3 - (-(a4 * (z4 / g123))))
              = (g123 * a3') * z3 + a4 * (g123 * (z4 / g123)) := by ring
          _ = a3 * z3 + a4 * z4 := by rw [ha3'_mul, hdiv_z4]
          _ = g12 * k := hk
          _ = g123 * (m3 * k) := by rw [← hm3_mul]; ring
      exact mul_left_cancel₀ (ne_of_gt hg123_pos) hmul
    have hd_m2 : m2 ∣ a2' * z2 - (-((a3 * z3 + a4 * z4) / g12)) := by
      have hdiv_34 : g12 * ((a3 * z3 + a4 * z4) / g12) = a3 * z3 + a4 * z4 := Int.mul_ediv_cancel' hd_g12
      obtain ⟨k, hk⟩ := hd_a1
      refine ⟨k, ?_⟩
      have hmul : g12 * (a2' * z2 - (-((a3 * z3 + a4 * z4) / g12))) = g12 * (m2 * k) := by
        calc
          g12 * (a2' * z2 - (-((a3 * z3 + a4 * z4) / g12)))
              = (g12 * a2') * z2 + g12 * ((a3 * z3 + a4 * z4) / g12) := by ring
          _ = a2 * z2 + a3 * z3 + a4 * z4 := by rw [ha2'_mul, hdiv_34]; ring
          _ = a1abs * k := hk
          _ = g12 * (m2 * k) := by rw [← hm2_mul]; ring
      exact mul_left_cancel₀ (ne_of_gt hg12_pos) hmul
    refine Finset.mem_image.mpr ⟨⟨z4, ⟨z3, z2⟩⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, by simpa using hd_g123_z4⟩, ?_⟩
    · have hle : -(6 * (M : E) * A / p4) ≤ (z4 : E) := by
        have := (abs_le.mp hbd.1).1; rw [← neg_div, div_le_iff₀ hp4]; dsimp [z4]; linarith
      exact_mod_cast (Int.floor_le _).trans hle
    · have hle : (z4 : E) ≤ 6 * (M : E) * A / p4 := by
        have := (abs_le.mp hbd.1).2; rw [le_div_iff₀ hp4]; dsimp [z4]; linarith
      exact_mod_cast hle.trans (Int.le_ceil _)
    · rw [Finset.mem_sigma]
      refine ⟨mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hd_m3⟩,
        mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hd_m2⟩⟩
      · have hle : (p4 * (z4 : E) - 6 * (M : E) * B) / p3 ≤ (z3 : E) := by
          have := (abs_le.mp hbd.2.1).1; rw [div_le_iff₀ hp3]; dsimp [z3, z4]; linarith
        exact_mod_cast (Int.floor_le _).trans hle
      · have hle : (z3 : E) ≤ (p4 * (z4 : E) + 6 * (M : E) * B) / p3 := by
          have := (abs_le.mp hbd.2.1).2; rw [le_div_iff₀ hp3]; dsimp [z3, z4]; linarith
        exact_mod_cast hle.trans (Int.le_ceil _)
      · have hle : (p4 * (z4 : E) - 6 * (M : E) * B) / p2 ≤ (z2 : E) := by
          have := (abs_le.mp hbd.2.2).1; rw [div_le_iff₀ hp2]; dsimp [z2, z4]; linarith
        exact_mod_cast (Int.floor_le _).trans hle
      · have hle : (z2 : E) ≤ (p4 * (z4 : E) + 6 * (M : E) * B) / p2 := by
          have := (abs_le.mp hbd.2.2).2; rw [le_div_iff₀ hp2]; dsimp [z2, z4]; linarith
        exact_mod_cast hle.trans (Int.le_ceil _)
  have hcard_I4 : (I4.card : E) ≤ 14 * (M : E) * A / (p4 * (g123 : E)) := by
    have hlo : -(6 * (M : E) * A / p4) ≤ 6 * (M : E) * A / p4 := by
      have : 0 ≤ 6 * (M : E) * A / p4 := by positivity
      linarith
    have h := card_int_congr_interval 1 0 g123 hg123_pos isCoprime_one_left _ _ hlo
    have hdiff : (6 * (M : E) * A / p4 - -(6 * (M : E) * A / p4)) / (g123 : E) =
        12 * (M : E) * A / (p4 * (g123 : E)) := by field_simp [hp4.ne', hg123R.ne']; ring
    have h3 : (3 : E) ≤ 2 * (M : E) * A / (p4 * (g123 : E)) := by
      rw [le_div_iff₀ (mul_pos hp4 hg123R)]
      have h1 := (div_le_iff₀ hA).mp hM4
      have h2 : (0 : E) ≤ (M : E) * A := by positivity
      linarith [show 2 * p4 * (g123 : E) = 2 * (p4 * (g123 : E)) by ring, show 2 * (M : E) * A = 2 * ((M : E) * A) by ring]
    have hsum : 12 * (M : E) * A / (p4 * (g123 : E)) + 2 * (M : E) * A / (p4 * (g123 : E)) =
        14 * (M : E) * A / (p4 * (g123 : E)) := by ring
    change (((Finset.Icc ⌊-(6 * (M : E) * A / p4)⌋ ⌈6 * (M : E) * A / p4⌉).filter
      (fun z4 => g123 ∣ 1 * z4 - 0)).card : E) ≤ _
    linarith
  have hcard_F3 : ∀ z4 : ℤ, ((F3 z4).card : E) ≤ 14 * (M : E) * B / (p3 * (m3 : E)) := by
    intro z4
    have hlo : (p4 * (z4 : E) - 6 * (M : E) * B) / p3 ≤ (p4 * (z4 : E) + 6 * (M : E) * B) / p3 :=
      div_le_div_of_nonneg_right (by linarith [mul_nonneg hMR.le hB.le]) hp3.le
    have h := card_int_congr_interval a3' (-(a4 * (z4 / g123))) m3 hm3_pos hcop_a3m3 _ _ hlo
    have hdiff : ((p4 * (z4 : E) + 6 * (M : E) * B) / p3 -
        (p4 * (z4 : E) - 6 * (M : E) * B) / p3) / (m3 : E) =
        12 * (M : E) * B / (p3 * (m3 : E)) := by field_simp [hp3.ne', hm3R.ne']; ring
    have h3 : (3 : E) ≤ 2 * (M : E) * B / (p3 * (m3 : E)) := by
      rw [le_div_iff₀ (mul_pos hp3 hm3R)]
      have h1 := (div_le_iff₀ hB).mp hM3
      have h2 : (0 : E) ≤ (M : E) * B := by positivity
      linarith [show 2 * p3 * (m3 : E) = 2 * (p3 * (m3 : E)) by ring, show 2 * (M : E) * B = 2 * ((M : E) * B) by ring]
    have hsum : 12 * (M : E) * B / (p3 * (m3 : E)) + 2 * (M : E) * B / (p3 * (m3 : E)) =
        14 * (M : E) * B / (p3 * (m3 : E)) := by ring
    change (((Finset.Icc ⌊(p4 * (z4 : E) - 6 * (M : E) * B) / p3⌋
      ⌈(p4 * (z4 : E) + 6 * (M : E) * B) / p3⌉).filter
      (fun z3 => m3 ∣ a3' * z3 - (-(a4 * (z4 / g123))))).card : E) ≤ _
    linarith
  have hcard_F2 : ∀ z4 z3 : ℤ, ((F2 z4 z3).card : E) ≤ 14 * (M : E) * B / (p2 * (m2 : E)) := by
    intro z4 z3
    have hlo : (p4 * (z4 : E) - 6 * (M : E) * B) / p2 ≤ (p4 * (z4 : E) + 6 * (M : E) * B) / p2 :=
      div_le_div_of_nonneg_right (by linarith [mul_nonneg hMR.le hB.le]) hp2.le
    have h := card_int_congr_interval a2' (-((a3 * z3 + a4 * z4) / g12)) m2 hm2_pos hcop_a2m2 _ _ hlo
    have hdiff : ((p4 * (z4 : E) + 6 * (M : E) * B) / p2 -
        (p4 * (z4 : E) - 6 * (M : E) * B) / p2) / (m2 : E) =
        12 * (M : E) * B / (p2 * (m2 : E)) := by field_simp [hp2.ne', hm2R.ne']; ring
    have h3 : (3 : E) ≤ 2 * (M : E) * B / (p2 * (m2 : E)) := by
      rw [le_div_iff₀ (mul_pos hp2 hm2R)]
      have h1 := (div_le_iff₀ hB).mp hM2
      have h2 : (0 : E) ≤ (M : E) * B := by positivity
      linarith [show 2 * p2 * (m2 : E) = 2 * (p2 * (m2 : E)) by ring, show 2 * (M : E) * B = 2 * ((M : E) * B) by ring]
    have hsum : 12 * (M : E) * B / (p2 * (m2 : E)) + 2 * (M : E) * B / (p2 * (m2 : E)) =
        14 * (M : E) * B / (p2 * (m2 : E)) := by ring
    change (((Finset.Icc ⌊(p4 * (z4 : E) - 6 * (M : E) * B) / p2⌋
      ⌈(p4 * (z4 : E) + 6 * (M : E) * B) / p2⌉).filter
      (fun z2 => m2 ∣ a2' * z2 - (-((a3 * z3 + a4 * z4) / g12)))).card : E) ≤ _
    linarith
  have hprod_a1 : (g123 : E) * (m3 : E) * (m2 : E) = |(a1 : E)| := by
    have h1 : g123 * m3 * m2 = a1abs := by rw [hm3_mul, hm2_mul]
    have h2 : ((g123 * m3 * m2 : ℤ) : E) = (a1abs : E) := by exact_mod_cast h1
    push_cast at h2
    have h3 : (a1abs : E) = |(a1 : E)| := by dsimp [a1abs]; exact Int.cast_abs
    linarith
  have hcard_box : (box.card : E) ≤ 3000 * (M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    have hinner : ∀ z4 ∈ I4, (((F3 z4).sigma (fun z3 => F2 z4 z3)).card : E) ≤
        (14 * (M : E) * B / (p3 * (m3 : E))) * (14 * (M : E) * B / (p2 * (m2 : E))) := by
      intro z4 _
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ z3 ∈ F3 z4, ((F2 z4 z3).card : E)
            ≤ ∑ _z3 ∈ F3 z4, (14 * (M : E) * B / (p2 * (m2 : E))) :=
          sum_le_sum (fun z3 _ => hcard_F2 z4 z3)
        _ = ((F3 z4).card : E) * (14 * (M : E) * B / (p2 * (m2 : E))) := by simp
        _ ≤ (14 * (M : E) * B / (p3 * (m3 : E))) * (14 * (M : E) * B / (p2 * (m2 : E))) :=
          mul_le_mul_of_nonneg_right (hcard_F3 z4) (by positivity)
    calc
      ∑ z4 ∈ I4, (((F3 z4).sigma (fun z3 => F2 z4 z3)).card : E)
          ≤ ∑ _z4 ∈ I4, ((14 * (M : E) * B / (p3 * (m3 : E))) * (14 * (M : E) * B / (p2 * (m2 : E)))) :=
        sum_le_sum hinner
      _ = (I4.card : E) * ((14 * (M : E) * B / (p3 * (m3 : E))) * (14 * (M : E) * B / (p2 * (m2 : E)))) := by
        simp
      _ ≤ (14 * (M : E) * A / (p4 * (g123 : E))) *
          ((14 * (M : E) * B / (p3 * (m3 : E))) * (14 * (M : E) * B / (p2 * (m2 : E)))) :=
        mul_le_mul_of_nonneg_right hcard_I4 (by positivity)
      _ = 2744 * (M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * ((g123 : E) * (m3 : E) * (m2 : E))) := by
        ring
      _ = 2744 * (M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|) := by rw [hprod_a1]
      _ ≤ 3000 * (M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|) := by
        have hnn : 0 ≤ (M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|) := by positivity
        calc 2744 * (M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|)
            = 2744 * ((M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|)) := by ring
          _ ≤ 3000 * ((M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|)) :=
              mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = 3000 * (M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|) := by ring
  have hcard_dom : (dom.card : E) = (S.card : E) * (M : E) ^ 3 := by
    simp only [dom, Finset.card_product, card_range]; push_cast; ring
  have hle : (S.card : E) * (M : E) ^ 3 ≤
      (3000 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|)) * (M : E) ^ 3 := by
    calc
      (S.card : E) * (M : E) ^ 3 = (dom.card : E) := hcard_dom.symm
      _ = ((dom.image φ).card : E) := by exact_mod_cast (Finset.card_image_iff.mpr hφ_inj).symm
      _ = (((dom.image φ).image ψ).card : E) := by exact_mod_cast (Finset.card_image_iff.mpr hψ_inj).symm
      _ ≤ ((box.image (fun t => (t.1, t.2.1, t.2.2))).card : E) := by
        exact_mod_cast Finset.card_le_card himg_sub
      _ ≤ (box.card : E) := by exact_mod_cast card_image_le
      _ ≤ 3000 * (M : E) ^ 3 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|) := hcard_box
      _ = (3000 * A * B ^ 2 / (p2 * p3 * p4 * |(a1 : E)|)) * (M : E) ^ 3 := by ring
  exact le_of_mul_le_mul_right hle (pow_pos hMR 3)

-- =========================================================================
-- Dyadic min helper for 1/(2^k)^4 and 4-prime congruence root bound
-- =========================================================================

lemma sum_dyadic_min_4_le (T : ℕ) {U V : E} (hU : 0 < U) (hV : 0 ≤ V) :
    ∑ k ∈ Finset.range T, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4) ≤
      6 * U ^ (3 / 4 : E) * V ^ (1 / 4 : E) := by
  by_cases hV0 : V = 0
  · subst hV0
    have h0 : ∀ k ∈ Finset.range T, (2 : E) ^ k * min U (0 / ((2 : E) ^ k) ^ 4) ≤ 0 := by
      intro k _
      have : min U (0 / ((2 : E) ^ k) ^ 4) ≤ 0 := by rw [zero_div]; exact min_le_right _ _
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    calc
      ∑ k ∈ Finset.range T, (2 : E) ^ k * min U (0 / ((2 : E) ^ k) ^ 4)
          ≤ ∑ _k ∈ Finset.range T, (0 : E) := sum_le_sum h0
      _ = 0 := by simp
      _ ≤ 6 * U ^ (3 / 4 : E) * (0 : E) ^ (1 / 4 : E) := by positivity
  · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
    let X : E := (V / U) ^ (1 / 4 : E)
    have hXpos : 0 < X := rpow_pos_of_pos (div_pos hVpos hU) _
    have hX4 : X ^ 4 = V / U := by
      dsimp [X]; rw [← rpow_natCast, ← rpow_mul (div_nonneg hV hU.le)]; norm_num
    let S1 := (Finset.range T).filter (fun k => (2 : E) ^ k ≤ X)
    let S2 := (Finset.range T).filter (fun k => ¬ (2 : E) ^ k ≤ X)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range T)
      (fun k => (2 : E) ^ k ≤ X) (fun k => (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4))).symm
    have hS1 : ∑ k ∈ S1, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4) ≤ 2 * U * X := by
      have hle : ∑ k ∈ S1, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4) ≤
          U * ∑ k ∈ S1, ((2 : E) ^ k) ^ (1 : E) := by
        rw [Finset.mul_sum]
        apply sum_le_sum; intro k _
        rw [rpow_one]
        have := min_le_left U (V / ((2 : E) ^ k) ^ 4)
        nlinarith [show (0 : E) ≤ (2 : E) ^ k by positivity]
      have hdyad := sum_dyadic_rpow_le (S := S1) hXpos (by norm_num : (0 : E) < 1)
        (fun k hk => (mem_filter.mp hk).2)
      have hc : (1 : E) / (1 - (2 : E) ^ (-(1 : E))) = 2 := by
        rw [Real.rpow_neg_one]; norm_num
      rw [rpow_one, hc] at hdyad
      have hmul := mul_le_mul_of_nonneg_left hdyad hU.le
      linarith
    have hS2 : ∑ k ∈ S2, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4) ≤ 2 * V / X ^ 3 := by
      by_cases hne : S2.Nonempty
      · let k0 : ℕ := S2.min' hne
        have hk0_mem : k0 ∈ S2 := Finset.min'_mem S2 hne
        have hk0_gt : X < (2 : E) ^ k0 := lt_of_not_ge (mem_filter.mp hk0_mem).2
        have hstep : ∑ k ∈ S2, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4) ≤
            V * ∑ k ∈ S2, ((2 : E) ^ k) ^ (-(3 : E)) := by
          rw [Finset.mul_sum]
          apply sum_le_sum; intro k _
          have hm := min_le_right U (V / ((2 : E) ^ k) ^ 4)
          have h2pos : (0 : E) < (2 : E) ^ k := by positivity
          have heq : (2 : E) ^ k * (V / ((2 : E) ^ k) ^ 4) = V * ((2 : E) ^ k) ^ (-(3 : E)) := by
            rw [rpow_neg h2pos.le, show (3 : E) = ((3 : ℕ) : E) by norm_num, rpow_natCast]
            field_simp [h2pos.ne']
          have hmul := mul_le_mul_of_nonneg_left hm h2pos.le
          linarith
        have hsum_inv : ∑ k ∈ S2, ((2 : E) ^ k) ^ (-(3 : E)) ≤ 2 / ((2 : E) ^ k0) ^ 3 := by
          have hsub : S2 ⊆ (Finset.range T).image (fun j => k0 + j) := by
            intro k hk
            have hk_ge : k0 ≤ k := Finset.min'_le S2 k hk
            have hk_lt : k < T := Finset.mem_range.mp (mem_filter.mp hk).1
            exact Finset.mem_image.mpr ⟨k - k0, Finset.mem_range.mpr (by omega), by omega⟩
          have h2k0 : (0 : E) < (2 : E) ^ k0 := by positivity
          have h1 : ∑ k ∈ S2, ((2 : E) ^ k) ^ (-(3 : E)) ≤
              ∑ k ∈ (Finset.range T).image (fun j => k0 + j), ((2 : E) ^ k) ^ (-(3 : E)) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          rw [Finset.sum_image (fun a _ b _ h => by omega)] at h1
          have h2 : ∑ j ∈ Finset.range T, ((2 : E) ^ (k0 + j)) ^ (-(3 : E)) =
              ((2 : E) ^ k0) ^ (-(3 : E)) * ∑ j ∈ Finset.range T, ((2 : E) ^ j) ^ (-(3 : E)) := by
            rw [Finset.mul_sum]; apply sum_congr rfl; intro j _
            rw [pow_add, mul_rpow (by positivity) (by positivity)]
          have h3 := sum_dyadic_inv_rpow_le T (α := 3) (by norm_num)
          have h4 : (1 : E) / (1 - (2 : E) ^ (-(3 : E))) ≤ 2 := by
            rw [rpow_neg (by norm_num), show (3 : E) = ((3 : ℕ) : E) by norm_num, rpow_natCast]
            norm_num
          have h5 : ((2 : E) ^ k0) ^ (-(3 : E)) = 1 / ((2 : E) ^ k0) ^ 3 := by
            rw [rpow_neg h2k0.le, show (3 : E) = ((3 : ℕ) : E) by norm_num, rpow_natCast, one_div]
          calc
            ∑ k ∈ S2, ((2 : E) ^ k) ^ (-(3 : E))
                ≤ ((2 : E) ^ k0) ^ (-(3 : E)) * ∑ j ∈ Finset.range T, ((2 : E) ^ j) ^ (-(3 : E)) := by
              rw [← h2]; exact h1
            _ ≤ ((2 : E) ^ k0) ^ (-(3 : E)) * 2 :=
              mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
            _ = 2 / ((2 : E) ^ k0) ^ 3 := by rw [h5]; ring
        have hX3 : X ^ 3 ≤ ((2 : E) ^ k0) ^ 3 := pow_le_pow_left₀ hXpos.le hk0_gt.le 3
        calc
          ∑ k ∈ S2, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4)
              ≤ V * (2 / ((2 : E) ^ k0) ^ 3) := hstep.trans (mul_le_mul_of_nonneg_left hsum_inv hV)
          _ ≤ V * (2 / X ^ 3) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) (pow_pos hXpos 3) hX3) hV
          _ = 2 * V / X ^ 3 := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    have hUX : U * X = U ^ (3 / 4 : E) * V ^ (1 / 4 : E) := by
      dsimp [X]; rw [div_rpow hV hU.le, mul_div_assoc']
      have : U / U ^ (1 / 4 : E) = U ^ (3 / 4 : E) := by
        rw [div_eq_mul_inv, ← rpow_neg hU.le]
        conv_lhs => arg 1; rw [← rpow_one U]
        rw [← rpow_add hU]; norm_num
      rw [mul_comm U (V ^ (1 / 4 : E)), mul_div_assoc, this, mul_comm]
    have hVX : V / X ^ 3 = U ^ (3 / 4 : E) * V ^ (1 / 4 : E) := by
      have : V / X ^ 3 = U * X := by
        field_simp [hXpos.ne']
        have h1 : U * X ^ 4 = V := by rw [hX4]; field_simp [hU.ne']
        linarith
      rw [this, hUX]
    calc ∑ k ∈ Finset.range T, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4)
        = (∑ k ∈ S1, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4)) +
          (∑ k ∈ S2, (2 : E) ^ k * min U (V / ((2 : E) ^ k) ^ 4)) := hsplit
      _ ≤ 2 * U * X + 2 * V / X ^ 3 := add_le_add hS1 hS2
      _ = 2 * (U * X) + 2 * (V / X ^ 3) := by ring
      _ = 4 * (U ^ (3 / 4 : E) * V ^ (1 / 4 : E)) := by rw [hUX, hVX]; ring
      _ ≤ 6 * (U ^ (3 / 4 : E) * V ^ (1 / 4 : E)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 6 * U ^ (3 / 4 : E) * V ^ (1 / 4 : E) := by ring

lemma card_filter_sq_congr_prime_sq_le_two_3 {P p1 p2 p3 : ℕ} {a1 A : ℤ}
    (_hP : 2 ≤ P) (hp1_ico : p1 ∈ Finset.Ico P (2 * P)) (hp1 : Nat.Prime p1)
    (hp2 : Nat.Prime p2) (hp3 : Nat.Prime p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (ha1_ne : a1 ≠ 0) (ha1_lt : |a1| < (P : ℤ) ^ 2) :
    ((Finset.Ico P (2 * P)).filter (fun p4 =>
      Nat.Prime p4 ∧ p4 ≠ p1 ∧
        ((p1 : ℤ) ^ 2 ∣ a1 * (p2 : ℤ) ^ 2 * (p3 : ℤ) ^ 2 * (p4 : ℤ) ^ 2 - A))).card ≤ 2 := by
  let F := (Finset.Ico P (2 * P)).filter (fun p4 =>
    Nat.Prime p4 ∧ p4 ≠ p1 ∧
      ((p1 : ℤ) ^ 2 ∣ a1 * (p2 : ℤ) ^ 2 * (p3 : ℤ) ^ 2 * (p4 : ℤ) ^ 2 - A))
  change F.card ≤ 2
  by_contra hgt
  have hge3 : 3 ≤ F.card := by omega
  let emb := F.orderEmbOfFin rfl
  let x := emb ⟨0, by omega⟩
  let y := emb ⟨1, by omega⟩
  let z := emb ⟨2, by omega⟩
  have hx_mem : x ∈ F := Finset.orderEmbOfFin_mem F rfl _
  have hy_mem : y ∈ F := Finset.orderEmbOfFin_mem F rfl _
  have hz_mem : z ∈ F := Finset.orderEmbOfFin_mem F rfl _
  have hxy : x < y := emb.strictMono (show (⟨0, by omega⟩ : Fin F.card) < ⟨1, by omega⟩ by show 0 < 1; omega)
  have hyz : y < z := emb.strictMono (show (⟨1, by omega⟩ : Fin F.card) < ⟨2, by omega⟩ by show 1 < 2; omega)
  have hp1_ge : P ≤ p1 := (Finset.mem_Ico.mp hp1_ico).1
  have hnot_p1sq_a1 : ¬ ((p1 : ℤ) ^ 2 ∣ a1) := by
    intro hdvd
    have hle : (p1 : ℤ) ^ 2 ≤ |a1| := Int.le_of_dvd (abs_pos.mpr ha1_ne) (int_dvd_abs hdvd)
    have hp1sq : (P : ℤ) ^ 2 ≤ (p1 : ℤ) ^ 2 := by nlinarith
    linarith
  have hdvd_sum : ∀ u v : ℕ, u ∈ F → v ∈ F → u < v → (p1 : ℤ) ∣ (u : ℤ) + (v : ℤ) := by
    intro u v hu hv huv
    have hu_fl := mem_filter.mp hu
    have hv_fl := mem_filter.mp hv
    have hsub : (p1 : ℤ) ^ 2 ∣ a1 * (p2 : ℤ) ^ 2 * (p3 : ℤ) ^ 2 * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h1 := hv_fl.2.2.2; have h2 := hu_fl.2.2.2
      have hdiff : a1 * (p2 : ℤ) ^ 2 * (p3 : ℤ) ^ 2 * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) =
          (a1 * (p2 : ℤ) ^ 2 * (p3 : ℤ) ^ 2 * (v : ℤ) ^ 2 - A) -
          (a1 * (p2 : ℤ) ^ 2 * (p3 : ℤ) ^ 2 * (u : ℤ) ^ 2 - A) := by ring
      rw [hdiff]; exact dvd_sub h1 h2
    have hcop_p2 : IsCoprime ((p1 : ℤ) ^ 2) ((p2 : ℤ) ^ 2) :=
      ((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp1 hp2).mpr h12)).pow_left).pow_right
    have hcop_p3 : IsCoprime ((p1 : ℤ) ^ 2) ((p3 : ℤ) ^ 2) :=
      ((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp1 hp3).mpr h13)).pow_left).pow_right
    have hdiv1 : (p1 : ℤ) ^ 2 ∣ a1 * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have hrew1 : a1 * (p2 : ℤ) ^ 2 * (p3 : ℤ) ^ 2 * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) =
          (p2 : ℤ) ^ 2 * ((p3 : ℤ) ^ 2 * (a1 * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2))) := by ring
      rw [hrew1] at hsub
      exact hcop_p3.dvd_of_dvd_mul_left (hcop_p2.dvd_of_dvd_mul_left hsub)
    have hp1_int : Prime (p1 : ℤ) := Nat.prime_iff_prime_int.mp hp1
    have hp1_dvd_sq : (p1 : ℤ) ∣ (v : ℤ) ^ 2 - (u : ℤ) ^ 2 := by
      by_cases hpa : (p1 : ℤ) ∣ a1
      · rcases hpa with ⟨a1', ha1'⟩
        have hnot_p1_a1' : ¬ ((p1 : ℤ) ∣ a1') := by
          intro h; rcases h with ⟨k, rfl⟩; exact hnot_p1sq_a1 ⟨k, by rw [ha1']; ring⟩
        have hd2 : (p1 : ℤ) ∣ a1' * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
          rcases hdiv1 with ⟨k, hk⟩; refine ⟨k, ?_⟩
          have hmul : (p1 : ℤ) * (a1' * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2)) = (p1 : ℤ) * ((p1 : ℤ) * k) := by
            rw [ha1'] at hk; linarith
          exact mul_left_cancel₀ (by exact_mod_cast hp1.ne_zero) hmul
        exact (hp1_int.dvd_or_dvd hd2).resolve_left hnot_p1_a1'
      · have h1 : (p1 : ℤ) ∣ a1 * ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) :=
          (dvd_pow_self (p1 : ℤ) (by norm_num : 2 ≠ 0)).trans hdiv1
        exact (hp1_int.dvd_or_dvd h1).resolve_left hpa
    have hfac : (v : ℤ) ^ 2 - (u : ℤ) ^ 2 = ((v : ℤ) - (u : ℤ)) * ((u : ℤ) + (v : ℤ)) := by ring
    rw [hfac] at hp1_dvd_sq
    rcases hp1_int.dvd_or_dvd hp1_dvd_sq with hsub_d | hadd_d
    · exfalso
      have hle : (p1 : ℤ) ≤ (v : ℤ) - (u : ℤ) := Int.le_of_dvd (by omega) hsub_d
      have hu_ge : P ≤ u := (Finset.mem_Ico.mp hu_fl.1).1
      have hv_lt : v < 2 * P := (Finset.mem_Ico.mp hv_fl.1).2
      omega
    · exact hadd_d
  have h1 : (p1 : ℤ) ∣ (x : ℤ) + (y : ℤ) := hdvd_sum x y hx_mem hy_mem hxy
  have h2 : (p1 : ℤ) ∣ (x : ℤ) + (z : ℤ) := hdvd_sum x z hx_mem hz_mem (hxy.trans hyz)
  have h3 : (p1 : ℤ) ∣ (z : ℤ) - (y : ℤ) := by
    have : (z : ℤ) - (y : ℤ) = ((x : ℤ) + (z : ℤ)) - ((x : ℤ) + (y : ℤ)) := by ring
    rw [this]; exact dvd_sub h2 h1
  have hle : (p1 : ℤ) ≤ (z : ℤ) - (y : ℤ) := Int.le_of_dvd (by omega) h3
  have hy_ge : P ≤ y := (Finset.mem_Ico.mp (mem_filter.mp hy_mem).1).1
  have hz_lt : z < 2 * P := (Finset.mem_Ico.mp (mem_filter.mp hz_mem).1).2
  omega

-- =========================================================================
-- Octuple Fiber, Rank Decomposition, and Bounds
-- =========================================================================

def PrimeQuads (P : ℕ) : Finset QuadN :=
  ((Finset.Ico P (2 * P)) ×ˢ (Finset.Ico P (2 * P)) ×ˢ
   (Finset.Ico P (2 * P)) ×ˢ (Finset.Ico P (2 * P))).filter fun t =>
    Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2.1 ∧ Nat.Prime t.2.2.2 ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

lemma card_primeQuads_le (P : ℕ) : ((PrimeQuads P).card : E) ≤ (P : E) ^ 4 := by
  have h1 : (PrimeQuads P).card ≤ ((Finset.Ico P (2 * P)) ×ˢ (Finset.Ico P (2 * P)) ×ˢ
      (Finset.Ico P (2 * P)) ×ˢ (Finset.Ico P (2 * P))).card := Finset.card_filter_le _ _
  simp only [Finset.card_product, Nat.card_Ico] at h1
  have h2P : 2 * P - P = P := by omega
  rw [h2P] at h1
  have h2 : ((PrimeQuads P).card : E) ≤ (P : E) * ((P : E) * ((P : E) * (P : E))) := by
    exact_mod_cast h1
  linarith

noncomputable def octupleFiber (N H P D D' : ℕ) (t : QuadN) : Finset QuadN := by
  classical
  let Qmax : ℕ := 2 * N / P ^ 2 + 1
  exact ((Finset.Icc 1 Qmax) ×ˢ (Finset.Icc 1 Qmax) ×ˢ
         (Finset.Icc 1 Qmax) ×ˢ (Finset.Icc 1 Qmax)).filter fun q =>
    N / 2 ≤ t.1 ^ 2 * q.1 ∧ t.1 ^ 2 * q.1 ≤ 2 * N ∧
    t.2.1 ^ 2 * q.2.1 ≤ 2 * N ∧
    t.2.2.1 ^ 2 * q.2.2.1 ≤ 2 * N ∧
    t.2.2.2 ^ 2 * q.2.2.2 ≤ 2 * N ∧
    1 ≤ |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| ∧
    |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) ∧
    |((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) ∧
    |((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) ∧
    IsMinPrimeSqDiv P t.1 (t.1 ^ 2 * q.1) ∧
    IsMinPrimeSqDiv P t.2.1 (t.2.1 ^ 2 * q.2.1) ∧
    IsMinPrimeSqDiv P t.2.2.1 (t.2.2.1 ^ 2 * q.2.2.1) ∧
    IsMinPrimeSqDiv P t.2.2.2 (t.2.2.2 ^ 2 * q.2.2.2) ∧
    Nat.gcd (Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2.1) q.2.2.2 ≤ D ∧
    Nat.gcd q.1 q.2.1 ≤ D'

noncomputable def octupleCount (N H P D D' : ℕ) : ℕ :=
  ∑ t ∈ PrimeQuads P, (octupleFiber N H P D D' t).card

def toIntQuad (q : QuadN) : V4Z := ((q.1 : ℤ), (q.2.1 : ℤ), (q.2.2.1 : ℤ), (q.2.2.2 : ℤ))

lemma toIntQuad_injective : Function.Injective toIntQuad := by
  intro a b h
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  simp only [toIntQuad, Prod.mk.injEq, Nat.cast_inj] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

def OctRank4 (Q : Finset QuadN) : Prop :=
  ∃ w1 ∈ Q, ∃ w2 ∈ Q, ∃ w3 ∈ Q, ∃ w4 ∈ Q,
    det4 (toIntQuad w1) (toIntQuad w2) (toIntQuad w3) (toIntQuad w4) ≠ 0

def OctRank3 (Q : Finset QuadN) : Prop :=
  ¬ OctRank4 Q ∧ ∃ w1 ∈ Q, ∃ w2 ∈ Q, ∃ w3 ∈ Q,
    cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad w3) ≠ (0, 0, 0, 0)

def OctRank2 (Q : Finset QuadN) : Prop :=
  ¬ OctRank4 Q ∧ ¬ OctRank3 Q ∧ ∃ w1 ∈ Q, ∃ w2 ∈ Q,
    PairLI4 (toIntQuad w1) (toIntQuad w2)

def OctRank1 (Q : Finset QuadN) : Prop :=
  Q.Nonempty ∧ ¬ OctRank4 Q ∧ ¬ OctRank3 Q ∧ ¬ OctRank2 Q

-- Rank 4 bound
lemma sum_oct_rank4_le {N H P D D' : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (hP : 1 ≤ P) :
    (∑ t ∈ (PrimeQuads P).filter (fun t => OctRank4 (octupleFiber N H P D D' t)),
      ((octupleFiber N H P D D' t).card : E)) ≤
      4 * 10 ^ 6 * (N : E) * (H : E) ^ 3 / (P : E) ^ 4 := by
  classical
  have hP_pos : (0 : E) < (P : E) := by exact_mod_cast hP
  have hN_pos : (0 : E) < (N : E) := by exact_mod_cast hN
  have hH_pos : (0 : E) < (H : E) := by exact_mod_cast hH
  let R4 := (PrimeQuads P).filter (fun t => OctRank4 (octupleFiber N H P D D' t))
  have hterm : ∀ t ∈ R4, ((octupleFiber N H P D D' t).card : E) ≤
      4 * 10 ^ 6 * (N : E) * (H : E) ^ 3 / (P : E) ^ 8 := by
    intro t ht
    have ht_pr := (mem_filter.mp ht).1
    have hrk4 := (mem_filter.mp ht).2
    have hfl := (mem_filter.mp ht_pr).1
    have hp1_ge : P ≤ t.1 := (Finset.mem_Ico.mp (mem_product.mp hfl).1).1
    have hp2_ge : P ≤ t.2.1 := (Finset.mem_Ico.mp (mem_product.mp (mem_product.mp hfl).2).1).1
    have hp3_ge : P ≤ t.2.2.1 := (Finset.mem_Ico.mp (mem_product.mp (mem_product.mp (mem_product.mp hfl).2).2).1).1
    have hp4_ge : P ≤ t.2.2.2 := (Finset.mem_Ico.mp (mem_product.mp (mem_product.mp (mem_product.mp hfl).2).2).2).1
    let S := (octupleFiber N H P D D' t).image toIntQuad
    have hScard : S.card = (octupleFiber N H P D D' t).card :=
      Finset.card_image_of_injective _ toIntQuad_injective
    have hp1R : (0 : E) < ((t.1 : E) ^ 2) := pow_pos (by exact_mod_cast (show 0 < t.1 by omega)) 2
    have hp2R : (0 : E) < ((t.2.1 : E) ^ 2) := pow_pos (by exact_mod_cast (show 0 < t.2.1 by omega)) 2
    have hp3R : (0 : E) < ((t.2.2.1 : E) ^ 2) := pow_pos (by exact_mod_cast (show 0 < t.2.2.1 by omega)) 2
    have hp4R : (0 : E) < ((t.2.2.2 : E) ^ 2) := pow_pos (by exact_mod_cast (show 0 < t.2.2.2 by omega)) 2
    have hSbox : ∀ v ∈ S,
        |(t.2.2.2 : E) ^ 2 * (v.2.2.2 : E)| ≤ 2 * (N : E) ∧
        |(t.2.2.1 : E) ^ 2 * (v.2.2.1 : E) - (t.2.2.2 : E) ^ 2 * (v.2.2.2 : E)| ≤ 2 * (H : E) ∧
        |(t.2.1 : E) ^ 2 * (v.2.1 : E) - (t.2.2.2 : E) ^ 2 * (v.2.2.2 : E)| ≤ 2 * (H : E) ∧
        |(t.1 : E) ^ 2 * (v.1 : E) - (t.2.2.2 : E) ^ 2 * (v.2.2.2 : E)| ≤ 2 * (H : E) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      have hqf := (mem_filter.mp hq).2
      have h1 : ((t.2.2.2 : E) ^ 2 * (q.2.2.2 : E)) ≤ 2 * (N : E) := by exact_mod_cast hqf.2.2.2.2.1
      have hd2 : |(t.2.1 : E) ^ 2 * (q.2.1 : E) - (t.1 : E) ^ 2 * (q.1 : E)| ≤ (H : E) := by
        have : |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| ≤ (H : ℤ) := hqf.2.2.2.2.2.2.1.le
        exact_mod_cast this
      have hd3 : |(t.2.2.1 : E) ^ 2 * (q.2.2.1 : E) - (t.1 : E) ^ 2 * (q.1 : E)| ≤ (H : E) := by
        have : |((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| ≤ (H : ℤ) := hqf.2.2.2.2.2.2.2.1.le
        exact_mod_cast this
      have hd4 : |(t.2.2.2 : E) ^ 2 * (q.2.2.2 : E) - (t.1 : E) ^ 2 * (q.1 : E)| ≤ (H : E) := by
        have : |((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| ≤ (H : ℤ) := hqf.2.2.2.2.2.2.2.2.1.le
        exact_mod_cast this
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [toIntQuad]; rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact h1
      · dsimp [toIntQuad]; simp only [Int.cast_natCast]
        have htr := abs_sub_le ((t.2.2.1 : E) ^ 2 * (q.2.2.1 : E)) ((t.1 : E) ^ 2 * (q.1 : E)) ((t.2.2.2 : E) ^ 2 * (q.2.2.2 : E))
        rw [abs_sub_comm ((t.1 : E) ^ 2 * (q.1 : E))] at htr
        linarith
      · dsimp [toIntQuad]; simp only [Int.cast_natCast]
        have htr := abs_sub_le ((t.2.1 : E) ^ 2 * (q.2.1 : E)) ((t.1 : E) ^ 2 * (q.1 : E)) ((t.2.2.2 : E) ^ 2 * (q.2.2.2 : E))
        rw [abs_sub_comm ((t.1 : E) ^ 2 * (q.1 : E))] at htr
        linarith
      · dsimp [toIntQuad]; simp only [Int.cast_natCast]
        rw [abs_sub_comm]; linarith
    have hSrank : ∃ w1 ∈ S, ∃ w2 ∈ S, ∃ w3 ∈ S, ∃ w4 ∈ S, det4 w1 w2 w3 w4 ≠ 0 := by
      rcases hrk4 with ⟨w1, hw1, w2, hw2, w3, hw3, w4, hw4, hdet⟩
      exact ⟨toIntQuad w1, Finset.mem_image_of_mem _ hw1, toIntQuad w2, Finset.mem_image_of_mem _ hw2,
        toIntQuad w3, Finset.mem_image_of_mem _ hw3, toIntQuad w4, Finset.mem_image_of_mem _ hw4, hdet⟩
    have hbd := card_rank4_box_le hp1R hp2R hp3R hp4R (by positivity : 0 < 2 * (N : E))
      (by positivity : 0 < 2 * (H : E)) S hSbox hSrank
    have hden : (P : E) ^ 8 ≤ (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 := by
      have h1 : (P : E) ^ 2 ≤ (t.1 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp1_ge 2
      have h2 : (P : E) ^ 2 ≤ (t.2.1 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp2_ge 2
      have h3 : (P : E) ^ 2 ≤ (t.2.2.1 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp3_ge 2
      have h4 : (P : E) ^ 2 ≤ (t.2.2.2 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp4_ge 2
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h34 := mul_le_mul h3 h4 (by positivity) (by positivity)
      have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith [show ((P : E) ^ 2 * (P : E) ^ 2) * ((P : E) ^ 2 * (P : E) ^ 2) = (P : E) ^ 8 by ring,
        show ((t.1 : E) ^ 2 * (t.2.1 : E) ^ 2) * ((t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2) =
          (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 by ring]
    rw [← hScard]
    calc
      (S.card : E) ≤ 250000 * (2 * (N : E)) * (2 * (H : E)) ^ 3 /
          ((t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2) := hbd
      _ ≤ 250000 * (2 * (N : E)) * (2 * (H : E)) ^ 3 / (P : E) ^ 8 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * 10 ^ 6 * (N : E) * (H : E) ^ 3 / (P : E) ^ 8 := by ring
  calc
    ∑ t ∈ R4, ((octupleFiber N H P D D' t).card : E)
        ≤ ∑ _t ∈ R4, (4 * 10 ^ 6 * (N : E) * (H : E) ^ 3 / (P : E) ^ 8) := sum_le_sum hterm
    _ = (R4.card : E) * (4 * 10 ^ 6 * (N : E) * (H : E) ^ 3 / (P : E) ^ 8) := by simp
    _ ≤ (P : E) ^ 4 * (4 * 10 ^ 6 * (N : E) * (H : E) ^ 3 / (P : E) ^ 8) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (by exact_mod_cast Finset.card_filter_le _ _ : (R4.card : E) ≤ _).trans (card_primeQuads_le P)
    _ = 4 * 10 ^ 6 * (N : E) * (H : E) ^ 3 / (P : E) ^ 4 := by field_simp [hP_pos.ne']



-- =========================================================================
-- Octuple Rank 3, Rank 2, Rank 1, octupleCount_le, and 4-tuple Double Counting
-- =========================================================================

-- Helper: general Rank 3 bound when |a1| = M = max_i |a_i| on a symmetric box
set_option maxHeartbeats 800000 in
private lemma sum_oct_rank3_coord1_le {N H P : ℕ} (hN : 8 ≤ N) (hH : 1 ≤ H) (hP : 4 ≤ P)
    (S : Finset QuadN) (Q : QuadN → Finset QuadN)
    (hS_sub : S ⊆ PrimeQuads P)
    (hQ_box : ∀ t ∈ S, ∀ q ∈ Q t,
      N / 4 ≤ t.1 ^ 2 * q.1 ∧ t.1 ^ 2 * q.1 ≤ 2 * N ∧
      t.2.1 ^ 2 * q.2.1 ≤ 2 * N ∧ t.2.2.1 ^ 2 * q.2.2.1 ≤ 2 * N ∧ t.2.2.2 ^ 2 * q.2.2.2 ≤ 2 * N ∧
      |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < 2 * (H : ℤ) ∧
      |((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < 2 * (H : ℤ) ∧
      |((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < 2 * (H : ℤ))
    (hQ_rk3 : ∀ t ∈ S, ∃ w1 ∈ Q t, ∃ w2 ∈ Q t, ∃ w3 ∈ Q t,
      cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad w3) ≠ (0, 0, 0, 0))
    (hQ_norm : ∀ t ∈ S, ∃ a : V4Z,
      Int.gcd (Int.gcd (Int.gcd a.1 a.2.1 : ℤ) a.2.2.1 : ℤ) a.2.2.2 = 1 ∧
      (∀ q ∈ Q t, a.1 * (q.1 : ℤ) + a.2.1 * (q.2.1 : ℤ) + a.2.2.1 * (q.2.2.1 : ℤ) + a.2.2.2 * (q.2.2.2 : ℤ) = 0) ∧
      a.1 ≠ 0 ∧ |a.2.1| ≤ |a.1| ∧ |a.2.2.1| ≤ |a.1| ∧ |a.2.2.2| ≤ |a.1|) :
    ∑ t ∈ S, ((Q t).card : E) ≤
      10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
      2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
  classical
  have hP_pos : (0 : E) < (P : E) := by exact_mod_cast (show 0 < P by omega)
  have hN_pos : (0 : E) < (N : E) := by exact_mod_cast (show 0 < N by omega)
  have hH_pos : (0 : E) < (H : E) := by exact_mod_cast hH
  let normOf : QuadN → V4Z := fun t => if h : t ∈ S then Classical.choose (hQ_norm t h) else (1, 0, 0, 0)
  have hnorm_spec : ∀ t ∈ S,
      Int.gcd (Int.gcd (Int.gcd (normOf t).1 (normOf t).2.1 : ℤ) (normOf t).2.2.1 : ℤ) (normOf t).2.2.2 = 1 ∧
      (∀ q ∈ Q t, (normOf t).1 * (q.1 : ℤ) + (normOf t).2.1 * (q.2.1 : ℤ) +
        (normOf t).2.2.1 * (q.2.2.1 : ℤ) + (normOf t).2.2.2 * (q.2.2.2 : ℤ) = 0) ∧
      (normOf t).1 ≠ 0 ∧ |(normOf t).2.1| ≤ |(normOf t).1| ∧
      |(normOf t).2.2.1| ≤ |(normOf t).1| ∧ |(normOf t).2.2.2| ≤ |(normOf t).1| := by
    intro t ht; simp only [normOf, ht, ↓reduceDIte]; exact Classical.choose_spec (hQ_norm t ht)
  let M_of : QuadN → ℤ := fun t => |(normOf t).1|
  let A_of : QuadN → ℤ := fun t =>
    (normOf t).1 * (t.2.1 : ℤ) ^ 2 * (t.2.2.1 : ℤ) ^ 2 * (t.2.2.2 : ℤ) ^ 2 +
    (normOf t).2.1 * (t.1 : ℤ) ^ 2 * (t.2.2.1 : ℤ) ^ 2 * (t.2.2.2 : ℤ) ^ 2 +
    (normOf t).2.2.1 * (t.1 : ℤ) ^ 2 * (t.2.1 : ℤ) ^ 2 * (t.2.2.2 : ℤ) ^ 2 +
    (normOf t).2.2.2 * (t.1 : ℤ) ^ 2 * (t.2.1 : ℤ) ^ 2 * (t.2.2.1 : ℤ) ^ 2
  have hcard_le_M : ∀ t ∈ S, ((Q t).card : E) ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E)) := by
    intro t ht
    have ht_pr := hS_sub ht
    have hfl := (mem_filter.mp ht_pr).1
    have hp1_ge : P ≤ t.1 := (Finset.mem_Ico.mp (mem_product.mp hfl).1).1
    have hp2_ge : P ≤ t.2.1 := (Finset.mem_Ico.mp (mem_product.mp (mem_product.mp hfl).2).1).1
    have hp3_ge : P ≤ t.2.2.1 := (Finset.mem_Ico.mp (mem_product.mp (mem_product.mp (mem_product.mp hfl).2).2).1).1
    have hp4_ge : P ≤ t.2.2.2 := (Finset.mem_Ico.mp (mem_product.mp (mem_product.mp (mem_product.mp hfl).2).2).2).1
    have hns := hnorm_spec t ht
    let SQ := (Q t).image toIntQuad
    have hSQ_card : SQ.card = (Q t).card := Finset.card_image_of_injective _ toIntQuad_injective
    have hSbox : ∀ v ∈ SQ,
        |(t.2.2.2 : E) ^ 2 * (v.2.2.2 : E)| ≤ 2 * (N : E) ∧
        |(t.2.2.1 : E) ^ 2 * (v.2.2.1 : E) - (t.2.2.2 : E) ^ 2 * (v.2.2.2 : E)| ≤ 4 * (H : E) ∧
        |(t.2.1 : E) ^ 2 * (v.2.1 : E) - (t.2.2.2 : E) ^ 2 * (v.2.2.2 : E)| ≤ 4 * (H : E) ∧
        |(t.1 : E) ^ 2 * (v.1 : E) - (t.2.2.2 : E) ^ 2 * (v.2.2.2 : E)| ≤ 4 * (H : E) := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      have hqb := hQ_box t ht q hq
      have h4 : (t.2.2.2 : E) ^ 2 * (q.2.2.2 : E) ≤ 2 * (N : E) := by exact_mod_cast hqb.2.2.2.2.1
      have hd2 : |(t.2.1 : E) ^ 2 * (q.2.1 : E) - (t.1 : E) ^ 2 * (q.1 : E)| ≤ 2 * (H : E) := by
        exact_mod_cast hqb.2.2.2.2.2.1.le
      have hd3 : |(t.2.2.1 : E) ^ 2 * (q.2.2.1 : E) - (t.1 : E) ^ 2 * (q.1 : E)| ≤ 2 * (H : E) := by
        exact_mod_cast hqb.2.2.2.2.2.2.1.le
      have hd4 : |(t.2.2.2 : E) ^ 2 * (q.2.2.2 : E) - (t.1 : E) ^ 2 * (q.1 : E)| ≤ 2 * (H : E) := by
        exact_mod_cast hqb.2.2.2.2.2.2.2.le
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [toIntQuad]; rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact h4
      · dsimp [toIntQuad]; simp only [Int.cast_natCast]
        have htr := abs_sub_le ((t.2.2.1 : E) ^ 2 * (q.2.2.1 : E)) ((t.1 : E) ^ 2 * (q.1 : E)) ((t.2.2.2 : E) ^ 2 * (q.2.2.2 : E))
        rw [abs_sub_comm ((t.1 : E) ^ 2 * (q.1 : E))] at htr; linarith
      · dsimp [toIntQuad]; simp only [Int.cast_natCast]
        have htr := abs_sub_le ((t.2.1 : E) ^ 2 * (q.2.1 : E)) ((t.1 : E) ^ 2 * (q.1 : E)) ((t.2.2.2 : E) ^ 2 * (q.2.2.2 : E))
        rw [abs_sub_comm ((t.1 : E) ^ 2 * (q.1 : E))] at htr; linarith
      · dsimp [toIntQuad]; simp only [Int.cast_natCast]; rw [abs_sub_comm]; linarith
    have hSpl : ∀ v ∈ SQ, (normOf t).1 * v.1 + (normOf t).2.1 * v.2.1 +
        (normOf t).2.2.1 * v.2.2.1 + (normOf t).2.2.2 * v.2.2.2 = 0 := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩; exact hns.2.1 q hq
    have hSrk : ∃ w1 ∈ SQ, ∃ w2 ∈ SQ, ∃ w3 ∈ SQ, cross4 w1 w2 w3 ≠ (0, 0, 0, 0) := by
      rcases hQ_rk3 t ht with ⟨w1, hw1, w2, hw2, w3, hw3, hne⟩
      exact ⟨toIntQuad w1, Finset.mem_image_of_mem _ hw1, toIntQuad w2, Finset.mem_image_of_mem _ hw2,
        toIntQuad w3, Finset.mem_image_of_mem _ hw3, hne⟩
    have hbd := card_rank3_hyperplane_le
      (show (0 : E) < (t.1 : E) ^ 2 by exact pow_pos (by exact_mod_cast (show 0 < t.1 by omega)) 2)
      (show (0 : E) < (t.2.1 : E) ^ 2 by exact pow_pos (by exact_mod_cast (show 0 < t.2.1 by omega)) 2)
      (show (0 : E) < (t.2.2.1 : E) ^ 2 by exact pow_pos (by exact_mod_cast (show 0 < t.2.2.1 by omega)) 2)
      (show (0 : E) < (t.2.2.2 : E) ^ 2 by exact pow_pos (by exact_mod_cast (show 0 < t.2.2.2 by omega)) 2)
      (by positivity : 0 < 2 * (N : E)) (by positivity : 0 < 4 * (H : E))
      (normOf t).1 (normOf t).2.1 (normOf t).2.2.1 (normOf t).2.2.2 hns.2.2.1 hns.1 SQ hSpl hSbox hSrk
    have hMpos : (0 : E) < (M_of t : E) := by exact_mod_cast abs_pos.mpr hns.2.2.1
    have hMeq : |((normOf t).1 : E)| = (M_of t : E) := by dsimp [M_of]; exact (Int.cast_abs).symm
    have hden : (P : E) ^ 6 * (M_of t : E) ≤
        (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 * |((normOf t).1 : E)| := by
      rw [hMeq]
      have h2 : (P : E) ^ 2 ≤ (t.2.1 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp2_ge 2
      have h3 : (P : E) ^ 2 ≤ (t.2.2.1 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp3_ge 2
      have h4 : (P : E) ^ 2 ≤ (t.2.2.2 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp4_ge 2
      have h23 := mul_le_mul h2 h3 (by positivity) (by positivity)
      have h234 := mul_le_mul h23 h4 (by positivity) (by positivity)
      have hP6 : (P : E) ^ 6 = (P : E) ^ 2 * (P : E) ^ 2 * (P : E) ^ 2 := by ring
      rw [hP6]; exact mul_le_mul_of_nonneg_right h234 hMpos.le
    rw [← hSQ_card]
    calc
      (SQ.card : E) ≤ 3000 * (2 * (N : E)) * (4 * (H : E)) ^ 2 /
          ((t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 * |((normOf t).1 : E)|) := hbd
      _ ≤ 3000 * (2 * (N : E)) * (4 * (H : E)) ^ 2 / ((P : E) ^ 6 * (M_of t : E)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 96000 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E)) := by ring
      _ ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E)) := by
        have hnn : 0 ≤ (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E)) := by positivity
        have h1 : 96000 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E)) =
            96000 * ((N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E))) := by ring
        have h2 : 10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E)) =
            10 ^ 5 * ((N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E))) := by ring
        linarith
  have hA_le : ∀ t ∈ S, |(A_of t : E)| ≤ 3072 * (M_of t : E) * (H : E) * (P : E) ^ 6 / (N : E) := by
    intro t ht
    have ht_pr := hS_sub ht
    have hfl := (mem_filter.mp ht_pr).1
    have hp1_ico := Finset.mem_Ico.mp (mem_product.mp hfl).1
    have hp2_ico := Finset.mem_Ico.mp (mem_product.mp (mem_product.mp hfl).2).1
    have hp3_ico := Finset.mem_Ico.mp (mem_product.mp (mem_product.mp (mem_product.mp hfl).2).2).1
    have hp4_ico := Finset.mem_Ico.mp (mem_product.mp (mem_product.mp (mem_product.mp hfl).2).2).2
    have hns := hnorm_spec t ht
    obtain ⟨w1, hw1, _, _, _, _, _⟩ := hQ_rk3 t ht
    have hwb := hQ_box t ht w1 hw1
    have hpl := hns.2.1 w1 hw1
    have hplE : ((normOf t).1 : E) * (w1.1 : E) + ((normOf t).2.1 : E) * (w1.2.1 : E) +
        ((normOf t).2.2.1 : E) * (w1.2.2.1 : E) + ((normOf t).2.2.2 : E) * (w1.2.2.2 : E) = 0 := by
      exact_mod_cast hpl
    let x1 : E := (t.1 : E) ^ 2 * (w1.1 : E)
    let δ2 : E := (t.2.1 : E) ^ 2 * (w1.2.1 : E) - x1
    let δ3 : E := (t.2.2.1 : E) ^ 2 * (w1.2.2.1 : E) - x1
    let δ4 : E := (t.2.2.2 : E) ^ 2 * (w1.2.2.2 : E) - x1
    have hδ2 : |δ2| ≤ 2 * (H : E) := by dsimp [δ2, x1]; exact_mod_cast hwb.2.2.2.2.2.1.le
    have hδ3 : |δ3| ≤ 2 * (H : E) := by dsimp [δ3, x1]; exact_mod_cast hwb.2.2.2.2.2.2.1.le
    have hδ4 : |δ4| ≤ 2 * (H : E) := by dsimp [δ4, x1]; exact_mod_cast hwb.2.2.2.2.2.2.2.le
    have hident : x1 * (A_of t : E) =
        -((normOf t).2.1 : E) * δ2 * (t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 -
        ((normOf t).2.2.1 : E) * δ3 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 -
        ((normOf t).2.2.2 : E) * δ4 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 := by
      have hA_cast : (A_of t : E) =
          ((normOf t).1 : E) * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 +
          ((normOf t).2.1 : E) * (t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 +
          ((normOf t).2.2.1 : E) * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 +
          ((normOf t).2.2.2 : E) * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 := by
        dsimp [A_of]; push_cast; ring
      rw [hA_cast]; dsimp [x1, δ2, δ3, δ4]
      linear_combination (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 * hplE
    have ha2 : |((normOf t).2.1 : E)| ≤ (M_of t : E) := by
      dsimp [M_of]; rw [← Int.cast_abs]; exact_mod_cast hns.2.2.2.1
    have ha3 : |((normOf t).2.2.1 : E)| ≤ (M_of t : E) := by
      dsimp [M_of]; rw [← Int.cast_abs]; exact_mod_cast hns.2.2.2.2.1
    have ha4 : |((normOf t).2.2.2 : E)| ≤ (M_of t : E) := by
      dsimp [M_of]; rw [← Int.cast_abs]; exact_mod_cast hns.2.2.2.2.2
    have hp1u : (t.1 : E) ^ 2 ≤ 4 * (P : E) ^ 2 := by
      have : (t.1 : E) ≤ 2 * (P : E) := by exact_mod_cast hp1_ico.2.le
      nlinarith
    have hp2u : (t.2.1 : E) ^ 2 ≤ 4 * (P : E) ^ 2 := by
      have : (t.2.1 : E) ≤ 2 * (P : E) := by exact_mod_cast hp2_ico.2.le
      nlinarith
    have hp3u : (t.2.2.1 : E) ^ 2 ≤ 4 * (P : E) ^ 2 := by
      have : (t.2.2.1 : E) ≤ 2 * (P : E) := by exact_mod_cast hp3_ico.2.le
      nlinarith
    have hp4u : (t.2.2.2 : E) ^ 2 ≤ 4 * (P : E) ^ 2 := by
      have : (t.2.2.2 : E) ≤ 2 * (P : E) := by exact_mod_cast hp4_ico.2.le
      nlinarith
    have hMnn : (0 : E) ≤ (M_of t : E) := by exact_mod_cast abs_nonneg (normOf t).1
    have hprod_le : ∀ a b c : E, 0 ≤ a → a ≤ 4 * (P : E) ^ 2 → 0 ≤ b → b ≤ 4 * (P : E) ^ 2 →
        0 ≤ c → c ≤ 4 * (P : E) ^ 2 → a * b * c ≤ 64 * (P : E) ^ 6 := by
      intro a b c ha0 ha hb0 hb hc0 hc
      have hab := mul_le_mul ha hb hb0 (by positivity)
      have habc := mul_le_mul hab hc hc0 (by positivity)
      linarith [show 4 * (P : E) ^ 2 * (4 * (P : E) ^ 2) * (4 * (P : E) ^ 2) = 64 * (P : E) ^ 6 by ring]
    have hx1_ge : (N : E) / 8 ≤ x1 := by
      have h3 : ((N / 4 : ℕ) : E) ≤ x1 := by dsimp [x1]; exact_mod_cast hwb.1
      have h4 : N ≤ 8 * (N / 4) := by omega
      have h5 : (N : E) ≤ 8 * ((N / 4 : ℕ) : E) := by exact_mod_cast h4
      linarith
    have hx1_pos : (0 : E) < x1 := by linarith
    have h1 : |x1 * (A_of t : E)| ≤ 384 * (M_of t : E) * (H : E) * (P : E) ^ 6 := by
      rw [hident]
      have habs3 : ∀ u v w : E, |-u - v - w| ≤ |u| + |v| + |w| := by
        intro u v w
        calc |-u - v - w| = |(-u + -v) + -w| := by ring_nf
          _ ≤ |-u + -v| + |-w| := abs_add_le _ _
          _ ≤ (|-u| + |-v|) + |-w| := by linarith [abs_add_le (-u) (-v)]
          _ = |u| + |v| + |w| := by simp [abs_neg]
      have hstep := habs3
        (((normOf t).2.1 : E) * δ2 * (t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2)
        (((normOf t).2.2.1 : E) * δ3 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2)
        (((normOf t).2.2.2 : E) * δ4 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2)
      have hb1 : |((normOf t).2.1 : E) * δ2 * (t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2| ≤
          128 * (M_of t : E) * (H : E) * (P : E) ^ 6 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (t.1 : E)), abs_of_nonneg (sq_nonneg (t.2.2.1 : E)), abs_of_nonneg (sq_nonneg (t.2.2.2 : E))]
        have hp := hprod_le _ _ _ (sq_nonneg _) hp1u (sq_nonneg _) hp3u (sq_nonneg _) hp4u
        have hm := mul_le_mul ha2 hδ2 (abs_nonneg _) hMnn
        have htot := mul_le_mul hm hp (by positivity) (by positivity)
        linarith [show (M_of t : E) * (2 * (H : E)) * (64 * (P : E) ^ 6) =
          128 * (M_of t : E) * (H : E) * (P : E) ^ 6 by ring,
          show |((normOf t).2.1 : E)| * |δ2| * ((t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2) =
          |((normOf t).2.1 : E)| * |δ2| * (t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 by ring]
      have hb2 : |((normOf t).2.2.1 : E) * δ3 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2| ≤
          128 * (M_of t : E) * (H : E) * (P : E) ^ 6 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (t.1 : E)), abs_of_nonneg (sq_nonneg (t.2.1 : E)), abs_of_nonneg (sq_nonneg (t.2.2.2 : E))]
        have hp := hprod_le _ _ _ (sq_nonneg _) hp1u (sq_nonneg _) hp2u (sq_nonneg _) hp4u
        have hm := mul_le_mul ha3 hδ3 (abs_nonneg _) hMnn
        have htot := mul_le_mul hm hp (by positivity) (by positivity)
        linarith [show (M_of t : E) * (2 * (H : E)) * (64 * (P : E) ^ 6) =
          128 * (M_of t : E) * (H : E) * (P : E) ^ 6 by ring,
          show |((normOf t).2.2.1 : E)| * |δ3| * ((t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2) =
          |((normOf t).2.2.1 : E)| * |δ3| * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 by ring]
      have hb3 : |((normOf t).2.2.2 : E) * δ4 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2| ≤
          128 * (M_of t : E) * (H : E) * (P : E) ^ 6 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (t.1 : E)), abs_of_nonneg (sq_nonneg (t.2.1 : E)), abs_of_nonneg (sq_nonneg (t.2.2.1 : E))]
        have hp := hprod_le _ _ _ (sq_nonneg _) hp1u (sq_nonneg _) hp2u (sq_nonneg _) hp3u
        have hm := mul_le_mul ha4 hδ4 (abs_nonneg _) hMnn
        have htot := mul_le_mul hm hp (by positivity) (by positivity)
        linarith [show (M_of t : E) * (2 * (H : E)) * (64 * (P : E) ^ 6) =
          128 * (M_of t : E) * (H : E) * (P : E) ^ 6 by ring,
          show |((normOf t).2.2.2 : E)| * |δ4| * ((t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2) =
          |((normOf t).2.2.2 : E)| * |δ4| * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 by ring]
      calc |-((normOf t).2.1 : E) * δ2 * (t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 -
            ((normOf t).2.2.1 : E) * δ3 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 -
            ((normOf t).2.2.2 : E) * δ4 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2|
          = |-(((normOf t).2.1 : E) * δ2 * (t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2) -
              ((normOf t).2.2.1 : E) * δ3 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2 -
              ((normOf t).2.2.2 : E) * δ4 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2| := by
            congr 1; ring
        _ ≤ |((normOf t).2.1 : E) * δ2 * (t.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2| +
            |((normOf t).2.2.1 : E) * δ3 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.2 : E) ^ 2| +
            |((normOf t).2.2.2 : E) * δ4 * (t.1 : E) ^ 2 * (t.2.1 : E) ^ 2 * (t.2.2.1 : E) ^ 2| := hstep
        _ ≤ 128 * (M_of t : E) * (H : E) * (P : E) ^ 6 +
            128 * (M_of t : E) * (H : E) * (P : E) ^ 6 +
            128 * (M_of t : E) * (H : E) * (P : E) ^ 6 := add_le_add (add_le_add hb1 hb2) hb3
        _ = 384 * (M_of t : E) * (H : E) * (P : E) ^ 6 := by ring
    rw [abs_mul, abs_of_pos hx1_pos] at h1
    rw [le_div_iff₀ hN_pos]
    have h2 : (N : E) / 8 * |(A_of t : E)| ≤ x1 * |(A_of t : E)| :=
      mul_le_mul_of_nonneg_right hx1_ge (abs_nonneg _)
    have h3 : (N : E) / 8 * |(A_of t : E)| ≤ 384 * (M_of t : E) * (H : E) * (P : E) ^ 6 := h2.trans h1
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : E) ≤ 8)
    calc |(A_of t : E)| * (N : E) = 8 * ((N : E) / 8 * |(A_of t : E)|) := by ring
      _ ≤ 8 * (384 * (M_of t : E) * (H : E) * (P : E) ^ 6) := h4
      _ = 3072 * (M_of t : E) * (H : E) * (P : E) ^ 6 := by ring
  -- Split S into S_big (M_of t >= P^2) and S_small (M_of t < P^2)
  let S_big := S.filter (fun t => (P : ℤ) ^ 2 ≤ M_of t)
  let S_small := S.filter (fun t => ¬ ((P : ℤ) ^ 2 ≤ M_of t))
  have hsplit : ∑ t ∈ S, ((Q t).card : E) =
      (∑ t ∈ S_big, ((Q t).card : E)) + (∑ t ∈ S_small, ((Q t).card : E)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun t => (P : ℤ) ^ 2 ≤ M_of t) (fun t => ((Q t).card : E))).symm
  have hbig : ∑ t ∈ S_big, ((Q t).card : E) ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 := by
    have hterm : ∀ t ∈ S_big, ((Q t).card : E) ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 8 := by
      intro t ht
      rcases mem_filter.mp ht with ⟨htS, hMge⟩
      have hMR : (P : E) ^ 2 ≤ (M_of t : E) := by exact_mod_cast hMge
      have hden : (P : E) ^ 8 ≤ (P : E) ^ 6 * (M_of t : E) := by
        calc (P : E) ^ 8 = (P : E) ^ 6 * (P : E) ^ 2 := by ring
          _ ≤ (P : E) ^ 6 * (M_of t : E) := mul_le_mul_of_nonneg_left hMR (by positivity)
      exact (hcard_le_M t htS).trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos 8) hden)
    calc
      ∑ t ∈ S_big, ((Q t).card : E) ≤ ∑ _t ∈ S_big, (10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 8) :=
        sum_le_sum hterm
      _ = (S_big.card : E) * (10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 8) := by simp
      _ ≤ (P : E) ^ 4 * (10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 8) := by
        have h1 : (S_big.card : E) ≤ ((PrimeQuads P).card : E) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_le_card hS_sub)
        exact mul_le_mul_of_nonneg_right (h1.trans (card_primeQuads_le P)) (by positivity)
      _ = 10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 := by field_simp [hP_pos.ne']
  -- On S_small: M_of t < P^2 forces A_of t != 0 and |Q t| * |A_of t| <= 4 * 10^8 * H^3
  have hA_ne_small : ∀ t ∈ S_small, A_of t ≠ 0 := by
    intro t ht hA0
    rcases mem_filter.mp ht with ⟨htS, hMlt⟩
    push Not at hMlt
    have ht_pr := hS_sub htS
    have hfl := mem_filter.mp ht_pr
    rcases hfl.2 with ⟨hp1_pr, hp2_pr, hp3_pr, hp4_pr, h12, h13, h14, _, _, _⟩
    have hns := hnorm_spec t htS
    have hp1_ge : P ≤ t.1 := (Finset.mem_Ico.mp (mem_product.mp hfl.1).1).1
    have hd1 : (t.1 : ℤ) ^ 2 ∣ (normOf t).1 * ((t.2.1 : ℤ) ^ 2 * (t.2.2.1 : ℤ) ^ 2 * (t.2.2.2 : ℤ) ^ 2) := by
      refine ⟨-((normOf t).2.1 * (t.2.2.1 : ℤ) ^ 2 * (t.2.2.2 : ℤ) ^ 2 +
        (normOf t).2.2.1 * (t.2.1 : ℤ) ^ 2 * (t.2.2.2 : ℤ) ^ 2 +
        (normOf t).2.2.2 * (t.2.1 : ℤ) ^ 2 * (t.2.2.1 : ℤ) ^ 2), ?_⟩
      dsimp [A_of] at hA0; linarith
    have hcop2 : IsCoprime ((t.1 : ℤ) ^ 2) ((t.2.1 : ℤ) ^ 2) :=
      ((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp1_pr hp2_pr).mpr h12)).pow_left).pow_right
    have hcop3 : IsCoprime ((t.1 : ℤ) ^ 2) ((t.2.2.1 : ℤ) ^ 2) :=
      ((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp1_pr hp3_pr).mpr h13)).pow_left).pow_right
    have hcop4 : IsCoprime ((t.1 : ℤ) ^ 2) ((t.2.2.2 : ℤ) ^ 2) :=
      ((Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp1_pr hp4_pr).mpr h14)).pow_left).pow_right
    have hd_a1 : (t.1 : ℤ) ^ 2 ∣ (normOf t).1 :=
      ((hcop2.mul_right hcop3).mul_right hcop4).dvd_of_dvd_mul_right hd1
    have hle : (t.1 : ℤ) ^ 2 ≤ M_of t := Int.le_of_dvd (abs_pos.mpr hns.2.2.1) (int_dvd_abs hd_a1)
    have hPsq : (P : ℤ) ^ 2 ≤ (t.1 : ℤ) ^ 2 := by nlinarith
    omega
  have hQA_le : ∀ t ∈ S_small, ((Q t).card : E) * |(A_of t : E)| ≤ 4 * 10 ^ 8 * (H : E) ^ 3 := by
    intro t ht
    have htS : t ∈ S := (mem_filter.mp ht).1
    have hns := hnorm_spec t htS
    have hMpos : (0 : E) < (M_of t : E) := by exact_mod_cast abs_pos.mpr hns.2.2.1
    have hc := hcard_le_M t htS
    have hA := hA_le t htS
    have hmul := mul_le_mul hc hA (abs_nonneg _) (by positivity)
    have hrew : (10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * (M_of t : E))) *
        (3072 * (M_of t : E) * (H : E) * (P : E) ^ 6 / (N : E)) = 3072 * 10 ^ 5 * (H : E) ^ 3 := by
      field_simp [hN_pos.ne', hP_pos.ne', hMpos.ne']
    rw [hrew] at hmul
    nlinarith [pow_pos hH_pos 3]
  -- Dyadic layers on S_small by |Q t|
  let Kmax : ℕ := 4 * 10 ^ 8 * H ^ 3 + 1
  let B_log : ℕ := Nat.log 2 Kmax + 2
  let layer : ℕ → Finset QuadN := fun j =>
    S_small.filter (fun t => 2 ^ j ≤ (Q t).card ∧ (Q t).card < 2 ^ (j + 1))
  have hsmall_layers : ∑ t ∈ S_small, ((Q t).card : E) ≤ ∑ j ∈ Finset.range B_log, (2 * (2 : E) ^ j * ((layer j).card : E)) := by
    have hcov : S_small = (Finset.range B_log).biUnion layer := by
      ext t; simp only [Finset.mem_biUnion, Finset.mem_range, layer, mem_filter]; constructor
      · intro ht
        have htS : t ∈ S := (mem_filter.mp ht).1
        obtain ⟨w1, hw1, _⟩ := hQ_rk3 t htS
        have hpos : 1 ≤ (Q t).card := Finset.card_pos.mpr ⟨w1, hw1⟩
        have hAne : A_of t ≠ 0 := hA_ne_small t ht
        have hAge1 : (1 : E) ≤ |(A_of t : E)| := by exact_mod_cast Int.one_le_abs hAne
        have hcle : ((Q t).card : E) ≤ 4 * 10 ^ 8 * (H : E) ^ 3 := by
          have := hQA_le t ht
          nlinarith [Nat.cast_nonneg (α := E) (Q t).card]
        have hcnat : (Q t).card ≤ Kmax := by
          have : (Q t).card ≤ 4 * 10 ^ 8 * H ^ 3 := by exact_mod_cast hcle
          dsimp [Kmax]; omega
        let j := Nat.log 2 (Q t).card
        refine ⟨j, ?_, ht, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
        have := Nat.log_mono_right (b := 2) hcnat; dsimp [B_log]; omega
      · rintro ⟨_, _, ht, _, _⟩; exact ht
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range B_log) : Set ℕ) layer := by
      intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
      have h1 := (mem_filter.mp ht1).2; have h2 := (mem_filter.mp ht2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      · have : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    rw [hcov, Finset.sum_biUnion hdisj]; apply sum_le_sum; intro j _
    calc
      ∑ t ∈ layer j, ((Q t).card : E) ≤ ∑ _t ∈ layer j, (2 * (2 : E) ^ j) := by
        apply sum_le_sum; intro t ht
        have hlt : (Q t).card ≤ 2 ^ (j + 1) := (mem_filter.mp ht).2.2.le
        have : ((Q t).card : E) ≤ (2 : E) ^ (j + 1) := by exact_mod_cast hlt
        rw [pow_succ'] at this; linarith
      _ = 2 * (2 : E) ^ j * ((layer j).card : E) := by simp; ring
  have hlayer_triv : ∀ j, ((layer j).card : E) ≤ (P : E) ^ 4 := fun j => by
    have hnat : (layer j).card ≤ (PrimeQuads P).card :=
      ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (Finset.card_le_card hS_sub)
    exact (by exact_mod_cast hnat : ((layer j).card : E) ≤ ((PrimeQuads P).card : E)).trans (card_primeQuads_le P)
  have hlayer_bd : ∀ j, ((layer j).card : E) ≤ 4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / ((P : E) ^ 3 * ((2 : E) ^ j) ^ 2) := by
    intro j
    let K : E := (2 : E) ^ j
    have hK_pos : (0 : E) < K := by positivity
    let Mmax : ℕ := ⌊10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * K)⌋₊
    let Amax : ℕ := ⌊4 * 10 ^ 8 * (H : E) ^ 3 / K⌋₊
    by_cases hMA0 : Mmax = 0 ∨ Amax = 0
    · have hemp : layer j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
        rcases mem_filter.mp ht with ⟨ht_sm, hge, _⟩
        have htS : t ∈ S := (mem_filter.mp ht_sm).1
        have hK_le : K ≤ ((Q t).card : E) := by dsimp [K]; exact_mod_cast hge
        have hns := hnorm_spec t htS
        rcases hMA0 with hM0 | hA0
        · have hlt1 : 10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * K) < 1 := Nat.floor_eq_zero.mp hM0
          have hMge1 : (1 : E) ≤ (M_of t : E) := by exact_mod_cast Int.one_le_abs hns.2.2.1
          have h1 := hK_le.trans (hcard_le_M t htS)
          rw [le_div_iff₀ (by positivity)] at h1
          have h2 : (M_of t : E) ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * K) := by
            rw [le_div_iff₀ (by positivity)]
            calc (M_of t : E) * ((P : E) ^ 6 * K) = K * ((P : E) ^ 6 * (M_of t : E)) := by ring
              _ ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 := h1
          linarith
        · have hlt1 : 4 * 10 ^ 8 * (H : E) ^ 3 / K < 1 := Nat.floor_eq_zero.mp hA0
          have hAge1 : (1 : E) ≤ |(A_of t : E)| := by exact_mod_cast Int.one_le_abs (hA_ne_small t ht_sm)
          have h1 := hQA_le t ht_sm
          have h2 : K * |(A_of t : E)| ≤ 4 * 10 ^ 8 * (H : E) ^ 3 :=
            (mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)).trans h1
          have h3 : |(A_of t : E)| ≤ 4 * 10 ^ 8 * (H : E) ^ 3 / K := by
            rw [le_div_iff₀ hK_pos, mul_comm]; exact h2
          linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · push Not at hMA0
      have hMmax_pos : 1 ≤ Mmax := Nat.pos_of_ne_zero hMA0.1
      have hAmax_pos : 1 ≤ Amax := Nat.pos_of_ne_zero hMA0.2
      have hMmax_le : (Mmax : E) ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * K) := Nat.floor_le (by positivity)
      have hAmax_le : (Amax : E) ≤ 4 * 10 ^ 8 * (H : E) ^ 3 / K := Nat.floor_le (by positivity)
      let key : QuadN → ℕ × ℕ × ℕ × ℤ × ℤ := fun t => (t.1, t.2.1, t.2.2.1, (normOf t).1, A_of t)
      let Kset := (Finset.Ico P (2 * P)) ×ˢ (Finset.Ico P (2 * P)) ×ˢ (Finset.Ico P (2 * P)) ×ˢ
        ((Finset.Icc (-(Mmax : ℤ)) (Mmax : ℤ)).erase 0) ×ˢ
        ((Finset.Icc (-(Amax : ℤ)) (Amax : ℤ)).erase 0)
      have hkey_in : ∀ t ∈ layer j, key t ∈ Kset := by
        intro t ht
        rcases mem_filter.mp ht with ⟨ht_sm, hge, _⟩
        have htS : t ∈ S := (mem_filter.mp ht_sm).1
        have ht_pr := hS_sub htS
        have hfl := (mem_filter.mp ht_pr).1
        have hns := hnorm_spec t htS
        have hK_le : K ≤ ((Q t).card : E) := by dsimp [K]; exact_mod_cast hge
        have hM_le : (M_of t : E) ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * K) := by
          have h1 := hK_le.trans (hcard_le_M t htS)
          have hMpos : (0 : E) < (M_of t : E) := by exact_mod_cast abs_pos.mpr hns.2.2.1
          rw [le_div_iff₀ (by positivity)] at h1
          rw [le_div_iff₀ (by positivity)]
          calc (M_of t : E) * ((P : E) ^ 6 * K) = K * ((P : E) ^ 6 * (M_of t : E)) := by ring
            _ ≤ 10 ^ 5 * (N : E) * (H : E) ^ 2 := h1
        have hA_le' : |(A_of t : E)| ≤ 4 * 10 ^ 8 * (H : E) ^ 3 / K := by
          have h1 := (mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)).trans (hQA_le t ht_sm)
          rw [le_div_iff₀ hK_pos, mul_comm]; exact h1
        have hM_nat : M_of t ≤ (Mmax : ℤ) := by
          have hnn : (0 : ℤ) ≤ M_of t := abs_nonneg _
          have hcast : ((M_of t).toNat : E) = (M_of t : E) := by exact_mod_cast Int.toNat_of_nonneg hnn
          have h2 : (M_of t).toNat ≤ Mmax := Nat.le_floor (by rw [hcast]; exact hM_le)
          omega
        have hA_nat : |A_of t| ≤ (Amax : ℤ) := by
          have hnn : (0 : ℤ) ≤ |A_of t| := abs_nonneg _
          have hcast : ((|A_of t|).toNat : E) = |(A_of t : E)| := by
            have h1 : ((|A_of t|).toNat : E) = ((|A_of t| : ℤ) : E) := by exact_mod_cast Int.toNat_of_nonneg hnn
            rw [h1]; exact Int.cast_abs
          have h2 : (|A_of t|).toNat ≤ Amax := Nat.le_floor (by rw [hcast]; exact hA_le')
          omega
        simp only [Kset, key, mem_product, mem_erase, Finset.mem_Icc]
        exact ⟨(mem_product.mp hfl).1, (mem_product.mp (mem_product.mp hfl).2).1,
          (mem_product.mp (mem_product.mp (mem_product.mp hfl).2).2).1,
          ⟨hns.2.2.1, abs_le.mp hM_nat⟩, ⟨hA_ne_small t ht_sm, abs_le.mp hA_nat⟩⟩
      have hfib : ∀ w ∈ Kset, ((layer j).filter (fun t => key t = w)).card ≤ 2 := by
        intro w hw
        let F := (layer j).filter (fun t => key t = w)
        by_cases hne : F.Nonempty
        · rcases hne with ⟨t0, ht0⟩
          have ht0_lk := (mem_filter.mp ht0).1
          have hkw0 := (mem_filter.mp ht0).2
          have ht0_sm := (mem_filter.mp ht0_lk).1
          have ht0_pr := hS_sub (mem_filter.mp ht0_sm).1
          have hfl0 := mem_filter.mp ht0_pr
          rcases hfl0.2 with ⟨hp1_0, hp2_0, hp3_0, _, h12_0, h13_0, _, _, _, _⟩
          have hw1 : w.1 = t0.1 := congrArg Prod.fst hkw0.symm
          have hw2 : w.2.1 = t0.2.1 := congrArg (fun x => x.2.1) hkw0.symm
          have hw3 : w.2.2.1 = t0.2.2.1 := congrArg (fun x => x.2.2.1) hkw0.symm
          have hw4 : w.2.2.2.1 = (normOf t0).1 := congrArg (fun x => x.2.2.2.1) hkw0.symm
          have hp1_ico : w.1 ∈ Finset.Ico P (2 * P) := (mem_product.mp hw).1
          have hp1_pr : Nat.Prime w.1 := hw1 ▸ hp1_0
          have hp2_pr : Nat.Prime w.2.1 := hw2 ▸ hp2_0
          have hp3_pr : Nat.Prime w.2.2.1 := hw3 ▸ hp3_0
          have h12 : w.1 ≠ w.2.1 := by rw [hw1, hw2]; exact h12_0
          have h13 : w.1 ≠ w.2.2.1 := by rw [hw1, hw3]; exact h13_0
          have ha1_ne : w.2.2.2.1 ≠ 0 := (mem_erase.mp (mem_product.mp (mem_product.mp (mem_product.mp (mem_product.mp hw).2).2).2).1).1
          have ha1_lt : |w.2.2.2.1| < (P : ℤ) ^ 2 := by
            rw [hw4]; exact lt_of_not_ge (mem_filter.mp ht0_sm).2
          have hinj : Set.InjOn (fun t : QuadN => t.2.2.2) F := by
            intro t1 ht1 t2 ht2 heq
            have hk : key t1 = key t2 := (mem_filter.mp ht1).2.trans (mem_filter.mp ht2).2.symm
            rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩
            simp only [key, Prod.mk.injEq] at hk heq ⊢
            exact ⟨hk.1, hk.2.1, hk.2.2.1, heq⟩
          have hsub : F.image (fun t => t.2.2.2) ⊆
              (Finset.Ico P (2 * P)).filter (fun p4 =>
                Nat.Prime p4 ∧ p4 ≠ w.1 ∧
                  ((w.1 : ℤ) ^ 2 ∣ w.2.2.2.1 * (w.2.1 : ℤ) ^ 2 * (w.2.2.1 : ℤ) ^ 2 * (p4 : ℤ) ^ 2 - w.2.2.2.2)) := by
            intro p4 hp4
            rcases Finset.mem_image.mp hp4 with ⟨t, htF, rfl⟩
            rcases mem_filter.mp htF with ⟨ht_lk, hkw⟩
            have ht_pr := hS_sub (mem_filter.mp (mem_filter.mp ht_lk).1).1
            have hfl := mem_filter.mp ht_pr
            rcases hfl.2 with ⟨_, _, _, hp4_t, _, _, h14_t, _, _, _⟩
            have h1 : t.1 = w.1 := congrArg Prod.fst hkw
            have h2 : t.2.1 = w.2.1 := congrArg (fun x => x.2.1) hkw
            have h3 : t.2.2.1 = w.2.2.1 := congrArg (fun x => x.2.2.1) hkw
            have h4 : (normOf t).1 = w.2.2.2.1 := congrArg (fun x => x.2.2.2.1) hkw
            have h5 : A_of t = w.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hkw
            refine mem_filter.mpr ⟨(mem_product.mp (mem_product.mp (mem_product.mp hfl.1).2).2).2,
              hp4_t, by rw [← h1]; exact h14_t.symm, ?_⟩
            refine ⟨-((normOf t).2.1 * (t.2.2.1 : ℤ) ^ 2 * (t.2.2.2 : ℤ) ^ 2 +
              (normOf t).2.2.1 * (t.2.1 : ℤ) ^ 2 * (t.2.2.2 : ℤ) ^ 2 +
              (normOf t).2.2.2 * (t.2.1 : ℤ) ^ 2 * (t.2.2.1 : ℤ) ^ 2), ?_⟩
            rw [← h1, ← h2, ← h3, ← h4, ← h5]; dsimp [A_of]; ring
          calc
            F.card = (F.image (fun t => t.2.2.2)).card := (Finset.card_image_iff.mpr hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
            _ ≤ 2 := card_filter_sq_congr_prime_sq_le_two_3 (by omega) hp1_ico hp1_pr hp2_pr hp3_pr h12 h13 ha1_ne ha1_lt
        · change F.card ≤ 2; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
      have hpart : (layer j).card = ∑ w ∈ Kset, ((layer j).filter (fun t => key t = w)).card := by
        rw [← card_biUnion]
        · congr 1; ext t; simp only [Finset.mem_biUnion, mem_filter]; constructor
          · intro ht; exact ⟨key t, hkey_in t ht, ht, rfl⟩
          · rintro ⟨_, _, ht, _⟩; exact ht
        · intro w1 _ w2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hKset_card : (Kset.card : E) ≤ 4 * (P : E) ^ 3 * (Mmax : E) * (Amax : E) := by
        have herase : ∀ m : ℕ, 1 ≤ m → ((Finset.Icc (-(m : ℤ)) (m : ℤ)).erase 0).card = 2 * m := by
          intro m hm; rw [card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]; omega
        have h1 : Kset.card = P * (P * (P * ((2 * Mmax) * (2 * Amax)))) := by
          simp only [Kset, Finset.card_product, Nat.card_Ico, herase Mmax hMmax_pos, herase Amax hAmax_pos]
          have h2P : 2 * P - P = P := by omega
          rw [h2P]
        have h2 : Kset.card = 4 * P ^ 3 * Mmax * Amax := by rw [h1]; ring
        exact_mod_cast h2.le
      have htot : ((layer j).card : E) ≤ (Kset.card : E) * 2 := by
        rw [hpart, Nat.cast_sum]
        calc _ ≤ ∑ _w ∈ Kset, (2 : E) := sum_le_sum (fun w hw => by exact_mod_cast hfib w hw)
          _ = _ := by simp
      calc
        ((layer j).card : E) ≤ (Kset.card : E) * 2 := htot
        _ ≤ (4 * (P : E) ^ 3 * (Mmax : E) * (Amax : E)) * 2 := mul_le_mul_of_nonneg_right hKset_card (by norm_num)
        _ = 8 * (P : E) ^ 3 * (Mmax : E) * (Amax : E) := by ring
        _ ≤ 8 * (P : E) ^ 3 * (10 ^ 5 * (N : E) * (H : E) ^ 2 / ((P : E) ^ 6 * K)) *
            (4 * 10 ^ 8 * (H : E) ^ 3 / K) := by gcongr
        _ = (32 * 10 ^ 13 : E) * ((N : E) * (H : E) ^ 5 / ((P : E) ^ 3 * K ^ 2)) := by
          field_simp [hP_pos.ne', hK_pos.ne']; ring
        _ ≤ (4 * 10 ^ 14 : E) * ((N : E) * (H : E) ^ 5 / ((P : E) ^ 3 * K ^ 2)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / ((P : E) ^ 3 * K ^ 2) := by ring
  have hsmall : ∑ t ∈ S_small, ((Q t).card : E) ≤
      2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
    have hsum := sum_dyadic_min_le B_log (U := (P : E) ^ 4)
      (V := 4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3) (by positivity) (by positivity)
    have hterm : ∀ j ∈ Finset.range B_log, 2 * (2 : E) ^ j * ((layer j).card : E) ≤
        2 * min ((2 : E) ^ j * (P : E) ^ 4)
          (4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3 / (2 : E) ^ j) := by
      intro j _
      have h1 : (2 : E) ^ j * ((layer j).card : E) ≤ (2 : E) ^ j * (P : E) ^ 4 :=
        mul_le_mul_of_nonneg_left (hlayer_triv j) (by positivity)
      have h2 : (2 : E) ^ j * ((layer j).card : E) ≤
          4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3 / (2 : E) ^ j := by
        have h := mul_le_mul_of_nonneg_left (hlayer_bd j) (by positivity : (0 : E) ≤ (2 : E) ^ j)
        have hrew : (2 : E) ^ j * (4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / ((P : E) ^ 3 * ((2 : E) ^ j) ^ 2)) =
            4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3 / (2 : E) ^ j := by
          field_simp [pow_ne_zero j (by norm_num : (2 : E) ≠ 0)]
        linarith
      linarith [le_min h1 h2]
    have hle1 : ∑ t ∈ S_small, ((Q t).card : E) ≤
        8 * ((P : E) ^ 4 * (4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3)) ^ (1 / 2 : E) := by
      calc
        _ ≤ ∑ j ∈ Finset.range B_log, (2 * (2 : E) ^ j * ((layer j).card : E)) := hsmall_layers
        _ ≤ ∑ j ∈ Finset.range B_log, (2 * min ((2 : E) ^ j * (P : E) ^ 4)
            (4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3 / (2 : E) ^ j)) := sum_le_sum hterm
        _ = 2 * ∑ j ∈ Finset.range B_log, min ((2 : E) ^ j * (P : E) ^ 4)
            (4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3 / (2 : E) ^ j) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (4 * ((P : E) ^ 4 * (4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3)) ^ (1 / 2 : E)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = _ := by ring
    have hsimp : ((P : E) ^ 4 * (4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3)) ^ (1 / 2 : E) ≤
        2 * 10 ^ 7 * ((N : E) ^ (1 / 2 : E) * ((H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E))) := by
      have hrew : (P : E) ^ 4 * (4 * 10 ^ 14 * (N : E) * (H : E) ^ 5 / (P : E) ^ 3) =
          (4 * 10 ^ 14 : E) * ((N : E) * ((H : E) ^ 5 * (P : E))) := by
        field_simp [hP_pos.ne']
      rw [hrew, mul_rpow (by positivity) (by positivity), mul_rpow hN_pos.le (by positivity),
        mul_rpow (by positivity) hP_pos.le, ← rpow_natCast (H : E) 5, ← rpow_mul hH_pos.le]
      have h5half : (5 : E) * (1 / 2 : E) = 5 / 2 := by norm_num
      push_cast; rw [h5half]
      have hc : (4 * 10 ^ 14 : E) ^ (1 / 2 : E) ≤ 2 * 10 ^ 7 := by
        have hle : (4 * 10 ^ 14 : E) ≤ (2 * 10 ^ 7 : E) ^ 2 := by norm_num
        have hrp := rpow_le_rpow (by positivity) hle (by norm_num : (0 : E) ≤ 1 / 2)
        rw [← rpow_natCast (2 * 10 ^ 7 : E) 2, ← rpow_mul (by positivity)] at hrp
        have h21 : ((2 : ℕ) : E) * (1 / 2 : E) = 1 := by norm_num
        rw [h21, rpow_one] at hrp; exact hrp
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    calc
      ∑ t ∈ S_small, ((Q t).card : E)
          ≤ 8 * (2 * 10 ^ 7 * ((N : E) ^ (1 / 2 : E) * ((H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E)))) :=
        hle1.trans (mul_le_mul_of_nonneg_left hsimp (by norm_num))
      _ = 16 * 10 ^ 7 * ((N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E)) := by ring
      _ ≤ 2 * 10 ^ 8 * ((N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by ring
  linarith

-- Primitive normal vector for an OctRank3 fiber
private lemma oct_rank3_normal {Q : Finset QuadN} (hrk3 : OctRank3 Q) :
    ∃ a : V4Z,
      Int.gcd (Int.gcd (Int.gcd a.1 a.2.1 : ℤ) a.2.2.1 : ℤ) a.2.2.2 = 1 ∧
      (∀ q ∈ Q, a.1 * (q.1 : ℤ) + a.2.1 * (q.2.1 : ℤ) + a.2.2.1 * (q.2.2.1 : ℤ) + a.2.2.2 * (q.2.2.2 : ℤ) = 0) ∧
      (a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2.1 ≠ 0 ∨ a.2.2.2 ≠ 0) := by
  rcases hrk3 with ⟨hno4, w1, hw1, w2, hw2, w3, hw3, hcross⟩
  let c := cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad w3)
  have hc_ne : c.1 ≠ 0 ∨ c.2.1 ≠ 0 ∨ c.2.2.1 ≠ 0 ∨ c.2.2.2 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hcross
    exact Prod.ext hall.1 (Prod.ext hall.2.1 (Prod.ext hall.2.2.1 hall.2.2.2))
  let g12 : ℕ := Int.gcd c.1 c.2.1
  let g123 : ℕ := Int.gcd (g12 : ℤ) c.2.2.1
  let gN : ℕ := Int.gcd (g123 : ℤ) c.2.2.2
  let g : ℤ := (gN : ℤ)
  have hgN_pos : 0 < gN := by
    apply Nat.pos_of_ne_zero; intro h0
    have h4 : c.2.2.2 = 0 := (Int.gcd_eq_zero_iff.mp h0).2
    have h123 : g123 = 0 := by have := (Int.gcd_eq_zero_iff.mp h0).1; omega
    have h3 : c.2.2.1 = 0 := (Int.gcd_eq_zero_iff.mp h123).2
    have h12 : g12 = 0 := by have := (Int.gcd_eq_zero_iff.mp h123).1; omega
    have h1 : c.1 = 0 := (Int.gcd_eq_zero_iff.mp h12).1
    have h2 : c.2.1 = 0 := (Int.gcd_eq_zero_iff.mp h12).2
    rcases hc_ne with h | h | h | h <;> contradiction
  have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast hgN_pos
  have hd123 : g ∣ (g123 : ℤ) := Int.gcd_dvd_left (g123 : ℤ) c.2.2.2
  have hd12 : g ∣ (g12 : ℤ) := hd123.trans (Int.gcd_dvd_left (g12 : ℤ) c.2.2.1)
  have hg_dvd1 : g ∣ c.1 := hd12.trans (Int.gcd_dvd_left c.1 c.2.1)
  have hg_dvd2 : g ∣ c.2.1 := hd12.trans (Int.gcd_dvd_right c.1 c.2.1)
  have hg_dvd3 : g ∣ c.2.2.1 := hd123.trans (Int.gcd_dvd_right (g12 : ℤ) c.2.2.1)
  have hg_dvd4 : g ∣ c.2.2.2 := Int.gcd_dvd_right (g123 : ℤ) c.2.2.2
  let a : V4Z := (c.1 / g, c.2.1 / g, c.2.2.1 / g, c.2.2.2 / g)
  have ha1 : g * a.1 = c.1 := Int.mul_ediv_cancel' hg_dvd1
  have ha2 : g * a.2.1 = c.2.1 := Int.mul_ediv_cancel' hg_dvd2
  have ha3 : g * a.2.2.1 = c.2.2.1 := Int.mul_ediv_cancel' hg_dvd3
  have ha4 : g * a.2.2.2 = c.2.2.2 := Int.mul_ediv_cancel' hg_dvd4
  have ha_ne : a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2.1 ≠ 0 ∨ a.2.2.2 ≠ 0 := by
    rcases hc_ne with h | h | h | h
    · left; intro h0; rw [h0, mul_zero] at ha1; exact h ha1.symm
    · right; left; intro h0; rw [h0, mul_zero] at ha2; exact h ha2.symm
    · right; right; left; intro h0; rw [h0, mul_zero] at ha3; exact h ha3.symm
    · right; right; right; intro h0; rw [h0, mul_zero] at ha4; exact h ha4.symm
  have hprim : Int.gcd (Int.gcd (Int.gcd a.1 a.2.1 : ℤ) a.2.2.1 : ℤ) a.2.2.2 = 1 := by
    set d := Int.gcd (Int.gcd (Int.gcd a.1 a.2.1 : ℤ) a.2.2.1 : ℤ) a.2.2.2
    have hd_pos : 0 < d := by
      apply Nat.pos_of_ne_zero; intro h0
      have h4 : a.2.2.2 = 0 := (Int.gcd_eq_zero_iff.mp h0).2
      have h123 : Int.gcd (Int.gcd a.1 a.2.1 : ℤ) a.2.2.1 = 0 := by have := (Int.gcd_eq_zero_iff.mp h0).1; omega
      have h3 : a.2.2.1 = 0 := (Int.gcd_eq_zero_iff.mp h123).2
      have h12 : Int.gcd a.1 a.2.1 = 0 := by have := (Int.gcd_eq_zero_iff.mp h123).1; omega
      have h1 : a.1 = 0 := (Int.gcd_eq_zero_iff.mp h12).1
      have h2 : a.2.1 = 0 := (Int.gcd_eq_zero_iff.mp h12).2
      rcases ha_ne with h | h | h | h <;> contradiction
    have hd_d123 : (d : ℤ) ∣ (Int.gcd (Int.gcd a.1 a.2.1 : ℤ) a.2.2.1 : ℤ) := Int.gcd_dvd_left _ _
    have hd_d12 : (d : ℤ) ∣ (Int.gcd a.1 a.2.1 : ℤ) := hd_d123.trans (Int.gcd_dvd_left _ _)
    have hd1 : (d : ℤ) ∣ a.1 := hd_d12.trans (Int.gcd_dvd_left _ _)
    have hd2 : (d : ℤ) ∣ a.2.1 := hd_d12.trans (Int.gcd_dvd_right _ _)
    have hd3 : (d : ℤ) ∣ a.2.2.1 := hd_d123.trans (Int.gcd_dvd_right _ _)
    have hd4 : (d : ℤ) ∣ a.2.2.2 := Int.gcd_dvd_right _ _
    have hgd1 : ((gN * d : ℕ) : ℤ) ∣ c.1 := by push_cast; exact ha1 ▸ mul_dvd_mul_left g hd1
    have hgd2 : ((gN * d : ℕ) : ℤ) ∣ c.2.1 := by push_cast; exact ha2 ▸ mul_dvd_mul_left g hd2
    have hgd3 : ((gN * d : ℕ) : ℤ) ∣ c.2.2.1 := by push_cast; exact ha3 ▸ mul_dvd_mul_left g hd3
    have hgd4 : ((gN * d : ℕ) : ℤ) ∣ c.2.2.2 := by push_cast; exact ha4 ▸ mul_dvd_mul_left g hd4
    have hgd12 : ((gN * d : ℕ) : ℤ) ∣ (g12 : ℤ) := Int.ofNat_dvd.mpr (Int.dvd_gcd hgd1 hgd2)
    have hgd123 : ((gN * d : ℕ) : ℤ) ∣ (g123 : ℤ) := Int.ofNat_dvd.mpr (Int.dvd_gcd hgd12 hgd3)
    have hgdN : gN * d ∣ gN := Int.dvd_gcd hgd123 hgd4
    have hle : gN * d ≤ gN := Nat.le_of_dvd hgN_pos hgdN
    nlinarith
  have hplane : ∀ q ∈ Q, a.1 * (q.1 : ℤ) + a.2.1 * (q.2.1 : ℤ) + a.2.2.1 * (q.2.2.1 : ℤ) + a.2.2.2 * (q.2.2.2 : ℤ) = 0 := by
    intro q hq
    have hdet0 : det4 (toIntQuad q) (toIntQuad w1) (toIntQuad w2) (toIntQuad w3) = 0 := by
      by_contra hne; exact hno4 ⟨q, hq, w1, hw1, w2, hw2, w3, hw3, hne⟩
    have hdot : c.1 * (q.1 : ℤ) + c.2.1 * (q.2.1 : ℤ) + c.2.2.1 * (q.2.2.1 : ℤ) + c.2.2.2 * (q.2.2.2 : ℤ) = 0 := by
      rw [det4_eq_dot_cross4] at hdet0; dsimp [toIntQuad, c] at hdet0 ⊢; linarith
    have hmul : g * (a.1 * (q.1 : ℤ) + a.2.1 * (q.2.1 : ℤ) + a.2.2.1 * (q.2.2.1 : ℤ) + a.2.2.2 * (q.2.2.2 : ℤ)) = 0 := by
      linear_combination (q.1 : ℤ) * ha1 + (q.2.1 : ℤ) * ha2 + (q.2.2.1 : ℤ) * ha3 + (q.2.2.2 : ℤ) * ha4 + hdot
    exact (mul_eq_zero.mp hmul).resolve_left hg_pos.ne'
  exact ⟨a, hprim, hplane, ha_ne⟩

private lemma gcd4_swap12 (a1 a2 a3 a4 : ℤ)
    (h : Int.gcd (Int.gcd (Int.gcd a1 a2 : ℤ) a3 : ℤ) a4 = 1) :
    Int.gcd (Int.gcd (Int.gcd a2 a1 : ℤ) a3 : ℤ) a4 = 1 := by
  rw [Int.gcd_comm a2 a1]; exact h

private lemma gcd4_swap13 (a1 a2 a3 a4 : ℤ)
    (h : Int.gcd (Int.gcd (Int.gcd a1 a2 : ℤ) a3 : ℤ) a4 = 1) :
    Int.gcd (Int.gcd (Int.gcd a3 a2 : ℤ) a1 : ℤ) a4 = 1 := by
  set d := Int.gcd (Int.gcd (Int.gcd a3 a2 : ℤ) a1 : ℤ) a4
  have h123 : (d : ℤ) ∣ (Int.gcd (Int.gcd a3 a2 : ℤ) a1 : ℤ) := Int.gcd_dvd_left _ _
  have h12 : (d : ℤ) ∣ (Int.gcd a3 a2 : ℤ) := h123.trans (Int.gcd_dvd_left _ _)
  have hd3 : (d : ℤ) ∣ a3 := h12.trans (Int.gcd_dvd_left _ _)
  have hd2 : (d : ℤ) ∣ a2 := h12.trans (Int.gcd_dvd_right _ _)
  have hd1 : (d : ℤ) ∣ a1 := h123.trans (Int.gcd_dvd_right _ _)
  have hd4 : (d : ℤ) ∣ a4 := Int.gcd_dvd_right _ _
  have g12 : (d : ℤ) ∣ (Int.gcd a1 a2 : ℤ) := Int.ofNat_dvd.mpr (Int.dvd_gcd hd1 hd2)
  have g123 : (d : ℤ) ∣ (Int.gcd (Int.gcd a1 a2 : ℤ) a3 : ℤ) := Int.ofNat_dvd.mpr (Int.dvd_gcd g12 hd3)
  have gd1 : d ∣ 1 := by have := Int.dvd_gcd g123 hd4; rwa [h] at this
  exact Nat.eq_one_of_dvd_one gd1

private lemma gcd4_swap14 (a1 a2 a3 a4 : ℤ)
    (h : Int.gcd (Int.gcd (Int.gcd a1 a2 : ℤ) a3 : ℤ) a4 = 1) :
    Int.gcd (Int.gcd (Int.gcd a4 a2 : ℤ) a3 : ℤ) a1 = 1 := by
  set d := Int.gcd (Int.gcd (Int.gcd a4 a2 : ℤ) a3 : ℤ) a1
  have h123 : (d : ℤ) ∣ (Int.gcd (Int.gcd a4 a2 : ℤ) a3 : ℤ) := Int.gcd_dvd_left _ _
  have h12 : (d : ℤ) ∣ (Int.gcd a4 a2 : ℤ) := h123.trans (Int.gcd_dvd_left _ _)
  have hd4 : (d : ℤ) ∣ a4 := h12.trans (Int.gcd_dvd_left _ _)
  have hd2 : (d : ℤ) ∣ a2 := h12.trans (Int.gcd_dvd_right _ _)
  have hd3 : (d : ℤ) ∣ a3 := h123.trans (Int.gcd_dvd_right _ _)
  have hd1 : (d : ℤ) ∣ a1 := Int.gcd_dvd_right _ _
  have g12 : (d : ℤ) ∣ (Int.gcd a1 a2 : ℤ) := Int.ofNat_dvd.mpr (Int.dvd_gcd hd1 hd2)
  have g123 : (d : ℤ) ∣ (Int.gcd (Int.gcd a1 a2 : ℤ) a3 : ℤ) := Int.ofNat_dvd.mpr (Int.dvd_gcd g12 hd3)
  have gd1 : d ∣ 1 := by have := Int.dvd_gcd g123 hd4; rwa [h] at this
  exact Nat.eq_one_of_dvd_one gd1

-- Full OctRank3 bound combining all 4 coordinate permutations
lemma sum_oct_rank3_le {N H P D D' : ℕ} (hN : 8 ≤ N) (hH : 1 ≤ H) (hHN : 4 * H ≤ N) (hP : 4 ≤ P) :
    (∑ t ∈ (PrimeQuads P).filter (fun t => OctRank3 (octupleFiber N H P D D' t)),
      ((octupleFiber N H P D D' t).card : E)) ≤
      4 * 10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
      8 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
  classical
  let R3 := (PrimeQuads P).filter (fun t => OctRank3 (octupleFiber N H P D D' t))
  have hex : ∀ t ∈ R3, ∃ a : V4Z,
      Int.gcd (Int.gcd (Int.gcd a.1 a.2.1 : ℤ) a.2.2.1 : ℤ) a.2.2.2 = 1 ∧
      (∀ q ∈ octupleFiber N H P D D' t, a.1 * (q.1 : ℤ) + a.2.1 * (q.2.1 : ℤ) +
        a.2.2.1 * (q.2.2.1 : ℤ) + a.2.2.2 * (q.2.2.2 : ℤ) = 0) ∧
      (a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2.1 ≠ 0 ∨ a.2.2.2 ≠ 0) :=
    fun t ht => oct_rank3_normal (mem_filter.mp ht).2
  let aOf : QuadN → V4Z := fun t => if h : t ∈ R3 then Classical.choose (hex t h) else (1, 0, 0, 0)
  have haOf : ∀ t ∈ R3,
      Int.gcd (Int.gcd (Int.gcd (aOf t).1 (aOf t).2.1 : ℤ) (aOf t).2.2.1 : ℤ) (aOf t).2.2.2 = 1 ∧
      (∀ q ∈ octupleFiber N H P D D' t, (aOf t).1 * (q.1 : ℤ) + (aOf t).2.1 * (q.2.1 : ℤ) +
        (aOf t).2.2.1 * (q.2.2.1 : ℤ) + (aOf t).2.2.2 * (q.2.2.2 : ℤ) = 0) ∧
      ((aOf t).1 ≠ 0 ∨ (aOf t).2.1 ≠ 0 ∨ (aOf t).2.2.1 ≠ 0 ∨ (aOf t).2.2.2 ≠ 0) := by
    intro t ht; simp only [aOf, ht, ↓reduceDIte]; exact Classical.choose_spec (hex t ht)
  let R3_1 := R3.filter (fun t => |(aOf t).2.1| ≤ |(aOf t).1| ∧ |(aOf t).2.2.1| ≤ |(aOf t).1| ∧ |(aOf t).2.2.2| ≤ |(aOf t).1|)
  let R3_2 := R3.filter (fun t => |(aOf t).1| ≤ |(aOf t).2.1| ∧ |(aOf t).2.2.1| ≤ |(aOf t).2.1| ∧ |(aOf t).2.2.2| ≤ |(aOf t).2.1|)
  let R3_3 := R3.filter (fun t => |(aOf t).1| ≤ |(aOf t).2.2.1| ∧ |(aOf t).2.1| ≤ |(aOf t).2.2.1| ∧ |(aOf t).2.2.2| ≤ |(aOf t).2.2.1|)
  let R3_4 := R3.filter (fun t => |(aOf t).1| ≤ |(aOf t).2.2.2| ∧ |(aOf t).2.1| ≤ |(aOf t).2.2.2| ∧ |(aOf t).2.2.1| ≤ |(aOf t).2.2.2|)
  have hcov : R3 ⊆ R3_1 ∪ R3_2 ∪ R3_3 ∪ R3_4 := by
    intro t ht
    simp only [Finset.mem_union, R3_1, R3_2, R3_3, R3_4, mem_filter]
    set x1 := |(aOf t).1|; set x2 := |(aOf t).2.1|; set x3 := |(aOf t).2.2.1|; set x4 := |(aOf t).2.2.2|
    by_cases h1 : x2 ≤ x1 ∧ x3 ≤ x1 ∧ x4 ≤ x1
    · left; left; left; exact ⟨ht, h1⟩
    · by_cases h2 : x1 ≤ x2 ∧ x3 ≤ x2 ∧ x4 ≤ x2
      · left; left; right; exact ⟨ht, h2⟩
      · by_cases h3 : x1 ≤ x3 ∧ x2 ≤ x3 ∧ x4 ≤ x3
        · left; right; exact ⟨ht, h3⟩
        · right; refine ⟨ht, ?_, ?_, ?_⟩ <;> omega
  have hsum_union : ∀ A B : Finset QuadN,
      ∑ t ∈ A ∪ B, ((octupleFiber N H P D D' t).card : E) ≤
      (∑ t ∈ A, ((octupleFiber N H P D D' t).card : E)) +
      (∑ t ∈ B, ((octupleFiber N H P D D' t).card : E)) := by
    intro A B
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun t => ((octupleFiber N H P D D' t).card : E))
    have h2 : 0 ≤ ∑ t ∈ A ∩ B, ((octupleFiber N H P D D' t).card : E) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith
  have hsum_cov : ∑ t ∈ R3, ((octupleFiber N H P D D' t).card : E) ≤
      (∑ t ∈ R3_1, ((octupleFiber N H P D D' t).card : E)) +
      (∑ t ∈ R3_2, ((octupleFiber N H P D D' t).card : E)) +
      (∑ t ∈ R3_3, ((octupleFiber N H P D D' t).card : E)) +
      (∑ t ∈ R3_4, ((octupleFiber N H P D D' t).card : E)) := by
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun t => ((octupleFiber N H P D D' t).card : E)) hcov (fun _ _ _ => Nat.cast_nonneg _)
    have h2 := hsum_union (R3_1 ∪ R3_2 ∪ R3_3) R3_4
    have h3 := hsum_union (R3_1 ∪ R3_2) R3_3
    have h4 := hsum_union R3_1 R3_2
    linarith
  -- Helper: box property of octupleFiber for any coordinate
  have hfib_box : ∀ t ∈ R3, ∀ q ∈ octupleFiber N H P D D' t,
      N / 4 ≤ t.1 ^ 2 * q.1 ∧ N / 4 ≤ t.2.1 ^ 2 * q.2.1 ∧
      N / 4 ≤ t.2.2.1 ^ 2 * q.2.2.1 ∧ N / 4 ≤ t.2.2.2 ^ 2 * q.2.2.2 ∧
      t.1 ^ 2 * q.1 ≤ 2 * N ∧ t.2.1 ^ 2 * q.2.1 ≤ 2 * N ∧
      t.2.2.1 ^ 2 * q.2.2.1 ≤ 2 * N ∧ t.2.2.2 ^ 2 * q.2.2.2 ≤ 2 * N ∧
      |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) ∧
      |((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) ∧
      |((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) := by
    intro t _ q hq
    have hf := (mem_filter.mp hq).2
    have h1 := hf.1; have h1u := hf.2.1; have h2u := hf.2.2.1; have h3u := hf.2.2.2.1; have h4u := hf.2.2.2.2.1
    have hd2 := hf.2.2.2.2.2.2.1; have hd3 := hf.2.2.2.2.2.2.2.1; have hd4 := hf.2.2.2.2.2.2.2.2.1
    have hlow : ∀ y : ℕ, |((y : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) → N / 4 ≤ y := by
      intro y hy
      have hy1 : (t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (H : ℤ) < (y : ℤ) := by linarith [(abs_lt.mp hy).1]
      have hN1 : (N / 2 : ℕ) ≤ t.1 ^ 2 * q.1 := h1
      have hN2 : (N / 4 : ℕ) + H ≤ N / 2 := by omega
      have hN2Z : ((N / 4 : ℕ) : ℤ) + (H : ℤ) ≤ ((t.1 ^ 2 * q.1 : ℕ) : ℤ) := by exact_mod_cast (hN2.trans hN1)
      push_cast at hN2Z; omega
    refine ⟨by omega, hlow (t.2.1 ^ 2 * q.2.1) (by push_cast; exact hd2),
      hlow (t.2.2.1 ^ 2 * q.2.2.1) (by push_cast; exact hd3),
      hlow (t.2.2.2 ^ 2 * q.2.2.2) (by push_cast; exact hd4),
      h1u, h2u, h3u, h4u, hd2, hd3, hd4⟩
  -- Bound R3_1 directly
  have hB1 : ∑ t ∈ R3_1, ((octupleFiber N H P D D' t).card : E) ≤
      10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
      2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
    apply sum_oct_rank3_coord1_le hN hH hP R3_1 (octupleFiber N H P D D')
    · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    · intro t ht q hq
      have hb := hfib_box t (mem_filter.mp ht).1 q hq
      refine ⟨hb.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
        by linarith [hb.2.2.2.2.2.2.2.2.1], by linarith [hb.2.2.2.2.2.2.2.2.2.1], by linarith [hb.2.2.2.2.2.2.2.2.2.2]⟩
    · intro t ht; exact (mem_filter.mp (mem_filter.mp ht).1).2.2
    · intro t ht
      have hsp := haOf t (mem_filter.mp ht).1
      have hmax := (mem_filter.mp ht).2
      have hne1 : (aOf t).1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hmax
        rcases hsp.2.2 with h | h | h | h
        · exact h h0
        · exact h (abs_eq_zero.mp (le_antisymm hmax.1 (abs_nonneg _)))
        · exact h (abs_eq_zero.mp (le_antisymm hmax.2.1 (abs_nonneg _)))
        · exact h (abs_eq_zero.mp (le_antisymm hmax.2.2 (abs_nonneg _)))
      exact ⟨aOf t, hsp.1, hsp.2.1, hne1, hmax.1, hmax.2.1, hmax.2.2⟩
  -- Helper for involutive coordinate swaps
  have hB_swap : ∀ (σ : QuadN → QuadN) (σZ : V4Z → V4Z) (R3i : Finset QuadN),
      R3i ⊆ R3 →
      (∀ x, σ (σ x) = x) →
      (∀ t ∈ PrimeQuads P, σ t ∈ PrimeQuads P) →
      (∀ q, toIntQuad (σ q) = σZ (toIntQuad q)) →
      (∀ u v w : V4Z, cross4 u v w ≠ (0, 0, 0, 0) → cross4 (σZ u) (σZ v) (σZ w) ≠ (0, 0, 0, 0)) →
      (∀ t ∈ R3i, ∃ a : V4Z,
        Int.gcd (Int.gcd (Int.gcd a.1 a.2.1 : ℤ) a.2.2.1 : ℤ) a.2.2.2 = 1 ∧
        (∀ q ∈ octupleFiber N H P D D' t,
          a.1 * ((σ q).1 : ℤ) + a.2.1 * ((σ q).2.1 : ℤ) + a.2.2.1 * ((σ q).2.2.1 : ℤ) + a.2.2.2 * ((σ q).2.2.2 : ℤ) = 0) ∧
        a.1 ≠ 0 ∧ |a.2.1| ≤ |a.1| ∧ |a.2.2.1| ≤ |a.1| ∧ |a.2.2.2| ≤ |a.1|) →
      (∀ t ∈ R3i, ∀ q ∈ octupleFiber N H P D D' t,
        N / 4 ≤ (σ t).1 ^ 2 * (σ q).1 ∧ (σ t).1 ^ 2 * (σ q).1 ≤ 2 * N ∧
        (σ t).2.1 ^ 2 * (σ q).2.1 ≤ 2 * N ∧ (σ t).2.2.1 ^ 2 * (σ q).2.2.1 ≤ 2 * N ∧
        (σ t).2.2.2 ^ 2 * (σ q).2.2.2 ≤ 2 * N ∧
        |(((σ t).2.1 : ℤ) ^ 2 * ((σ q).2.1 : ℤ) - ((σ t).1 : ℤ) ^ 2 * ((σ q).1 : ℤ))| < 2 * (H : ℤ) ∧
        |(((σ t).2.2.1 : ℤ) ^ 2 * ((σ q).2.2.1 : ℤ) - ((σ t).1 : ℤ) ^ 2 * ((σ q).1 : ℤ))| < 2 * (H : ℤ) ∧
        |(((σ t).2.2.2 : ℤ) ^ 2 * ((σ q).2.2.2 : ℤ) - ((σ t).1 : ℤ) ^ 2 * ((σ q).1 : ℤ))| < 2 * (H : ℤ)) →
      ∑ t ∈ R3i, ((octupleFiber N H P D D' t).card : E) ≤
        10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
        2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
    intro σ σZ R3i hsub hinv hPQ hZ hcr hnorm hbox
    have hσ_inj : Function.Injective σ := Function.LeftInverse.injective hinv
    let S' := R3i.image σ
    let Q' : QuadN → Finset QuadN := fun s => (octupleFiber N H P D D' (σ s)).image σ
    have hsum_eq : ∑ t ∈ R3i, ((octupleFiber N H P D D' t).card : E) = ∑ s ∈ S', ((Q' s).card : E) := by
      rw [Finset.sum_image (fun a _ b _ h => hσ_inj h)]
      apply sum_congr rfl; intro t _
      dsimp [Q']; rw [hinv t, Finset.card_image_of_injective _ hσ_inj]
    rw [hsum_eq]
    apply sum_oct_rank3_coord1_le hN hH hP S' Q'
    · intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      exact hPQ t ((mem_filter.mp (hsub ht)).1)
    · intro s hs q' hq'
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      dsimp [Q'] at hq'; rw [hinv t] at hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      exact hbox t ht q hq
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      rcases (mem_filter.mp (hsub ht)).2.2 with ⟨w1, hw1, w2, hw2, w3, hw3, hne⟩
      refine ⟨σ w1, ?_, σ w2, ?_, σ w3, ?_, ?_⟩
      · dsimp [Q']; rw [hinv t]; exact Finset.mem_image_of_mem _ hw1
      · dsimp [Q']; rw [hinv t]; exact Finset.mem_image_of_mem _ hw2
      · dsimp [Q']; rw [hinv t]; exact Finset.mem_image_of_mem _ hw3
      · rw [hZ, hZ, hZ]; exact hcr _ _ _ hne
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      rcases hnorm t ht with ⟨a, hpr, hpl, hne1, hm2, hm3, hm4⟩
      refine ⟨a, hpr, ?_, hne1, hm2, hm3, hm4⟩
      intro q' hq'; dsimp [Q'] at hq'; rw [hinv t] at hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      exact hpl q hq
  -- Bound R3_2 (swap 1 <-> 2)
  have hB2 : ∑ t ∈ R3_2, ((octupleFiber N H P D D' t).card : E) ≤
      10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
      2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
    apply hB_swap (fun x => (x.2.1, x.1, x.2.2.1, x.2.2.2)) (fun x => (x.2.1, x.1, x.2.2.1, x.2.2.2)) R3_2
      (Finset.filter_subset _ _)
    · intro ⟨a, b, c, d⟩; rfl
    · intro ⟨p1, p2, p3, p4⟩ ht; simp only [PrimeQuads, mem_filter, mem_product] at ht ⊢
      exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2.1, ht.1.2.2.2⟩, ht.2.2.1, ht.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
        ht.2.2.2.2.2.1.symm, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1,
        ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2⟩
    · intro ⟨a, b, c, d⟩; rfl
    · intro u v w hne h0; apply hne
      have h1 := congrArg Prod.fst h0; have h2 := congrArg (fun x => x.2.1) h0
      have h3 := congrArg (fun x => x.2.2.1) h0; have h4 := congrArg (fun x => x.2.2.2) h0
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp [cross4, det3] at h1 h2 h3 h4 ⊢; linarith)
    · intro t ht
      have hsp := haOf t (mem_filter.mp ht).1; have hmax := (mem_filter.mp ht).2
      have hne2 : (aOf t).2.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hmax
        rcases hsp.2.2 with h | h | h | h
        · exact h (abs_eq_zero.mp (le_antisymm hmax.1 (abs_nonneg _)))
        · exact h h0
        · exact h (abs_eq_zero.mp (le_antisymm hmax.2.1 (abs_nonneg _)))
        · exact h (abs_eq_zero.mp (le_antisymm hmax.2.2 (abs_nonneg _)))
      refine ⟨((aOf t).2.1, (aOf t).1, (aOf t).2.2.1, (aOf t).2.2.2), gcd4_swap12 _ _ _ _ hsp.1, ?_,
        hne2, hmax.1, hmax.2.1, hmax.2.2⟩
      intro q hq; have := hsp.2.1 q hq; dsimp only; linarith
    · intro t ht q hq; have hb := hfib_box t (mem_filter.mp ht).1 q hq
      dsimp only
      have hd12 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))| < 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.2.2.2.2.1]
      have hd32 : |((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ) - (t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))| < 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr
        linarith [hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1]
      have hd42 : |((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ) - (t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))| < 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr
        linarith [hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2]
      exact ⟨hb.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hd12, hd32, hd42⟩
  -- Bound R3_3 (swap 1 <-> 3)
  have hB3 : ∑ t ∈ R3_3, ((octupleFiber N H P D D' t).card : E) ≤
      10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
      2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
    apply hB_swap (fun x => (x.2.2.1, x.2.1, x.1, x.2.2.2)) (fun x => (x.2.2.1, x.2.1, x.1, x.2.2.2)) R3_3
      (Finset.filter_subset _ _)
    · intro ⟨a, b, c, d⟩; rfl
    · intro ⟨p1, p2, p3, p4⟩ ht; simp only [PrimeQuads, mem_filter, mem_product] at ht ⊢
      exact ⟨⟨ht.1.2.2.1, ht.1.2.1, ht.1.1, ht.1.2.2.2⟩, ht.2.2.2.1, ht.2.2.1, ht.2.1, ht.2.2.2.2.1,
        ht.2.2.2.2.2.2.2.2.1.symm, ht.2.2.2.2.2.2.1.symm, ht.2.2.2.2.2.2.2.2.2.2,
        ht.2.2.2.2.2.1.symm, ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1⟩
    · intro ⟨a, b, c, d⟩; rfl
    · intro u v w hne h0; apply hne
      have h1 := congrArg Prod.fst h0; have h2 := congrArg (fun x => x.2.1) h0
      have h3 := congrArg (fun x => x.2.2.1) h0; have h4 := congrArg (fun x => x.2.2.2) h0
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp [cross4, det3] at h1 h2 h3 h4 ⊢; linarith)
    · intro t ht
      have hsp := haOf t (mem_filter.mp ht).1; have hmax := (mem_filter.mp ht).2
      have hne3 : (aOf t).2.2.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hmax
        rcases hsp.2.2 with h | h | h | h
        · exact h (abs_eq_zero.mp (le_antisymm hmax.1 (abs_nonneg _)))
        · exact h (abs_eq_zero.mp (le_antisymm hmax.2.1 (abs_nonneg _)))
        · exact h h0
        · exact h (abs_eq_zero.mp (le_antisymm hmax.2.2 (abs_nonneg _)))
      refine ⟨((aOf t).2.2.1, (aOf t).2.1, (aOf t).1, (aOf t).2.2.2), gcd4_swap13 _ _ _ _ hsp.1, ?_,
        hne3, hmax.2.1, hmax.1, hmax.2.2⟩
      intro q hq; have := hsp.2.1 q hq; dsimp only; linarith
    · intro t ht q hq; have hb := hfib_box t (mem_filter.mp ht).1 q hq
      dsimp only
      have hd23 : |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| < 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr
        linarith [hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1]
      have hd13 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| < 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.2.2.2.2.2.1]
      have hd43 : |((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| < 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr
        linarith [hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2]
      exact ⟨hb.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hd23, hd13, hd43⟩
  -- Bound R3_4 (swap 1 <-> 4)
  have hB4 : ∑ t ∈ R3_4, ((octupleFiber N H P D D' t).card : E) ≤
      10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
      2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
    apply hB_swap (fun x => (x.2.2.2, x.2.1, x.2.2.1, x.1)) (fun x => (x.2.2.2, x.2.1, x.2.2.1, x.1)) R3_4
      (Finset.filter_subset _ _)
    · intro ⟨a, b, c, d⟩; rfl
    · intro ⟨p1, p2, p3, p4⟩ ht; simp only [PrimeQuads, mem_filter, mem_product] at ht ⊢
      exact ⟨⟨ht.1.2.2.2, ht.1.2.1, ht.1.2.2.1, ht.1.1⟩, ht.2.2.2.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.1,
        ht.2.2.2.2.2.2.2.2.2.1.symm, ht.2.2.2.2.2.2.2.2.2.2.symm, ht.2.2.2.2.2.2.2.1.symm,
        ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.1.symm, ht.2.2.2.2.2.2.1.symm⟩
    · intro ⟨a, b, c, d⟩; rfl
    · intro u v w hne h0; apply hne
      have h1 := congrArg Prod.fst h0; have h2 := congrArg (fun x => x.2.1) h0
      have h3 := congrArg (fun x => x.2.2.1) h0; have h4 := congrArg (fun x => x.2.2.2) h0
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp [cross4, det3] at h1 h2 h3 h4 ⊢; linarith)
    · intro t ht
      have hsp := haOf t (mem_filter.mp ht).1; have hmax := (mem_filter.mp ht).2
      have hne4 : (aOf t).2.2.2 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hmax
        rcases hsp.2.2 with h | h | h | h
        · exact h (abs_eq_zero.mp (le_antisymm hmax.1 (abs_nonneg _)))
        · exact h (abs_eq_zero.mp (le_antisymm hmax.2.1 (abs_nonneg _)))
        · exact h (abs_eq_zero.mp (le_antisymm hmax.2.2 (abs_nonneg _)))
        · exact h h0
      refine ⟨((aOf t).2.2.2, (aOf t).2.1, (aOf t).2.2.1, (aOf t).1), gcd4_swap14 _ _ _ _ hsp.1, ?_,
        hne4, hmax.2.1, hmax.2.2, hmax.1⟩
      intro q hq; have := hsp.2.1 q hq; dsimp only; linarith
    · intro t ht q hq; have hb := hfib_box t (mem_filter.mp ht).1 q hq
      dsimp only
      have hd24 : |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))| < 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr
        linarith [hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2]
      have hd34 : |((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ) - (t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))| < 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr
        linarith [hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2]
      have hd14 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))| < 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.2.2.2.2.2.2]
      exact ⟨hb.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.1, hd24, hd34, hd14⟩
  change ∑ t ∈ R3, ((octupleFiber N H P D D' t).card : E) ≤ _
  calc ∑ t ∈ R3, ((octupleFiber N H P D D' t).card : E)
      ≤ (∑ t ∈ R3_1, ((octupleFiber N H P D D' t).card : E)) +
        (∑ t ∈ R3_2, ((octupleFiber N H P D D' t).card : E)) +
        (∑ t ∈ R3_3, ((octupleFiber N H P D D' t).card : E)) +
        (∑ t ∈ R3_4, ((octupleFiber N H P D D' t).card : E)) := hsum_cov
    _ ≤ (10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
         2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E)) +
        (10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
         2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E)) +
        (10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
         2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E)) +
        (10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
         2 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E)) :=
        add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4
    _ = _ := by ring

-- =========================================================================
-- Octuple Rank 2 bound via projection to 3D FiberRank2 and Sextuple.sum_rank2_fibers_le_gen
-- =========================================================================

private lemma sum_oct_rank2_drop4_le {N H P : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (hP : 4 ≤ P)
    (hHP : 2 * H ≤ 4 * P)
    (S : Finset QuadN) (Q : QuadN → Finset QuadN)
    (hS_sub : S ⊆ PrimeQuads P)
    (hQ_box : ∀ t ∈ S, ∀ q ∈ Q t,
      t.1 ^ 2 * q.1 ≤ 2 * N ∧ t.2.1 ^ 2 * q.2.1 ≤ 2 * N ∧ t.2.2.1 ^ 2 * q.2.2.1 ≤ 2 * N ∧
      |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| ≤ (2 * H : ℤ) ∧
      |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| ≤ (2 * H : ℤ) ∧
      |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))| ≤ (2 * H : ℤ))
    (hQ_rk : ∀ t ∈ S, ¬ OctRank4 (Q t) ∧ ¬ OctRank3 (Q t) ∧
      ∃ w1 ∈ Q t, ∃ w2 ∈ Q t,
        let u := toIntQuad w1; let v := toIntQuad w2
        u.1 * v.2.1 - u.2.1 * v.1 ≠ 0 ∨ u.1 * v.2.2.1 - u.2.2.1 * v.1 ≠ 0 ∨ u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1 ≠ 0) :
    ∑ t ∈ S, ((Q t).card : E) ≤
      400 * (N : E) * (H : E) / (P : E) ^ 2 +
      1600000 * (H : E) ^ 3 * (P : E) +
      2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by
  classical
  have hP_pos : (0 : E) < (P : E) := by exact_mod_cast (show 0 < P by omega)
  let proj3 : QuadN → ℕ × ℕ × ℕ := fun q => (q.1, q.2.1, q.2.2.1)
  -- For each fixed p4 in Ico P (2*P), sum over (p1, p2, p3) in PrimeTriples P
  have hslice : ∀ p4 ∈ Finset.Ico P (2 * P),
      ∑ t ∈ S.filter (fun t => t.2.2.2 = p4), ((Q t).card : E) ≤
        200 * (N : E) * ((2 * H : ℕ) : E) / (P : E) ^ 3 +
        200000 * ((2 * H : ℕ) : E) ^ 3 +
        4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * ((2 * H : ℕ) : E) ^ (3 / 2 : E) * (P : E) ^ (1 / 2 : E) := by
    intro p4 _
    let Q3 : (ℕ × ℕ × ℕ) → Finset (ℕ × ℕ × ℕ) := fun s =>
      if (s.1, s.2.1, s.2.2, p4) ∈ S then (Q (s.1, s.2.1, s.2.2, p4)).image proj3 else ∅
    have hproj_inj : ∀ t ∈ S, Set.InjOn proj3 (Q t) := by
      intro t ht q1 hq1 q2 hq2 heq
      rcases hQ_rk t ht with ⟨hno4, hno3, w1, hw1, w2, hw2, hminor⟩
      have hcr : ∀ q ∈ Q t, cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad q) = (0, 0, 0, 0) := by
        intro q hq; by_contra hne; exact hno3 ⟨hno4, w1, hw1, w2, hw2, q, hq, hne⟩
      have hcr1 := hcr q1 hq1; have hcr2 := hcr q2 hq2
      dsimp [proj3] at heq
      have h1eq : q1.1 = q2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.1) heq
      have h2eq : q1.2.1 = q2.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) heq
      have h3eq : q1.2.2.1 = q2.2.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) heq
      have h4eq : q1.2.2.2 = q2.2.2.2 := by
        have hdiff0 : ∀ c : ℤ, c ≠ 0 → c * ((q1.2.2.2 : ℤ) - (q2.2.2.2 : ℤ)) = 0 → q1.2.2.2 = q2.2.2.2 := by
          intro c hc hmul
          have : (q1.2.2.2 : ℤ) - (q2.2.2.2 : ℤ) = 0 := (mul_eq_zero.mp hmul).resolve_left hc
          omega
        rcases hminor with h12 | h13 | h23
        · apply hdiff0 _ h12
          have e1 : (cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad q1)).2.2.1 = 0 := congrArg (fun x => x.2.2.1) hcr1
          have e2 : (cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad q2)).2.2.1 = 0 := congrArg (fun x => x.2.2.1) hcr2
          dsimp [cross4, det3, toIntQuad] at e1 e2 ⊢; rw [h1eq, h2eq] at e1; linarith
        · apply hdiff0 _ h13
          have e1 : (cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad q1)).2.1 = 0 := congrArg (fun x => x.2.1) hcr1
          have e2 : (cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad q2)).2.1 = 0 := congrArg (fun x => x.2.1) hcr2
          dsimp [cross4, det3, toIntQuad] at e1 e2 ⊢; rw [h1eq, h3eq] at e1; linarith
        · apply hdiff0 _ h23
          have e1 : (cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad q1)).1 = 0 := congrArg Prod.fst hcr1
          have e2 : (cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad q2)).1 = 0 := congrArg Prod.fst hcr2
          dsimp [cross4, det3, toIntQuad] at e1 e2 ⊢; rw [h2eq, h3eq] at e1; linarith
      rcases q1 with ⟨a1, b1, c1, d1⟩; rcases q2 with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at h1eq h2eq h3eq h4eq ⊢; exact ⟨h1eq, h2eq, h3eq, h4eq⟩
    have hQ3_rk2 : ∀ t ∈ S.filter (fun t => t.2.2.2 = p4), FiberRank2 (Q3 (proj3 t)) := by
      intro t ht
      rcases mem_filter.mp ht with ⟨htS, hp4eq⟩
      have ht_eq : (t.1, t.2.1, t.2.2.1, p4) = t := by
        rcases t with ⟨a, b, c, d⟩; dsimp only at hp4eq; rw [hp4eq]
      have hQ3_eq : Q3 (proj3 t) = (Q t).image proj3 := by
        dsimp [Q3, proj3]; rw [ht_eq, if_pos htS]
      rw [hQ3_eq]
      rcases hQ_rk t htS with ⟨hno4, hno3, w1, hw1, w2, hw2, hminor⟩
      refine ⟨?_, proj3 w1, Finset.mem_image_of_mem _ hw1, proj3 w2, Finset.mem_image_of_mem _ hw2, ?_⟩
      · rintro ⟨x1, hx1, x2, hx2, x3, hx3, hdet⟩
        rcases Finset.mem_image.mp hx1 with ⟨q1, hq1, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨q2, hq2, rfl⟩
        rcases Finset.mem_image.mp hx3 with ⟨q3, hq3, rfl⟩
        apply hno3; refine ⟨hno4, q1, hq1, q2, hq2, q3, hq3, ?_⟩
        intro h0; have h4 := congrArg (fun x => x.2.2.2) h0
        dsimp [cross4, det3, toIntQuad, toIntTriple, proj3] at h4 hdet
        exact hdet (by linarith)
      · dsimp [toIntTriple, proj3, toIntQuad] at hminor ⊢
        rcases hminor with h12 | h13 | h23
        · right; right; exact h12
        · right; left; intro h0; exact h13 (by linarith)
        · left; exact h23
    have hQ3_box : ∀ s ∈ PrimeTriples P, ∀ q ∈ Q3 s,
        s.1 ^ 2 * q.1 ≤ 2 * N ∧ s.2.1 ^ 2 * q.2.1 ≤ 2 * N ∧ s.2.2 ^ 2 * q.2.2 ≤ 2 * N ∧
        |((s.1 : ℤ) ^ 2 * (q.1 : ℤ) - (s.2.2 : ℤ) ^ 2 * (q.2.2 : ℤ))| ≤ ((2 * H : ℕ) : ℤ) ∧
        |((s.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (s.2.2 : ℤ) ^ 2 * (q.2.2 : ℤ))| ≤ ((2 * H : ℕ) : ℤ) ∧
        |((s.1 : ℤ) ^ 2 * (q.1 : ℤ) - (s.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))| ≤ ((2 * H : ℕ) : ℤ) := by
      intro s _ q hq
      dsimp [Q3] at hq
      by_cases hmem : (s.1, s.2.1, s.2.2, p4) ∈ S
      · rw [if_pos hmem] at hq
        rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
        have hb := hQ_box _ hmem q0 hq0
        dsimp [proj3] at hb ⊢
        refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, ?_, ?_⟩
        · push_cast; exact hb.2.2.2.1
        · push_cast; exact hb.2.2.2.2.1
        · push_cast; exact hb.2.2.2.2.2
      · rw [if_neg hmem] at hq; exact absurd hq (Finset.notMem_empty _)
    have hmap_sub : (S.filter (fun t => t.2.2.2 = p4)).image proj3 ⊆
        (PrimeTriples P).filter (fun s => FiberRank2 (Q3 s)) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      have ht_pr := hS_sub (mem_filter.mp ht).1
      have hfl := mem_filter.mp ht_pr
      rcases hfl.2 with ⟨hp1_t, hp2_t, hp3_t, _, h12_t, h13_t, _, h23_t, _, _⟩
      refine mem_filter.mpr ⟨?_, hQ3_rk2 t ht⟩
      simp only [PrimeTriples, mem_filter, mem_product, proj3]
      exact ⟨⟨(mem_product.mp hfl.1).1, (mem_product.mp (mem_product.mp hfl.1).2).1,
        (mem_product.mp (mem_product.mp (mem_product.mp hfl.1).2).2).1⟩,
        hp1_t, hp2_t, hp3_t, h12_t, h13_t, h23_t⟩
    have hmap_inj : Set.InjOn proj3 (S.filter (fun t => t.2.2.2 = p4)) := by
      intro t1 ht1 t2 ht2 heq
      have h41 := (mem_filter.mp ht1).2; have h42 := (mem_filter.mp ht2).2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩
      simp only [proj3, Prod.mk.injEq] at heq h41 h42 ⊢
      exact ⟨heq.1, heq.2.1, heq.2.2, h41.trans h42.symm⟩
    have hsum_le : ∑ t ∈ S.filter (fun t => t.2.2.2 = p4), ((Q t).card : E) ≤
        ∑ s ∈ (PrimeTriples P).filter (fun s => FiberRank2 (Q3 s)), ((Q3 s).card : E) := by
      have heq1 : ∑ t ∈ S.filter (fun t => t.2.2.2 = p4), ((Q t).card : E) =
          ∑ s ∈ (S.filter (fun t => t.2.2.2 = p4)).image proj3, ((Q3 s).card : E) := by
        rw [Finset.sum_image hmap_inj]
        apply sum_congr rfl; intro t ht
        rcases mem_filter.mp ht with ⟨htS, hp4eq⟩
        have ht_eq : (t.1, t.2.1, t.2.2.1, p4) = t := by
          rcases t with ⟨a, b, c, d⟩; dsimp only at hp4eq; rw [hp4eq]
        dsimp [Q3, proj3]; rw [ht_eq, if_pos htS, Finset.card_image_iff.mpr (hproj_inj t htS)]
      rw [heq1]
      exact sum_le_sum_of_subset_of_nonneg hmap_sub (fun _ _ _ => Nat.cast_nonneg _)
    have hgen := Sextuple.sum_rank2_fibers_le_gen hN (show 1 ≤ 2 * H by omega) hP hHP Q3 hQ3_box
    have hmin := min_le_right (10 ^ 7 * (N : E) * ((2 * H : ℕ) : E) / (P : E) ^ (3 / 2 : E))
      (4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * ((2 * H : ℕ) : E) ^ (3 / 2 : E) * (P : E) ^ (1 / 2 : E))
    exact hsum_le.trans (hgen.trans (by linarith))
  have hpart : ∑ t ∈ S, ((Q t).card : E) =
      ∑ p4 ∈ Finset.Ico P (2 * P), ∑ t ∈ S.filter (fun t => t.2.2.2 = p4), ((Q t).card : E) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext t; simp only [Finset.mem_biUnion, mem_filter]; constructor
      · intro ht; exact ⟨t.2.2.2, (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp (hS_sub ht)).1).2).2).2, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have h2H32 : ((2 * H : ℕ) : E) ^ (3 / 2 : E) ≤ 3 * (H : E) ^ (3 / 2 : E) := by
    have h1 : ((2 * H : ℕ) : E) = 2 * (H : E) := by push_cast; ring
    rw [h1, mul_rpow (by norm_num) (Nat.cast_nonneg H)]
    have h2 : (2 : E) ^ (3 / 2 : E) ≤ 3 := by
      have hsq : (2 : E) ^ 3 ≤ (3 : E) ^ 2 := by norm_num
      have hrp := rpow_le_rpow (by positivity) hsq (by norm_num : (0 : E) ≤ 1 / 2)
      rw [← rpow_natCast (2 : E) 3, ← rpow_mul (by norm_num), ← rpow_natCast (3 : E) 2, ← rpow_mul (by norm_num)] at hrp
      norm_num at hrp; exact hrp
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  calc
    ∑ t ∈ S, ((Q t).card : E)
        ≤ ∑ _p4 ∈ Finset.Ico P (2 * P),
            (200 * (N : E) * ((2 * H : ℕ) : E) / (P : E) ^ 3 +
             200000 * ((2 * H : ℕ) : E) ^ 3 +
             4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * ((2 * H : ℕ) : E) ^ (3 / 2 : E) * (P : E) ^ (1 / 2 : E)) := by
          rw [hpart]; exact sum_le_sum hslice
    _ = (P : E) * (200 * (N : E) * ((2 * H : ℕ) : E) / (P : E) ^ 3 +
             200000 * ((2 * H : ℕ) : E) ^ 3 +
             4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * ((2 * H : ℕ) : E) ^ (3 / 2 : E) * (P : E) ^ (1 / 2 : E)) := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * P - P = P by omega]
    _ ≤ 400 * (N : E) * (H : E) / (P : E) ^ 2 +
        1600000 * (H : E) ^ 3 * (P : E) +
        2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by
          have ht1 : (P : E) * (200 * (N : E) * ((2 * H : ℕ) : E) / (P : E) ^ 3) =
              400 * (N : E) * (H : E) / (P : E) ^ 2 := by
            push_cast; field_simp [hP_pos.ne']; ring
          have ht2 : (P : E) * (200000 * ((2 * H : ℕ) : E) ^ 3) =
              1600000 * (H : E) ^ 3 * (P : E) := by push_cast; ring
          have ht3 : (P : E) * (4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * ((2 * H : ℕ) : E) ^ (3 / 2 : E) * (P : E) ^ (1 / 2 : E)) ≤
              2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by
            have hP32 : (P : E) * (P : E) ^ (1 / 2 : E) = (P : E) ^ (3 / 2 : E) := by
              calc (P : E) * (P : E) ^ (1 / 2 : E) = (P : E) ^ (1 : E) * (P : E) ^ (1 / 2 : E) := by rw [rpow_one]
                _ = (P : E) ^ ((1 : E) + 1 / 2) := (rpow_add hP_pos _ _).symm
                _ = (P : E) ^ (3 / 2 : E) := by norm_num
            have h1 : (P : E) * (4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * ((2 * H : ℕ) : E) ^ (3 / 2 : E) * (P : E) ^ (1 / 2 : E)) =
                (4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * (P : E) ^ (3 / 2 : E)) * ((2 * H : ℕ) : E) ^ (3 / 2 : E) := by
              rw [← hP32]; ring
            rw [h1]
            have h2 := mul_le_mul_of_nonneg_left h2H32 (show (0 : E) ≤ 4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * (P : E) ^ (3 / 2 : E) by positivity)
            have h3 : (4 * 10 ^ 4 * (N : E) ^ (1 / 2 : E) * (P : E) ^ (3 / 2 : E)) * (3 * (H : E) ^ (3 / 2 : E)) =
                12 * 10 ^ 4 * ((N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E)) := by ring
            have h4 : 0 ≤ (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by positivity
            linarith
          linarith

-- Full OctRank2 bound combining the 3 coordinate triples (1,2,3), (1,2,4), (1,3,4)
lemma sum_oct_rank2_le {N H P D D' : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (hP : 4 ≤ P) (hHP : 2 * H ≤ 4 * P) :
    (∑ t ∈ (PrimeQuads P).filter (fun t => OctRank2 (octupleFiber N H P D D' t)),
      ((octupleFiber N H P D D' t).card : E)) ≤
      1200 * (N : E) * (H : E) / (P : E) ^ 2 +
      4800000 * (H : E) ^ 3 * (P : E) +
      6 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by
  classical
  let R2 := (PrimeQuads P).filter (fun t => OctRank2 (octupleFiber N H P D D' t))
  let P123 : QuadN → Prop := fun t => ∃ w1 ∈ octupleFiber N H P D D' t, ∃ w2 ∈ octupleFiber N H P D D' t,
    let u := toIntQuad w1; let v := toIntQuad w2
    u.1 * v.2.1 - u.2.1 * v.1 ≠ 0 ∨ u.1 * v.2.2.1 - u.2.2.1 * v.1 ≠ 0 ∨ u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1 ≠ 0
  let P124 : QuadN → Prop := fun t => ∃ w1 ∈ octupleFiber N H P D D' t, ∃ w2 ∈ octupleFiber N H P D D' t,
    let u := toIntQuad w1; let v := toIntQuad w2
    u.1 * v.2.2.2 - u.2.2.2 * v.1 ≠ 0 ∨ u.2.1 * v.2.2.2 - u.2.2.2 * v.2.1 ≠ 0
  let P134 : QuadN → Prop := fun t => ∃ w1 ∈ octupleFiber N H P D D' t, ∃ w2 ∈ octupleFiber N H P D D' t,
    let u := toIntQuad w1; let v := toIntQuad w2
    u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1 ≠ 0
  let R2_A := R2.filter P123; let R2_B := R2.filter P124; let R2_C := R2.filter P134
  have hcov : R2 ⊆ R2_A ∪ R2_B ∪ R2_C := by
    intro t ht
    rcases (mem_filter.mp ht).2 with ⟨_, _, w1, hw1, w2, hw2, hli⟩
    simp only [Finset.mem_union, R2_A, R2_B, R2_C, mem_filter]
    rcases hli with h12 | h13 | h14 | h23 | h24 | h34
    · left; left; exact ⟨ht, w1, hw1, w2, hw2, Or.inl h12⟩
    · left; left; exact ⟨ht, w1, hw1, w2, hw2, Or.inr (Or.inl h13)⟩
    · left; right; exact ⟨ht, w1, hw1, w2, hw2, Or.inl h14⟩
    · left; left; exact ⟨ht, w1, hw1, w2, hw2, Or.inr (Or.inr h23)⟩
    · left; right; exact ⟨ht, w1, hw1, w2, hw2, Or.inr h24⟩
    · right; exact ⟨ht, w1, hw1, w2, hw2, h34⟩
  have hsum_union : ∀ A B : Finset QuadN,
      ∑ t ∈ A ∪ B, ((octupleFiber N H P D D' t).card : E) ≤
      (∑ t ∈ A, ((octupleFiber N H P D D' t).card : E)) +
      (∑ t ∈ B, ((octupleFiber N H P D D' t).card : E)) := by
    intro A B
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun t => ((octupleFiber N H P D D' t).card : E))
    have h2 : 0 ≤ ∑ t ∈ A ∩ B, ((octupleFiber N H P D D' t).card : E) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith
  have hsum_cov : ∑ t ∈ R2, ((octupleFiber N H P D D' t).card : E) ≤
      (∑ t ∈ R2_A, ((octupleFiber N H P D D' t).card : E)) +
      (∑ t ∈ R2_B, ((octupleFiber N H P D D' t).card : E)) +
      (∑ t ∈ R2_C, ((octupleFiber N H P D D' t).card : E)) := by
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun t => ((octupleFiber N H P D D' t).card : E)) hcov (fun _ _ _ => Nat.cast_nonneg _)
    have h2 := hsum_union (R2_A ∪ R2_B) R2_C
    have h3 := hsum_union R2_A R2_B
    linarith
  have hbox_all : ∀ t ∈ R2, ∀ q ∈ octupleFiber N H P D D' t,
      t.1 ^ 2 * q.1 ≤ 2 * N ∧ t.2.1 ^ 2 * q.2.1 ≤ 2 * N ∧
      t.2.2.1 ^ 2 * q.2.2.1 ≤ 2 * N ∧ t.2.2.2 ^ 2 * q.2.2.2 ≤ 2 * N ∧
      |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) ∧
      |((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) ∧
      |((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ) - (t.1 : ℤ) ^ 2 * (q.1 : ℤ))| < (H : ℤ) := by
    intro t _ q hq; have hf := (mem_filter.mp hq).2
    exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1⟩
  have hBA : ∑ t ∈ R2_A, ((octupleFiber N H P D D' t).card : E) ≤
      400 * (N : E) * (H : E) / (P : E) ^ 2 +
      1600000 * (H : E) ^ 3 * (P : E) +
      2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by
    apply sum_oct_rank2_drop4_le hN hH hP hHP R2_A (octupleFiber N H P D D')
    · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    · intro t ht q hq; have hb := hbox_all t (mem_filter.mp ht).1 q hq
      have h13 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| ≤ 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.2.1]
      have h23 : |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| ≤ 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr; linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]
      have h12 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))| ≤ 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.1]
      exact ⟨hb.1, hb.2.1, hb.2.2.1, h13, h23, h12⟩
    · intro t ht; have hr := (mem_filter.mp (mem_filter.mp ht).1).2
      exact ⟨hr.1, hr.2.1, (mem_filter.mp ht).2⟩
  -- Helper for involutive coordinate swaps in Rank 2
  have hB_swap2 : ∀ (σ : QuadN → QuadN) (σZ : V4Z → V4Z) (R2i : Finset QuadN),
      R2i ⊆ R2 →
      (∀ x, σ (σ x) = x) →
      (∀ t ∈ PrimeQuads P, σ t ∈ PrimeQuads P) →
      (∀ q, toIntQuad (σ q) = σZ (toIntQuad q)) →
      (∀ a b c d : V4Z, det4 (σZ a) (σZ b) (σZ c) (σZ d) ≠ 0 → det4 a b c d ≠ 0) →
      (∀ u v w : V4Z, cross4 (σZ u) (σZ v) (σZ w) ≠ (0, 0, 0, 0) → cross4 u v w ≠ (0, 0, 0, 0)) →
      (∀ t ∈ R2i, ∃ w1 ∈ octupleFiber N H P D D' t, ∃ w2 ∈ octupleFiber N H P D D' t,
        let u := toIntQuad (σ w1); let v := toIntQuad (σ w2)
        u.1 * v.2.1 - u.2.1 * v.1 ≠ 0 ∨ u.1 * v.2.2.1 - u.2.2.1 * v.1 ≠ 0 ∨ u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1 ≠ 0) →
      (∀ t ∈ R2i, ∀ q ∈ octupleFiber N H P D D' t,
        (σ t).1 ^ 2 * (σ q).1 ≤ 2 * N ∧ (σ t).2.1 ^ 2 * (σ q).2.1 ≤ 2 * N ∧ (σ t).2.2.1 ^ 2 * (σ q).2.2.1 ≤ 2 * N ∧
        |(((σ t).1 : ℤ) ^ 2 * ((σ q).1 : ℤ) - ((σ t).2.2.1 : ℤ) ^ 2 * ((σ q).2.2.1 : ℤ))| ≤ 2 * (H : ℤ) ∧
        |(((σ t).2.1 : ℤ) ^ 2 * ((σ q).2.1 : ℤ) - ((σ t).2.2.1 : ℤ) ^ 2 * ((σ q).2.2.1 : ℤ))| ≤ 2 * (H : ℤ) ∧
        |(((σ t).1 : ℤ) ^ 2 * ((σ q).1 : ℤ) - ((σ t).2.1 : ℤ) ^ 2 * ((σ q).2.1 : ℤ))| ≤ 2 * (H : ℤ)) →
      ∑ t ∈ R2i, ((octupleFiber N H P D D' t).card : E) ≤
        400 * (N : E) * (H : E) / (P : E) ^ 2 +
        1600000 * (H : E) ^ 3 * (P : E) +
        2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by
    intro σ σZ R2i hsub hinv hPQ hZ hdet hcr hmin hbox
    have hσ_inj : Function.Injective σ := Function.LeftInverse.injective hinv
    let S' := R2i.image σ
    let Q' : QuadN → Finset QuadN := fun s => (octupleFiber N H P D D' (σ s)).image σ
    have hsum_eq : ∑ t ∈ R2i, ((octupleFiber N H P D D' t).card : E) = ∑ s ∈ S', ((Q' s).card : E) := by
      rw [Finset.sum_image (fun a _ b _ h => hσ_inj h)]
      apply sum_congr rfl; intro t _
      dsimp [Q']; rw [hinv t, Finset.card_image_of_injective _ hσ_inj]
    rw [hsum_eq]
    apply sum_oct_rank2_drop4_le hN hH hP hHP S' Q'
    · intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      exact hPQ t ((mem_filter.mp (hsub ht)).1)
    · intro s hs q' hq'
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      dsimp [Q'] at hq'; rw [hinv t] at hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      exact hbox t ht q hq
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      have hrk2 := (mem_filter.mp (hsub ht)).2
      have hQeq : Q' (σ t) = (octupleFiber N H P D D' t).image σ := by dsimp [Q']; rw [hinv t]
      rw [hQeq]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨x1, hx1, x2, hx2, x3, hx3, x4, hx4, hd⟩
        rcases Finset.mem_image.mp hx1 with ⟨q1, hq1, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨q2, hq2, rfl⟩
        rcases Finset.mem_image.mp hx3 with ⟨q3, hq3, rfl⟩
        rcases Finset.mem_image.mp hx4 with ⟨q4, hq4, rfl⟩
        rw [hZ, hZ, hZ, hZ] at hd
        exact hrk2.1 ⟨q1, hq1, q2, hq2, q3, hq3, q4, hq4, hdet _ _ _ _ hd⟩
      · rintro ⟨_, x1, hx1, x2, hx2, x3, hx3, hc⟩
        rcases Finset.mem_image.mp hx1 with ⟨q1, hq1, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨q2, hq2, rfl⟩
        rcases Finset.mem_image.mp hx3 with ⟨q3, hq3, rfl⟩
        rw [hZ, hZ, hZ] at hc
        exact hrk2.2.1 ⟨hrk2.1, q1, hq1, q2, hq2, q3, hq3, hcr _ _ _ hc⟩
      · rcases hmin t ht with ⟨w1, hw1, w2, hw2, hli⟩
        exact ⟨σ w1, Finset.mem_image_of_mem _ hw1, σ w2, Finset.mem_image_of_mem _ hw2, hli⟩
  -- R2_B: swap 3 <-> 4
  have hBB : ∑ t ∈ R2_B, ((octupleFiber N H P D D' t).card : E) ≤
      400 * (N : E) * (H : E) / (P : E) ^ 2 +
      1600000 * (H : E) ^ 3 * (P : E) +
      2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by
    apply hB_swap2 (fun x => (x.1, x.2.1, x.2.2.2, x.2.2.1)) (fun x => (x.1, x.2.1, x.2.2.2, x.2.2.1)) R2_B
      (Finset.filter_subset _ _)
    · intro ⟨a, b, c, d⟩; rfl
    · intro ⟨p1, p2, p3, p4⟩ ht; simp only [PrimeQuads, mem_filter, mem_product] at ht ⊢
      exact ⟨⟨ht.1.1, ht.1.2.1, ht.1.2.2.2, ht.1.2.2.1⟩, ht.2.1, ht.2.2.1, ht.2.2.2.2.1, ht.2.2.2.1,
        ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.1,
        ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.symm⟩
    · intro ⟨a, b, c, d⟩; rfl
    · intro a b c d hne h0; apply hne; dsimp [det4, det3] at h0 ⊢; linarith
    · intro u v w hne h0; apply hne
      have h1 := congrArg Prod.fst h0; have h2 := congrArg (fun x => x.2.1) h0
      have h3 := congrArg (fun x => x.2.2.1) h0; have h4 := congrArg (fun x => x.2.2.2) h0
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp [cross4, det3] at h1 h2 h3 h4 ⊢; linarith)
    · intro t ht; rcases (mem_filter.mp ht).2 with ⟨w1, hw1, w2, hw2, h14 | h24⟩
      · exact ⟨w1, hw1, w2, hw2, Or.inr (Or.inl h14)⟩
      · exact ⟨w1, hw1, w2, hw2, Or.inr (Or.inr h24)⟩
    · intro t ht q hq; have hb := hbox_all t (mem_filter.mp ht).1 q hq; dsimp only
      have h14 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))| ≤ 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.2.2]
      have h24 : |((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ) - (t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))| ≤ 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr; linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.2]
      have h12 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.1 : ℤ) ^ 2 * (q.2.1 : ℤ))| ≤ 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.1]
      exact ⟨hb.1, hb.2.1, hb.2.2.2.1, h14, h24, h12⟩
  -- R2_C: swap 2 <-> 4
  have hBC : ∑ t ∈ R2_C, ((octupleFiber N H P D D' t).card : E) ≤
      400 * (N : E) * (H : E) / (P : E) ^ 2 +
      1600000 * (H : E) ^ 3 * (P : E) +
      2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) := by
    apply hB_swap2 (fun x => (x.1, x.2.2.2, x.2.2.1, x.2.1)) (fun x => (x.1, x.2.2.2, x.2.2.1, x.2.1)) R2_C
      (Finset.filter_subset _ _)
    · intro ⟨a, b, c, d⟩; rfl
    · intro ⟨p1, p2, p3, p4⟩ ht; simp only [PrimeQuads, mem_filter, mem_product] at ht ⊢
      exact ⟨⟨ht.1.1, ht.1.2.2.2, ht.1.2.2.1, ht.1.2.1⟩, ht.2.1, ht.2.2.2.2.1, ht.2.2.2.1, ht.2.2.1,
        ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.1,
        ht.2.2.2.2.2.2.2.2.2.2.symm, ht.2.2.2.2.2.2.2.2.2.1.symm, ht.2.2.2.2.2.2.2.2.1.symm⟩
    · intro ⟨a, b, c, d⟩; rfl
    · intro a b c d hne h0; apply hne; dsimp [det4, det3] at h0 ⊢; linarith
    · intro u v w hne h0; apply hne
      have h1 := congrArg Prod.fst h0; have h2 := congrArg (fun x => x.2.1) h0
      have h3 := congrArg (fun x => x.2.2.1) h0; have h4 := congrArg (fun x => x.2.2.2) h0
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp [cross4, det3] at h1 h2 h3 h4 ⊢; linarith)
    · intro t ht; rcases (mem_filter.mp ht).2 with ⟨w1, hw1, w2, hw2, h34⟩
      exact ⟨w1, hw1, w2, hw2, Or.inr (Or.inr (by dsimp [toIntQuad] at h34 ⊢; intro h0; exact h34 (by linarith)))⟩
    · intro t ht q hq; have hb := hbox_all t (mem_filter.mp ht).1 q hq; dsimp only
      have h13 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| ≤ 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.2.1]
      have h43 : |((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))| ≤ 2 * (H : ℤ) := by
        have htr := abs_sub_le ((t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ)) ((t.1 : ℤ) ^ 2 * (q.1 : ℤ)) ((t.2.2.1 : ℤ) ^ 2 * (q.2.2.1 : ℤ))
        rw [abs_sub_comm ((t.1 : ℤ) ^ 2 * (q.1 : ℤ))] at htr; linarith [hb.2.2.2.2.2.1, hb.2.2.2.2.2.2]
      have h14 : |((t.1 : ℤ) ^ 2 * (q.1 : ℤ) - (t.2.2.2 : ℤ) ^ 2 * (q.2.2.2 : ℤ))| ≤ 2 * (H : ℤ) := by
        rw [abs_sub_comm]; linarith [hb.2.2.2.2.2.2]
      exact ⟨hb.1, hb.2.2.2.1, hb.2.2.1, h13, h43, h14⟩
  change ∑ t ∈ R2, ((octupleFiber N H P D D' t).card : E) ≤ _
  calc ∑ t ∈ R2, ((octupleFiber N H P D D' t).card : E)
      ≤ (∑ t ∈ R2_A, ((octupleFiber N H P D D' t).card : E)) +
        (∑ t ∈ R2_B, ((octupleFiber N H P D D' t).card : E)) +
        (∑ t ∈ R2_C, ((octupleFiber N H P D D' t).card : E)) := hsum_cov
    _ ≤ (400 * (N : E) * (H : E) / (P : E) ^ 2 +
         1600000 * (H : E) ^ 3 * (P : E) +
         2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E)) +
        (400 * (N : E) * (H : E) / (P : E) ^ 2 +
         1600000 * (H : E) ^ 3 * (P : E) +
         2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E)) +
        (400 * (N : E) * (H : E) / (P : E) ^ 2 +
         1600000 * (H : E) ^ 3 * (P : E) +
         2 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E)) :=
        add_le_add (add_le_add hBA hBB) hBC
    _ = _ := by ring

-- =========================================================================
-- Octuple Rank 1 bound (super clean: pairRank2 via sum_dyadic_min_4_le, rank-1 pairs via trivial P^2 * D')
-- =========================================================================

set_option maxHeartbeats 800000 in
private lemma oct_rank1_fiber_primitive {N H P D D' : ℕ} {t : QuadN}
    (hrk1 : OctRank1 (octupleFiber N H P D D' t)) :
    ∃ r1 r2 r3 r4 d0 : ℕ, 1 ≤ r1 ∧ 1 ≤ r2 ∧ 1 ≤ r3 ∧ 1 ≤ r4 ∧
      (octupleFiber N H P D D' t).card ≤ d0 ∧ d0 ≤ D ∧
      (d0 * r1, d0 * r2, d0 * r3, d0 * r4) ∈ octupleFiber N H P D D' t := by
  let Q := octupleFiber N H P D D' t
  rcases hrk1 with ⟨⟨q0, hq0⟩, hno4, hno3, hno2⟩
  have hprop : ∀ a ∈ Q, ∀ b ∈ Q,
      a.1 * b.2.1 = a.2.1 * b.1 ∧ a.1 * b.2.2.1 = a.2.2.1 * b.1 ∧ a.1 * b.2.2.2 = a.2.2.2 * b.1 := by
    intro a ha b hb
    have hnot : ¬ PairLI4 (toIntQuad a) (toIntQuad b) := fun h => hno2 ⟨hno4, hno3, a, ha, b, hb, h⟩
    simp only [PairLI4, toIntQuad, not_or, not_not] at hnot
    exact ⟨by exact_mod_cast sub_eq_zero.mp hnot.1,
           by exact_mod_cast sub_eq_zero.mp hnot.2.1,
           by exact_mod_cast sub_eq_zero.mp hnot.2.2.1⟩
  have hpos : ∀ q ∈ Q, 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 := by
    intro q hq
    have hm := mem_product.mp (mem_filter.mp hq).1
    have hm2 := mem_product.mp hm.2; have hm3 := mem_product.mp hm2.2
    exact ⟨(Finset.mem_Icc.mp hm.1).1, (Finset.mem_Icc.mp hm2.1).1,
      (Finset.mem_Icc.mp hm3.1).1, (Finset.mem_Icc.mp hm3.2).1⟩
  have hq0p := hpos q0 hq0
  let gcd4N : QuadN → ℕ := fun q => Nat.gcd (Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2.1) q.2.2.2
  have hgcd_pos : ∀ q ∈ Q, 1 ≤ gcd4N q := by
    intro q hq; have hp := hpos q hq
    have h1 := Nat.gcd_pos_of_pos_left q.2.1 (by omega : 0 < q.1)
    have h2 := Nat.gcd_pos_of_pos_left q.2.2.1 h1
    exact Nat.gcd_pos_of_pos_left q.2.2.2 h2
  let g0 := gcd4N q0
  have hg0_pos : 0 < g0 := hgcd_pos q0 hq0
  have hg0_d123 : g0 ∣ Nat.gcd (Nat.gcd q0.1 q0.2.1) q0.2.2.1 := Nat.gcd_dvd_left _ _
  have hg0_d12 : g0 ∣ Nat.gcd q0.1 q0.2.1 := hg0_d123.trans (Nat.gcd_dvd_left _ _)
  let r1 := q0.1 / g0; let r2 := q0.2.1 / g0; let r3 := q0.2.2.1 / g0; let r4 := q0.2.2.2 / g0
  have hr1m : g0 * r1 = q0.1 := Nat.mul_div_cancel' (hg0_d12.trans (Nat.gcd_dvd_left _ _))
  have hr2m : g0 * r2 = q0.2.1 := Nat.mul_div_cancel' (hg0_d12.trans (Nat.gcd_dvd_right _ _))
  have hr3m : g0 * r3 = q0.2.2.1 := Nat.mul_div_cancel' (hg0_d123.trans (Nat.gcd_dvd_right _ _))
  have hr4m : g0 * r4 = q0.2.2.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hrp : 1 ≤ r1 ∧ 1 ≤ r2 ∧ 1 ≤ r3 ∧ 1 ≤ r4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (by_contra h; push Not at h; have h0 := Nat.lt_one_iff.mp h; nlinarith)
  have hprim : gcd4N (r1, r2, r3, r4) = 1 := by
    set d := gcd4N (r1, r2, r3, r4)
    have hd_pos : 0 < d := by
      have h1 := Nat.gcd_pos_of_pos_left r2 (by omega : 0 < r1)
      have h2 := Nat.gcd_pos_of_pos_left r3 h1
      exact Nat.gcd_pos_of_pos_left r4 h2
    have h123 : d ∣ Nat.gcd (Nat.gcd r1 r2) r3 := Nat.gcd_dvd_left _ _
    have h12 : d ∣ Nat.gcd r1 r2 := h123.trans (Nat.gcd_dvd_left _ _)
    have hd1 : g0 * d ∣ q0.1 := hr1m ▸ mul_dvd_mul_left g0 (h12.trans (Nat.gcd_dvd_left _ _))
    have hd2 : g0 * d ∣ q0.2.1 := hr2m ▸ mul_dvd_mul_left g0 (h12.trans (Nat.gcd_dvd_right _ _))
    have hd3 : g0 * d ∣ q0.2.2.1 := hr3m ▸ mul_dvd_mul_left g0 (h123.trans (Nat.gcd_dvd_right _ _))
    have hd4 : g0 * d ∣ q0.2.2.2 := hr4m ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_right _ _)
    have hle : g0 * d ≤ g0 := Nat.le_of_dvd hg0_pos (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hd1 hd2) hd3) hd4)
    nlinarith
  have hmul_all : ∀ q ∈ Q, q = (gcd4N q * r1, gcd4N q * r2, gcd4N q * r3, gcd4N q * r4) ∧ 1 ≤ gcd4N q ∧ gcd4N q ≤ D := by
    intro q hq
    have hqp := hpos q hq; set e := gcd4N q; have he_pos : 1 ≤ e := hgcd_pos q hq
    have he_le : e ≤ D := by
      rcases (mem_filter.mp hq).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hgcd4, _⟩
      exact hgcd4
    have he_d123 : e ∣ Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2.1 := Nat.gcd_dvd_left _ _
    have he_d12 : e ∣ Nat.gcd q.1 q.2.1 := he_d123.trans (Nat.gcd_dvd_left _ _)
    let s1 := q.1 / e; let s2 := q.2.1 / e; let s3 := q.2.2.1 / e; let s4 := q.2.2.2 / e
    have hs1 : e * s1 = q.1 := Nat.mul_div_cancel' (he_d12.trans (Nat.gcd_dvd_left _ _))
    have hs2 : e * s2 = q.2.1 := Nat.mul_div_cancel' (he_d12.trans (Nat.gcd_dvd_right _ _))
    have hs3 : e * s3 = q.2.2.1 := Nat.mul_div_cancel' (he_d123.trans (Nat.gcd_dvd_right _ _))
    have hs4 : e * s4 = q.2.2.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hsp : 1 ≤ s1 ∧ 1 ≤ s2 ∧ 1 ≤ s3 ∧ 1 ≤ s4 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (by_contra h; push Not at h; have h0 := Nat.lt_one_iff.mp h; nlinarith)
    have hpr_s : gcd4N (s1, s2, s3, s4) = 1 := by
      set d := gcd4N (s1, s2, s3, s4)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s4 (Nat.gcd_pos_of_pos_left s3 (Nat.gcd_pos_of_pos_left s2 (by omega)))
      have h123 : d ∣ Nat.gcd (Nat.gcd s1 s2) s3 := Nat.gcd_dvd_left _ _
      have h12 : d ∣ Nat.gcd s1 s2 := h123.trans (Nat.gcd_dvd_left _ _)
      have hd1 : e * d ∣ q.1 := hs1 ▸ mul_dvd_mul_left e (h12.trans (Nat.gcd_dvd_left _ _))
      have hd2 : e * d ∣ q.2.1 := hs2 ▸ mul_dvd_mul_left e (h12.trans (Nat.gcd_dvd_right _ _))
      have hd3 : e * d ∣ q.2.2.1 := hs3 ▸ mul_dvd_mul_left e (h123.trans (Nat.gcd_dvd_right _ _))
      have hd4 : e * d ∣ q.2.2.2 := hs4 ▸ mul_dvd_mul_left e (Nat.gcd_dvd_right _ _)
      have hle : e * d ≤ e := Nat.le_of_dvd (by omega) (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hd1 hd2) hd3) hd4)
      nlinarith
    have hpp := hprop q0 hq0 q hq
    have hc2 : r1 * s2 = r2 * s1 := mul_left_cancel₀ (show g0 * e ≠ 0 by positivity) (by
      calc (g0 * e) * (r1 * s2) = (g0 * r1) * (e * s2) := by ring
        _ = q0.1 * q.2.1 := by rw [hr1m, hs2]
        _ = q0.2.1 * q.1 := hpp.1
        _ = (g0 * r2) * (e * s1) := by rw [hr2m, hs1]
        _ = (g0 * e) * (r2 * s1) := by ring)
    have hc3 : r1 * s3 = r3 * s1 := mul_left_cancel₀ (show g0 * e ≠ 0 by positivity) (by
      calc (g0 * e) * (r1 * s3) = (g0 * r1) * (e * s3) := by ring
        _ = q0.1 * q.2.2.1 := by rw [hr1m, hs3]
        _ = q0.2.2.1 * q.1 := hpp.2.1
        _ = (g0 * r3) * (e * s1) := by rw [hr3m, hs1]
        _ = (g0 * e) * (r3 * s1) := by ring)
    have hc4 : r1 * s4 = r4 * s1 := mul_left_cancel₀ (show g0 * e ≠ 0 by positivity) (by
      calc (g0 * e) * (r1 * s4) = (g0 * r1) * (e * s4) := by ring
        _ = q0.1 * q.2.2.2 := by rw [hr1m, hs4]
        _ = q0.2.2.2 * q.1 := hpp.2.2
        _ = (g0 * r4) * (e * s1) := by rw [hr4m, hs1]
        _ = (g0 * e) * (r4 * s1) := by ring)
    have hr1_eq : r1 = s1 := by
      have hL : gcd4N (r1 * s1, r1 * s2, r1 * s3, r1 * s4) = r1 := by
        dsimp [gcd4N]; rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left]
        have : Nat.gcd (Nat.gcd (Nat.gcd s1 s2) s3) s4 = 1 := hpr_s
        rw [this, mul_one]
      have hR : gcd4N (s1 * r1, s1 * r2, s1 * r3, s1 * r4) = s1 := by
        dsimp [gcd4N]; rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left]
        have : Nat.gcd (Nat.gcd (Nat.gcd r1 r2) r3) r4 = 1 := hprim
        rw [this, mul_one]
      calc r1 = gcd4N (r1 * s1, r1 * s2, r1 * s3, r1 * s4) := hL.symm
        _ = gcd4N (s1 * r1, s1 * r2, s1 * r3, s1 * r4) := by
          rw [mul_comm r1 s1, hc2, hc3, hc4, mul_comm r2 s1, mul_comm r3 s1, mul_comm r4 s1]
        _ = s1 := hR
    have hr2_eq : r2 = s2 := (mul_left_cancel₀ (by omega : r1 ≠ 0) (by rw [hc2, ← hr1_eq, mul_comm])).symm
    have hr3_eq : r3 = s3 := (mul_left_cancel₀ (by omega : r1 ≠ 0) (by rw [hc3, ← hr1_eq, mul_comm])).symm
    have hr4_eq : r4 = s4 := (mul_left_cancel₀ (by omega : r1 ≠ 0) (by rw [hc4, ← hr1_eq, mul_comm])).symm
    refine ⟨?_, he_pos, he_le⟩
    rcases q with ⟨a, b, c, d⟩; simp only [Prod.mk.injEq]
    exact ⟨by rw [hr1_eq, hs1], by rw [hr2_eq, hs2], by rw [hr3_eq, hs3], by rw [hr4_eq, hs4]⟩
  let dSet := Q.image gcd4N
  have hdSet_ne : dSet.Nonempty := ⟨_, Finset.mem_image_of_mem _ hq0⟩
  let d0 := dSet.max' hdSet_ne
  rcases Finset.mem_image.mp (Finset.max'_mem dSet hdSet_ne) with ⟨qm, hqm, hd0_eq⟩
  have hqm_sp := hmul_all qm hqm
  have hcard_le : Q.card ≤ d0 := by
    have hinj : Set.InjOn gcd4N Q := by
      intro a ha b hb heq; rw [(hmul_all a ha).1, (hmul_all b hb).1, heq]
    have hsub : dSet ⊆ Finset.Icc 1 d0 := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(hmul_all q hq).2.1, Finset.le_max' dSet _ hd⟩
    calc Q.card = dSet.card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ (Finset.Icc 1 d0).card := Finset.card_le_card hsub
      _ = d0 := by rw [Nat.card_Icc]; omega
  have hd0_eq' : gcd4N qm = d0 := hd0_eq
  refine ⟨r1, r2, r3, r4, d0, hrp.1, hrp.2.1, hrp.2.2.1, hrp.2.2.2, hcard_le, hd0_eq' ▸ hqm_sp.2.2, ?_⟩
  rw [← hd0_eq', ← hqm_sp.1]; exact hqm

set_option maxHeartbeats 800000 in
lemma sum_oct_rank1_le {N H P D D' : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (hP : 4 ≤ P)
    (_hD : 1 ≤ D) (hDH : D ≤ H) (hD' : 1 ≤ D') :
    (∑ t ∈ (PrimeQuads P).filter (fun t => OctRank1 (octupleFiber N H P D D' t)),
      ((octupleFiber N H P D D' t).card : E)) ≤
      100 * (N : E) ^ (1 / 4 : E) * (H : E) ^ (3 / 4 : E) * (P : E) ^ (5 / 2 : E) +
      36 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) := by
  classical
  let R1 := (PrimeQuads P).filter (fun t => OctRank1 (octupleFiber N H P D D' t))
  have hP_pos : (0 : E) < (P : E) := by exact_mod_cast (show 0 < P by omega)
  have hN_pos : (0 : E) < (N : E) := by exact_mod_cast hN
  have hH_pos : (0 : E) < (H : E) := by exact_mod_cast hH
  let B1 : ℕ := Nat.log 2 D + 2
  let T1 : ℕ → Finset QuadN := fun j =>
    R1.filter (fun t => 2 ^ j ≤ (octupleFiber N H P D D' t).card ∧ (octupleFiber N H P D D' t).card < 2 ^ (j + 1))
  have hR1_layers : ∑ t ∈ R1, ((octupleFiber N H P D D' t).card : E) ≤
      ∑ j ∈ Finset.range B1, (2 * (2 : E) ^ j * ((T1 j).card : E)) := by
    have hcov : R1 = (Finset.range B1).biUnion T1 := by
      ext t; simp only [Finset.mem_biUnion, Finset.mem_range, T1, mem_filter]; constructor
      · intro ht
        have hrk1 := (mem_filter.mp ht).2
        obtain ⟨_, _, _, _, d0, _, _, _, _, hcd0, hd0D, _⟩ := oct_rank1_fiber_primitive hrk1
        have hpos : 1 ≤ (octupleFiber N H P D D' t).card := Finset.card_pos.mpr hrk1.1
        have hleD : (octupleFiber N H P D D' t).card ≤ D := hcd0.trans hd0D
        let j := Nat.log 2 (octupleFiber N H P D D' t).card
        refine ⟨j, ?_, ht, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
        have := Nat.log_mono_right (b := 2) hleD; dsimp [B1]; omega
      · rintro ⟨_, _, ht, _, _⟩; exact ht
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range B1) : Set ℕ) T1 := by
      intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
      have h1 := (mem_filter.mp ht1).2; have h2 := (mem_filter.mp ht2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
      · have : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    rw [hcov, Finset.sum_biUnion hdisj]; apply sum_le_sum; intro j _
    calc
      ∑ t ∈ T1 j, ((octupleFiber N H P D D' t).card : E) ≤ ∑ _t ∈ T1 j, (2 * (2 : E) ^ j) := by
        apply sum_le_sum; intro t ht
        have : ((octupleFiber N H P D D' t).card : E) ≤ (2 : E) ^ (j + 1) := by exact_mod_cast (mem_filter.mp ht).2.2.le
        rw [pow_succ'] at this; linarith
      _ = 2 * (2 : E) ^ j * ((T1 j).card : E) := by simp; ring
  let PrimePairs : Finset (ℕ × ℕ) := ((Finset.Ico P (2 * P)) ×ˢ (Finset.Ico P (2 * P))).filter
    (fun p => Nat.Prime p.1 ∧ Nat.Prime p.2 ∧ p.1 ≠ p.2)
  have hPP_card : (PrimePairs.card : E) ≤ (P : E) ^ 2 := by
    have h1 := Finset.card_filter_le ((Finset.Ico P (2 * P)) ×ˢ (Finset.Ico P (2 * P)))
      (fun p => Nat.Prime p.1 ∧ Nat.Prime p.2 ∧ p.1 ≠ p.2)
    simp only [Finset.card_product, Nat.card_Ico, show 2 * P - P = P by omega] at h1
    have : (PrimePairs.card : E) ≤ (P : E) * (P : E) := by exact_mod_cast h1
    linarith
  let pairFiber : ℕ → (ℕ × ℕ) → Finset (ℕ × ℕ) := fun j p =>
    let K := 2 ^ j; let Rmax := 2 * N / (K * P ^ 2)
    ((Finset.Icc 1 Rmax) ×ˢ (Finset.Icc 1 Rmax)).filter (fun r =>
      K * (p.1 ^ 2 * r.1) ≤ 2 * N ∧ K * (p.2 ^ 2 * r.2) ≤ 2 * N ∧
      1 ≤ |((p.1 : ℤ) ^ 2 * (r.1 : ℤ) - (p.2 : ℤ) ^ 2 * (r.2 : ℤ))| ∧
      (K : ℤ) * |((p.1 : ℤ) ^ 2 * (r.1 : ℤ) - (p.2 : ℤ) ^ 2 * (r.2 : ℤ))| < (H : ℤ) ∧
      Nat.gcd r.1 r.2 ≤ D')
  let pairRank2 : ℕ → (ℕ × ℕ) → Prop := fun j p =>
    ∃ u ∈ pairFiber j p, ∃ v ∈ pairFiber j p, (u.1 : ℤ) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ) ≠ 0
  have hT1_bound : ∀ j ∈ Finset.range B1,
      2 * (2 : E) ^ j * ((T1 j).card : E) ≤
        2 * (2 : E) ^ j * min ((P : E) ^ 4) (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4) +
        18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (2 : E) ^ j := by
    intro j _
    by_cases hne : (T1 j).Nonempty
    · have hK_le_H : 2 ^ j ≤ H := by
        rcases hne with ⟨t0, ht0⟩
        rcases mem_filter.mp ht0 with ⟨ht0_R1, hge, _⟩
        obtain ⟨_, _, _, _, d0, _, _, _, _, hcd0, hd0D, _⟩ := oct_rank1_fiber_primitive (mem_filter.mp ht0_R1).2
        omega
      let K := 2 ^ j
      have hK_pos : 0 < K := Nat.pos_of_ne_zero (by positivity)
      have hKR_pos : (0 : E) < (K : E) := by positivity
      have hex_prim : ∀ t ∈ T1 j, ∃ r : QuadN,
          (r.1, r.2.1) ∈ pairFiber j (t.1, t.2.1) ∧
          (K : ℤ) * |((t.1 : ℤ) ^ 2 * (r.1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * (r.2.2.1 : ℤ))| < (H : ℤ) ∧
          (K : ℤ) * |((t.1 : ℤ) ^ 2 * (r.1 : ℤ) - (t.2.2.2 : ℤ) ^ 2 * (r.2.2.2 : ℤ))| < (H : ℤ) ∧
          IsMinPrimeSqDiv P t.2.2.1 (t.2.2.1 ^ 2 * r.2.2.1) ∧
          IsMinPrimeSqDiv P t.2.2.2 (t.2.2.2 ^ 2 * r.2.2.2) := by
        intro t ht
        rcases mem_filter.mp ht with ⟨ht_R1, hge, _⟩
        have ht_pr := (mem_filter.mp ht_R1).1
        have hfl_pr := mem_filter.mp ht_pr
        obtain ⟨r1, r2, r3, r4, d0, hr1, hr2, hr3, hr4, hcd0, _, hmem⟩ :=
          oct_rank1_fiber_primitive (mem_filter.mp ht_R1).2
        have hK_le_d0 : K ≤ d0 := hge.trans hcd0
        rcases (mem_filter.mp hmem).2 with ⟨_, h1u, h2u, _, _, hd12_1, hd12, hd13, hd14, _, _, hm3, hm4, _, hgcd12_raw⟩
        have hp1_ge : P ≤ t.1 := (Finset.mem_Ico.mp (mem_product.mp hfl_pr.1).1).1
        have hp2_ge : P ≤ t.2.1 := (Finset.mem_Ico.mp (mem_product.mp (mem_product.mp hfl_pr.1).2).1).1
        have h1_le : K * (t.1 ^ 2 * r1) ≤ 2 * N := by
          calc K * (t.1 ^ 2 * r1) ≤ d0 * (t.1 ^ 2 * r1) := Nat.mul_le_mul_right _ hK_le_d0
            _ = t.1 ^ 2 * (d0 * r1) := by ring
            _ ≤ 2 * N := h1u
        have h2_le : K * (t.2.1 ^ 2 * r2) ≤ 2 * N := by
          calc K * (t.2.1 ^ 2 * r2) ≤ d0 * (t.2.1 ^ 2 * r2) := Nat.mul_le_mul_right _ hK_le_d0
            _ = t.2.1 ^ 2 * (d0 * r2) := by ring
            _ ≤ 2 * N := h2u
        have hr1_le : r1 ≤ 2 * N / (K * P ^ 2) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
          calc r1 * (K * P ^ 2) = K * (P ^ 2 * r1) := by ring
            _ ≤ K * (t.1 ^ 2 * r1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp1_ge 2))
            _ ≤ 2 * N := h1_le)
        have hr2_le : r2 ≤ 2 * N / (K * P ^ 2) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
          calc r2 * (K * P ^ 2) = K * (P ^ 2 * r2) := by ring
            _ ≤ K * (t.2.1 ^ 2 * r2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp2_ge 2))
            _ ≤ 2 * N := h2_le)
        have hdiff_scale : ∀ (pA pB qA qB : ℕ),
            |((pB : ℤ) ^ 2 * ((d0 * qB : ℕ) : ℤ) - (pA : ℤ) ^ 2 * ((d0 * qA : ℕ) : ℤ))| < (H : ℤ) →
            (K : ℤ) * |((pA : ℤ) ^ 2 * (qA : ℤ) - (pB : ℤ) ^ 2 * (qB : ℤ))| < (H : ℤ) := by
          intro pA pB qA qB hlt
          have hrew : |((pB : ℤ) ^ 2 * ((d0 * qB : ℕ) : ℤ) - (pA : ℤ) ^ 2 * ((d0 * qA : ℕ) : ℤ))| =
              (d0 : ℤ) * |((pA : ℤ) ^ 2 * (qA : ℤ) - (pB : ℤ) ^ 2 * (qB : ℤ))| := by
            push_cast
            rw [show (pB : ℤ) ^ 2 * ((d0 : ℤ) * (qB : ℤ)) - (pA : ℤ) ^ 2 * ((d0 : ℤ) * (qA : ℤ)) =
              (-(d0 : ℤ)) * ((pA : ℤ) ^ 2 * (qA : ℤ) - (pB : ℤ) ^ 2 * (qB : ℤ)) by ring,
              abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg d0)]
          rw [hrew] at hlt
          have hKd0Z : (K : ℤ) ≤ (d0 : ℤ) := by exact_mod_cast hK_le_d0
          have hmul := mul_le_mul_of_nonneg_right hKd0Z (abs_nonneg ((pA : ℤ) ^ 2 * (qA : ℤ) - (pB : ℤ) ^ 2 * (qB : ℤ)))
          linarith
        have h12_ge1 : 1 ≤ |((t.1 : ℤ) ^ 2 * (r1 : ℤ) - (t.2.1 : ℤ) ^ 2 * (r2 : ℤ))| := by
          apply Int.one_le_abs; intro h0
          have h0' : (t.2.1 : ℤ) ^ 2 * ((d0 * r2 : ℕ) : ℤ) - (t.1 : ℤ) ^ 2 * ((d0 * r1 : ℕ) : ℤ) = 0 := by
            push_cast; linear_combination -(d0 : ℤ) * h0
          rw [h0', abs_zero] at hd12_1; omega
        have hgcd12 : Nat.gcd r1 r2 ≤ D' := by
          rw [Nat.gcd_mul_left] at hgcd12_raw
          have : 1 ≤ d0 := by omega
          nlinarith
        refine ⟨(r1, r2, r3, r4), ?_, hdiff_scale t.1 t.2.2.1 r1 r3 hd13,
          hdiff_scale t.1 t.2.2.2 r1 r4 hd14,
          isMinPrimeSqDiv_of_mul_dvd hm3,
          isMinPrimeSqDiv_of_mul_dvd hm4⟩
        simp only [pairFiber, mem_filter, mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hr1, hr1_le⟩, ⟨hr2, hr2_le⟩⟩, h1_le, h2_le, h12_ge1,
          hdiff_scale t.1 t.2.1 r1 r2 hd12, hgcd12⟩
      let rOf : QuadN → QuadN := fun t => if h : t ∈ T1 j then Classical.choose (hex_prim t h) else (1, 1, 1, 1)
      have hrOf : ∀ t ∈ T1 j,
          ((rOf t).1, (rOf t).2.1) ∈ pairFiber j (t.1, t.2.1) ∧
          (K : ℤ) * |((t.1 : ℤ) ^ 2 * ((rOf t).1 : ℤ) - (t.2.2.1 : ℤ) ^ 2 * ((rOf t).2.2.1 : ℤ))| < (H : ℤ) ∧
          (K : ℤ) * |((t.1 : ℤ) ^ 2 * ((rOf t).1 : ℤ) - (t.2.2.2 : ℤ) ^ 2 * ((rOf t).2.2.2 : ℤ))| < (H : ℤ) ∧
          IsMinPrimeSqDiv P t.2.2.1 (t.2.2.1 ^ 2 * (rOf t).2.2.1) ∧
          IsMinPrimeSqDiv P t.2.2.2 (t.2.2.2 ^ 2 * (rOf t).2.2.2) := by
        intro t ht; simp only [rOf, ht, ↓reduceDIte]; exact Classical.choose_spec (hex_prim t ht)
      -- Projection: for fixed (p1, p2, r1, r2), at most (3 * H / K)^2 choices for (p3, p4)
      have hproj : ∀ (U : Finset QuadN) (PP : Finset (ℕ × ℕ)),
          U ⊆ T1 j → (∀ t ∈ U, (t.1, t.2.1) ∈ PP) →
          (U.card : E) ≤ (9 * (H : E) ^ 2 / (K : E) ^ 2) * ∑ p ∈ PP, ((pairFiber j p).card : E) := by
        intro U PP hUsub hUpp
        let keyU : QuadN → (ℕ × ℕ) × (ℕ × ℕ) := fun t => ((t.1, t.2.1), ((rOf t).1, (rOf t).2.1))
        let Dom := PP.biUnion (fun p => (pairFiber j p).image (fun r => (p, r)))
        have hDom_card : Dom.card = ∑ p ∈ PP, (pairFiber j p).card := by
          rw [card_biUnion]
          · apply sum_congr rfl; intro p _
            exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
          · intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x hx1 hx2; rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; exact hne (congrArg Prod.fst h).symm
        have hkey_in : ∀ t ∈ U, keyU t ∈ Dom := fun t ht =>
          mem_biUnion.mpr ⟨(t.1, t.2.1), hUpp t ht, Finset.mem_image_of_mem _ (hrOf t (hUsub ht)).1⟩
        have hfib_le : ∀ w ∈ Dom, ((U.filter (fun t => keyU t = w)).card : E) ≤ 9 * (H : E) ^ 2 / (K : E) ^ 2 := by
          intro w _
          let F := U.filter (fun t => keyU t = w)
          let c0 : ℤ := (w.1.1 : ℤ) ^ 2 * (w.2.1 : ℤ)
          let R_nat : ℕ := H / K
          let R_int : ℤ := (R_nat : ℤ)
          let I := Finset.Icc (c0 - R_int) (c0 + R_int)
          let mp : QuadN → ℤ × ℤ := fun t =>
            ((t.2.2.1 : ℤ) ^ 2 * ((rOf t).2.2.1 : ℤ), (t.2.2.2 : ℤ) ^ 2 * ((rOf t).2.2.2 : ℤ))
          have hmp_inj : Set.InjOn mp F := by
            intro t1 ht1 t2 ht2 heq
            rcases mem_filter.mp ht1 with ⟨ht1U, hk1⟩; rcases mem_filter.mp ht2 with ⟨ht2U, hk2⟩
            have hk : keyU t1 = keyU t2 := hk1.trans hk2.symm
            have hp1 : t1.1 = t2.1 := congrArg (fun x => x.1.1) hk
            have hp2 : t1.2.1 = t2.2.1 := congrArg (fun x => x.1.2) hk
            have hm3_1 := (hrOf t1 (hUsub ht1U)).2.2.2.1; have hm3_2 := (hrOf t2 (hUsub ht2U)).2.2.2.1
            have hm4_1 := (hrOf t1 (hUsub ht1U)).2.2.2.2; have hm4_2 := (hrOf t2 (hUsub ht2U)).2.2.2.2
            have heq3 : t1.2.2.1 ^ 2 * (rOf t1).2.2.1 = t2.2.2.1 ^ 2 * (rOf t2).2.2.1 := by
              have := congrArg Prod.fst heq; dsimp [mp] at this; exact_mod_cast this
            have heq4 : t1.2.2.2 ^ 2 * (rOf t1).2.2.2 = t2.2.2.2 ^ 2 * (rOf t2).2.2.2 := by
              have := congrArg Prod.snd heq; dsimp [mp] at this; exact_mod_cast this
            have hp3 : t1.2.2.1 = t2.2.2.1 := isMinPrimeSqDiv_unique hm3_1 (heq3 ▸ hm3_2)
            have hp4 : t1.2.2.2 = t2.2.2.2 := isMinPrimeSqDiv_unique hm4_1 (heq4 ▸ hm4_2)
            rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩
            simp only [Prod.mk.injEq] at hp1 hp2 hp3 hp4 ⊢; exact ⟨hp1, hp2, hp3, hp4⟩
          have hmp_sub : F.image mp ⊆ I ×ˢ I := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨t, htF, rfl⟩
            rcases mem_filter.mp htF with ⟨htU, hkw⟩
            have hc_eq : (t.1 : ℤ) ^ 2 * ((rOf t).1 : ℤ) = c0 := by
              have h1 : t.1 = w.1.1 := congrArg (fun x => x.1.1) hkw
              have h2 : (rOf t).1 = w.2.1 := congrArg (fun x => x.2.1) hkw
              dsimp [c0]; rw [h1, h2]
            have hbound : ∀ y : ℤ, (K : ℤ) * |c0 - y| < (H : ℤ) → y ∈ I := by
              intro y hy
              have hlt_nat : H < K * (R_nat + 1) := by
                have hdm := Nat.div_add_mod H K
                have hmod := Nat.mod_lt H hK_pos
                dsimp [R_nat]; nlinarith
              have hltZ : (H : ℤ) < (K : ℤ) * (R_int + 1) := by
                dsimp [R_int]; exact_mod_cast hlt_nat
              have hle : |c0 - y| ≤ R_int := by
                have hKZ : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK_pos
                have : |c0 - y| < R_int + 1 := by nlinarith
                omega
              have habs := abs_le.mp hle
              exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
            have h3 := (hrOf t (hUsub htU)).2.1; rw [hc_eq] at h3
            have h4 := (hrOf t (hUsub htU)).2.2.1; rw [hc_eq] at h4
            exact mem_product.mpr ⟨hbound _ h3, hbound _ h4⟩
          have hI_card : (I.card : E) ≤ 3 * (H : E) / (K : E) := by
            have hR_nn : 0 ≤ R_int := Nat.cast_nonneg R_nat
            have hcardI : I.card = (2 * R_int + 1).toNat := by dsimp [I]; rw [Int.card_Icc]; congr 1; ring
            have hI_Z : (I.card : ℤ) = 2 * R_int + 1 := by rw [hcardI]; exact Int.toNat_of_nonneg (by linarith)
            have hRK : (K : ℤ) * R_int ≤ (H : ℤ) := by dsimp [R_int, R_nat]; exact_mod_cast Nat.mul_div_le H K
            have h1 : (K : ℤ) * (I.card : ℤ) ≤ 3 * (H : ℤ) := by
              have hKH : (K : ℤ) ≤ (H : ℤ) := by exact_mod_cast hK_le_H
              nlinarith
            have h1E : (K : E) * (I.card : E) ≤ 3 * (H : E) := by exact_mod_cast h1
            rw [le_div_iff₀ hKR_pos]; linarith
          have hF_le : (F.card : E) ≤ (I.card : E) ^ 2 := by
            have hnat : F.card ≤ I.card * I.card := by
              calc F.card = (F.image mp).card := (Finset.card_image_iff.mpr hmp_inj).symm
                _ ≤ (I ×ˢ I).card := Finset.card_le_card hmp_sub
                _ = I.card * I.card := Finset.card_product I I
            have hr : (F.card : E) ≤ (I.card : E) * (I.card : E) := by exact_mod_cast hnat
            linarith
          calc (F.card : E) ≤ (I.card : E) ^ 2 := hF_le
            _ ≤ (3 * (H : E) / (K : E)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hI_card 2
            _ = 9 * (H : E) ^ 2 / (K : E) ^ 2 := by ring
        have hpart : U.card = ∑ w ∈ Dom, (U.filter (fun t => keyU t = w)).card := by
          rw [← card_biUnion]
          · congr 1; ext t; simp only [Finset.mem_biUnion, mem_filter]; constructor
            · intro ht; exact ⟨keyU t, hkey_in t ht, ht, rfl⟩
            · rintro ⟨_, _, ht, _⟩; exact ht
          · intro w1 _ w2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
            exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        calc
          (U.card : E) = ∑ w ∈ Dom, ((U.filter (fun t => keyU t = w)).card : E) := by rw [hpart, Nat.cast_sum]
          _ ≤ ∑ _w ∈ Dom, (9 * (H : E) ^ 2 / (K : E) ^ 2) := sum_le_sum hfib_le
          _ = (Dom.card : E) * (9 * (H : E) ^ 2 / (K : E) ^ 2) := by simp
          _ = (9 * (H : E) ^ 2 / (K : E) ^ 2) * ∑ p ∈ PP, ((pairFiber j p).card : E) := by
            rw [hDom_card, Nat.cast_sum, mul_comm]
      -- Split T1 j into T1_rk2 (pairRank2) and T1_rk1 (not pairRank2)
      let T1_rk2 := (T1 j).filter (fun t => pairRank2 j (t.1, t.2.1))
      let T1_rk1 := (T1 j).filter (fun t => ¬ pairRank2 j (t.1, t.2.1))
      have hsplit : (T1 j).card = T1_rk2.card + T1_rk1.card :=
        (Finset.card_filter_add_card_filter_not (s := T1 j) (p := fun t => pairRank2 j (t.1, t.2.1))).symm
      have hT1_rk2_triv : (T1_rk2.card : E) ≤ (P : E) ^ 4 :=
        (by exact_mod_cast (((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans
          (Finset.card_filter_le _ _)) : (T1_rk2.card : E) ≤ ((PrimeQuads P).card : E)).trans (card_primeQuads_le P)
      let PP2 := PrimePairs.filter (fun p => pairRank2 j p)
      have hT1_rk2_lat : (T1_rk2.card : E) ≤ 1800 * (N : E) * (H : E) ^ 3 / ((K : E) ^ 4 * (P : E) ^ 2) := by
        have h1 := hproj T1_rk2 PP2 (Finset.filter_subset _ _) (by
          intro t ht; rcases mem_filter.mp ht with ⟨ht_T1, hrk2⟩
          have hfl := mem_filter.mp (mem_filter.mp (mem_filter.mp ht_T1).1).1
          rcases hfl.2 with ⟨hp1_t, hp2_t, _, _, h12_t, _, _, _, _, _⟩
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hfl.1).1,
            (mem_product.mp (mem_product.mp hfl.1).2).1⟩, hp1_t, hp2_t, h12_t⟩, hrk2⟩)
        have hfib2 : ∀ p ∈ PP2, ((pairFiber j p).card : E) ≤ 200 * (N : E) * (H : E) / ((K : E) ^ 2 * (P : E) ^ 4) := by
          intro p hp; rcases mem_filter.mp hp with ⟨hp_pp, hrk2⟩
          have hp_prod := mem_product.mp (mem_filter.mp hp_pp).1
          have hp1_ge : P ≤ p.1 := (Finset.mem_Ico.mp hp_prod.1).1
          have hp2_ge : P ≤ p.2 := (Finset.mem_Ico.mp hp_prod.2).1
          let S2 := (pairFiber j p).image (fun r : ℕ × ℕ => ((r.1 : ℤ), (r.2 : ℤ)))
          have hS2_card : S2.card = (pairFiber j p).card :=
            Finset.card_image_of_injective _ (fun a b h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp only [Prod.mk.injEq, Nat.cast_inj] at h ⊢; exact h)
          have hbox2 := card_rank2_box_le
            (p1 := (p.1 : E) ^ 2) (p2 := (p.2 : E) ^ 2) (A := 2 * (N : E) / (K : E)) (B := (H : E) / (K : E))
            (pow_pos (by exact_mod_cast (show 0 < p.1 by omega)) 2)
            (pow_pos (by exact_mod_cast (show 0 < p.2 by omega)) 2) (by positivity) (by positivity) S2
            (by intro v hv; rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
                have hrf := (mem_filter.mp hr).2
                have h1 : (K : E) * ((p.1 : E) ^ 2 * (r.1 : E)) ≤ 2 * (N : E) := by exact_mod_cast hrf.1
                have hd : (K : E) * |(p.1 : E) ^ 2 * (r.1 : E) - (p.2 : E) ^ 2 * (r.2 : E)| ≤ (H : E) := by
                  exact_mod_cast hrf.2.2.2.1.le
                refine ⟨?_, ?_⟩
                · rw [Int.cast_natCast, abs_of_nonneg (by positivity), le_div_iff₀ hKR_pos]
                  nlinarith
                · simp only [Int.cast_natCast]; rw [le_div_iff₀ hKR_pos]; nlinarith)
            (by rcases hrk2 with ⟨u, hu, v, hv, hne⟩
                exact ⟨((u.1 : ℤ), (u.2 : ℤ)), Finset.mem_image_of_mem _ hu, ((v.1 : ℤ), (v.2 : ℤ)), Finset.mem_image_of_mem _ hv, hne⟩)
          rw [← hS2_card]
          have hden : (P : E) ^ 4 ≤ (p.1 : E) ^ 2 * (p.2 : E) ^ 2 := by
            have h1' : (P : E) ^ 2 ≤ (p.1 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp1_ge 2
            have h2' : (P : E) ^ 2 ≤ (p.2 : E) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hp2_ge 2
            calc (P : E) ^ 4 = (P : E) ^ 2 * (P : E) ^ 2 := by ring
              _ ≤ _ := mul_le_mul h1' h2' (by positivity) (by positivity)
          calc
            (S2.card : E) ≤ 100 * (2 * (N : E) / (K : E)) * ((H : E) / (K : E)) / ((p.1 : E) ^ 2 * (p.2 : E) ^ 2) := hbox2
            _ = (200 * (N : E) * (H : E) / (K : E) ^ 2) / ((p.1 : E) ^ 2 * (p.2 : E) ^ 2) := by ring
            _ ≤ (200 * (N : E) * (H : E) / (K : E) ^ 2) / (P : E) ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos 4) hden
            _ = 200 * (N : E) * (H : E) / ((K : E) ^ 2 * (P : E) ^ 4) := by ring
        have hsum2 : ∑ p ∈ PP2, ((pairFiber j p).card : E) ≤ 200 * (N : E) * (H : E) / ((K : E) ^ 2 * (P : E) ^ 2) := by
          calc _ ≤ ∑ _p ∈ PP2, (200 * (N : E) * (H : E) / ((K : E) ^ 2 * (P : E) ^ 4)) := sum_le_sum hfib2
            _ = (PP2.card : E) * (200 * (N : E) * (H : E) / ((K : E) ^ 2 * (P : E) ^ 4)) := by simp
            _ ≤ (P : E) ^ 2 * (200 * (N : E) * (H : E) / ((K : E) ^ 2 * (P : E) ^ 4)) := by
              have hle : (PP2.card : E) ≤ (PrimePairs.card : E) := by exact_mod_cast Finset.card_filter_le _ _
              exact mul_le_mul_of_nonneg_right (hle.trans hPP_card) (by positivity)
            _ = 200 * (N : E) * (H : E) / ((K : E) ^ 2 * (P : E) ^ 2) := by field_simp [hP_pos.ne']
        calc (T1_rk2.card : E) ≤ (9 * (H : E) ^ 2 / (K : E) ^ 2) * (200 * (N : E) * (H : E) / ((K : E) ^ 2 * (P : E) ^ 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
          _ = 1800 * (N : E) * (H : E) ^ 3 / ((K : E) ^ 4 * (P : E) ^ 2) := by ring
      -- Trivial rank-1 pair fiber bound: |pairFiber j p| <= D' when not pairRank2!
      let PP1 := PrimePairs.filter (fun p => (pairFiber j p).Nonempty ∧ ¬ pairRank2 j p)
      have hpair1_card : ∀ p ∈ PP1, ((pairFiber j p).card : E) ≤ (D' : E) := by
        intro p hp
        rcases mem_filter.mp hp with ⟨_, ⟨r0, hr0⟩, hno2⟩
        have hprop : ∀ a ∈ pairFiber j p, ∀ b ∈ pairFiber j p, a.1 * b.2 = a.2 * b.1 := by
          intro a ha b hb
          have h : ¬ ((a.1 : ℤ) * (b.2 : ℤ) - (a.2 : ℤ) * (b.1 : ℤ) ≠ 0) := fun hne => hno2 ⟨a, ha, b, hb, hne⟩
          push Not at h; exact_mod_cast sub_eq_zero.mp h
        have hr0p : 1 ≤ r0.1 ∧ 1 ≤ r0.2 := by
          have h := mem_product.mp (mem_filter.mp hr0).1
          exact ⟨(Finset.mem_Icc.mp h.1).1, (Finset.mem_Icc.mp h.2).1⟩
        let g0 := Nat.gcd r0.1 r0.2; have hg0p : 0 < g0 := Nat.gcd_pos_of_pos_left _ (by omega)
        let u := r0.1 / g0; let v := r0.2 / g0
        have hu : g0 * u = r0.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hv : g0 * v = r0.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hup : 1 ≤ u ∧ 1 ≤ v := ⟨by by_contra h; push Not at h; rw [Nat.lt_one_iff.mp h, mul_zero] at hu; omega,
          by by_contra h; push Not at h; rw [Nat.lt_one_iff.mp h, mul_zero] at hv; omega⟩
        have hprim_uv : Nat.gcd u v = 1 := by
          set d := Nat.gcd u v; have hdp : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
          have hle : g0 * d ≤ g0 := Nat.le_of_dvd hg0p (Nat.dvd_gcd (hu ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_left _ _))
            (hv ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_right _ _)))
          nlinarith
        have hmul_r : ∀ r ∈ pairFiber j p, r = (Nat.gcd r.1 r.2 * u, Nat.gcd r.1 r.2 * v) ∧ 1 ≤ Nat.gcd r.1 r.2 ∧ Nat.gcd r.1 r.2 ≤ D' := by
          intro r hr
          have hrp : 1 ≤ r.1 ∧ 1 ≤ r.2 := by
            have h := mem_product.mp (mem_filter.mp hr).1
            exact ⟨(Finset.mem_Icc.mp h.1).1, (Finset.mem_Icc.mp h.2).1⟩
          set e := Nat.gcd r.1 r.2; have hep : 1 ≤ e := Nat.gcd_pos_of_pos_left _ (by omega)
          have heD : e ≤ D' := (mem_filter.mp hr).2.2.2.2.2
          let s1 := r.1 / e; let s2 := r.2 / e
          have hs1 : e * s1 = r.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
          have hs2 : e * s2 = r.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
          have hsp : 1 ≤ s1 ∧ 1 ≤ s2 := ⟨by by_contra h; push Not at h; rw [Nat.lt_one_iff.mp h, mul_zero] at hs1; omega,
            by by_contra h; push Not at h; rw [Nat.lt_one_iff.mp h, mul_zero] at hs2; omega⟩
          have hpr_s : Nat.gcd s1 s2 = 1 := by
            set d := Nat.gcd s1 s2; have hdp : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
            have hle : e * d ≤ e := Nat.le_of_dvd (by omega) (Nat.dvd_gcd (hs1 ▸ mul_dvd_mul_left e (Nat.gcd_dvd_left _ _))
              (hs2 ▸ mul_dvd_mul_left e (Nat.gcd_dvd_right _ _)))
            nlinarith
          have huvs : u * s2 = v * s1 := mul_left_cancel₀ (show g0 * e ≠ 0 by positivity) (by
            calc (g0 * e) * (u * s2) = (g0 * u) * (e * s2) := by ring
              _ = r0.1 * r.2 := by rw [hu, hs2]
              _ = r0.2 * r.1 := hprop r0 hr0 r hr
              _ = (g0 * v) * (e * s1) := by rw [hv, hs1]
              _ = (g0 * e) * (v * s1) := by ring)
          have hu_eq : u = s1 := by
            calc u = Nat.gcd (u * s1) (u * s2) := by rw [Nat.gcd_mul_left, hpr_s, mul_one]
              _ = Nat.gcd (s1 * u) (s1 * v) := by rw [mul_comm u s1, huvs, mul_comm v s1]
              _ = s1 := by rw [Nat.gcd_mul_left, hprim_uv, mul_one]
          have hv_eq : v = s2 := (mul_left_cancel₀ (by omega : u ≠ 0) (by rw [huvs, ← hu_eq, mul_comm])).symm
          refine ⟨?_, hep, heD⟩; rcases r with ⟨a, b⟩; simp only [Prod.mk.injEq]
          exact ⟨by rw [hu_eq, hs1], by rw [hv_eq, hs2]⟩
        have hinj : Set.InjOn (fun r : ℕ × ℕ => Nat.gcd r.1 r.2) (pairFiber j p) := by
          intro a ha b hb heq; dsimp only at heq; rw [(hmul_r a ha).1, (hmul_r b hb).1, heq]
        have hsub : (pairFiber j p).image (fun r => Nat.gcd r.1 r.2) ⊆ Finset.Icc 1 D' := by
          intro e he; rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
          exact Finset.mem_Icc.mpr ⟨(hmul_r r hr).2.1, (hmul_r r hr).2.2⟩
        have hnat : (pairFiber j p).card ≤ D' := by
          calc (pairFiber j p).card = ((pairFiber j p).image (fun r => Nat.gcd r.1 r.2)).card :=
              (Finset.card_image_iff.mpr hinj).symm
            _ ≤ (Finset.Icc 1 D').card := Finset.card_le_card hsub
            _ = D' := by rw [Nat.card_Icc]; omega
        exact_mod_cast hnat
      have hT1_rk1 : (T1_rk1.card : E) ≤ 9 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (K : E) ^ 2 := by
        have h1 := hproj T1_rk1 PP1 (Finset.filter_subset _ _) (by
          intro t ht; rcases mem_filter.mp ht with ⟨ht_T1, hnot2⟩
          have hfl := mem_filter.mp (mem_filter.mp (mem_filter.mp ht_T1).1).1
          rcases hfl.2 with ⟨hp1_t, hp2_t, _, _, h12_t, _, _, _, _, _⟩
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hfl.1).1,
            (mem_product.mp (mem_product.mp hfl.1).2).1⟩, hp1_t, hp2_t, h12_t⟩,
            ⟨_, (hrOf t ht_T1).1⟩, hnot2⟩)
        have hsum1 : ∑ p ∈ PP1, ((pairFiber j p).card : E) ≤ (P : E) ^ 2 * (D' : E) := by
          calc _ ≤ ∑ _p ∈ PP1, (D' : E) := sum_le_sum hpair1_card
            _ = (PP1.card : E) * (D' : E) := by simp
            _ ≤ (P : E) ^ 2 * (D' : E) := by
              have hle : (PP1.card : E) ≤ (PrimePairs.card : E) := by exact_mod_cast Finset.card_filter_le _ _
              exact mul_le_mul_of_nonneg_right (hle.trans hPP_card) (Nat.cast_nonneg _)
        calc (T1_rk1.card : E) ≤ (9 * (H : E) ^ 2 / (K : E) ^ 2) * ((P : E) ^ 2 * (D' : E)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum1 (by positivity))
          _ = 9 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (K : E) ^ 2 := by ring
      have hK_cast : (K : E) = (2 : E) ^ j := by dsimp [K]; push_cast; rfl
      have h2K_rk2 : 2 * (2 : E) ^ j * (T1_rk2.card : E) ≤
          2 * (2 : E) ^ j * min ((P : E) ^ 4) (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_min hT1_rk2_triv ?_
        rw [hK_cast] at hT1_rk2_lat
        have hrew : 1800 * (N : E) * (H : E) ^ 3 / (((2 : E) ^ j) ^ 4 * (P : E) ^ 2) =
            1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4 := by ring
        linarith
      have h2K_rk1 : 2 * (2 : E) ^ j * (T1_rk1.card : E) ≤
          18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (2 : E) ^ j := by
        rw [hK_cast] at hT1_rk1
        have h := mul_le_mul_of_nonneg_left hT1_rk1 (by positivity : (0 : E) ≤ 2 * (2 : E) ^ j)
        have hrew : 2 * (2 : E) ^ j * (9 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / ((2 : E) ^ j) ^ 2) =
            18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (2 : E) ^ j := by
          field_simp [pow_ne_zero j (by norm_num : (2 : E) ≠ 0)]; ring
        linarith
      have hsplitR : ((T1 j).card : E) = (T1_rk2.card : E) + (T1_rk1.card : E) := by exact_mod_cast hsplit
      rw [hsplitR]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, mul_zero]
      have h1 : 0 ≤ min ((P : E) ^ 4) (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4) :=
        le_min (by positivity) (by positivity)
      positivity
  -- Sum both terms over j in range B1
  have hS1a : ∑ j ∈ Finset.range B1,
      2 * (2 : E) ^ j * min ((P : E) ^ 4) (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4) ≤
      100 * (N : E) ^ (1 / 4 : E) * (H : E) ^ (3 / 4 : E) * (P : E) ^ (5 / 2 : E) := by
    have hsum := sum_dyadic_min_4_le B1 (U := (P : E) ^ 4)
      (V := 1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2) (by positivity) (by positivity)
    have hrew : ∑ j ∈ Finset.range B1,
        2 * (2 : E) ^ j * min ((P : E) ^ 4) (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4) =
        2 * ∑ j ∈ Finset.range B1,
          (2 : E) ^ j * min ((P : E) ^ 4) (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4) := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; ring
    have hsimp : ((P : E) ^ 4) ^ (3 / 4 : E) * (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2) ^ (1 / 4 : E) ≤
        8 * ((N : E) ^ (1 / 4 : E) * (H : E) ^ (3 / 4 : E) * (P : E) ^ (5 / 2 : E)) := by
      have hP1 : ((P : E) ^ 4) ^ (3 / 4 : E) = (P : E) ^ 3 := by
        rw [← rpow_natCast (P : E) 4, ← rpow_mul hP_pos.le]; norm_num
      have hV1 : (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2) ^ (1 / 4 : E) =
          (1800 : E) ^ (1 / 4 : E) * (N : E) ^ (1 / 4 : E) * (H : E) ^ (3 / 4 : E) / (P : E) ^ (1 / 2 : E) := by
        rw [div_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
          mul_rpow (by positivity) hN_pos.le, ← rpow_natCast (H : E) 3, ← rpow_mul hH_pos.le,
          ← rpow_natCast (P : E) 2, ← rpow_mul hP_pos.le]; norm_num
      have hP52 : (P : E) ^ 3 / (P : E) ^ (1 / 2 : E) = (P : E) ^ (5 / 2 : E) := by
        rw [← rpow_natCast (P : E) 3, ← Real.rpow_sub hP_pos]; norm_num
      have h1800 : (1800 : E) ^ (1 / 4 : E) ≤ 8 := by
        have hle : (1800 : E) ≤ (8 : E) ^ 4 := by norm_num
        have hrp := rpow_le_rpow (by positivity) hle (by norm_num : (0 : E) ≤ 1 / 4)
        rw [← rpow_natCast (8 : E) 4, ← rpow_mul (by norm_num)] at hrp; norm_num at hrp; exact hrp
      rw [hP1, hV1]
      have h2 : (P : E) ^ 3 * ((1800 : E) ^ (1 / 4 : E) * (N : E) ^ (1 / 4 : E) * (H : E) ^ (3 / 4 : E) / (P : E) ^ (1 / 2 : E)) =
          (1800 : E) ^ (1 / 4 : E) * ((N : E) ^ (1 / 4 : E) * (H : E) ^ (3 / 4 : E) * ((P : E) ^ 3 / (P : E) ^ (1 / 2 : E))) := by ring
      rw [h2, hP52]
      exact mul_le_mul_of_nonneg_right h1800 (by positivity)
    rw [hrew]
    have hle := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : E) ≤ 2)
    have hnn : 0 ≤ (N : E) ^ (1 / 4 : E) * (H : E) ^ (3 / 4 : E) * (P : E) ^ (5 / 2 : E) := by positivity
    linarith [mul_le_mul_of_nonneg_left hsimp (by norm_num : (0 : E) ≤ 12)]
  have hS1b : ∑ j ∈ Finset.range B1, (18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (2 : E) ^ j) ≤
      36 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) := by
    have hgeom := sum_dyadic_inv_rpow_le B1 (α := 1) (by norm_num)
    have h2 : (1 : E) / (1 - (2 : E) ^ (-(1 : E))) = 2 := by rw [Real.rpow_neg_one]; norm_num
    rw [h2] at hgeom
    have hrew : ∑ j ∈ Finset.range B1, (18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (2 : E) ^ j) =
        (18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E)) * ∑ j ∈ Finset.range B1, ((2 : E) ^ j) ^ (-(1 : E)) := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro j _
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [hrew]
    have := mul_le_mul_of_nonneg_left hgeom (show (0 : E) ≤ 18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) by positivity)
    linarith
  calc
    ∑ t ∈ R1, ((octupleFiber N H P D D' t).card : E)
        ≤ ∑ j ∈ Finset.range B1, (2 * (2 : E) ^ j * ((T1 j).card : E)) := hR1_layers
    _ ≤ ∑ j ∈ Finset.range B1,
          (2 * (2 : E) ^ j * min ((P : E) ^ 4) (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4) +
           18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (2 : E) ^ j) := sum_le_sum hT1_bound
    _ = (∑ j ∈ Finset.range B1,
          2 * (2 : E) ^ j * min ((P : E) ^ 4) (1800 * (N : E) * (H : E) ^ 3 / (P : E) ^ 2 / ((2 : E) ^ j) ^ 4)) +
        (∑ j ∈ Finset.range B1, (18 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) / (2 : E) ^ j)) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hS1a hS1b

-- =========================================================================
-- Master Octuple Count Theorem
-- =========================================================================

theorem octupleCount_le {N H P D D' : ℕ} (hN : 8 ≤ N) (hH : 1 ≤ H) (hHN : 4 * H ≤ N)
    (hP : 4 ≤ P) (hHP : 2 * H ≤ 4 * P) (hD : 1 ≤ D) (hDH : D ≤ H) (hD' : 1 ≤ D') :
    (octupleCount N H P D D' : E) ≤
      4 * 10 ^ 6 * (N : E) * (H : E) ^ 3 / (P : E) ^ 4 +
      4 * 10 ^ 5 * (N : E) * (H : E) ^ 2 / (P : E) ^ 4 +
      8 * 10 ^ 8 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (5 / 2 : E) * (P : E) ^ (1 / 2 : E) +
      1200 * (N : E) * (H : E) / (P : E) ^ 2 +
      4800000 * (H : E) ^ 3 * (P : E) +
      6 * 10 ^ 5 * (N : E) ^ (1 / 2 : E) * (H : E) ^ (3 / 2 : E) * (P : E) ^ (3 / 2 : E) +
      100 * (N : E) ^ (1 / 4 : E) * (H : E) ^ (3 / 4 : E) * (P : E) ^ (5 / 2 : E) +
      36 * (H : E) ^ 2 * (P : E) ^ 2 * (D' : E) := by
  classical
  let Q := octupleFiber N H P D D'
  let R4 := (PrimeQuads P).filter (fun t => OctRank4 (Q t))
  let R3 := (PrimeQuads P).filter (fun t => OctRank3 (Q t))
  let R2 := (PrimeQuads P).filter (fun t => OctRank2 (Q t))
  let R1 := (PrimeQuads P).filter (fun t => OctRank1 (Q t))
  let R0 := (PrimeQuads P).filter (fun t => ¬ (Q t).Nonempty)
  have hpart : (octupleCount N H P D D' : E) =
      (∑ t ∈ R4, ((Q t).card : E)) + (∑ t ∈ R3, ((Q t).card : E)) +
      (∑ t ∈ R2, ((Q t).card : E)) + (∑ t ∈ R1, ((Q t).card : E)) := by
    have hcov : PrimeQuads P = R4 ∪ R3 ∪ R2 ∪ R1 ∪ R0 := by
      ext t
      simp only [Finset.mem_union, R4, R3, R2, R1, R0, Finset.mem_filter]
      dsimp only [OctRank3, OctRank2, OctRank1]
      constructor
      · intro ht
        by_cases h4 : OctRank4 (Q t)
        · left; left; left; left; exact ⟨ht, h4⟩
        · by_cases h3 : ∃ w1 ∈ Q t, ∃ w2 ∈ Q t, ∃ w3 ∈ Q t, cross4 (toIntQuad w1) (toIntQuad w2) (toIntQuad w3) ≠ (0, 0, 0, 0)
          · left; left; left; right; exact ⟨ht, h4, h3⟩
          · by_cases h2 : ∃ w1 ∈ Q t, ∃ w2 ∈ Q t, PairLI4 (toIntQuad w1) (toIntQuad w2)
            · left; left; right; exact ⟨ht, h4, fun h => h3 h.2, h2⟩
            · by_cases h1 : (Q t).Nonempty
              · left; right; exact ⟨ht, h1, h4, fun h => h3 h.2, fun h => h2 h.2.2⟩
              · right; exact ⟨ht, h1⟩
      · rintro ((((h | h) | h) | h) | h) <;> exact h.1
    have hd43 : Disjoint R4 R3 := Finset.disjoint_left.mpr (fun t h1 h2 => (mem_filter.mp h2).2.1 (mem_filter.mp h1).2)
    have hd43_2 : Disjoint (R4 ∪ R3) R2 := Finset.disjoint_left.mpr (fun t h1 h2 => by
      rcases Finset.mem_union.mp h1 with h4 | h3
      · exact (mem_filter.mp h2).2.1 (mem_filter.mp h4).2
      · exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h3).2)
    have hd432_1 : Disjoint (R4 ∪ R3 ∪ R2) R1 := Finset.disjoint_left.mpr (fun t h1 h2 => by
      rcases Finset.mem_union.mp h1 with h43 | h2'
      · rcases Finset.mem_union.mp h43 with h4 | h3
        · exact (mem_filter.mp h2).2.2.1 (mem_filter.mp h4).2
        · exact (mem_filter.mp h2).2.2.2.1 (mem_filter.mp h3).2
      · exact (mem_filter.mp h2).2.2.2.2 (mem_filter.mp h2').2)
    have hd4321_0 : Disjoint (R4 ∪ R3 ∪ R2 ∪ R1) R0 := Finset.disjoint_left.mpr (fun t h1 h2 => by
      have hne0 := (mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h432 | h1'
      · rcases Finset.mem_union.mp h432 with h43 | h2'
        · rcases Finset.mem_union.mp h43 with h4 | h3
          · rcases (mem_filter.mp h4).2 with ⟨w1, hw1, _⟩; exact hne0 ⟨w1, hw1⟩
          · rcases (mem_filter.mp h3).2.2 with ⟨w1, hw1, _⟩; exact hne0 ⟨w1, hw1⟩
        · rcases (mem_filter.mp h2').2.2.2 with ⟨w1, hw1, _⟩; exact hne0 ⟨w1, hw1⟩
      · exact hne0 (mem_filter.mp h1').2.1)
    have hR0 : ∑ t ∈ R0, ((Q t).card : E) = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      rw [Finset.not_nonempty_iff_eq_empty.mp (mem_filter.mp ht).2, Finset.card_empty, Nat.cast_zero]
    dsimp only [octupleCount]
    rw [Nat.cast_sum, hcov, Finset.sum_union hd4321_0, Finset.sum_union hd432_1,
      Finset.sum_union hd43_2, Finset.sum_union hd43, hR0, add_zero]
  have h4 := sum_oct_rank4_le (D := D) (D' := D') (by omega : 1 ≤ N) hH (by omega : 1 ≤ P)
  have h3 := sum_oct_rank3_le (D := D) (D' := D') hN hH hHN hP
  have h2 := sum_oct_rank2_le (D := D) (D' := D') (by omega : 1 ≤ N) hH hP hHP
  have h1 := sum_oct_rank1_le (D := D) (D' := D') (by omega : 1 ≤ N) hH hP hD hDH hD'
  linarith

-- =========================================================================
-- 4-Tuple Double Counting: badDyadicPrime <= 4 * H / L0^4 * octupleCount
-- =========================================================================

private lemma sum_inv_fourth_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ d ∈ Finset.Icc a b, (1 : E) / (d : E) ^ 4 ≤ 1 / ((a : E) - 1) ^ 3 := by
  have ha1_pos : (0 : E) < (a : E) - 1 := by
    have : (2 : E) ≤ (a : E) := by exact_mod_cast ha
    linarith
  have hterm : ∀ d ∈ Finset.Icc a b, (1 : E) / (d : E) ^ 4 ≤ (1 / ((a : E) - 1)) * (1 / (d : E) ^ 3) := by
    intro d hd
    have hda : a ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : E) < (d : E) := by exact_mod_cast (show 0 < d by omega)
    have hle : (a : E) - 1 ≤ (d : E) := by
      have : (a : E) ≤ (d : E) := by exact_mod_cast hda
      linarith
    have hinv : 1 / (d : E) ≤ 1 / ((a : E) - 1) :=
      div_le_div_of_nonneg_left (by norm_num) ha1_pos hle
    calc (1 : E) / (d : E) ^ 4 = (1 / (d : E)) * (1 / (d : E) ^ 3) := by field_simp [hd_pos.ne']
      _ ≤ (1 / ((a : E) - 1)) * (1 / (d : E) ^ 3) := mul_le_mul_of_nonneg_right hinv (by positivity)
  have hcube := Sextuple.sum_inv_cube_Icc_le a b ha
  calc
    ∑ d ∈ Finset.Icc a b, (1 : E) / (d : E) ^ 4
        ≤ ∑ d ∈ Finset.Icc a b, ((1 / ((a : E) - 1)) * (1 / (d : E) ^ 3)) := sum_le_sum hterm
    _ = (1 / ((a : E) - 1)) * ∑ d ∈ Finset.Icc a b, (1 / (d : E) ^ 3) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / ((a : E) - 1)) * (1 / ((a : E) - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = 1 / ((a : E) - 1) ^ 3 := by rw [div_mul_div_comm, one_mul, ← pow_succ']

set_option maxHeartbeats 1200000 in
lemma card_badDyadicPrime_le_octupleCount {N H P L₀ D D' : ℕ}
    (_hN : 1 ≤ N) (hH : 1 ≤ H) (hHN : H ≤ N) (hP_sq : H ≤ P ^ 2)
    (hL₀ : 20 ≤ L₀) (hD : 2 ≤ D) (hD' : 2 ≤ D')
    (hD_big : 16 * (H : E) ^ 4 / (D : E) ^ 3 ≤ (L₀ : E) ^ 4 / 8)
    (hD'_big : 4 * (L₀ : E) ^ 2 * (H : E) ^ 2 / (D' : E) ≤ (L₀ : E) ^ 4 / 8) :
    ((badDyadicPrime N H P L₀).card : E) ≤ 4 * (H : E) / (L₀ : E) ^ 4 * (octupleCount N H P D D' : E) := by
  classical
  let B := badDyadicPrime N H P L₀
  let Jv : ℕ → Finset ℕ := fun v =>
    (Finset.Ioo 0 H).filter (fun j => ∃ p ∈ Finset.Ico P (2 * P), Nat.Prime p ∧ p ^ 2 ∣ v + j)
  have hexA : ∀ v ∈ B, ∃ A ⊆ Jv v, A.card = L₀ := fun v hv => Finset.exists_subset_card_eq (mem_filter.mp hv).2
  let Av : ℕ → Finset ℕ := fun v => if h : v ∈ B then Classical.choose (hexA v h) else ∅
  have hAv_sub : ∀ v ∈ B, Av v ⊆ Jv v := fun v hv => by simp only [Av, hv, ↓reduceDIte]; exact (Classical.choose_spec (hexA v hv)).1
  have hAv_card : ∀ v ∈ B, (Av v).card = L₀ := fun v hv => by simp only [Av, hv, ↓reduceDIte]; exact (Classical.choose_spec (hexA v hv)).2
  let minP : ℕ → ℕ := fun n =>
    let S := (Finset.Ico P (2 * P)).filter (fun p => Nat.Prime p ∧ p ^ 2 ∣ n)
    if h : S.Nonempty then S.min' h else 0
  have hminP_spec : ∀ n, (∃ p ∈ Finset.Ico P (2 * P), Nat.Prime p ∧ p ^ 2 ∣ n) → IsMinPrimeSqDiv P (minP n) n := by
    intro n hex
    let S := (Finset.Ico P (2 * P)).filter (fun p => Nat.Prime p ∧ p ^ 2 ∣ n)
    have hne : S.Nonempty := by rcases hex with ⟨p, hp1, hp2, hp3⟩; exact ⟨p, mem_filter.mpr ⟨hp1, hp2, hp3⟩⟩
    have heq : minP n = S.min' hne := dif_pos hne; rw [heq]
    have hmem := mem_filter.mp (Finset.min'_mem S hne)
    exact ⟨hmem.1, hmem.2.1, hmem.2.2, fun q hq1 hq2 hq3 => Finset.min'_le S q (mem_filter.mpr ⟨hq1, hq2, hq3⟩)⟩
  let qOf : ℕ → ℕ := fun n => n / (minP n) ^ 2
  have hminP_inj : ∀ v ∈ B, ∀ j1 ∈ Av v, ∀ j2 ∈ Av v, j1 ≠ j2 → minP (v + j1) ≠ minP (v + j2) := by
    intro v hv j1 hj1 j2 hj2 hne heq
    have hm1 := hminP_spec (v + j1) (mem_filter.mp (hAv_sub v hv hj1)).2
    have hm2 := hminP_spec (v + j2) (mem_filter.mp (hAv_sub v hv hj2)).2
    have hp_ge : P ≤ minP (v + j1) := (Finset.mem_Ico.mp hm1.1).1
    have hp_sq_ge : H ≤ (minP (v + j1)) ^ 2 := hP_sq.trans (Nat.pow_le_pow_left hp_ge 2)
    have hd1 := hm1.2.2.1; have hd2 : (minP (v + j1)) ^ 2 ∣ v + j2 := heq ▸ hm2.2.2.1
    have hj1_ioo := Finset.mem_Ioo.mp (mem_filter.mp (hAv_sub v hv hj1)).1
    have hj2_ioo := Finset.mem_Ioo.mp (mem_filter.mp (hAv_sub v hv hj2)).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (minP (v + j1)) ^ 2 ∣ j2 - j1 := (Nat.dvd_add_right hd1).mp (by rwa [show v + j1 + (j2 - j1) = v + j2 by omega])
      have := Nat.le_of_dvd (by omega) hsub; omega
    · have hsub : (minP (v + j1)) ^ 2 ∣ j1 - j2 := (Nat.dvd_add_right hd2).mp (by rwa [show v + j2 + (j1 - j2) = v + j1 by omega])
      have := Nat.le_of_dvd (by omega) hsub; omega
  let Quads : ℕ → Finset QuadN := fun v =>
    (Av v ×ˢ Av v ×ˢ Av v ×ˢ Av v).filter (fun x =>
      x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2.1 ∧ x.1 ≠ x.2.2.2 ∧
      x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2 ∧ x.2.2.1 ≠ x.2.2.2)
  let Good : ℕ → Finset QuadN := fun v =>
    (Quads v).filter (fun x =>
      Nat.gcd (Nat.gcd (Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1))) (qOf (v + x.2.2.1))) (qOf (v + x.2.2.2)) ≤ D ∧
      Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1)) ≤ D')
  have hGood_lb : ∀ v ∈ B, (L₀ : E) ^ 4 / 4 ≤ ((Good v).card : E) := by
    intro v hv
    have hQuads_card : (Quads v).card = L₀ * (L₀ - 1) * (L₀ - 2) * (L₀ - 3) := by
      let F3 : ℕ → ℕ → ℕ → Finset QuadN := fun a b c =>
        ((((Av v).erase a).erase b).erase c).image (fun d => (a, b, c, d))
      let F2 : ℕ → ℕ → Finset QuadN := fun a b => (((Av v).erase a).erase b).biUnion (F3 a b)
      let F1 : ℕ → Finset QuadN := fun a => ((Av v).erase a).biUnion (F2 a)
      have heq : Quads v = (Av v).biUnion F1 := by
        ext ⟨a, b, c, d⟩
        simp only [Quads, F1, F2, F3, mem_filter, mem_product, Finset.mem_biUnion, mem_erase, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb, hc, hd⟩, hab, hac, had, hbc, hbd, hcd⟩
          exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hac.symm, hc⟩, d, ⟨hcd.symm, hbd.symm, had.symm, hd⟩, rfl, rfl, rfl, rfl⟩
        · rintro ⟨a', ha', b', ⟨hba', hb'⟩, c', ⟨hcb', hca', hc'⟩, d', ⟨hdc', hdb', hda', hd'⟩, rfl, rfl, rfl, rfl⟩
          exact ⟨⟨ha', hb', hc', hd'⟩, hba'.symm, hca'.symm, hda'.symm, hcb'.symm, hdb'.symm, hdc'.symm⟩
      have hcard_eq : (Quads v).card = ∑ a ∈ Av v, ∑ b ∈ (Av v).erase a, ∑ c ∈ ((Av v).erase a).erase b,
          ((((Av v).erase a).erase b).erase c).card := by
        rw [heq, card_biUnion]
        · apply sum_congr rfl; intro a _; rw [card_biUnion]
          · apply sum_congr rfl; intro b _; rw [card_biUnion]
            · apply sum_congr rfl; intro c _
              exact Finset.card_image_of_injective _ (fun d1 d2 h => by simpa using h)
            · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro x hx1 hx2; rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; exact hne (congrArg (fun p => p.2.2.1) h).symm
          · intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, h1⟩; rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, h2⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
            exact hne (congrArg (fun p => p.2.1) h).symm
        · intro a1 _ a2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, h1⟩; rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
          rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
          rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, h2⟩; rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
          rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩; exact hne (congrArg Prod.fst h).symm
      rw [hcard_eq]; have hcardA := hAv_card v hv
      calc
        ∑ a ∈ Av v, ∑ b ∈ (Av v).erase a, ∑ c ∈ ((Av v).erase a).erase b, ((((Av v).erase a).erase b).erase c).card
            = ∑ a ∈ Av v, ∑ b ∈ (Av v).erase a, ∑ _c ∈ ((Av v).erase a).erase b, (L₀ - 3) := by
              apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb; apply sum_congr rfl; intro c hc
              rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem ha, hcardA]; omega
        _ = ∑ a ∈ Av v, ∑ _b ∈ (Av v).erase a, (L₀ - 2) * (L₀ - 3) := by
              apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb
              rw [sum_const, smul_eq_mul, card_erase_of_mem hb, card_erase_of_mem ha, hcardA]
              have : L₀ - 1 - 1 = L₀ - 2 := by omega
              rw [this]
        _ = ∑ _a ∈ Av v, (L₀ - 1) * ((L₀ - 2) * (L₀ - 3)) := by
              apply sum_congr rfl; intro a ha
              rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hcardA]
        _ = L₀ * ((L₀ - 1) * ((L₀ - 2) * (L₀ - 3))) := by rw [sum_const, smul_eq_mul, hcardA]
        _ = L₀ * (L₀ - 1) * (L₀ - 2) * (L₀ - 3) := by ring
    have hQuads_ge : (L₀ : E) ^ 4 / 2 ≤ ((Quads v).card : E) := by
      have hL₀R : (20 : E) ≤ (L₀ : E) := by exact_mod_cast hL₀
      have hcast : ((Quads v).card : E) = (L₀ : E) * ((L₀ : E) - 1) * ((L₀ : E) - 2) * ((L₀ : E) - 3) := by
        rw [hQuads_card]; push_cast [Nat.cast_sub (by omega : 1 ≤ L₀), Nat.cast_sub (by omega : 2 ≤ L₀), Nat.cast_sub (by omega : 3 ≤ L₀)]; ring
      rw [hcast]
      have h1 : (9 / 10 : E) * (L₀ : E) ^ 2 ≤ (L₀ : E) * ((L₀ : E) - 1) := by nlinarith
      have h2 : (7 / 10 : E) * (L₀ : E) ^ 2 ≤ ((L₀ : E) - 2) * ((L₀ : E) - 3) := by nlinarith
      have hprod := mul_le_mul h1 h2 (by positivity) (by nlinarith)
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := E) L₀) 4]
    let Bad1 := (Quads v).filter (fun x => D < Nat.gcd (Nat.gcd (Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1))) (qOf (v + x.2.2.1))) (qOf (v + x.2.2.2)))
    let Bad2 := (Quads v).filter (fun x => D' < Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1)))
    have hBad1_le : (Bad1.card : E) ≤ (L₀ : E) ^ 4 / 8 := by
      have hsub : Bad1 ⊆ (Finset.Icc (D + 1) H).biUnion (fun d =>
          let Fd := (Finset.Ioo 0 H).filter (fun j => d ∣ v + j)
          Fd ×ˢ Fd ×ˢ Fd ×ˢ Fd) := by
        intro x hx; rcases mem_filter.mp hx with ⟨hxQ, hg⟩
        set d := Nat.gcd (Nat.gcd (Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1))) (qOf (v + x.2.2.1))) (qOf (v + x.2.2.2))
        have hfl := mem_filter.mp hxQ; have hpr := mem_product.mp hfl.1; have hpr2 := mem_product.mp hpr.2; have hpr3 := mem_product.mp hpr2.2
        have hioo1 := (mem_filter.mp (hAv_sub v hv hpr.1)).1
        have hioo2 := (mem_filter.mp (hAv_sub v hv hpr2.1)).1
        have hioo3 := (mem_filter.mp (hAv_sub v hv hpr3.1)).1
        have hioo4 := (mem_filter.mp (hAv_sub v hv hpr3.2)).1
        have hd_dvd : ∀ j ∈ Av v, d ∣ qOf (v + j) → d ∣ v + j := by
          intro j hj hdj
          have hm := hminP_spec (v + j) (mem_filter.mp (hAv_sub v hv hj)).2
          have hmul : (minP (v + j)) ^ 2 * qOf (v + j) = v + j := Nat.mul_div_cancel' hm.2.2.1
          exact hmul ▸ dvd_mul_of_dvd_right hdj _
        have hd123 : d ∣ Nat.gcd (Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1))) (qOf (v + x.2.2.1)) := Nat.gcd_dvd_left _ _
        have hd12 : d ∣ Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1)) := hd123.trans (Nat.gcd_dvd_left _ _)
        have hdv1 := hd_dvd x.1 hpr.1 (hd12.trans (Nat.gcd_dvd_left _ _))
        have hdv2 := hd_dvd x.2.1 hpr2.1 (hd12.trans (Nat.gcd_dvd_right _ _))
        have hdv3 := hd_dvd x.2.2.1 hpr3.1 (hd123.trans (Nat.gcd_dvd_right _ _))
        have hdv4 := hd_dvd x.2.2.2 hpr3.2 (Nat.gcd_dvd_right _ _)
        have hd_le_H : d ≤ H := by
          have hj1 := Finset.mem_Ioo.mp hioo1; have hj2 := Finset.mem_Ioo.mp hioo2
          rcases lt_or_gt_of_ne hfl.2.1 with hlt | hgt
          · have hsub' : d ∣ x.2.1 - x.1 := (Nat.dvd_add_right hdv1).mp (by rwa [show v + x.1 + (x.2.1 - x.1) = v + x.2.1 by omega])
            have := Nat.le_of_dvd (by omega) hsub'; omega
          · have hsub' : d ∣ x.1 - x.2.1 := (Nat.dvd_add_right hdv2).mp (by rwa [show v + x.2.1 + (x.1 - x.2.1) = v + x.1 by omega])
            have := Nat.le_of_dvd (by omega) hsub'; omega
        refine mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, hd_le_H⟩, ?_⟩
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hioo1, hdv1⟩, mem_product.mpr ⟨mem_filter.mpr ⟨hioo2, hdv2⟩,
          mem_product.mpr ⟨mem_filter.mpr ⟨hioo3, hdv3⟩, mem_filter.mpr ⟨hioo4, hdv4⟩⟩⟩⟩
      have hcard_le : (Bad1.card : E) ≤ ∑ d ∈ Finset.Icc (D + 1) H, (((Finset.Ioo 0 H).filter (fun j => d ∣ v + j)).card : E) ^ 4 := by
        have h1 : Bad1.card ≤ ∑ d ∈ Finset.Icc (D + 1) H, (((Finset.Ioo 0 H).filter (fun j => d ∣ v + j)).card) ^ 4 := by
          calc Bad1.card ≤ ((Finset.Icc (D + 1) H).biUnion (fun d =>
                let Fd := (Finset.Ioo 0 H).filter (fun j => d ∣ v + j); Fd ×ˢ Fd ×ˢ Fd ×ˢ Fd)).card := Finset.card_le_card hsub
            _ ≤ ∑ d ∈ Finset.Icc (D + 1) H, (let Fd := (Finset.Ioo 0 H).filter (fun j => d ∣ v + j); (Fd ×ˢ Fd ×ˢ Fd ×ˢ Fd).card) := card_biUnion_le
            _ = _ := by apply sum_congr rfl; intro d _; simp only [Finset.card_product]; ring
        have h2 : (Bad1.card : E) ≤ ((∑ d ∈ Finset.Icc (D + 1) H, (((Finset.Ioo 0 H).filter (fun j => d ∣ v + j)).card) ^ 4 : ℕ) : E) := by exact_mod_cast h1
        simpa [Nat.cast_sum, Nat.cast_pow] using h2
      have hterm : ∀ d ∈ Finset.Icc (D + 1) H, (((Finset.Ioo 0 H).filter (fun j => d ∣ v + j)).card : E) ^ 4 ≤ 16 * (H : E) ^ 4 * (1 / (d : E) ^ 4) := by
        intro d hd; have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hd_le : (d : E) ≤ (H : E) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
        have h1 := card_dvd_in_Ioo_le v H d hd_pos
        have h2 : (H : E) / (d : E) + 1 ≤ 2 * (H : E) / (d : E) := by
          have : (1 : E) ≤ (H : E) / (d : E) := (one_le_div (by exact_mod_cast hd_pos)).mpr hd_le
          have hrew : 2 * (H : E) / (d : E) = (H : E) / (d : E) + (H : E) / (d : E) := by ring
          linarith
        have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h2) 4
        have hrew : (2 * (H : E) / (d : E)) ^ 4 = 16 * (H : E) ^ 4 * (1 / (d : E) ^ 4) := by ring
        linarith
      calc (Bad1.card : E) ≤ ∑ d ∈ Finset.Icc (D + 1) H, (16 * (H : E) ^ 4 * (1 / (d : E) ^ 4)) := hcard_le.trans (sum_le_sum hterm)
        _ = 16 * (H : E) ^ 4 * ∑ d ∈ Finset.Icc (D + 1) H, (1 / (d : E) ^ 4) := (Finset.mul_sum _ _ _).symm
        _ ≤ 16 * (H : E) ^ 4 * (1 / (D : E) ^ 3) := by
            have h4 := sum_inv_fourth_Icc_le (D + 1) H (by omega)
            have hsubD : ((D + 1 : ℕ) : E) - 1 = (D : E) := by push_cast; ring
            rw [hsubD] at h4
            exact mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 16 * (H : E) ^ 4 / (D : E) ^ 3 := by ring
        _ ≤ (L₀ : E) ^ 4 / 8 := hD_big
    have hBad2_le : (Bad2.card : E) ≤ (L₀ : E) ^ 4 / 8 := by
      have hsub : Bad2 ⊆ (Finset.Icc (D' + 1) H).biUnion (fun d =>
          let Fd := (Finset.Ioo 0 H).filter (fun j => d ∣ v + j)
          Fd ×ˢ Fd ×ˢ Av v ×ˢ Av v) := by
        intro x hx; rcases mem_filter.mp hx with ⟨hxQ, hg⟩
        set d := Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1))
        have hfl := mem_filter.mp hxQ; have hpr := mem_product.mp hfl.1; have hpr2 := mem_product.mp hpr.2; have hpr3 := mem_product.mp hpr2.2
        have hioo1 := (mem_filter.mp (hAv_sub v hv hpr.1)).1; have hioo2 := (mem_filter.mp (hAv_sub v hv hpr2.1)).1
        have hm1 := hminP_spec (v + x.1) (mem_filter.mp (hAv_sub v hv hpr.1)).2
        have hm2 := hminP_spec (v + x.2.1) (mem_filter.mp (hAv_sub v hv hpr2.1)).2
        have hdv1 : d ∣ v + x.1 := (Nat.mul_div_cancel' hm1.2.2.1) ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
        have hdv2 : d ∣ v + x.2.1 := (Nat.mul_div_cancel' hm2.2.2.1) ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
        have hd_le_H : d ≤ H := by
          have hj1 := Finset.mem_Ioo.mp hioo1; have hj2 := Finset.mem_Ioo.mp hioo2
          rcases lt_or_gt_of_ne hfl.2.1 with hlt | hgt
          · have hsub' : d ∣ x.2.1 - x.1 := (Nat.dvd_add_right hdv1).mp (by rwa [show v + x.1 + (x.2.1 - x.1) = v + x.2.1 by omega])
            have := Nat.le_of_dvd (by omega) hsub'; omega
          · have hsub' : d ∣ x.1 - x.2.1 := (Nat.dvd_add_right hdv2).mp (by rwa [show v + x.2.1 + (x.1 - x.2.1) = v + x.1 by omega])
            have := Nat.le_of_dvd (by omega) hsub'; omega
        refine mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, hd_le_H⟩, ?_⟩
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hioo1, hdv1⟩, mem_product.mpr ⟨mem_filter.mpr ⟨hioo2, hdv2⟩, mem_product.mpr ⟨hpr3.1, hpr3.2⟩⟩⟩
      have hcard_le : (Bad2.card : E) ≤ ∑ d ∈ Finset.Icc (D' + 1) H, (L₀ : E) ^ 2 * (((Finset.Ioo 0 H).filter (fun j => d ∣ v + j)).card : E) ^ 2 := by
        have h1 : Bad2.card ≤ ∑ d ∈ Finset.Icc (D' + 1) H, L₀ ^ 2 * (((Finset.Ioo 0 H).filter (fun j => d ∣ v + j)).card) ^ 2 := by
          calc Bad2.card ≤ ((Finset.Icc (D' + 1) H).biUnion (fun d =>
                let Fd := (Finset.Ioo 0 H).filter (fun j => d ∣ v + j); Fd ×ˢ Fd ×ˢ Av v ×ˢ Av v)).card := Finset.card_le_card hsub
            _ ≤ ∑ d ∈ Finset.Icc (D' + 1) H, (let Fd := (Finset.Ioo 0 H).filter (fun j => d ∣ v + j); (Fd ×ˢ Fd ×ˢ Av v ×ˢ Av v).card) := card_biUnion_le
            _ = _ := by apply sum_congr rfl; intro d _; simp only [Finset.card_product, hAv_card v hv]; ring
        have h2 : (Bad2.card : E) ≤ ((∑ d ∈ Finset.Icc (D' + 1) H, L₀ ^ 2 * (((Finset.Ioo 0 H).filter (fun j => d ∣ v + j)).card) ^ 2 : ℕ) : E) := by exact_mod_cast h1
        simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h2
      have hterm : ∀ d ∈ Finset.Icc (D' + 1) H, (L₀ : E) ^ 2 * (((Finset.Ioo 0 H).filter (fun j => d ∣ v + j)).card : E) ^ 2 ≤
          4 * (L₀ : E) ^ 2 * (H : E) ^ 2 * (1 / (d : E) ^ 2) := by
        intro d hd; have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hd_le : (d : E) ≤ (H : E) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
        have h1 := card_dvd_in_Ioo_le v H d hd_pos
        have h2 : (H : E) / (d : E) + 1 ≤ 2 * (H : E) / (d : E) := by
          have : (1 : E) ≤ (H : E) / (d : E) := (one_le_div (by exact_mod_cast hd_pos)).mpr hd_le
          have hrew : 2 * (H : E) / (d : E) = (H : E) / (d : E) + (H : E) / (d : E) := by ring
          linarith
        have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h2) 2
        have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (L₀ : E))
        have hrew : (L₀ : E) ^ 2 * (2 * (H : E) / (d : E)) ^ 2 = 4 * (L₀ : E) ^ 2 * (H : E) ^ 2 * (1 / (d : E) ^ 2) := by ring
        linarith
      calc (Bad2.card : E) ≤ ∑ d ∈ Finset.Icc (D' + 1) H, (4 * (L₀ : E) ^ 2 * (H : E) ^ 2 * (1 / (d : E) ^ 2)) := hcard_le.trans (sum_le_sum hterm)
        _ = 4 * (L₀ : E) ^ 2 * (H : E) ^ 2 * ∑ d ∈ Finset.Icc (D' + 1) H, (1 / (d : E) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (L₀ : E) ^ 2 * (H : E) ^ 2 * (1 / (D' : E)) := by
            have hsq := Sextuple.sum_inv_sq_Icc_le (D' + 1) H (by omega)
            have hsubD' : ((D' + 1 : ℕ) : E) - 1 = (D' : E) := by push_cast; ring
            rw [hsubD'] at hsq
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * (L₀ : E) ^ 2 * (H : E) ^ 2 / (D' : E) := by ring
        _ ≤ (L₀ : E) ^ 4 / 8 := hD'_big
    have hcovQ : Quads v ⊆ Good v ∪ Bad1 ∪ Bad2 := by
      intro x hx; simp only [Finset.mem_union, Good, Bad1, Bad2, mem_filter]
      by_cases h1 : Nat.gcd (Nat.gcd (Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1))) (qOf (v + x.2.2.1))) (qOf (v + x.2.2.2)) ≤ D
      · by_cases h2 : Nat.gcd (qOf (v + x.1)) (qOf (v + x.2.1)) ≤ D'
        · left; left; exact ⟨hx, h1, h2⟩
        · right; exact ⟨hx, by omega⟩
      · left; right; exact ⟨hx, by omega⟩
    have hcardQ : (Quads v).card ≤ (Good v).card + Bad1.card + Bad2.card := by
      calc (Quads v).card ≤ (Good v ∪ Bad1 ∪ Bad2).card := Finset.card_le_card hcovQ
        _ ≤ (Good v ∪ Bad1).card + Bad2.card := Finset.card_union_le _ _
        _ ≤ (Good v).card + Bad1.card + Bad2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hcardQR : ((Quads v).card : E) ≤ ((Good v).card : E) + (Bad1.card : E) + (Bad2.card : E) := by exact_mod_cast hcardQ
    linarith
  -- Double counting: sum_{v in B} |Good v| <= H * octupleCount N H P D D'
  let Pairs : Finset (ℕ × QuadN) := B.biUnion (fun v => (Good v).image (fun x => (v, x)))
  have hPairs_card : Pairs.card = ∑ v ∈ B, (Good v).card := by
    rw [card_biUnion]
    · apply sum_congr rfl; intro v _
      exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    · intro v1 _ v2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2; rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩; exact hne (congrArg Prod.fst h).symm
  have hPairs_lb : (B.card : E) * ((L₀ : E) ^ 4 / 4) ≤ (Pairs.card : E) := by
    rw [hPairs_card, Nat.cast_sum]
    calc (B.card : E) * ((L₀ : E) ^ 4 / 4) = ∑ _v ∈ B, ((L₀ : E) ^ 4 / 4) := by simp
      _ ≤ ∑ v ∈ B, ((Good v).card : E) := sum_le_sum hGood_lb
  let AllOct : Finset (QuadN × QuadN) := (PrimeQuads P).biUnion (fun t => (octupleFiber N H P D D' t).image (fun q => (t, q)))
  have hAllOct_card : AllOct.card = octupleCount N H P D D' := by
    dsimp [AllOct, octupleCount]; rw [card_biUnion]
    · apply sum_congr rfl; intro t _
      exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    · intro t1 _ t2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro z hz1 hz2; rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩; exact hne (congrArg Prod.fst h).symm
  let Φ : ℕ × QuadN → QuadN × QuadN := fun vx =>
    let v := vx.1; let x := vx.2
    ((minP (v + x.1), minP (v + x.2.1), minP (v + x.2.2.1), minP (v + x.2.2.2)),
     (qOf (v + x.1), qOf (v + x.2.1), qOf (v + x.2.2.1), qOf (v + x.2.2.2)))
  have hΦ_mem : ∀ vx ∈ Pairs, Φ vx ∈ AllOct := by
    intro vx hvx
    rcases Finset.mem_biUnion.mp hvx with ⟨v, hvB, hvimg⟩
    rcases Finset.mem_image.mp hvimg with ⟨x, hxG, rfl⟩
    rcases mem_filter.mp hxG with ⟨hxQ, hgcd4, hgcd12⟩
    rcases mem_filter.mp hxQ with ⟨hxP, h12, h13, h14, h23, h24, h34⟩
    have hpr := mem_product.mp hxP; have hpr2 := mem_product.mp hpr.2; have hpr3 := mem_product.mp hpr2.2
    have hv_ico := Finset.mem_Ico.mp (mem_filter.mp hvB).1
    have hj1 := mem_filter.mp (hAv_sub v hvB hpr.1); have hj2 := mem_filter.mp (hAv_sub v hvB hpr2.1)
    have hj3 := mem_filter.mp (hAv_sub v hvB hpr3.1); have hj4 := mem_filter.mp (hAv_sub v hvB hpr3.2)
    have hm1 := hminP_spec (v + x.1) hj1.2; have hm2 := hminP_spec (v + x.2.1) hj2.2
    have hm3 := hminP_spec (v + x.2.2.1) hj3.2; have hm4 := hminP_spec (v + x.2.2.2) hj4.2
    have heq1 : (minP (v + x.1)) ^ 2 * qOf (v + x.1) = v + x.1 := Nat.mul_div_cancel' hm1.2.2.1
    have heq2 : (minP (v + x.2.1)) ^ 2 * qOf (v + x.2.1) = v + x.2.1 := Nat.mul_div_cancel' hm2.2.2.1
    have heq3 : (minP (v + x.2.2.1)) ^ 2 * qOf (v + x.2.2.1) = v + x.2.2.1 := Nat.mul_div_cancel' hm3.2.2.1
    have heq4 : (minP (v + x.2.2.2)) ^ 2 * qOf (v + x.2.2.2) = v + x.2.2.2 := Nat.mul_div_cancel' hm4.2.2.1
    have hioo1 := Finset.mem_Ioo.mp hj1.1; have hioo2 := Finset.mem_Ioo.mp hj2.1
    have hioo3 := Finset.mem_Ioo.mp hj3.1; have hioo4 := Finset.mem_Ioo.mp hj4.1
    have ht_mem : (minP (v + x.1), minP (v + x.2.1), minP (v + x.2.2.1), minP (v + x.2.2.2)) ∈ PrimeQuads P := by
      simp only [PrimeQuads, mem_filter, mem_product]
      exact ⟨⟨hm1.1, hm2.1, hm3.1, hm4.1⟩, hm1.2.1, hm2.2.1, hm3.2.1, hm4.2.1,
        hminP_inj v hvB _ hpr.1 _ hpr2.1 h12, hminP_inj v hvB _ hpr.1 _ hpr3.1 h13,
        hminP_inj v hvB _ hpr.1 _ hpr3.2 h14, hminP_inj v hvB _ hpr2.1 _ hpr3.1 h23,
        hminP_inj v hvB _ hpr2.1 _ hpr3.2 h24, hminP_inj v hvB _ hpr3.1 _ hpr3.2 h34⟩
    have hq_bounds : ∀ j ∈ Av v, 1 ≤ qOf (v + j) ∧ qOf (v + j) ≤ 2 * N / P ^ 2 + 1 ∧ (minP (v + j)) ^ 2 * qOf (v + j) ≤ 2 * N := by
      intro j hj
      have hjf := mem_filter.mp (hAv_sub v hvB hj); have hioo := Finset.mem_Ioo.mp hjf.1
      have hm := hminP_spec (v + j) hjf.2
      have heq : (minP (v + j)) ^ 2 * qOf (v + j) = v + j := Nat.mul_div_cancel' hm.2.2.1
      have hp_ge : P ≤ minP (v + j) := (Finset.mem_Ico.mp hm.1).1
      have hle2N : (minP (v + j)) ^ 2 * qOf (v + j) ≤ 2 * N := by omega
      have hpos : 1 ≤ qOf (v + j) := by
        by_contra h0; push Not at h0; have : qOf (v + j) = 0 := Nat.lt_one_iff.mp h0; rw [this, mul_zero] at heq; omega
      have hqle : qOf (v + j) ≤ 2 * N / P ^ 2 := (Nat.le_div_iff_mul_le (by have := hm.2.1.pos; nlinarith)).mpr (by
        calc qOf (v + j) * P ^ 2 = P ^ 2 * qOf (v + j) := by ring
          _ ≤ (minP (v + j)) ^ 2 * qOf (v + j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp_ge 2)
          _ ≤ 2 * N := hle2N)
      exact ⟨hpos, by omega, hle2N⟩
    have hqb1 := hq_bounds x.1 hpr.1; have hqb2 := hq_bounds x.2.1 hpr2.1
    have hqb3 := hq_bounds x.2.2.1 hpr3.1; have hqb4 := hq_bounds x.2.2.2 hpr3.2
    have hd_lt : ∀ j ∈ Av v, |((minP (v + j) : ℤ) ^ 2 * (qOf (v + j) : ℤ) - (minP (v + x.1) : ℤ) ^ 2 * (qOf (v + x.1) : ℤ))| < (H : ℤ) := by
      intro j hj
      have hjf := mem_filter.mp (hAv_sub v hvB hj); have hioo := Finset.mem_Ioo.mp hjf.1
      have hm := hminP_spec (v + j) hjf.2
      have heq : (minP (v + j)) ^ 2 * qOf (v + j) = v + j := Nat.mul_div_cancel' hm.2.2.1
      have h1Z : (minP (v + x.1) : ℤ) ^ 2 * (qOf (v + x.1) : ℤ) = (v : ℤ) + (x.1 : ℤ) := by exact_mod_cast heq1
      have hjZ : (minP (v + j) : ℤ) ^ 2 * (qOf (v + j) : ℤ) = (v : ℤ) + (j : ℤ) := by exact_mod_cast heq
      rw [h1Z, hjZ, show ((v : ℤ) + (j : ℤ)) - ((v : ℤ) + (x.1 : ℤ)) = (j : ℤ) - (x.1 : ℤ) by ring]
      exact abs_lt.mpr ⟨by omega, by omega⟩
    have hd12_ge1 : 1 ≤ |((minP (v + x.2.1) : ℤ) ^ 2 * (qOf (v + x.2.1) : ℤ) - (minP (v + x.1) : ℤ) ^ 2 * (qOf (v + x.1) : ℤ))| := by
      have h1Z : (minP (v + x.1) : ℤ) ^ 2 * (qOf (v + x.1) : ℤ) = (v : ℤ) + (x.1 : ℤ) := by exact_mod_cast heq1
      have h2Z : (minP (v + x.2.1) : ℤ) ^ 2 * (qOf (v + x.2.1) : ℤ) = (v : ℤ) + (x.2.1 : ℤ) := by exact_mod_cast heq2
      rw [h1Z, h2Z, show ((v : ℤ) + (x.2.1 : ℤ)) - ((v : ℤ) + (x.1 : ℤ)) = (x.2.1 : ℤ) - (x.1 : ℤ) by ring]
      exact Int.one_le_abs (by omega)
    refine mem_biUnion.mpr ⟨_, ht_mem, Finset.mem_image_of_mem _ ?_⟩
    simp only [octupleFiber, mem_filter, mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨hqb1.1, hqb1.2.1⟩, ⟨hqb2.1, hqb2.2.1⟩, ⟨hqb3.1, hqb3.2.1⟩, ⟨hqb4.1, hqb4.2.1⟩⟩,
      by omega, hqb1.2.2, hqb2.2.2, hqb3.2.2, hqb4.2.2,
      hd12_ge1, hd_lt x.2.1 hpr2.1, hd_lt x.2.2.1 hpr3.1, hd_lt x.2.2.2 hpr3.2,
      heq1.symm ▸ hm1, heq2.symm ▸ hm2, heq3.symm ▸ hm3, heq4.symm ▸ hm4, hgcd4, hgcd12⟩
  have hPairs_ub : (Pairs.card : E) ≤ (octupleCount N H P D D' : E) * (H : E) := by
    have hfib_le : ∀ w ∈ AllOct, (Pairs.filter (fun vx => Φ vx = w)).card ≤ H := by
      intro w _
      let F := Pairs.filter (fun vx => Φ vx = w)
      have hinj : Set.InjOn (fun vx : ℕ × QuadN => vx.2.1) F := by
        intro a ha b hb heq
        rcases mem_filter.mp ha with ⟨haP, hΦa⟩; rcases mem_filter.mp hb with ⟨hbP, hΦb⟩
        have hΦeq : Φ a = Φ b := hΦa.trans hΦb.symm
        rcases Finset.mem_biUnion.mp haP with ⟨va, hvaB, hvaimg⟩; rcases Finset.mem_image.mp hvaimg with ⟨xa, hxaG, rfl⟩
        rcases Finset.mem_biUnion.mp hbP with ⟨vb, hvbB, hvbimg⟩; rcases Finset.mem_image.mp hvbimg with ⟨xb, hxbG, rfl⟩
        dsimp only at heq
        have hxaP := mem_product.mp (mem_filter.mp (mem_filter.mp hxaG).1).1
        have hxaP2 := mem_product.mp hxaP.2; have hxaP3 := mem_product.mp hxaP2.2
        have hxbP := mem_product.mp (mem_filter.mp (mem_filter.mp hxbG).1).1
        have hxbP2 := mem_product.mp hxbP.2; have hxbP3 := mem_product.mp hxbP2.2
        have hmul_a : ∀ j ∈ Av va, (minP (va + j)) ^ 2 * qOf (va + j) = va + j := fun j hj =>
          Nat.mul_div_cancel' (hminP_spec (va + j) (mem_filter.mp (hAv_sub va hvaB hj)).2).2.2.1
        have hmul_b : ∀ j ∈ Av vb, (minP (vb + j)) ^ 2 * qOf (vb + j) = vb + j := fun j hj =>
          Nat.mul_div_cancel' (hminP_spec (vb + j) (mem_filter.mp (hAv_sub vb hvbB hj)).2).2.2.1
        have hp1 : minP (va + xa.1) = minP (vb + xb.1) := congrArg (fun z => z.1.1) hΦeq
        have hp2 : minP (va + xa.2.1) = minP (vb + xb.2.1) := congrArg (fun z => z.1.2.1) hΦeq
        have hp3 : minP (va + xa.2.2.1) = minP (vb + xb.2.2.1) := congrArg (fun z => z.1.2.2.1) hΦeq
        have hp4 : minP (va + xa.2.2.2) = minP (vb + xb.2.2.2) := congrArg (fun z => z.1.2.2.2) hΦeq
        have hq1 : qOf (va + xa.1) = qOf (vb + xb.1) := congrArg (fun z => z.2.1) hΦeq
        have hq2 : qOf (va + xa.2.1) = qOf (vb + xb.2.1) := congrArg (fun z => z.2.2.1) hΦeq
        have hq3 : qOf (va + xa.2.2.1) = qOf (vb + xb.2.2.1) := congrArg (fun z => z.2.2.2.1) hΦeq
        have hq4 : qOf (va + xa.2.2.2) = qOf (vb + xb.2.2.2) := congrArg (fun z => z.2.2.2.2) hΦeq
        have hv1 : va + xa.1 = vb + xb.1 := by rw [← hmul_a xa.1 hxaP.1, ← hmul_b xb.1 hxbP.1, hp1, hq1]
        have hv2 : va + xa.2.1 = vb + xb.2.1 := by rw [← hmul_a xa.2.1 hxaP2.1, ← hmul_b xb.2.1 hxbP2.1, hp2, hq2]
        have hv3 : va + xa.2.2.1 = vb + xb.2.2.1 := by rw [← hmul_a xa.2.2.1 hxaP3.1, ← hmul_b xb.2.2.1 hxbP3.1, hp3, hq3]
        have hv4 : va + xa.2.2.2 = vb + xb.2.2.2 := by rw [← hmul_a xa.2.2.2 hxaP3.2, ← hmul_b xb.2.2.2 hxbP3.2, hp4, hq4]
        have hveq : va = vb := by omega
        rcases xa with ⟨x1, x2, x3, x4⟩; rcases xb with ⟨y1, y2, y3, y4⟩
        simp only [Prod.mk.injEq] at heq hv1 hv2 hv3 hv4 ⊢
        exact ⟨hveq, heq, by omega, by omega, by omega⟩
      have hsub : F.image (fun vx : ℕ × QuadN => vx.2.1) ⊆ Finset.Ioo 0 H := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨vx, hvx, rfl⟩
        rcases Finset.mem_biUnion.mp (mem_filter.mp hvx).1 with ⟨v, hvB, hvimg⟩
        rcases Finset.mem_image.mp hvimg with ⟨x, hxG, rfl⟩
        exact (mem_filter.mp (hAv_sub v hvB (mem_product.mp (mem_filter.mp (mem_filter.mp hxG).1).1).1)).1
      calc F.card = (F.image (fun vx : ℕ × QuadN => vx.2.1)).card := (Finset.card_image_iff.mpr hinj).symm
        _ ≤ (Finset.Ioo 0 H).card := Finset.card_le_card hsub
        _ ≤ H := by rw [Nat.card_Ioo]; omega
    have hpart : Pairs.card = ∑ w ∈ AllOct, (Pairs.filter (fun vx => Φ vx = w)).card := by
      rw [← card_biUnion]
      · congr 1; ext vx; simp only [Finset.mem_biUnion, mem_filter]; constructor
        · intro h; exact ⟨Φ vx, hΦ_mem vx h, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro w1 _ w2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro vx h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hnat : Pairs.card ≤ AllOct.card * H := by
      rw [hpart]; calc _ ≤ ∑ _w ∈ AllOct, H := sum_le_sum hfib_le
        _ = AllOct.card * H := by simp
    rw [hAllOct_card] at hnat; exact_mod_cast hnat
  have hcomb : (B.card : E) * ((L₀ : E) ^ 4 / 4) ≤ (octupleCount N H P D D' : E) * (H : E) := hPairs_lb.trans hPairs_ub
  have hL₀_pos : (0 : E) < (L₀ : E) := by exact_mod_cast (show 0 < L₀ by omega)
  have h4 : (B.card : E) * (L₀ : E) ^ 4 ≤ 4 * (H : E) * (octupleCount N H P D D' : E) := by linarith
  have hdiv : (B.card : E) ≤ (4 * (H : E) * (octupleCount N H P D D' : E)) / (L₀ : E) ^ 4 :=
    (le_div_iff₀ (pow_pos hL₀_pos 4)).mpr h4
  have hrew : (4 * (H : E) * (octupleCount N H P D D' : E)) / (L₀ : E) ^ 4 =
      4 * (H : E) / (L₀ : E) ^ 4 * (octupleCount N H P D D' : E) := by ring
  linarith

end Octuple

section OctAssembly

open Filter Finset Classical
open scoped Topology BigOperators

private def K0_oct : ℕ := 2 ^ 85

private abbrev s3_oct (k : ℕ) : ℕ :=
  (4 * k + 2) / 3 + 2 * (Nat.log 2 (k + 1) + 1) + 18

private def s4_oct (k : ℕ) : ℕ := 5 * k / 4

private lemma nat_le_two_pow_div100 (n : ℕ) : n ≤ 2 ^ (n / 100 + 8) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 200
    · exact le_trans (by omega : n ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
    · have hih := ih (n - 100) (by omega)
      have hdiv : n / 100 + 8 = ((n - 100) / 100 + 8) + 1 := by omega
      rw [hdiv, pow_succ]; omega

private lemma log_succ_le_div100 (k : ℕ) : Nat.log 2 (k + 1) ≤ (k + 1) / 100 + 8 := by
  calc Nat.log 2 (k + 1) ≤ Nat.log 2 (2 ^ ((k + 1) / 100 + 8)) :=
      Nat.log_mono_right (nat_le_two_pow_div100 (k + 1))
    _ = (k + 1) / 100 + 8 := Nat.log_pow (by norm_num : 1 < 2) _

private lemma pow_k_le_two_pow_half {k d : ℕ} (hk : 2 ^ 20 ≤ k) (hd : d ≤ 30) :
    k ^ d ≤ 2 ^ (k / 2) := by
  have h1 := nat_le_two_pow_div100 k
  have h2 : k ^ d ≤ 2 ^ (d * (k / 100 + 8)) := by
    calc k ^ d ≤ (2 ^ (k / 100 + 8)) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ (d * (k / 100 + 8)) := by rw [← pow_mul, mul_comm]
  have hexp : d * (k / 100 + 8) ≤ k / 2 := by
    have h30 : d * (k / 100 + 8) ≤ 30 * (k / 100 + 8) := Nat.mul_le_mul_right _ hd
    have hk_num : 1048576 ≤ k := le_trans (by norm_num : 1048576 ≤ 2 ^ 20) hk
    omega
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) hexp)

private lemma mul_pred_div_lt_m (c₀ m : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ (c₀ + m - 1) / m) :
    m * ((c₀ + m - 1) / m - 1) < c₀ := by
  have hdm := Nat.div_add_mod (c₀ + m - 1) m
  have hmod : (c₀ + m - 1) % m < m := Nat.mod_lt _ (by omega)
  have h1 : m * ((c₀ + m - 1) / m - 1) + m = m * ((c₀ + m - 1) / m) := by
    rw [← mul_add_one, Nat.sub_add_cancel hc]
  omega

private lemma rpow_term_bound {C_real x θ : ℝ} (hx : 1 ≤ x) (hA : C_real ≤ x ^ (1 - θ)) :
    C_real * x ^ θ ≤ x := by
  have hx_pos : (0 : ℝ) < x := by linarith
  calc C_real * x ^ θ ≤ x ^ (1 - θ) * x ^ θ := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hx_pos.le θ)
    _ = x ^ ((1 - θ) + θ) := (Real.rpow_add hx_pos (1 - θ) θ).symm
    _ = x ^ (1 : ℝ) := by congr 1; ring
    _ = x := Real.rpow_one x

private lemma rpow_frac_bound {A x : ℝ} {p q : ℕ}
    (hx : 1 ≤ x) (hA : 0 ≤ A) (hq : 0 < q) (hpq : p ≤ q) (hpow : A ^ q ≤ x ^ (q - p)) :
    A * x ^ ((p : ℝ) / (q : ℝ)) ≤ x := by
  have hx_pos : (0 : ℝ) < x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hA_le : A ≤ x ^ (1 - (p : ℝ) / (q : ℝ)) := by
    have hrp := Real.rpow_le_rpow (pow_nonneg hA q) hpow (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    have hL : (A ^ q) ^ (1 / (q : ℝ)) = A := by
      rw [← Real.rpow_natCast A q, ← Real.rpow_mul hA, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hR : (x ^ (q - p)) ^ (1 / (q : ℝ)) = x ^ (1 - (p : ℝ) / (q : ℝ)) := by
      rw [← Real.rpow_natCast x (q - p), ← Real.rpow_mul hx_pos.le]; congr 1
      rw [Nat.cast_sub hpq]; field_simp [hq_pos.ne']
    linarith only [hrp, hL, hR]
  exact rpow_term_bound hx hA_le

private lemma rpow_six_le {N_i x a : ℝ} (hx : 0 < x) (hN0 : 0 ≤ N_i) (hN_le : N_i ≤ 6 * x)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : N_i ^ a ≤ 6 * x ^ a := by
  have h1 : N_i ^ a ≤ (6 * x) ^ a := Real.rpow_le_rpow hN0 hN_le ha0
  rw [Real.mul_rpow (by norm_num) hx.le] at h1
  have h6 : (6 : ℝ) ^ a ≤ 6 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1).trans (by rw [Real.rpow_one])
  exact h1.trans (mul_le_mul_of_nonneg_right h6 (by positivity))

private lemma floor_ge_pow9 {k : ℕ} {x : ℝ} (hlo : 2 ^ (9 * k) * (k + 1) ^ 24 ≤ ⌊x⌋₊) :
    2 ^ (9 * k) ≤ ⌊x⌋₊ :=
  le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) hlo

private lemma s3_oct_le_three_halves {k : ℕ} (hk : K0_oct ≤ k) : 2 * s3_oct k ≤ 3 * k := by
  have hk20 : 2 ^ 20 ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 20 ≤ 85)) hk
  have hk_num : 1048576 ≤ k := le_trans (by norm_num : 1048576 ≤ 2 ^ 20) hk20
  have hlog := log_succ_le_div100 k
  dsimp [s3_oct]; omega

private lemma s3_sub_s4_le_k {k : ℕ} (hk : K0_oct ≤ k) : s3_oct k - s4_oct k ≤ k := by
  have h1 := s3_oct_le_three_halves hk
  dsimp [s4_oct]; omega

set_option maxHeartbeats 1600000 in
private lemma octuple_single_shell_m4
    (k N_i H_ioo e L₀ D D' M_oct : ℕ) (x : ℝ)
    (hk : K0_oct ≤ k) (hx : 5 ≤ x) (hlo : 2 ^ (9 * k) * (k + 1) ^ 24 ≤ ⌊x⌋₊)
    (hH_eq : H_ioo = 2 ^ (k - 1))
    (hNi_ge : 4 * H_ioo ≤ N_i) (hNi_le : (N_i : ℝ) ≤ 6 * x)
    (he_lo : s4_oct k ≤ e) (he_hi : e < s3_oct k)
    (hL0_ge : 20 ≤ L₀) (hM_eq : M_oct = 32 * k)
    (hH_le_ML : H_ioo ≤ M_oct * L₀)
    (hD_eq : D = 8 * M_oct ^ 2) (hD'_eq : D' = 32 * M_oct ^ 2) :
    ((2 : ℝ) ^ 4) ^ k * ((Sextuple.badDyadicPrime N_i H_ioo (2 ^ e) L₀).card : ℝ) ≤
      8 * x / ((4 * k ^ 2 : ℕ) : ℝ) := by
  set P := 2 ^ e
  have hk20 : 2 ^ 20 ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 20 ≤ 85)) hk
  have hk_num : 1048576 ≤ k := le_trans (by norm_num : 1048576 ≤ 2 ^ 20) hk20
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hH_pos_nat : 1 ≤ H_ioo := by rw [hH_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hH_pos : (0 : ℝ) < (H_ioo : ℝ) := Nat.cast_pos.mpr hH_pos_nat
  have hNi_ge8 : 8 ≤ N_i := by
    have : 2 ≤ H_ioo := by rw [hH_eq]; exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hNi_pos : (0 : ℝ) < (N_i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le_e : k ≤ e := by dsimp [s4_oct] at he_lo; omega
  have h2k_le_P : 2 ^ k ≤ P := Nat.pow_le_pow_right (by norm_num) hk_le_e
  have hH_lt_P : 2 * H_ioo ≤ P := by
    rw [hH_eq]; have : 2 * 2 ^ (k - 1) = 2 ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, pow_succ, mul_comm]
    omega
  have hP4 : 4 ≤ P := le_trans (le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ k))) h2k_le_P
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHP : 2 * H_ioo ≤ 4 * P := by omega
  have hH_le_P2 : H_ioo ≤ P ^ 2 := le_trans (by omega : H_ioo ≤ P) (Nat.le_self_pow (by norm_num : 2 ≠ 0) P)
  have hM_pos : 1 ≤ M_oct := by rw [hM_eq]; omega
  have hD_ge2 : 2 ≤ D := by rw [hD_eq]; have : 1 ≤ M_oct ^ 2 := Nat.one_le_pow 2 M_oct hM_pos; omega
  have hD'_ge2 : 2 ≤ D' := by rw [hD'_eq]; have : 1 ≤ M_oct ^ 2 := Nat.one_le_pow 2 M_oct hM_pos; omega
  have hD_le_H : D ≤ H_ioo := by
    rw [hD_eq, hM_eq, hH_eq]
    have h1 : 8 * (32 * k) ^ 2 ≤ k ^ 3 := by
      have : 8 * 32 ^ 2 ≤ k := by omega
      calc 8 * (32 * k) ^ 2 = (8 * 32 ^ 2) * k ^ 2 := by ring
        _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ this
        _ = k ^ 3 := by ring
    exact h1.trans ((pow_k_le_two_pow_half hk20 (by norm_num)).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hD_big : 16 * (H_ioo : ℝ) ^ 4 / (D : ℝ) ^ 3 ≤ (L₀ : ℝ) ^ 4 / 8 := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (pow_pos hD_pos 3) (by norm_num : (0 : ℝ) < 8)]
    have hnat : 128 * H_ioo ^ 4 ≤ D ^ 3 * L₀ ^ 4 := by
      have h1 : H_ioo ^ 4 ≤ (M_oct * L₀) ^ 4 := Nat.pow_le_pow_left hH_le_ML 4
      have h2 : M_oct ^ 4 ≤ M_oct ^ 6 := Nat.pow_le_pow_right hM_pos (by norm_num)
      calc 128 * H_ioo ^ 4 ≤ 128 * (M_oct * L₀) ^ 4 := Nat.mul_le_mul_left 128 h1
        _ = 128 * M_oct ^ 4 * L₀ ^ 4 := by ring
        _ ≤ 512 * M_oct ^ 6 * L₀ ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) h2)
        _ = (8 * M_oct ^ 2) ^ 3 * L₀ ^ 4 := by ring
        _ = D ^ 3 * L₀ ^ 4 := by rw [hD_eq]
    have hr : (128 : ℝ) * (H_ioo : ℝ) ^ 4 ≤ (D : ℝ) ^ 3 * (L₀ : ℝ) ^ 4 := by exact_mod_cast hnat
    linarith
  have hD'_big : 4 * (L₀ : ℝ) ^ 2 * (H_ioo : ℝ) ^ 2 / (D' : ℝ) ≤ (L₀ : ℝ) ^ 4 / 8 := by
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hD'_pos (by norm_num : (0 : ℝ) < 8)]
    have hnat : 32 * L₀ ^ 2 * H_ioo ^ 2 ≤ L₀ ^ 4 * D' := by
      have h1 : H_ioo ^ 2 ≤ (M_oct * L₀) ^ 2 := Nat.pow_le_pow_left hH_le_ML 2
      calc 32 * L₀ ^ 2 * H_ioo ^ 2 ≤ 32 * L₀ ^ 2 * (M_oct * L₀) ^ 2 := Nat.mul_le_mul_left _ h1
        _ = L₀ ^ 4 * (32 * M_oct ^ 2) := by ring
        _ = L₀ ^ 4 * D' := by rw [hD'_eq]
    have hr : (32 : ℝ) * (L₀ : ℝ) ^ 2 * (H_ioo : ℝ) ^ 2 ≤ (L₀ : ℝ) ^ 4 * (D' : ℝ) := by exact_mod_cast hnat
    linarith
  have hL0_pos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoeff_le : 4 * (H_ioo : ℝ) / (L₀ : ℝ) ^ 4 ≤ 4 * (M_oct : ℝ) ^ 4 / (H_ioo : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos hL0_pos 4) (pow_pos hH_pos 3)]
    have hr : (H_ioo : ℝ) ^ 4 ≤ ((M_oct : ℝ) * (L₀ : ℝ)) ^ 4 := by exact_mod_cast Nat.pow_le_pow_left hH_le_ML 4
    have hrew : ((M_oct : ℝ) * (L₀ : ℝ)) ^ 4 = (M_oct : ℝ) ^ 4 * (L₀ : ℝ) ^ 4 := mul_pow _ _ 4
    have hH4 : (H_ioo : ℝ) * (H_ioo : ℝ) ^ 3 = (H_ioo : ℝ) ^ 4 := by ring
    nlinarith only [hr, hrew, hH4]
  set Pre_nat : ℕ := 16 * 32 ^ 4 * k ^ 6
  let Pre : ℝ := ((4 * k ^ 2 : ℕ) : ℝ) * (4 * (M_oct : ℝ) ^ 4)
  have hPre_eq : Pre = (Pre_nat : ℝ) := by dsimp [Pre, Pre_nat]; rw [hM_eq]; push_cast; ring
  have hPre_nn : 0 ≤ Pre := by rw [hPre_eq]; positivity
  have hH_le_2k : (H_ioo : ℝ) ≤ (2 : ℝ) ^ k := by
    rw [hH_eq]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : k - 1 ≤ k)
  have hS_eq : ((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3 = 8 * (2 : ℝ) ^ k := by
    have hH3 : (H_ioo : ℝ) ^ 3 = (2 : ℝ) ^ (3 * (k - 1)) := by rw [hH_eq]; push_cast; rw [← pow_mul, mul_comm]
    have hsplit : 4 * k = k + (3 * (k - 1) + 3) := by omega
    have hne : (2 : ℝ) ^ (3 * (k - 1)) ≠ 0 := by positivity
    rw [hH3, ← pow_mul, hsplit, pow_add, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
    field_simp [hne]
  have hP_le_32 : P ≤ 2 ^ (3 * k / 2) := by
    have h1 := s3_oct_le_three_halves hk
    exact Nat.pow_le_pow_right (by norm_num) (by omega : e ≤ 3 * k / 2)
  have hP_le_32R : (P : ℝ) ≤ (2 : ℝ) ^ (3 * k / 2) := by exact_mod_cast hP_le_32
  -- Term O1: 4 * 10^6 * N_i * H_ioo^3 / P^4
  have hO1 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (4 * 10 ^ 6 * (N_i : ℝ) * (H_ioo : ℝ) ^ 3 / (P : ℝ) ^ 4) ≤ x := by
    have hcancel : (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (4 * 10 ^ 6 * (N_i : ℝ) * (H_ioo : ℝ) ^ 3 / (P : ℝ) ^ 4) =
        4 * 10 ^ 6 * (N_i : ℝ) * (2 : ℝ) ^ (4 * k) / (P : ℝ) ^ 4 := by rw [← pow_mul]; field_simp [hH_pos.ne']
    rw [mul_assoc, hcancel, hPre_eq]
    have hnat : Pre_nat * 24 * 10 ^ 6 * 2 ^ (4 * k) ≤ P ^ 4 := by
      have hnum : 16 * 32 ^ 4 * 24 * 10 ^ 6 ≤ k :=
        le_trans (by norm_num : 16 * 32 ^ 4 * 24 * 10 ^ 6 ≤ 2 ^ 60)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 60 ≤ 85)) hk)
      have hc : Pre_nat * 24 * 10 ^ 6 ≤ k ^ 7 := by
        calc Pre_nat * 24 * 10 ^ 6 = (16 * 32 ^ 4 * 24 * 10 ^ 6) * k ^ 6 := by dsimp [Pre_nat]; ring
          _ ≤ k * k ^ 6 := Nat.mul_le_mul_right _ hnum
          _ = k ^ 7 := by ring
      have h1 : k ^ 7 ≤ 2 ^ (k / 2) := pow_k_le_two_pow_half hk20 (by norm_num)
      calc Pre_nat * 24 * 10 ^ 6 * 2 ^ (4 * k) ≤ 2 ^ (k / 2) * 2 ^ (4 * k) := Nat.mul_le_mul_right _ (hc.trans h1)
        _ = 2 ^ (k / 2 + 4 * k) := by rw [← pow_add]
        _ ≤ 2 ^ (4 * e) := Nat.pow_le_pow_right (by norm_num) (by dsimp [s4_oct] at he_lo; omega)
        _ = P ^ 4 := by dsimp [P]; rw [← pow_mul, mul_comm]
    have hr : (Pre_nat : ℝ) * (24 * 10 ^ 6) * (2 : ℝ) ^ (4 * k) ≤ (P : ℝ) ^ 4 := by
      have := (by exact_mod_cast hnat : ((Pre_nat * 24 * 10 ^ 6 * 2 ^ (4 * k) : ℕ) : ℝ) ≤ ((P ^ 4 : ℕ) : ℝ))
      push_cast at this; linarith
    calc (Pre_nat : ℝ) * (4 * 10 ^ 6 * (N_i : ℝ) * (2 : ℝ) ^ (4 * k) / (P : ℝ) ^ 4)
        ≤ (Pre_nat : ℝ) * (4 * 10 ^ 6 * (6 * x) * (2 : ℝ) ^ (4 * k) / (P : ℝ) ^ 4) := by gcongr
      _ = ((Pre_nat : ℝ) * (24 * 10 ^ 6) * (2 : ℝ) ^ (4 * k) / (P : ℝ) ^ 4) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hr) hx_pos.le
      _ = x := one_mul x
  -- Term O2: 4 * 10^5 * N_i * H_ioo^2 / P^4 <= O1
  have hO2 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (4 * 10 ^ 5 * (N_i : ℝ) * (H_ioo : ℝ) ^ 2 / (P : ℝ) ^ 4) ≤ x := by
    have hH1 : (1 : ℝ) ≤ (H_ioo : ℝ) := by exact_mod_cast hH_pos_nat
    have hH23 : (H_ioo : ℝ) ^ 2 ≤ (H_ioo : ℝ) ^ 3 := by nlinarith [sq_nonneg (H_ioo : ℝ)]
    have hle : 4 * 10 ^ 5 * (N_i : ℝ) * (H_ioo : ℝ) ^ 2 / (P : ℝ) ^ 4 ≤
        4 * 10 ^ 6 * (N_i : ℝ) * (H_ioo : ℝ) ^ 3 / (P : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right (by nlinarith [hH23, hNi_pos, pow_nonneg hH_pos.le 2]) (by positivity)
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hO1
  -- Term O3: 8 * 10^8 * N_i^(1/2) * H_ioo^(5/2) * P^(1/2)
  have hO3 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) *
      (8 * 10 ^ 8 * (N_i : ℝ) ^ (1 / 2 : ℝ) * (H_ioo : ℝ) ^ (5 / 2 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ)) ≤ x := by
    rw [hS_eq, hPre_eq]
    have hN12 := rpow_six_le hx_pos hNi_pos.le hNi_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hH52 : (H_ioo : ℝ) ^ (5 / 2 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow hH_pos.le hH_le_2k (by norm_num)
    have hP12 : (P : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hP_pos.le hP_le_32R (by norm_num)
    let A3 : ℝ := (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (8 * 10 ^ 8 * 6 * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ))
    have hstep : (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) *
        (8 * 10 ^ 8 * (N_i : ℝ) ^ (1 / 2 : ℝ) * (H_ioo : ℝ) ^ (5 / 2 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ)) ≤ A3 * x ^ ((1 : ℝ) / (2 : ℝ)) := by
      have h1 : 8 * 10 ^ 8 * (N_i : ℝ) ^ (1 / 2 : ℝ) * (H_ioo : ℝ) ^ (5 / 2 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ) ≤
          8 * 10 ^ 8 * (6 * x ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ) := by gcongr
      calc _ ≤ (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) *
            (8 * 10 ^ 8 * (6 * x ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = A3 * x ^ ((1 : ℝ) / (2 : ℝ)) := by dsimp [A3]; norm_num; ring
    have hA3_nat : (Pre_nat * (384 * 10 ^ 9)) ^ 2 * 2 ^ (7 * k + 3 * k / 2) ≤ ⌊x⌋₊ := by
      have hnum : 16 * 32 ^ 4 * (384 * 10 ^ 9) ≤ k :=
        le_trans (by norm_num : 16 * 32 ^ 4 * (384 * 10 ^ 9) ≤ 2 ^ 65)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 65 ≤ 85)) hk)
      have hc : Pre_nat * (384 * 10 ^ 9) ≤ k ^ 7 := by
        calc Pre_nat * (384 * 10 ^ 9) = (16 * 32 ^ 4 * (384 * 10 ^ 9)) * k ^ 6 := by dsimp [Pre_nat]; ring
          _ ≤ k * k ^ 6 := Nat.mul_le_mul_right _ hnum
          _ = k ^ 7 := by ring
      have hpow2 : (Pre_nat * (384 * 10 ^ 9)) ^ 2 ≤ 2 ^ (k / 2) :=
        (Nat.pow_le_pow_left hc 2).trans (by rw [← pow_mul]; exact pow_k_le_two_pow_half hk20 (by norm_num))
      calc (Pre_nat * (384 * 10 ^ 9)) ^ 2 * 2 ^ (7 * k + 3 * k / 2)
          ≤ 2 ^ (k / 2) * 2 ^ (7 * k + 3 * k / 2) := Nat.mul_le_mul_right _ hpow2
        _ = 2 ^ (k / 2 + (7 * k + 3 * k / 2)) := by rw [← pow_add]
        _ ≤ 2 ^ (9 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ ⌊x⌋₊ := floor_ge_pow9 hlo
    have hA3_pow : A3 ^ 2 ≤ x ^ (2 - 1) := by
      have hr1 : (((2 : ℝ) ^ k) ^ (5 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ (5 * k) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num; rw [← pow_mul, mul_comm]
      have hr2 : (((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ (3 * k / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      have hA3_le : A3 ≤ ((Pre_nat * (384 * 10 ^ 9) : ℕ) : ℝ) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ)) := by
        dsimp [A3]; push_cast
        have : 0 ≤ (Pre_nat : ℝ) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ)) := by positivity
        nlinarith
      have hsq : A3 ^ 2 ≤ ((Pre_nat * (384 * 10 ^ 9) : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ)) ^ 2 := by
        calc A3 ^ 2 ≤ (((Pre_nat * (384 * 10 ^ 9) : ℕ) : ℝ) *
              ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by dsimp [A3]; positivity) hA3_le 2
          _ = ((Pre_nat * (384 * 10 ^ 9) : ℕ) : ℝ) ^ 2 *
              ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ)) ^ 2 := mul_pow _ _ 2
      have hpow_eq : ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (5 / 2 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (1 / 2 : ℝ)) ^ 2 =
          (2 : ℝ) ^ (7 * k + 3 * k / 2) := by
        rw [mul_pow, mul_pow, hr1, hr2, ← pow_mul, ← pow_add, ← pow_add,
          show k * 2 + 5 * k + 3 * k / 2 = 7 * k + 3 * k / 2 by omega]
      rw [hpow_eq] at hsq
      have hsq' : A3 ^ 2 ≤ (((Pre_nat * (384 * 10 ^ 9)) ^ 2 * 2 ^ (7 * k + 3 * k / 2) : ℕ) : ℝ) := by
        calc A3 ^ 2 ≤ ((Pre_nat * (384 * 10 ^ 9) : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (7 * k + 3 * k / 2) := hsq
          _ = (((Pre_nat * (384 * 10 ^ 9)) ^ 2 * 2 ^ (7 * k + 3 * k / 2) : ℕ) : ℝ) := by push_cast; ring
      calc A3 ^ 2 ≤ (((Pre_nat * (384 * 10 ^ 9)) ^ 2 * 2 ^ (7 * k + 3 * k / 2) : ℕ) : ℝ) := hsq'
        _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hA3_nat
        _ ≤ x := hfl_le
        _ = x ^ (2 - 1) := by simp
    have hfin := rpow_frac_bound (p := 1) (q := 2) hx1 (by dsimp [A3]; positivity) (by norm_num) (by norm_num) hA3_pow
    simp only [Nat.cast_one, Nat.cast_ofNat] at hfin
    exact hstep.trans hfin
  -- Term O4: 1200 * N_i * H_ioo / P^2
  have hO4 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (1200 * (N_i : ℝ) * (H_ioo : ℝ) / (P : ℝ) ^ 2) ≤ x := by
    rw [hS_eq, hPre_eq]
    have hnat : Pre_nat * 57600 * 2 ^ (2 * k) ≤ P ^ 2 := by
      have hnum : 16 * 32 ^ 4 * 57600 ≤ k :=
        le_trans (by norm_num : 16 * 32 ^ 4 * 57600 ≤ 2 ^ 55)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 55 ≤ 85)) hk)
      have hc : Pre_nat * 57600 ≤ k ^ 7 := by
        calc Pre_nat * 57600 = (16 * 32 ^ 4 * 57600) * k ^ 6 := by dsimp [Pre_nat]; ring
          _ ≤ k * k ^ 6 := Nat.mul_le_mul_right _ hnum
          _ = k ^ 7 := by ring
      have h1 : k ^ 7 ≤ 2 ^ (k / 2 - 2) := by
        have h2 := nat_le_two_pow_div100 k
        calc k ^ 7 ≤ (2 ^ (k / 100 + 8)) ^ 7 := Nat.pow_le_pow_left h2 7
          _ = 2 ^ (7 * (k / 100 + 8)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (k / 2 - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc Pre_nat * 57600 * 2 ^ (2 * k) ≤ 2 ^ (k / 2 - 2) * 2 ^ (2 * k) := Nat.mul_le_mul_right _ (hc.trans h1)
        _ = 2 ^ ((k / 2 - 2) + 2 * k) := by rw [← pow_add]
        _ ≤ 2 ^ (2 * e) := Nat.pow_le_pow_right (by norm_num) (by dsimp [s4_oct] at he_lo; omega)
        _ = P ^ 2 := by dsimp [P]; rw [← pow_mul, mul_comm]
    have hr : (Pre_nat : ℝ) * 57600 * (2 : ℝ) ^ (2 * k) ≤ (P : ℝ) ^ 2 := by
      have := (by exact_mod_cast hnat : ((Pre_nat * 57600 * 2 ^ (2 * k) : ℕ) : ℝ) ≤ ((P ^ 2 : ℕ) : ℝ))
      push_cast at this; linarith
    calc (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (1200 * (N_i : ℝ) * (H_ioo : ℝ) / (P : ℝ) ^ 2)
        ≤ (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (1200 * (6 * x) * (2 : ℝ) ^ k / (P : ℝ) ^ 2) := by gcongr
      _ = ((Pre_nat : ℝ) * 57600 * (2 : ℝ) ^ (2 * k) / (P : ℝ) ^ 2) * x := by
        rw [show 2 * k = k + k by ring, pow_add]; ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hr) hx_pos.le
      _ = x := one_mul x
  -- Term O5: 4800000 * H_ioo^3 * P
  have hO5 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (4800000 * (H_ioo : ℝ) ^ 3 * (P : ℝ)) ≤ x := by
    have hcancel : (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (4800000 * (H_ioo : ℝ) ^ 3 * (P : ℝ)) =
        4800000 * (2 : ℝ) ^ (4 * k) * (P : ℝ) := by rw [← pow_mul]; field_simp [hH_pos.ne']
    rw [mul_assoc, hcancel, hPre_eq]
    have hnat : Pre_nat * 4800000 * 2 ^ (4 * k) * P ≤ ⌊x⌋₊ := by
      have hnum : 16 * 32 ^ 4 * 4800000 ≤ k :=
        le_trans (by norm_num : 16 * 32 ^ 4 * 4800000 ≤ 2 ^ 60)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 60 ≤ 85)) hk)
      have hc : Pre_nat * 4800000 ≤ k ^ 7 := by
        calc Pre_nat * 4800000 = (16 * 32 ^ 4 * 4800000) * k ^ 6 := by dsimp [Pre_nat]; ring
          _ ≤ k * k ^ 6 := Nat.mul_le_mul_right _ hnum
          _ = k ^ 7 := by ring
      calc Pre_nat * 4800000 * 2 ^ (4 * k) * P
          ≤ 2 ^ (k / 2) * 2 ^ (4 * k) * 2 ^ (3 * k / 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (hc.trans (pow_k_le_two_pow_half hk20 (by norm_num)))) hP_le_32
        _ = 2 ^ (k / 2 + 4 * k + 3 * k / 2) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (9 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ ⌊x⌋₊ := floor_ge_pow9 hlo
    have hr : (Pre_nat : ℝ) * (4800000 * (2 : ℝ) ^ (4 * k) * (P : ℝ)) ≤ (⌊x⌋₊ : ℝ) := by
      have := (by exact_mod_cast hnat : ((Pre_nat * 4800000 * 2 ^ (4 * k) * P : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ))
      push_cast at this; linarith
    linarith
  -- Term O6 (SHARP TERM): 6 * 10^5 * N_i^(1/2) * H_ioo^(3/2) * P^(3/2)
  have hO6 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) *
      (6 * 10 ^ 5 * (N_i : ℝ) ^ (1 / 2 : ℝ) * (H_ioo : ℝ) ^ (3 / 2 : ℝ) * (P : ℝ) ^ (3 / 2 : ℝ)) ≤ x := by
    rw [hS_eq, hPre_eq]
    have hN12 := rpow_six_le hx_pos hNi_pos.le hNi_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hH32 : (H_ioo : ℝ) ^ (3 / 2 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hH_pos.le hH_le_2k (by norm_num)
    let A6 : ℝ := (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (6 * 10 ^ 5 * 6 * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ) * (P : ℝ) ^ (3 / 2 : ℝ))
    have hstep : (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) *
        (6 * 10 ^ 5 * (N_i : ℝ) ^ (1 / 2 : ℝ) * (H_ioo : ℝ) ^ (3 / 2 : ℝ) * (P : ℝ) ^ (3 / 2 : ℝ)) ≤ A6 * x ^ ((1 : ℝ) / (2 : ℝ)) := by
      have h1 : 6 * 10 ^ 5 * (N_i : ℝ) ^ (1 / 2 : ℝ) * (H_ioo : ℝ) ^ (3 / 2 : ℝ) * (P : ℝ) ^ (3 / 2 : ℝ) ≤
          6 * 10 ^ 5 * (6 * x ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ) * (P : ℝ) ^ (3 / 2 : ℝ) := by gcongr
      calc _ ≤ (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) *
            (6 * 10 ^ 5 * (6 * x ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ) * (P : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = A6 * x ^ ((1 : ℝ) / (2 : ℝ)) := by dsimp [A6]; norm_num; ring
    have hP3_le : P ^ 3 ≤ 2 ^ 59 * 2 ^ (4 * k) * (k + 1) ^ 6 := by
      have h3e : 3 * e ≤ 59 + 4 * k + 6 * Nat.log 2 (k + 1) := by dsimp [s3_oct] at he_hi; omega
      have hlog_pow : 2 ^ (6 * Nat.log 2 (k + 1)) ≤ (k + 1) ^ 6 := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 6
      calc P ^ 3 = 2 ^ (3 * e) := by dsimp [P]; rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (59 + 4 * k + 6 * Nat.log 2 (k + 1)) := Nat.pow_le_pow_right (by norm_num) h3e
        _ = 2 ^ 59 * 2 ^ (4 * k) * 2 ^ (6 * Nat.log 2 (k + 1)) := by rw [pow_add, pow_add]
        _ ≤ 2 ^ 59 * 2 ^ (4 * k) * (k + 1) ^ 6 := Nat.mul_le_mul_left _ hlog_pow
    have hA6_nat : (Pre_nat * (288 * 10 ^ 5)) ^ 2 * 2 ^ (5 * k) * P ^ 3 ≤ ⌊x⌋₊ := by
      have hc1 : 16 * 32 ^ 4 * (288 * 10 ^ 5) ≤ 2 ^ 50 := by norm_num
      have h159 : 2 ^ 159 ≤ (k + 1) ^ 6 := by
        have h1 : 2 ^ 159 ≤ (2 ^ 85) ^ 2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
        have h2 : (2 ^ 85) ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (le_trans hk (Nat.le_succ k)) 2
        have h3 : (k + 1) ^ 2 ≤ (k + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        exact h1.trans (h2.trans h3)
      have hc2 : (Pre_nat * (288 * 10 ^ 5)) ^ 2 ≤ 2 ^ 100 * (k + 1) ^ 12 := by
        calc (Pre_nat * (288 * 10 ^ 5)) ^ 2 = ((16 * 32 ^ 4 * (288 * 10 ^ 5)) * k ^ 6) ^ 2 := by dsimp [Pre_nat]; ring
          _ ≤ (2 ^ 50 * (k + 1) ^ 6) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul hc1 (Nat.pow_le_pow_left (by omega) 6)) 2
          _ = 2 ^ 100 * (k + 1) ^ 12 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      calc (Pre_nat * (288 * 10 ^ 5)) ^ 2 * 2 ^ (5 * k) * P ^ 3
          ≤ (2 ^ 100 * (k + 1) ^ 12) * 2 ^ (5 * k) * (2 ^ 59 * 2 ^ (4 * k) * (k + 1) ^ 6) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hc2) hP3_le
        _ = (2 ^ 100 * 2 ^ 59) * (2 ^ (5 * k) * 2 ^ (4 * k)) * ((k + 1) ^ 12 * (k + 1) ^ 6) := by ac_rfl
        _ = 2 ^ 159 * 2 ^ (9 * k) * (k + 1) ^ 18 := by
            rw [← pow_add 2 100 59, ← pow_add 2 (5 * k) (4 * k), ← pow_add (k + 1) 12 6,
              show 5 * k + 4 * k = 9 * k by omega]
        _ ≤ (k + 1) ^ 6 * 2 ^ (9 * k) * (k + 1) ^ 18 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h159)
        _ = 2 ^ (9 * k) * (k + 1) ^ 24 := by
            rw [mul_comm ((k + 1) ^ 6), mul_assoc, ← pow_add]
        _ ≤ ⌊x⌋₊ := hlo
    have hA6_pow : A6 ^ 2 ≤ x ^ (2 - 1) := by
      have hr1 : (((2 : ℝ) ^ k) ^ (3 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ (3 * k) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num; rw [← pow_mul, mul_comm]
      have hr2 : ((P : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (P : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
      have hA6_eq : A6 ^ 2 = (((Pre_nat * (288 * 10 ^ 5)) ^ 2 * 2 ^ (5 * k) * P ^ 3 : ℕ) : ℝ) := by
        dsimp [A6]
        have hre : (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (6 * 10 ^ 5 * 6 * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ) * (P : ℝ) ^ (3 / 2 : ℝ)) =
            ((Pre_nat : ℝ) * (288 * 10 ^ 5)) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ)) * (P : ℝ) ^ (3 / 2 : ℝ) := by ring
        rw [hre, mul_pow, mul_pow, mul_pow ((2 : ℝ) ^ k), hr1, hr2, ← pow_mul, ← pow_add,
          show k * 2 + 3 * k = 5 * k by ring]
        push_cast; ring
      rw [hA6_eq]
      calc (((Pre_nat * (288 * 10 ^ 5)) ^ 2 * 2 ^ (5 * k) * P ^ 3 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hA6_nat
        _ ≤ x := hfl_le
        _ = x ^ (2 - 1) := by simp
    have hfin := rpow_frac_bound (p := 1) (q := 2) hx1 (by dsimp [A6]; positivity) (by norm_num) (by norm_num) hA6_pow
    simp only [Nat.cast_one, Nat.cast_ofNat] at hfin
    exact hstep.trans hfin
  -- Term O7: 100 * N_i^(1/4) * H_ioo^(3/4) * P^(5/2)
  have hO7 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) *
      (100 * (N_i : ℝ) ^ (1 / 4 : ℝ) * (H_ioo : ℝ) ^ (3 / 4 : ℝ) * (P : ℝ) ^ (5 / 2 : ℝ)) ≤ x := by
    rw [hS_eq, hPre_eq]
    have hN14 := rpow_six_le hx_pos hNi_pos.le hNi_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have hH34 : (H_ioo : ℝ) ^ (3 / 4 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hH_pos.le hH_le_2k (by norm_num)
    have hP52 : (P : ℝ) ^ (5 / 2 : ℝ) ≤ ((2 : ℝ) ^ (3 * k / 2)) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow hP_pos.le hP_le_32R (by norm_num)
    let A7 : ℝ := (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (100 * 6 * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (5 / 2 : ℝ))
    have hstep : (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) *
        (100 * (N_i : ℝ) ^ (1 / 4 : ℝ) * (H_ioo : ℝ) ^ (3 / 4 : ℝ) * (P : ℝ) ^ (5 / 2 : ℝ)) ≤ A7 * x ^ ((1 : ℝ) / (4 : ℝ)) := by
      have h1 : 100 * (N_i : ℝ) ^ (1 / 4 : ℝ) * (H_ioo : ℝ) ^ (3 / 4 : ℝ) * (P : ℝ) ^ (5 / 2 : ℝ) ≤
          100 * (6 * x ^ (1 / 4 : ℝ)) * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (5 / 2 : ℝ) := by gcongr
      calc _ ≤ (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) *
            (100 * (6 * x ^ (1 / 4 : ℝ)) * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = A7 * x ^ ((1 : ℝ) / (4 : ℝ)) := by dsimp [A7]; norm_num; ring
    have hA7_nat : (Pre_nat * 4800) ^ 4 * 2 ^ (7 * k + 10 * (3 * k / 2)) ≤ ⌊x⌋₊ ^ 3 := by
      have hnum : 16 * 32 ^ 4 * 4800 ≤ k :=
        le_trans (by norm_num : 16 * 32 ^ 4 * 4800 ≤ 2 ^ 50)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 50 ≤ 85)) hk)
      have hc : Pre_nat * 4800 ≤ k ^ 7 := by
        calc Pre_nat * 4800 = (16 * 32 ^ 4 * 4800) * k ^ 6 := by dsimp [Pre_nat]; ring
          _ ≤ k * k ^ 6 := Nat.mul_le_mul_right _ hnum
          _ = k ^ 7 := by ring
      have hpow4 : (Pre_nat * 4800) ^ 4 ≤ 2 ^ (k / 2) :=
        (Nat.pow_le_pow_left hc 4).trans (by rw [← pow_mul]; exact pow_k_le_two_pow_half hk20 (by norm_num))
      calc (Pre_nat * 4800) ^ 4 * 2 ^ (7 * k + 10 * (3 * k / 2))
          ≤ 2 ^ (k / 2) * 2 ^ (7 * k + 10 * (3 * k / 2)) := Nat.mul_le_mul_right _ hpow4
        _ = 2 ^ (k / 2 + (7 * k + 10 * (3 * k / 2))) := by rw [← pow_add]
        _ ≤ 2 ^ (27 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ (9 * k)) ^ 3 := by rw [← pow_mul]; congr 1; ring
        _ ≤ ⌊x⌋₊ ^ 3 := Nat.pow_le_pow_left (floor_ge_pow9 hlo) 3
    have hA7_pow : A7 ^ 4 ≤ x ^ (4 - 1) := by
      have hr1 : (((2 : ℝ) ^ k) ^ (3 / 4 : ℝ)) ^ 4 = (2 : ℝ) ^ (3 * k) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num; rw [← pow_mul, mul_comm]
      have hr2 : (((2 : ℝ) ^ (3 * k / 2)) ^ (5 / 2 : ℝ)) ^ 4 = (2 : ℝ) ^ (10 * (3 * k / 2)) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num; rw [← pow_mul, mul_comm]
      have hA7_eq : A7 ^ 4 = (((Pre_nat * 4800) ^ 4 * 2 ^ (7 * k + 10 * (3 * k / 2)) : ℕ) : ℝ) := by
        dsimp [A7]
        have hre : (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (100 * 6 * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (3 * k / 2)) ^ (5 / 2 : ℝ)) =
            ((Pre_nat : ℝ) * 4800) * (((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ)) * ((2 : ℝ) ^ (3 * k / 2)) ^ (5 / 2 : ℝ)) := by ring
        have h2pow : (((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ)) * ((2 : ℝ) ^ (3 * k / 2)) ^ (5 / 2 : ℝ)) ^ 4 =
            (2 : ℝ) ^ (7 * k + 10 * (3 * k / 2)) := by
          rw [mul_pow, mul_pow, hr1, hr2, ← pow_mul, ← pow_add, ← pow_add,
            show k * 4 + 3 * k + 10 * (3 * k / 2) = 7 * k + 10 * (3 * k / 2) by ring]
        rw [hre, mul_pow, h2pow]
        push_cast; ring
      rw [hA7_eq]
      calc (((Pre_nat * 4800) ^ 4 * 2 ^ (7 * k + 10 * (3 * k / 2)) : ℕ) : ℝ) ≤ ((⌊x⌋₊ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hA7_nat
        _ = (⌊x⌋₊ : ℝ) ^ (4 - 1) := by push_cast; rfl
        _ ≤ x ^ (4 - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le _
    have hfin := rpow_frac_bound (p := 1) (q := 4) hx1 (by dsimp [A7]; positivity) (by norm_num) (by norm_num) hA7_pow
    simp only [Nat.cast_one, Nat.cast_ofNat] at hfin
    exact hstep.trans hfin
  -- Term O8: 36 * H_ioo^2 * P^2 * D'
  have hO8 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (36 * (H_ioo : ℝ) ^ 2 * (P : ℝ) ^ 2 * (D' : ℝ)) ≤ x := by
    rw [hS_eq, hPre_eq]
    have hD'_eq' : D' = 32768 * k ^ 2 := by rw [hD'_eq, hM_eq]; ring
    have hnat : Pre_nat * 288 * 32768 * k ^ 2 * 2 ^ (3 * k) * P ^ 2 ≤ ⌊x⌋₊ := by
      have hnum : 16 * 32 ^ 4 * 288 * 32768 ≤ k :=
        le_trans (by norm_num : 16 * 32 ^ 4 * 288 * 32768 ≤ 2 ^ 60)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 60 ≤ 85)) hk)
      have hc : Pre_nat * 288 * 32768 * k ^ 2 ≤ k ^ 9 := by
        calc Pre_nat * 288 * 32768 * k ^ 2 = (16 * 32 ^ 4 * 288 * 32768) * k ^ 8 := by dsimp [Pre_nat]; ring
          _ ≤ k * k ^ 8 := Nat.mul_le_mul_right _ hnum
          _ = k ^ 9 := by ring
      have hP2 : P ^ 2 ≤ 2 ^ (3 * k) := by
        calc P ^ 2 ≤ (2 ^ (3 * k / 2)) ^ 2 := Nat.pow_le_pow_left hP_le_32 2
          _ = 2 ^ (2 * (3 * k / 2)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc Pre_nat * 288 * 32768 * k ^ 2 * 2 ^ (3 * k) * P ^ 2
          ≤ 2 ^ (k / 2) * 2 ^ (3 * k) * 2 ^ (3 * k) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (hc.trans (pow_k_le_two_pow_half hk20 (by norm_num)))) hP2
        _ = 2 ^ (k / 2 + 3 * k + 3 * k) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (9 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ ⌊x⌋₊ := floor_ge_pow9 hlo
    have hr : (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (36 * ((2 : ℝ) ^ k) ^ 2 * (P : ℝ) ^ 2 * (D' : ℝ)) ≤ (⌊x⌋₊ : ℝ) := by
      have h1 : ((Pre_nat * 288 * 32768 * k ^ 2 * 2 ^ (3 * k) * P ^ 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat
      have heq : (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (36 * ((2 : ℝ) ^ k) ^ 2 * (P : ℝ) ^ 2 * (D' : ℝ)) =
          ((Pre_nat * 288 * 32768 * k ^ 2 * 2 ^ (3 * k) * P ^ 2 : ℕ) : ℝ) := by
        rw [hD'_eq']; push_cast
        rw [show 3 * k = k + 2 * k by ring, pow_add, show 2 * k = k * 2 by ring, pow_mul]
        ring
      rw [heq]; exact h1
    calc (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (36 * (H_ioo : ℝ) ^ 2 * (P : ℝ) ^ 2 * (D' : ℝ))
        ≤ (Pre_nat : ℝ) * (8 * (2 : ℝ) ^ k) * (36 * ((2 : ℝ) ^ k) ^ 2 * (P : ℝ) ^ 2 * (D' : ℝ)) := by gcongr
      _ ≤ (⌊x⌋₊ : ℝ) := hr
      _ ≤ x := hfl_le
  -- Combine all 8 terms
  have hcard_le := Octuple.card_badDyadicPrime_le_octupleCount
    (by omega : 1 ≤ N_i) hH_pos_nat (by omega : H_ioo ≤ N_i) hH_le_P2 hL0_ge hD_ge2 hD'_ge2 hD_big hD'_big
  have hoct_le := Octuple.octupleCount_le
    hNi_ge8 hH_pos_nat hNi_ge hP4 hHP (by omega : 1 ≤ D) hD_le_H (by omega : 1 ≤ D')
  have hcomb : ((4 * k ^ 2 : ℕ) : ℝ) *
      (((2 : ℝ) ^ 4) ^ k * ((Sextuple.badDyadicPrime N_i H_ioo P L₀).card : ℝ)) ≤ 8 * x := by
    have hstep1 : ((4 * k ^ 2 : ℕ) : ℝ) *
        (((2 : ℝ) ^ 4) ^ k * ((Sextuple.badDyadicPrime N_i H_ioo P L₀).card : ℝ)) ≤
        Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (Octuple.octupleCount N_i H_ioo P D D' : ℝ) := by
      calc ((4 * k ^ 2 : ℕ) : ℝ) * (((2 : ℝ) ^ 4) ^ k * ((Sextuple.badDyadicPrime N_i H_ioo P L₀).card : ℝ))
          ≤ ((4 * k ^ 2 : ℕ) : ℝ) * (((2 : ℝ) ^ 4) ^ k * (4 * (H_ioo : ℝ) / (L₀ : ℝ) ^ 4 *
              (Octuple.octupleCount N_i H_ioo P D D' : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_le (by positivity)) (by positivity)
        _ ≤ ((4 * k ^ 2 : ℕ) : ℝ) * (((2 : ℝ) ^ 4) ^ k * (4 * (M_oct : ℝ) ^ 4 / (H_ioo : ℝ) ^ 3 *
              (Octuple.octupleCount N_i H_ioo P D D' : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _)) (by positivity)) (by positivity)
        _ = Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) * (Octuple.octupleCount N_i H_ioo P D D' : ℝ) := by
            dsimp [Pre]; ring
    have hstep2 : Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) *
        (Octuple.octupleCount N_i H_ioo P D D' : ℝ) ≤ 8 * x := by
      have hmul := mul_le_mul_of_nonneg_left hoct_le (show (0 : ℝ) ≤ Pre * (((2 : ℝ) ^ 4) ^ k / (H_ioo : ℝ) ^ 3) by positivity)
      simp only [mul_add] at hmul
      linarith only [hmul, hO1, hO2, hO3, hO4, hO5, hO6, hO7, hO8]
    exact hstep1.trans hstep2
  have h4k2_pos : (0 : ℝ) < ((4 * k ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  rw [le_div_iff₀ h4k2_pos, mul_comm]; exact hcomb

lemma oct_bound_large_k (k : ℕ) (hk : K0_oct ≤ k)
    (x : ℝ) (hx5 : 5 ≤ x) (hlo : 2 ^ (9 * k) * (k + 1) ^ 24 ≤ ⌊x⌋₊)
    (octBad : Finset ℕ)
    (hsub : octBad ⊆ range (2 * ⌊x⌋₊ + 5))
    (hprop : ∀ v ∈ octBad,
      2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
        ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧ p < 2 ^ s3_oct k ∧ p ^ 2 ∣ v + j).card) :
    ((2 : ℝ) ^ 4) ^ k * (octBad.card : ℝ) ≤ 14 * x := by
  let N₀ := 2 * ⌊x⌋₊ + 5
  let H_ioo := 2 ^ (k - 1)
  let H := H_ioo - 1
  let c := (H + 15) / 16
  let s4 := s4_oct k
  let s3 := s3_oct k
  let L₀ := (c + k - 1) / k
  let M_oct := 32 * k
  let D := 8 * M_oct ^ 2
  let D' := 32 * M_oct ^ 2
  let J := Nat.log 2 N₀ + 1
  have hk20 : 2 ^ 20 ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 20 ≤ 85)) hk
  have hk_num : 1048576 ≤ k := le_trans (by norm_num : 1048576 ≤ 2 ^ 20) hk20
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_ge5 : 5 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx5)
  have hN₀_le_3x : (N₀ : ℝ) ≤ 3 * x := by dsimp [N₀]; push_cast; linarith
  have hpow_half : 2 ^ k / 2 = 2 ^ (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    omega
  have hH_ge : 2 ^ (k - 2) ≤ H := by
    dsimp [H, H_ioo]
    have h1 : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, pow_succ, mul_two]
    have h2 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hKc : H ≤ 16 * c := by dsimp [c]; omega
  have hL0_ge20 : 20 ≤ L₀ := by
    dsimp [L₀]; apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    have h1 : 20 * k * 16 ≤ 2 ^ (k - 2) := by
      have h320 : 320 ≤ k := by omega
      have hk2 : k ^ 2 ≤ 2 ^ (k - 2) :=
        (pow_k_le_two_pow_half hk20 (by norm_num)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc 20 * k * 16 = 320 * k := by ring
        _ ≤ k * k := Nat.mul_le_mul_right _ h320
        _ = k ^ 2 := by ring
        _ ≤ 2 ^ (k - 2) := hk2
    have h2 : 16 * (20 * k) ≤ 16 * c := by linarith
    have h3 : 20 * k ≤ c := Nat.le_of_mul_le_mul_left h2 (by norm_num)
    omega
  have hH_le_ML : H_ioo ≤ M_oct * L₀ := by
    have hc_le : c ≤ k * L₀ := by
      dsimp [L₀]
      have hdm := Nat.div_add_mod (c + k - 1) k
      have hmod : (c + k - 1) % k < k := Nat.mod_lt _ (by omega)
      omega
    have h1 : H_ioo ≤ 2 * H := by
      have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    calc H_ioo ≤ 2 * H := h1
      _ ≤ 2 * (16 * c) := Nat.mul_le_mul_left 2 hKc
      _ ≤ 2 * (16 * (k * L₀)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 16 hc_le)
      _ = M_oct * L₀ := by dsimp [M_oct]; ring
  have hN0_ge : 2 ^ (7 * k) ≤ N₀ := by
    have hfl := floor_ge_pow9 hlo
    have h79 : 2 ^ (7 * k) ≤ 2 ^ (9 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp [N₀]; omega
  have hJ_ge : 7 * k + 1 ≤ J := by
    dsimp [J]; have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN0_ge; omega
  have h4k_le_J : 4 * k ≤ J := by omega
  have hN0_lt_2J : N₀ < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N₀
  have h2J_le_2N0 : 2 ^ J ≤ 2 * N₀ := by
    dsimp [J]; rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by dsimp [N₀]; omega))
  have h2J_le_6x : (2 : ℝ) ^ J ≤ 6 * x := by
    have h1 : (2 : ℝ) ^ J ≤ 2 * (N₀ : ℝ) := by exact_mod_cast h2J_le_2N0
    linarith
  have hs_diff : s3 - s4 ≤ k := s3_sub_s4_le_k hk
  have hsub_u : octBad ⊆ range (2 ^ (J - 4 * k)) ∪
      (range (4 * k)).biUnion (fun i =>
        (Ico s4 s3).biUnion (fun e => Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀)) := by
    intro v hv
    by_cases hv_sm : v < 2 ^ (J - 4 * k)
    · exact mem_union_left _ (mem_range.mpr hv_sm)
    · apply mem_union_right
      have hv_ge : 2 ^ (J - 4 * k) ≤ v := Nat.le_of_not_lt hv_sm
      have hv_lt : v < 2 ^ J := lt_trans (mem_range.mp (hsub hv)) hN0_lt_2J
      have hv_pos : 1 ≤ v := le_trans (Nat.one_le_pow _ _ (by norm_num)) hv_ge
      let u := Nat.log 2 v
      have hu_ge : J - 4 * k ≤ u := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hv_ge
      have hu_lt : u < J := by
        by_contra hge
        have h1 : 2 ^ J ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
        have h2 : 2 ^ u ≤ v := Nat.pow_log_le_self 2 (by omega)
        omega
      let i := J - 1 - u
      have hi_lt : i < 4 * k := by dsimp [i]; omega
      have hJi : J - i = u + 1 := by dsimp [i]; omega
      have hv_Ico : v ∈ Ico (2 ^ (J - i) / 2) (2 ^ (J - i)) := by
        rw [hJi, pow_succ, show 2 ^ u * 2 / 2 = 2 ^ u by omega]
        exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v⟩
      let covE (e : ℕ) : Finset ℕ := (Ioo 0 H_ioo).filter
        (fun j => ∃ p ∈ Ico (2 ^ e) (2 * 2 ^ e), p.Prime ∧ p ^ 2 ∣ v + j)
      have hcov_c : c ≤ ((Ioo 0 H_ioo).filter fun j =>
          ∃ p : ℕ, p.Prime ∧ 2 ^ s4 ≤ p ∧ p < 2 ^ s3 ∧ p ^ 2 ∣ v + j).card := by
        have hv1 := hprop v hv; rw [hpow_half] at hv1
        have hcard_eq : ((Ioo 0 (2 ^ (k - 1))).filter fun j =>
            ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧ p < 2 ^ s3_oct k ∧ p ^ 2 ∣ v + j).card =
            ((Ioo 0 H_ioo).filter fun j =>
            ∃ p : ℕ, p.Prime ∧ 2 ^ s4 ≤ p ∧ p < 2 ^ s3 ∧ p ^ 2 ∣ v + j).card := by
          apply congrArg Finset.card; ext j; simp only [mem_filter, H_ioo, s4, s4_oct, s3]
        rw [hcard_eq] at hv1; dsimp [c, H, H_ioo] at hv1 ⊢; omega
      have hcov_sub : ((Ioo 0 H_ioo).filter fun j =>
          ∃ p : ℕ, p.Prime ∧ 2 ^ s4 ≤ p ∧ p < 2 ^ s3 ∧ p ^ 2 ∣ v + j) ⊆ (Ico s4 s3).biUnion covE := by
        intro j hj
        rcases mem_filter.mp hj with ⟨hjIoo, p, hp, hlo_p, hhi_p, hdvd⟩
        let e := Nat.log 2 p
        have he_ge : s4 ≤ e := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hlo_p
        have he_lt : e < s3 := by
          by_contra hge
          have h1 : 2 ^ s3 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
          have h2 : 2 ^ e ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
          omega
        refine mem_biUnion.mpr ⟨e, mem_Ico.mpr ⟨he_ge, he_lt⟩, ?_⟩
        simp only [covE, mem_filter]
        refine ⟨hjIoo, p, mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hp.ne_zero, ?_⟩, hp, hdvd⟩
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
        rw [pow_succ] at hlt
        change p < 2 ^ e * 2 at hlt
        omega
      have hex_e : ∃ e ∈ Ico s4 s3, L₀ ≤ (covE e).card := by
        by_contra hnot; push Not at hnot
        have hsum : c ≤ k * (L₀ - 1) := by
          calc c ≤ ((Ioo 0 H_ioo).filter fun j => ∃ p : ℕ, p.Prime ∧ 2 ^ s4 ≤ p ∧ p < 2 ^ s3 ∧ p ^ 2 ∣ v + j).card := hcov_c
            _ ≤ ((Ico s4 s3).biUnion covE).card := card_le_card hcov_sub
            _ ≤ ∑ e ∈ Ico s4 s3, (covE e).card := card_biUnion_le
            _ ≤ ∑ _e ∈ Ico s4 s3, (L₀ - 1) := sum_le_sum (fun e he => by have := hnot e he; omega)
            _ = (Ico s4 s3).card * (L₀ - 1) := by rw [sum_const, smul_eq_mul]
            _ ≤ k * (L₀ - 1) := Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; exact hs_diff)
        have hlt := mul_pred_div_lt_m c k (by omega) (by omega : 1 ≤ L₀)
        change k * (L₀ - 1) < c at hlt; omega
      obtain ⟨e, he_Ico, he_card⟩ := hex_e
      refine mem_biUnion.mpr ⟨i, mem_range.mpr hi_lt, mem_biUnion.mpr ⟨e, he_Ico, ?_⟩⟩
      unfold Sextuple.badDyadicPrime; refine mem_filter.mpr ⟨hv_Ico, ?_⟩
      exact le_trans he_card (card_le_card fun j hj => by simp only [covE, mem_filter] at hj ⊢; exact hj)
  have hcard_nat : octBad.card ≤ 2 ^ (J - 4 * k) +
      ∑ i ∈ range (4 * k), ∑ e ∈ Ico s4 s3, (Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card := by
    calc octBad.card ≤ (range (2 ^ (J - 4 * k)) ∪ (range (4 * k)).biUnion (fun i =>
          (Ico s4 s3).biUnion (fun e => Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀))).card := card_le_card hsub_u
      _ ≤ (range (2 ^ (J - 4 * k))).card + ((range (4 * k)).biUnion (fun i =>
          (Ico s4 s3).biUnion (fun e => Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀))).card := card_union_le _ _
      _ ≤ 2 ^ (J - 4 * k) + ∑ i ∈ range (4 * k), ((Ico s4 s3).biUnion (fun e =>
          Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀)).card := by
        rw [card_range]; exact Nat.add_le_add_left card_biUnion_le _
      _ ≤ _ := Nat.add_le_add_left (sum_le_sum (fun _ _ => card_biUnion_le)) _
  have hcard_r : (octBad.card : ℝ) ≤ ((2 ^ (J - 4 * k) : ℕ) : ℝ) +
      ∑ i ∈ range (4 * k), ∑ e ∈ Ico s4 s3, ((Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℝ) := by
    have h1 : (octBad.card : ℝ) ≤ ((2 ^ (J - 4 * k) + ∑ i ∈ range (4 * k), ∑ e ∈ Ico s4 s3,
        (Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    simpa only [Nat.cast_add, Nat.cast_sum] using h1
  have hsmall_term : ((2 : ℝ) ^ 4) ^ k * ((2 ^ (J - 4 * k) : ℕ) : ℝ) ≤ 6 * x := by
    have heq : ((2 : ℝ) ^ 4) ^ k * ((2 ^ (J - 4 * k) : ℕ) : ℝ) = (2 : ℝ) ^ J := by
      rw [← pow_mul]; push_cast; rw [← pow_add, Nat.add_sub_of_le h4k_le_J]
    rw [heq]; exact h2J_le_6x
  have hbig_term : ((2 : ℝ) ^ 4) ^ k *
      (∑ i ∈ range (4 * k), ∑ e ∈ Ico s4 s3, ((Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℝ)) ≤ 8 * x := by
    rw [mul_sum]
    calc
      ∑ i ∈ range (4 * k), ((2 : ℝ) ^ 4) ^ k * ∑ e ∈ Ico s4 s3,
          ((Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℝ)
          = ∑ i ∈ range (4 * k), ∑ e ∈ Ico s4 s3,
              ((2 : ℝ) ^ 4) ^ k * ((Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℝ) := by
        apply sum_congr rfl; intro i _; rw [mul_sum]
      _ ≤ ∑ _i ∈ range (4 * k), ∑ _e ∈ Ico s4 s3, (8 * x / ((4 * k ^ 2 : ℕ) : ℝ)) := by
        apply sum_le_sum; intro i hi; apply sum_le_sum; intro e he
        have hi_lt : i < 4 * k := mem_range.mp hi
        have he_b := mem_Ico.mp he
        have hNi_ge : 4 * H_ioo ≤ 2 ^ (J - i) := by
          dsimp [H_ioo]
          have : 4 * 2 ^ (k - 1) = 2 ^ (k + 1) := by
            have : k + 1 = (k - 1) + 2 := by omega
            rw [this, pow_add]; ring
          rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hNi_le : ((2 ^ (J - i) : ℕ) : ℝ) ≤ 6 * x := by
          have h1 : (2 : ℝ) ^ (J - i) ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) (Nat.sub_le J i)
          simpa using h1.trans h2J_le_6x
        exact octuple_single_shell_m4 k (2 ^ (J - i)) H_ioo e L₀ D D' M_oct x
          hk hx5 hlo rfl hNi_ge hNi_le he_b.1 he_b.2 hL0_ge20 rfl hH_le_ML rfl rfl
      _ = ((4 * k : ℕ) : ℝ) * (((Ico s4 s3).card : ℝ) * (8 * x / ((4 * k ^ 2 : ℕ) : ℝ))) := by
        simp [sum_const, nsmul_eq_mul]
      _ ≤ ((4 * k : ℕ) : ℝ) * ((k : ℝ) * (8 * x / ((4 * k ^ 2 : ℕ) : ℝ))) := by
        have hcard_e : ((Ico s4 s3).card : ℝ) ≤ (k : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast hs_diff
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_e (by positivity)) (Nat.cast_nonneg _)
      _ = 8 * x := by
        have hne : (k : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]
  have hmul := mul_le_mul_of_nonneg_left hcard_r (show (0 : ℝ) ≤ ((2 : ℝ) ^ 4) ^ k by positivity)
  rw [mul_add] at hmul
  linarith only [hmul, hsmall_term, hbig_term]

end OctAssembly
end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1

open Filter Finset Classical in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  let K_cut : ℕ := 2 ^ 85
  let C_small : ℝ := 3 * ((2 : ℝ) ^ 4) ^ K_cut
  let C : ℝ := max C_small 14
  refine ⟨C, by dsimp [C, C_small]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx5 k hlo _hhi
  dsimp only
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hgeneral : ∀ (S : Finset ℕ),
      S ⊆ range (2 * ⌊x⌋₊ + 5) →
      (∀ v ∈ S,
        2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
          ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
            p < 2 ^ ((4 * k + 2) / 3 + 2 * (Nat.log 2 (k + 1) + 1) + 18) ∧
            p ^ 2 ∣ v + j).card) →
      ((2 : ℝ) ^ 4) ^ k * (S.card : ℝ) ≤ C * x := by
    intro S hS_sub hS_prop
    by_cases hk : k < K_cut
    · have hcard : (S.card : ℝ) ≤ 3 * x := by
        have h1 : S.card ≤ 2 * ⌊x⌋₊ + 5 := (card_le_card hS_sub).trans (by rw [card_range])
        have h2 : (S.card : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) + 5 := by exact_mod_cast h1
        linarith [Nat.floor_le hx0]
      have hpow : ((2 : ℝ) ^ 4) ^ k ≤ ((2 : ℝ) ^ 4) ^ K_cut :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_of_lt hk)
      calc ((2 : ℝ) ^ 4) ^ k * (S.card : ℝ)
          ≤ ((2 : ℝ) ^ 4) ^ K_cut * (3 * x) := mul_le_mul hpow hcard (by positivity) (by positivity)
        _ = C_small * x := by dsimp [C_small]; ring
        _ ≤ C * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
    · have hk_ge : K_cut ≤ k := Nat.le_of_not_lt hk
      have hbd := OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1.oct_bound_large_k
        k hk_ge x hx5 hlo S hS_sub (fun v hv => by convert hS_prop v hv)
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
  have hsub_any : ∀ (inst : DecidablePred (fun v =>
      2 ^ k / 2 - 1 ≤ 16 * ((Ioo 0 (2 ^ k / 2)).filter fun j =>
        ∃ p : ℕ, p.Prime ∧ 2 ^ (5 * k / 4) ≤ p ∧
          p < 2 ^ ((4 * k + 2) / 3 + 2 * (Nat.log 2 (k + 1) + 1) + 18) ∧
          p ^ 2 ∣ v + j).card)),
      ((2 : ℝ) ^ 4) ^ k * ((@Finset.filter _ _ inst (range (2 * ⌊x⌋₊ + 5))).card : ℝ) ≤ C * x := by
    intro inst
    exact hgeneral (@Finset.filter _ _ inst (range (2 * ⌊x⌋₊ + 5)))
      (@Finset.filter_subset _ _ inst _)
      (fun _ hv => ((@Finset.mem_filter _ _ inst _ _).mp hv).2)
  exact hsub_any _

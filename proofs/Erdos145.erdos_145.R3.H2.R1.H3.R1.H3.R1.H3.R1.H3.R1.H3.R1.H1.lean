import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Sharp sextuple-sieve and multi-bucket CRT bound for smoothly-covered non-squarefree
intervals, proving H1 for all m >= 3 down to the sharp limits:
- m = 3: 2^(19 * k) * (k + 1)^45 <= floor x ^ 3 (exponent 19 / 3 up to polylog),
- m = 4: 2^(28 * k) <= floor x ^ 3 (exact exponent 28 / 3),
- m >= 5: 2^((3 * m - 3) * k) * (k + 1)^21 <= floor x (exponent 3 * m - 3 up to polylog).
-/
-- Credit: @bigdegenenergy, @mattdorman

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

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
lemma exists_unimodular_basis_3d (N:E × E × E->E)
  (hadd:∀ u v,N (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)<=N u+N v)
  (hsmul:∀ (t:E) (u:E × E × E),N (t*u.1,t*u.2.1,t*u.2.2) = |t| * N u)
  (w1 w2 w3:ℤ × ℤ × ℤ) (hdet:det3 w1 w2 w3≠0)
  (hw1:N (w1.1,w1.2.1,w1.2.2)<=1)
  (hw2:N (w2.1,w2.2.1,w2.2.2)<=1)
  (hw3:N (w3.1,w3.2.1,w3.2.2)<=1) :
  ∃ e1 e2 e3:ℤ × ℤ × ℤ,(det3 e1 e2 e3=1\/det3 e1 e2 e3=-1) ∧ N (e1.1,e1.2.1,e1.2.2)<=1 ∧ N (e2.1,e2.2.1,e2.2.2)<=3/2 ∧ N (e3.1,e3.2.1,e3.2.2)<=9/4:=by
 have hli:w1.2.1*w2.2.2-w1.2.2*w2.2.1≠0 ∨ w1.2.2*w2.1-w1.1*w2.2.2≠0 ∨ w1.1*w2.2.1-w1.2.1*w2.1≠0:=by
  by_contra h;push Not at h;rcases h with ⟨h1,h2,h3⟩
  apply hdet
  have:det3 w1 w2 w3=w3.1*(w1.2.1*w2.2.2-w1.2.2*w2.2.1) + w3.2.1*(w1.2.2*w2.1-w1.1*w2.2.2) + w3.2.2*(w1.1*w2.2.1-w1.2.1*w2.1):=by dsimp [det3];ring
  rw [this,h1,h2,h3];ring
 obtain ⟨e1,e2,f3,hdet_f,hw1_rep,hw2_rep,hNe1,hNe2⟩ :=exists_unimodular_basis_3d_rank2 N hadd hsmul w1 w2 hli hw1 hw2;let D:ℤ:=det3 e1 e2 f3;have hD_sq:D*D=1:=by rcases hdet_f with h | h <;> simp [D,h]
 let d1:ℤ:=D*det3 w3 e2 f3;let d2:ℤ:=D*det3 e1 w3 f3;let d3:ℤ:=D*det3 e1 e2 w3
 have hw3_1:w3.1=d1*e1.1+d2*e2.1+d3*f3.1:=by
  have hcr:(det3 e1 e2 f3)*w3.1 = (det3 w3 e2 f3)*e1.1+(det3 e1 w3 f3)*e2.1+(det3 e1 e2 w3)*f3.1:=by dsimp [det3];ring
  dsimp [d1,d2,d3,D] at hD_sq ⊢
  linear_combination -w3.1*hD_sq+det3 e1 e2 f3*hcr
 have hw3_2:w3.2.1=d1*e1.2.1+d2*e2.2.1+d3*f3.2.1:=by
  have hcr:(det3 e1 e2 f3)*w3.2.1 = (det3 w3 e2 f3)*e1.2.1+(det3 e1 w3 f3)*e2.2.1+(det3 e1 e2 w3)*f3.2.1:=by dsimp [det3];ring
  dsimp [d1,d2,d3,D] at hD_sq ⊢
  linear_combination -w3.2.1*hD_sq+det3 e1 e2 f3*hcr
 have hw3_3:w3.2.2=d1*e1.2.2+d2*e2.2.2+d3*f3.2.2:=by
  have hcr:(det3 e1 e2 f3)*w3.2.2 = (det3 w3 e2 f3)*e1.2.2+(det3 e1 w3 f3)*e2.2.2+(det3 e1 e2 w3)*f3.2.2:=by dsimp [det3];ring
  dsimp [d1,d2,d3,D] at hD_sq ⊢
  linear_combination -w3.2.2*hD_sq+det3 e1 e2 f3*hcr
 have hd3_ne:d3≠0:=by
  intro hd0;apply hdet;obtain ⟨g,_,h11,h12,h13⟩:=hw1_rep;obtain ⟨a,b,_,h21,h22,h23⟩:=hw2_rep
  have hd_e:det3 e1 e2 w3=0:=by
    have:D*d3=det3 e1 e2 w3:=by dsimp [d3];linear_combination det3 e1 e2 w3*hD_sq
    rw [hd0,mul_zero] at this;exact this.symm
  have hrel:det3 w1 w2 w3=g*b*det3 e1 e2 w3:=by dsimp [det3];rw [h11,h12,h13,h21,h22,h23];ring
  rw [hrel,hd_e,mul_zero]
 let sgn:ℤ:=if 0 < d3 then 1 else -1;have hsgn_sq:sgn*sgn=1:=by dsimp [sgn];split_ifs <;> norm_num
 let f3':ℤ × ℤ × ℤ:=(sgn*f3.1,sgn*f3.2.1,sgn*f3.2.2);let c:ℤ:=sgn*d3;have hc_pos:0 < c:=by dsimp [c,sgn];split_ifs with h <;> omega
 have hw3_1':w3.1=d1*e1.1+d2*e2.1+c*f3'.1:=by dsimp [c,f3'];rw [hw3_1];linear_combination -d3*f3.1*hsgn_sq
 have hw3_2':w3.2.1=d1*e1.2.1+d2*e2.2.1+c*f3'.2.1:=by dsimp [c,f3'];rw [hw3_2];linear_combination -d3*f3.2.1*hsgn_sq
 have hw3_3':w3.2.2=d1*e1.2.2+d2*e2.2.2+c*f3'.2.2:=by dsimp [c,f3'];rw [hw3_3];linear_combination -d3*f3.2.2*hsgn_sq
 obtain ⟨k1,hk1⟩:=exists_round_int_div d1 c hc_pos;obtain ⟨k2,hk2⟩:=exists_round_int_div d2 c hc_pos;let e3:ℤ × ℤ × ℤ := (f3'.1+k1*e1.1+k2*e2.1,f3'.2.1+k1*e1.2.1+k2*e2.2.1,f3'.2.2+k1*e1.2.2+k2*e2.2.2)
 have hdet_e3:det3 e1 e2 e3=sgn*D:=by dsimp [det3,e3,f3',D];ring
 have hN_nn:∀ u:E × E × E,0<=N u:=by
  intro u;have h0:=hsmul 0 u;have hneg:=hadd u (-u.1,-u.2.1,-u.2.2);have hneg2:=hsmul (-1) u;simp only [zero_mul,abs_zero,neg_one_mul,abs_neg,abs_one,one_mul] at h0 hneg2;have hzero:(u.1+-u.1,u.2.1+-u.2.1,u.2.2+-u.2.2)=(0,0,0):=by simp
  rw [hzero,hneg2] at hneg;linarith
 have hNe3:N (e3.1,e3.2.1,e3.2.2)<=9/4:=by
  have hcR:(0:E) < (c:E):=by exact_mod_cast hc_pos
  have hc1:(1:E)<=(c:E):=by exact_mod_cast hc_pos
  let t1:E:=((k1:E)*(c:E)-(d1:E))/(c:E);let t2:E:=((k2:E)*(c:E)-(d2:E))/(c:E);let t3:E:=1/(c:E)
  have he3_eq:((e3.1:E),(e3.2.1:E),(e3.2.2:E)) = ((t1*(e1.1:E)+t2*(e2.1:E))+t3*(w3.1:E),(t1*(e1.2.1:E)+t2*(e2.2.1:E))+t3*(w3.2.1:E),(t1*(e1.2.2:E)+t2*(e2.2.2:E))+t3*(w3.2.2:E)):=by
    have h1:(w3.1:E)=(d1:E)*(e1.1:E)+(d2:E)*(e2.1:E)+(c:E)*(f3'.1:E):=by exact_mod_cast hw3_1'
    have h2:(w3.2.1:E)=(d1:E)*(e1.2.1:E)+(d2:E)*(e2.2.1:E)+(c:E)*(f3'.2.1:E):=by exact_mod_cast hw3_2'
    have h3:(w3.2.2:E)=(d1:E)*(e1.2.2:E)+(d2:E)*(e2.2.2:E)+(c:E)*(f3'.2.2:E):=by exact_mod_cast hw3_3'
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
     dsimp [e3,t1,t2,t3] <;> push_cast <;> field_simp [hcR.ne'] <;> linarith
  rw [he3_eq]
  have htri1:=hadd (t1*(e1.1:E)+t2*(e2.1:E),t1*(e1.2.1:E)+t2*(e2.2.1:E),t1*(e1.2.2:E)+t2*(e2.2.2:E))
         (t3*(w3.1:E),t3*(w3.2.1:E),t3*(w3.2.2:E))
  have htri2:=hadd (t1*(e1.1:E),t1*(e1.2.1:E),t1*(e1.2.2:E))
         (t2*(e2.1:E),t2*(e2.2.1:E),t2*(e2.2.2:E))
  have hs1:=hsmul t1 (e1.1,e1.2.1,e1.2.2);have hs2:=hsmul t2 (e2.1,e2.2.1,e2.2.2);have hs3:=hsmul t3 (w3.1,w3.2.1,w3.2.2);have ht1:|t1| ≤ 1/2:=by dsimp [t1];rw [abs_div,abs_of_pos hcR,div_le_iff₀ hcR];linarith
  have ht2:|t2| ≤ 1/2:=by dsimp [t2];rw [abs_div,abs_of_pos hcR,div_le_iff₀ hcR];linarith
  have ht3:|t3| ≤ 1:=by dsimp [t3];rw [abs_of_pos (by positivity),div_le_one hcR];exact hc1
  nlinarith [hN_nn (e1.1,e1.2.1,e1.2.2),hN_nn (e2.1,e2.2.1,e2.2.2),hN_nn (w3.1,w3.2.1,w3.2.2)]
 refine ⟨e1,e2,e3,?_,hNe1,hNe2,hNe3⟩;rw [hdet_e3];rcases hdet_f with hD | hD <;> dsimp [sgn,D] at hD ⊢ <;> rw [hD] <;> split_ifs <;> simp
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
theorem card_rank3_box_le {p1 p2 p3 A B:E}
  (hp1:0 < p1) (hp2:0 < p2) (hp3:0 < p3) (hA:0 < A) (hB:0 < B)
  (S:Finset (ℤ × ℤ × ℤ))
  (hS:∀ v∈S,|p3*(v.2.2:E)| ≤ A ∧
         |p2*(v.2.1:E)-p3*(v.2.2:E)| ≤ B ∧
         |p1*(v.1:E)-p3*(v.2.2:E)| ≤ B)
  (hrank:∃ w1∈S,∃ w2∈S,∃ w3∈S,det3 w1 w2 w3≠0) :
  (S.card:E)<=3000*A*B^2/(p1*p2*p3):=by
 let N:E × E × E->E:=fun u =>
  max (|p3*u.2.2| / A) (max (|p2*u.2.1-p3*u.2.2| / B) (|p1*u.1-p3*u.2.2| / B))
 obtain ⟨hadd,hsmul⟩:=sheared_norm3_props (p1:=p1) (p2:=p2) (p3:=p3) hA hB
 have hNS:∀ v∈S,N (v.1,v.2.1,v.2.2)<=1:=by
  intro v hv;dsimp [N]
  exact max_le ((div_le_one hA).mpr (hS v hv).1)
    (max_le ((div_le_one hB).mpr (hS v hv).2.1) ((div_le_one hB).mpr (hS v hv).2.2))
 obtain ⟨w1,hw1,w2,hw2,w3,hw3,hdet⟩:=hrank;obtain ⟨e1,e2,e3,hedet,hNe1,hNe2,hNe3⟩ :=exists_unimodular_basis_3d N hadd hsmul w1 w2 w3 hdet (hNS w1 hw1) (hNS w2 hw2) (hNS w3 hw3);let M:ℕ:=⌈max (2*p3/A) (max (2*p2/B) (2*p1/B))⌉₊+10
 have hM_pos:0 < M:=by dsimp [M];omega
 have hMR:(0:E) < (M:E):=by exact_mod_cast hM_pos
 have hM3:2*p3/A<=(M:E):=by
  have h1:=le_max_left (2*p3/A) (max (2*p2/B) (2*p1/B));have h2:=Nat.le_ceil (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 have hM2:2*p2/B<=(M:E):=by
  have h1:=le_trans (le_max_left (2*p2/B) (2*p1/B)) (le_max_right (2*p3/A) _);have h2:=Nat.le_ceil (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 have hM1:2*p1/B<=(M:E):=by
  have h1:=le_trans (le_max_right (2*p2/B) (2*p1/B)) (le_max_right (2*p3/A) _);have h2:=Nat.le_ceil (max (2*p3/A) (max (2*p2/B) (2*p1/B)));dsimp [M];push_cast;linarith
 let dom:=S×ˢ(Finset.range M×ˢ(Finset.range M×ˢFinset.range M))
 let φ:(ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t =>
  ((M:ℤ)*t.1.1+(t.2.1:ℤ)*e1.1+(t.2.2.1:ℤ)*e2.1+(t.2.2.2:ℤ)*e3.1,(M:ℤ)*t.1.2.1+(t.2.1:ℤ)*e1.2.1+(t.2.2.1:ℤ)*e2.2.1+(t.2.2.2:ℤ)*e3.2.1,(M:ℤ)*t.1.2.2+(t.2.1:ℤ)*e1.2.2+(t.2.2.1:ℤ)*e2.2.2+(t.2.2.2:ℤ)*e3.2.2)
 have hφ_inj:Set.InjOn φ (dom:Set _):=by
  rintro ⟨v,i,j,k⟩ h1 ⟨v',i',j',k'⟩ h2 heq;simp only [dom,Finset.mem_coe,mem_product,Finset.mem_range] at h1 h2;have he1:=congrArg Prod.fst heq;have he2:=congrArg (fun x=>x.2.1) heq;have he3:=congrArg (fun x=>x.2.2) heq;dsimp [φ] at he1 he2 he3
  let dv:ℤ × ℤ × ℤ:=(v'.1-v.1,v'.2.1-v.2.1,v'.2.2-v.2.2)
  have hdi:(M:ℤ)∣((i:ℤ)-(i':ℤ)):=by
    have hlin:det3 e1 e2 e3*((i:ℤ)-(i':ℤ))=(M:ℤ)*det3 dv e2 e3:=by
     dsimp [det3,dv]
     linear_combination (e2.2.1*e3.2.2-e2.2.2*e3.2.1)*he1 -
      (e2.1*e3.2.2-e2.2.2*e3.1)*he2+(e2.1*e3.2.1-e2.2.1*e3.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 dv e2 e3,by linarith⟩
  have hdj:(M:ℤ)∣((j:ℤ)-(j':ℤ)):=by
    have hlin:det3 e1 e2 e3*((j:ℤ)-(j':ℤ))=(M:ℤ)*det3 e1 dv e3:=by
     dsimp [det3,dv]
     linear_combination -(e1.2.1*e3.2.2-e1.2.2*e3.2.1)*he1 + (e1.1*e3.2.2-e1.2.2*e3.1)*he2-(e1.1*e3.2.1-e1.2.1*e3.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 e1 dv e3,by linarith⟩
  have hdk:(M:ℤ)∣((k:ℤ)-(k':ℤ)):=by
    have hlin:det3 e1 e2 e3*((k:ℤ)-(k':ℤ))=(M:ℤ)*det3 e1 e2 dv:=by
     dsimp [det3,dv]
     linear_combination (e1.2.1*e2.2.2-e1.2.2*e2.2.1)*he1 -
      (e1.1*e2.2.2-e1.2.2*e2.1)*he2+(e1.1*e2.2.1-e1.2.1*e2.1)*he3
    rcases hedet with hd | hd
    · rw [hd,one_mul] at hlin;exact ⟨_,hlin⟩
    · rw [hd,neg_one_mul] at hlin;exact ⟨-det3 e1 e2 dv,by linarith⟩
  have hi_eq:i=i':=eq_of_nat_lt_of_dvd_sub h1.2.1 h2.2.1 hdi;have hj_eq:j=j':=eq_of_nat_lt_of_dvd_sub h1.2.2.1 h2.2.2.1 hdj;have hk_eq:k=k':=eq_of_nat_lt_of_dvd_sub h1.2.2.2 h2.2.2.2 hdk;subst hi_eq;subst hj_eq;subst hk_eq
  have hv1:v.1=v'.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.1=(M:ℤ)*v'.1);have hv2:v.2.1=v'.2.1:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2.1=(M:ℤ)*v'.2.1)
  have hv3:v.2.2=v'.2.2:=mul_left_cancel₀ (by exact_mod_cast hM_pos.ne') (by linarith:(M:ℤ)*v.2.2=(M:ℤ)*v'.2.2);exact Prod.ext (Prod.ext hv1 (Prod.ext hv2 hv3)) rfl
 have hφ_bd:∀ t∈dom,
    |p3*((φ t).2.2:E)| ≤ 6*(M:E)*A ∧
    |p2*((φ t).2.1:E)-p3*((φ t).2.2:E)| ≤ 6*(M:E)*B ∧
    |p1*((φ t).1:E)-p3*((φ t).2.2:E)| ≤ 6*(M:E)*B:=by
  rintro ⟨v,i,j,k⟩ ht;simp only [dom,mem_product,Finset.mem_range] at ht;have hiM:(i:E)<=(M:E):=by exact_mod_cast ht.2.1.le
  have hjM:(j:E)<=(M:E):=by exact_mod_cast ht.2.2.1.le
  have hkM:(k:E)<=(M:E):=by exact_mod_cast ht.2.2.2.le
  have hNφ:N ((φ (v,i,j,k)).1,(φ (v,i,j,k)).2.1,(φ (v,i,j,k)).2.2)<=6*(M:E):=by
    have heq:(((φ (v,i,j,k)).1:E),((φ (v,i,j,k)).2.1:E),((φ (v,i,j,k)).2.2:E)) = ((((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E))+(k:E)*(e3.1:E),(((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E))+(k:E)*(e3.2.1:E),(((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E))+(k:E)*(e3.2.2:E)):=by
     refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [φ] <;> push_cast <;> ring
    rw [heq]
    have h1:=hadd (((M:E)*(v.1:E)+(i:E)*(e1.1:E))+(j:E)*(e2.1:E),((M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E))+(j:E)*(e2.2.1:E),((M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))+(j:E)*(e2.2.2:E))
          ((k:E)*(e3.1:E),(k:E)*(e3.2.1:E),(k:E)*(e3.2.2:E))
    have h2:=hadd ((M:E)*(v.1:E)+(i:E)*(e1.1:E),(M:E)*(v.2.1:E)+(i:E)*(e1.2.1:E),(M:E)*(v.2.2:E)+(i:E)*(e1.2.2:E))
          ((j:E)*(e2.1:E),(j:E)*(e2.2.1:E),(j:E)*(e2.2.2:E))
    have h3:=hadd ((M:E)*(v.1:E),(M:E)*(v.2.1:E),(M:E)*(v.2.2:E))
          ((i:E)*(e1.1:E),(i:E)*(e1.2.1:E),(i:E)*(e1.2.2:E))
    have hsM:=hsmul (M:E) (v.1,v.2.1,v.2.2);have hsi:=hsmul (i:E) (e1.1,e1.2.1,e1.2.2);have hsj:=hsmul (j:E) (e2.1,e2.2.1,e2.2.2);have hsk:=hsmul (k:E) (e3.1,e3.2.1,e3.2.2);rw [abs_of_nonneg hMR.le] at hsM;rw [abs_of_nonneg (Nat.cast_nonneg i)] at hsi
    rw [abs_of_nonneg (Nat.cast_nonneg j)] at hsj;rw [abs_of_nonneg (Nat.cast_nonneg k)] at hsk;have hnn:∀ u,0<=N u:=fun u=>le_trans (div_nonneg (abs_nonneg _) hA.le) (le_max_left _ _);have hvN:=hNS v ht.1
    nlinarith [hnn (e1.1,e1.2.1,e1.2.2),hnn (e2.1,e2.2.1,e2.2.2),hnn (e3.1,e3.2.1,e3.2.2)]
  exact ⟨(div_le_iff₀ hA).mp ((le_max_left _ _).trans hNφ),(div_le_iff₀ hB).mp ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hNφ),(div_le_iff₀ hB).mp ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hNφ)⟩
 let I3:=Finset.Icc ⌊-(6*(M:E)*A/p3)⌋ ⌈6*(M:E)*A/p3⌉
 let F2:ℤ->Finset ℤ:=fun z3 =>
  Finset.Icc ⌊(p3*(z3:E)-6*(M:E)*B)/p2⌋ ⌈(p3*(z3:E)+6*(M:E)*B)/p2⌉
 let F1:ℤ->Finset ℤ:=fun z3 =>
  Finset.Icc ⌊(p3*(z3:E)-6*(M:E)*B)/p1⌋ ⌈(p3*(z3:E)+6*(M:E)*B)/p1⌉
 let box:=I3.sigma (fun z3=>F1 z3×ˢF2 z3)
 have himg_sub:(dom.image φ)⊆box.image (fun p=>(p.2.1,p.2.2,p.1)):=by
  intro z hz;rcases Finset.mem_image.mp hz with ⟨t,ht,rfl⟩;have hbd:=hφ_bd t ht;refine Finset.mem_image.mpr ⟨⟨(φ t).2.2,((φ t).1,(φ t).2.1)⟩,?_,rfl⟩;rw [Finset.mem_sigma,mem_product]
  refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,Finset.mem_Icc.mpr ⟨?_,?_⟩,Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
  ·
    have hle:-(6*(M:E)*A/p3)<=((φ t).2.2:E):=by
     have:=(abs_le.mp hbd.1).1;rw [← neg_div,div_le_iff₀ hp3];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).2.2:E)<=6*(M:E)*A/p3:=by
     have:=(abs_le.mp hbd.1).2;rw [le_div_iff₀ hp3];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  ·
    have hle:(p3*((φ t).2.2:E)-6*(M:E)*B)/p1<=((φ t).1:E):=by
     have:=(abs_le.mp hbd.2.2).1;rw [div_le_iff₀ hp1];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).1:E)<=(p3*((φ t).2.2:E)+6*(M:E)*B)/p1:=by
     have:=(abs_le.mp hbd.2.2).2;rw [le_div_iff₀ hp1];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
  ·
    have hle:(p3*((φ t).2.2:E)-6*(M:E)*B)/p2<=((φ t).2.1:E):=by
     have:=(abs_le.mp hbd.2.1).1;rw [div_le_iff₀ hp2];linarith
    exact_mod_cast (Int.floor_le _).trans hle
  ·
    have hle:((φ t).2.1:E)<=(p3*((φ t).2.2:E)+6*(M:E)*B)/p2:=by
     have:=(abs_le.mp hbd.2.1).2;rw [le_div_iff₀ hp2];linarith
    exact_mod_cast hle.trans (Int.le_ceil _)
 have hcard_I3:(I3.card:E)<=14*(M:E)*A/p3:=by
  have hlo:-(6*(M:E)*A/p3)<=6*(M:E)*A/p3:=by
    have:0<=6*(M:E)*A/p3:=by positivity
    linarith
  have h:=card_int_interval (-(6*(M:E)*A/p3)) (6*(M:E)*A/p3) hlo;have h2:(3:E)<=2*(M:E)*A/p3:=by rw [le_div_iff₀ hp3];have:=(div_le_iff₀ hA).mp hM3;linarith
  have hsum:6*(M:E)*A/p3 - -(6*(M:E)*A/p3)+2*(M:E)*A/p3 = 14*(M:E)*A/p3:=by ring
  change ((Finset.Icc ⌊-(6*(M:E)*A/p3)⌋ ⌈6*(M:E)*A/p3⌉).card:E)<=_;linarith
 have hcard_F2:∀ z3:ℤ,((F2 z3).card:E)<=14*(M:E)*B/p2:=by
  intro z3;have hlo:(p3*(z3:E)-6*(M:E)*B)/p2<=(p3*(z3:E)+6*(M:E)*B)/p2 :=div_le_div_of_nonneg_right (by linarith [mul_nonneg hMR.le hB.le]) hp2.le;have h:=card_int_interval _ _ hlo
  have hd:(p3*(z3:E)+6*(M:E)*B)/p2-(p3*(z3:E)-6*(M:E)*B)/p2 = 12*(M:E)*B/p2:=by ring
  rw [hd] at h;have h2:(3:E)<=2*(M:E)*B/p2:=by rw [le_div_iff₀ hp2];have:=(div_le_iff₀ hB).mp hM2;linarith
  have hsum:12*(M:E)*B/p2+2*(M:E)*B/p2=14*(M:E)*B/p2:=by ring
  change ((Finset.Icc ⌊(p3*(z3:E)-6*(M:E)*B)/p2⌋
        ⌈(p3*(z3:E)+6*(M:E)*B)/p2⌉).card:E)<=_
  linarith
 have hcard_F1:∀ z3:ℤ,((F1 z3).card:E)<=14*(M:E)*B/p1:=by
  intro z3;have hlo:(p3*(z3:E)-6*(M:E)*B)/p1<=(p3*(z3:E)+6*(M:E)*B)/p1 :=div_le_div_of_nonneg_right (by linarith [mul_nonneg hMR.le hB.le]) hp1.le;have h:=card_int_interval _ _ hlo
  have hd:(p3*(z3:E)+6*(M:E)*B)/p1-(p3*(z3:E)-6*(M:E)*B)/p1 = 12*(M:E)*B/p1:=by ring
  rw [hd] at h;have h2:(3:E)<=2*(M:E)*B/p1:=by rw [le_div_iff₀ hp1];have:=(div_le_iff₀ hB).mp hM1;linarith
  have hsum:12*(M:E)*B/p1+2*(M:E)*B/p1=14*(M:E)*B/p1:=by ring
  change ((Finset.Icc ⌊(p3*(z3:E)-6*(M:E)*B)/p1⌋
        ⌈(p3*(z3:E)+6*(M:E)*B)/p1⌉).card:E)<=_
  linarith
 have hcard_box:(box.card:E)<=3000*(M:E)^3*A*B^2/(p1*p2*p3):=by
  rw [Finset.card_sigma,Nat.cast_sum]
  calc
    (∑ z3∈I3,(((F1 z3×ˢF2 z3).card:ℕ):E))
      ≤ ∑ _z3∈I3,((14*(M:E)*B/p1)*(14*(M:E)*B/p2)):=by
     apply sum_le_sum;intro z3 _;rw [Finset.card_product,Nat.cast_mul];exact mul_le_mul (hcard_F1 z3) (hcard_F2 z3) (Nat.cast_nonneg _) (by positivity)
    _ = (I3.card:E)*((14*(M:E)*B/p1)*(14*(M:E)*B/p2)):=by simp
    _ <= (14*(M:E)*A/p3)*((14*(M:E)*B/p1)*(14*(M:E)*B/p2)) :=mul_le_mul_of_nonneg_right hcard_I3 (by positivity)
    _ = 2744*((M:E)^3*A*B^2/(p1*p2*p3)):=by ring
    _ <= 3000*((M:E)^3*A*B^2/(p1*p2*p3)):=by
     have:0<=(M:E)^3*A*B^2/(p1*p2*p3):=by positivity
     linarith
    _ = 3000*(M:E)^3*A*B^2/(p1*p2*p3):=by ring
 have hcard_dom:(dom.card:E)=(S.card:E)*(M:E)^3:=by
  simp only [dom,Finset.card_product,card_range];push_cast;ring
 have hle:(S.card:E)*(M:E)^3<=(3000*A*B^2/(p1*p2*p3))*(M:E)^3:=by
  calc
    (S.card:E)*(M:E)^3=(dom.card:E):=hcard_dom.symm
    _ = ((dom.image φ).card:E):=by exact_mod_cast (Finset.card_image_iff.mpr hφ_inj).symm
    _ <= ((box.image (fun p=>(p.2.1,p.2.2,p.1))).card:E) := by exact_mod_cast Finset.card_le_card himg_sub
    _ <= (box.card:E):=by exact_mod_cast card_image_le
    _ <= 3000*(M:E)^3*A*B^2/(p1*p2*p3):=hcard_box
    _ = (3000*A*B^2/(p1*p2*p3))*(M:E)^3:=by ring
 exact le_of_mul_le_mul_right hle (pow_pos hMR 3)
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
noncomputable def sextupleFiber (N H P D D':ℕ) (t:ℕ × ℕ × ℕ):Finset (ℕ × ℕ × ℕ):=by
 classical
 let Qmax:=2*N/P^2
 exact ((Finset.Icc 1 Qmax)×ˢ(Finset.Icc 1 Qmax)×ˢ(Finset.Icc 1 Qmax)).filter (fun q =>
  t.1^2*q.1<=2*N/\t.2.1^2*q.2.1<=2*N/\t.2.2^2*q.2.2<=2*N ∧
  |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| < (H:ℤ) ∧
  |((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| < (H:ℤ) ∧
  |((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| < (H:ℤ) ∧
  IsMinPrimeSqDiv P t.1 (t.1^2*q.1) ∧
  IsMinPrimeSqDiv P t.2.1 (t.2.1^2*q.2.1) ∧
  IsMinPrimeSqDiv P t.2.2 (t.2.2^2*q.2.2) ∧
  Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2<=D ∧
  Nat.gcd q.1 q.2.1<=D')
noncomputable def sextupleCount (N H P D D':ℕ):ℕ :=∑ t∈PrimeTriples P,(sextupleFiber N H P D D' t).card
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
lemma sum_rank3_fibers_le {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:1<=P) :
  (∑ t∈(PrimeTriples P).filter (fun t=>FiberRank3 (sextupleFiber N H P D D' t)),((sextupleFiber N H P D D' t).card:E)) ≤ 6000*(N:E)*(H:E)^2/(P:E)^3:=by
 have hP_pos:(0:E) < (P:E):=by exact_mod_cast hP
 have hfib:∀ t∈(PrimeTriples P).filter (fun t=>FiberRank3 (sextupleFiber N H P D D' t)),((sextupleFiber N H P D D' t).card:E)<=6000*(N:E)*(H:E)^2/(P:E)^6:=by
  intro t ht;rcases mem_filter.mp ht with ⟨ht_pr,w1,hw1,w2,hw2,w3,hw3,hdet⟩;have ht_fl:=mem_filter.mp ht_pr;have ht_prod:=mem_product.mp ht_fl.1;have ht_prod2:=mem_product.mp ht_prod.2;have hp1_ge:P<=t.1:=(Finset.mem_Ico.mp ht_prod.1).1
  have hp2_ge:P<=t.2.1:=(Finset.mem_Ico.mp ht_prod2.1).1;have hp3_ge:P<=t.2.2:=(Finset.mem_Ico.mp ht_prod2.2).1;let Q:=sextupleFiber N H P D D' t;let S:Finset (ℤ × ℤ × ℤ):=Q.image toIntTriple
  have hcard_eq:(Q.card:E)=(S.card:E):=by exact_mod_cast (Finset.card_image_of_injective Q toIntTriple_injective).symm
  have hS_bd:∀ v∈S,
     |((t.2.2:E)^2)*(v.2.2:E)| ≤ 2*(N:E) ∧
     |((t.2.1:E)^2)*(v.2.1:E)-((t.2.2:E)^2)*(v.2.2:E)| ≤ (H:E) ∧
     |((t.1:E)^2)*(v.1:E)-((t.2.2:E)^2)*(v.2.2:E)| ≤ (H:E):=by
   intro v hv;rcases Finset.mem_image.mp hv with ⟨q,hq,rfl⟩;have hfl:=(mem_filter.mp hq).2;refine ⟨?_,?_,?_⟩
   ·
     dsimp [toIntTriple];rw [abs_of_nonneg (by positivity)];exact_mod_cast hfl.2.2.1
   ·
     dsimp [toIntTriple];have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
   ·
     dsimp [toIntTriple];have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
  have h3:=card_rank3_box_le (p1:=(t.1:E)^2) (p2:=(t.2.1:E)^2) (p3:=(t.2.2:E)^2)
   (A:=2*(N:E)) (B:=(H:E))
   (pow_pos (by exact_mod_cast (show 0 < t.1 by omega)) 2)
   (pow_pos (by exact_mod_cast (show 0 < t.2.1 by omega)) 2)
   (pow_pos (by exact_mod_cast (show 0 < t.2.2 by omega)) 2)
   (by positivity) (by positivity) S hS_bd
   ⟨toIntTriple w1,Finset.mem_image_of_mem _ hw1,toIntTriple w2,Finset.mem_image_of_mem _ hw2,toIntTriple w3,Finset.mem_image_of_mem _ hw3,hdet⟩
  rw [hcard_eq]
  have hden:(P:E)^6<=(t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=by
   have h1:(P:E)^2<=(t.1:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp1_ge) 2;have h2:(P:E)^2<=(t.2.1:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2_ge) 2;have h3':(P:E)^2<=(t.2.2:E)^2:=pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp3_ge) 2
   have h12:(P:E)^4<=(t.1:E)^2*(t.2.1:E)^2:=by
     calc
      (P:E)^4=(P:E)^2*(P:E)^2:=by ring
      _ <= (t.1:E)^2*(t.2.1:E)^2:=mul_le_mul h1 h2 (by positivity) (by positivity)
   calc
     (P:E)^6=(P:E)^4*(P:E)^2:=by ring
     _ <= (t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2:=mul_le_mul h12 h3' (by positivity) (by positivity)
  calc
   (S.card:E)<=3000*(2*(N:E))*(H:E)^2/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=h3
   _ = 6000*(N:E)*(H:E)^2/((t.1:E)^2*(t.2.1:E)^2*(t.2.2:E)^2):=by ring
   _ <= 6000*(N:E)*(H:E)^2/(P:E)^6 :=div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos 6) hden
 calc
  _ <= ∑ _t∈(PrimeTriples P).filter (fun t=>FiberRank3 (sextupleFiber N H P D D' t)),(6000*(N:E)*(H:E)^2/(P:E)^6):=sum_le_sum hfib
  _ = (((PrimeTriples P).filter (fun t=>FiberRank3 (sextupleFiber N H P D D' t))).card:E) * (6000*(N:E)*(H:E)^2/(P:E)^6):=by simp
  _ <= (P:E)^3*(6000*(N:E)*(H:E)^2/(P:E)^6):=by
   have h1:(((PrimeTriples P).filter (fun t=>FiberRank3 (sextupleFiber N H P D D' t))).card:E) ≤ ((PrimeTriples P).card:E):=by exact_mod_cast Finset.card_filter_le _ _
   exact mul_le_mul_of_nonneg_right (h1.trans (card_primeTriples_le P)) (by positivity)
  _ = 6000*(N:E)*(H:E)^2/(P:E)^3:=by field_simp [hP_pos.ne']
set_option maxHeartbeats 800000 in
lemma rank2_fiber_normal_and_bounds {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:1<=P)
  {t:ℕ × ℕ × ℕ} (ht:t∈PrimeTriples P)
  (hrk2:FiberRank2 (sextupleFiber N H P D D' t)) :
  ∃ a1 a2 a3:ℤ,Int.gcd (Int.gcd a1 a2:ℤ) a3=1 ∧ (∀ q∈sextupleFiber N H P D D' t,a1*(q.1:ℤ)+a2*(q.2.1:ℤ)+a3*(q.2.2:ℤ)=0) ∧ ((sextupleFiber N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a1:E)| (max |(a2:E)| |(a3:E)|)) ∧ (let A:ℤ:=a1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a2*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a3*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((sextupleFiber N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
 let Q:=sextupleFiber N H P D D' t;rcases hrk2 with ⟨hno3,w1,hw1,w2,hw2,hcross⟩;let u:=toIntTriple w1;let v:=toIntTriple w2;let c1:ℤ:=u.2.1*v.2.2-u.2.2*v.2.1;let c2:ℤ:=u.2.2*v.1-u.1*v.2.2;let c3:ℤ:=u.1*v.2.1-u.2.1*v.1;have hc_ne:c1≠0\/c2≠0\/c3≠0:=hcross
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
       intro q hq;have hfl:=(mem_filter.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
       · dsimp only;rw [abs_of_nonneg (by positivity)];exact hqb.2.1
       ·
        dsimp only;have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.1:ℤ)^2*(q.2.1:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.2.1.le;exact_mod_cast h
       ·
        dsimp only;have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1.le;rw [abs_sub_comm];exact_mod_cast h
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
       intro q hq;have hfl:=(mem_filter.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
       · dsimp only;rw [abs_of_nonneg (by positivity)];exact hqb.2.2
       ·
        dsimp only;have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
       ·
        dsimp only;have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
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
   intro q hq;have hfl:=(mem_filter.mp hq).2;have hqb:=hQbd q hq;refine ⟨?_,?_,?_⟩
   · dsimp [toIntTriple];rw [abs_of_nonneg (by positivity)];exact hqb.2.2
   ·
     dsimp [toIntTriple];have h:|((t.2.1:ℤ)^2*(q.2.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.2.1.le;exact_mod_cast h
   ·
     dsimp [toIntTriple];have h:|((t.1:ℤ)^2*(q.1:ℤ)-(t.2.2:ℤ)^2*(q.2.2:ℤ))| ≤ (H:ℤ):=hfl.2.2.2.1.le;exact_mod_cast h
 have hbd1:(Q.card:E)<=200*(N:E)*(H:E)/((P:E)^4*Ma):=by
  have h:=hsym_bound (2*(N:E)) (by positivity) (by
   intro q hq;have hfl:=(mem_filter.mp hq).2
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
  intro q hq;have hfl:=(mem_filter.mp hq).2;have hplR:(a1:E)*(q.1:E)+(a2:E)*(q.2.1:E)+(a3:E)*(q.2.2:E)=0:=by exact_mod_cast hplane q hq
  have hd13:|(t.1:E)^2*(q.1:E)-(t.2.2:E)^2*(q.2.2:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.1.le
  have hd23:|(t.2.1:E)^2*(q.2.1:E)-(t.2.2:E)^2*(q.2.2:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.2.1.le
  have hd12:|(t.1:E)^2*(q.1:E)-(t.2.1:E)^2*(q.2.1:E)| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.2.2.1.le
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
lemma sum_rank2_fibers_le {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P) (hHP:H<=4*P) :
  (∑ t∈(PrimeTriples P).filter (fun t=>FiberRank2 (sextupleFiber N H P D D' t)),((sextupleFiber N H P D D' t).card:E)) ≤ 200*(N:E)*(H:E)/(P:E)^3 + 200000*(H:E)^3 + min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
      (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)):=by
 classical
 let R2:=(PrimeTriples P).filter (fun t=>FiberRank2 (sextupleFiber N H P D D' t));have hP_pos:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
 have hN_pos:(0:E) < (N:E):=by exact_mod_cast hN
 have hH_pos:(0:E) < (H:E):=by exact_mod_cast hH
 have hex:∀ t∈R2,∃ a:ℤ × ℤ × ℤ,Int.gcd (Int.gcd a.1 a.2.1:ℤ) a.2.2=1 ∧ (∀ q∈sextupleFiber N H P D D' t,a.1*(q.1:ℤ)+a.2.1*(q.2.1:ℤ)+a.2.2*(q.2.2:ℤ)=0) ∧ ((sextupleFiber N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a.1:E)| (max |(a.2.1:E)| |(a.2.2:E)|)) ∧ (let A:ℤ:=a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((sextupleFiber N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
  intro t ht;rcases mem_filter.mp ht with ⟨ht_pr,hrk2⟩;obtain ⟨a1,a2,a3,h1,h2,h3,h4⟩:=rank2_fiber_normal_and_bounds hN hH (by omega) ht_pr hrk2;exact ⟨(a1,a2,a3),h1,h2,h3,h4⟩
 let normOf:(ℕ × ℕ × ℕ)->ℤ × ℤ × ℤ:=fun t=>if h:t∈R2 then Classical.choose (hex t h) else (0,0,0)
 have hnorm_spec:∀ t∈R2,
   let a:=normOf t
   Int.gcd (Int.gcd a.1 a.2.1:ℤ) a.2.2=1 ∧
   (∀ q∈sextupleFiber N H P D D' t,a.1*(q.1:ℤ)+a.2.1*(q.2.1:ℤ)+a.2.2*(q.2.2:ℤ)=0) ∧
   ((sextupleFiber N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/((P:E)^4*max |(a.1:E)| (max |(a.2.1:E)| |(a.2.2:E)|)) ∧
   (let A:ℤ:=a.1*(t.2.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.1*(t.1:ℤ)^2*(t.2.2:ℤ)^2 + a.2.2*(t.1:ℤ)^2*(t.2.1:ℤ)^2
    A≠0->((sextupleFiber N H P D D' t).card:E)<=3200*(H:E)^2 / |(A:E)|):=by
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
 have hsplit:∑ t∈R2,((sextupleFiber N H P D D' t).card:E) = (∑ t∈R2_big,((sextupleFiber N H P D D' t).card:E)) + (∑ t∈R2_zero,((sextupleFiber N H P D D' t).card:E)) + (∑ t∈R2_main,((sextupleFiber N H P D D' t).card:E)):=by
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
 have hbig:∑ t∈R2_big,((sextupleFiber N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/(P:E)^3:=by
  have hterm:∀ t∈R2_big,((sextupleFiber N H P D D' t).card:E) ≤ 200*(N:E)*(H:E)/(P:E)^6:=by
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
 have hzero:∑ t∈R2_zero,((sextupleFiber N H P D D' t).card:E)<=200000*(H:E)^3:=by
  by_cases hne:R2_zero.Nonempty
  ·
   have hterm:∀ t∈R2_zero,((sextupleFiber N H P D D' t).card:E)<=3200*(H:E)^2/(P:E)^2:=by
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
     rcases hne with ⟨t0,ht0⟩;have h1:=hterm t0 ht0;have hrk2:=(mem_filter.mp (mem_filter.mp (mem_filter.mp ht0).1).1).2;rcases hrk2 with ⟨_,w1,hw1,_⟩;have hge1:(1:E)<=((sextupleFiber N H P D D' t0).card:E):=by exact_mod_cast Finset.card_pos.mpr ⟨w1,hw1⟩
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
  R2_main.filter (fun t=>2^k<=(sextupleFiber N H P D D' t).card ∧ (sextupleFiber N H P D D' t).card < 2^(k+1))
 have hmain_layers:∑ t∈R2_main,((sextupleFiber N H P D D' t).card:E) ≤ ∑ k∈Finset.range B_log,(2*(2:E)^k*((layer k).card:E)):=by
  have hcov:R2_main=(Finset.range B_log).biUnion layer:=by
   ext t;simp only [Finset.mem_biUnion,Finset.mem_range,layer,mem_filter];constructor
   ·
     intro ht;have hrk2:=(mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2;rcases hrk2 with ⟨_,w1,hw1,_⟩;have hpos:1<=(sextupleFiber N H P D D' t).card:=Finset.card_pos.mpr ⟨w1,hw1⟩;have hA_ne:A_of t≠0:=hA_ne_of_small t (mem_filter.mp ht).1
     have hA_ge1:(1:E) ≤ |(A_of t:E)|:=by exact_mod_cast Int.one_le_abs hA_ne
     have hsp:=hnorm_spec t (mem_filter.mp (mem_filter.mp ht).1).1;have hcard_le:((sextupleFiber N H P D D' t).card:E)<=3200*(H:E)^2 :=(hsp.2.2.2 hA_ne).trans (div_le_self (by positivity) hA_ge1)
     have hcard_nat:(sextupleFiber N H P D D' t).card<=Kmax:=by
      have:(sextupleFiber N H P D D' t).card<=3200*H^2:=by exact_mod_cast hcard_le
      dsimp [Kmax];omega
     let k:=Nat.log 2 (sextupleFiber N H P D D' t).card;refine ⟨k,?_,ht,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) _⟩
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
   ∑ t∈layer k,((sextupleFiber N H P D D' t).card:E)
      ≤ ∑ _t∈layer k,(2*(2:E)^k):=by
     apply sum_le_sum;intro t ht;have hlt:(sextupleFiber N H P D D' t).card<=2^(k+1):=(mem_filter.mp ht).2.2.le
     have:((sextupleFiber N H P D D' t).card:E)<=(2:E)^(k+1):=by exact_mod_cast hlt
     rw [pow_succ'] at this;linarith
   _ = 2*(2:E)^k*((layer k).card:E):=by simp;ring
 have hlayer_triv:∀ k,((layer k).card:E)<=(P:E)^3:=fun k =>
  (by exact_mod_cast (((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans
   (Finset.card_filter_le _ _)).trans (Finset.card_filter_le _ _):((layer k).card:E)<=((PrimeTriples P).card:E)).trans
   (card_primeTriples_le P)
 have hlayer_MA:∀ k,∀ t∈layer k,(M_of t:E)<=200*(N:E)*(H:E)/((P:E)^4*(2:E)^k) ∧
   |(A_of t:E)| ≤ 3200*(H:E)^2/(2:E)^k:=by
  intro k t ht;rcases mem_filter.mp ht with ⟨ht_m,hge,_⟩;have ht_sm:t∈R2_small:=(mem_filter.mp ht_m).1;have htR2:t∈R2:=(mem_filter.mp ht_sm).1;have hsp:=hnorm_spec t htR2;have hK_le:(2:E)^k<=((sextupleFiber N H P D D' t).card:E):=by exact_mod_cast hge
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
 have hmain_2A:∑ t∈R2_main,((sextupleFiber N H P D D' t).card:E) ≤ 10^7*(N:E)*(H:E)/(P:E)^(3/2:E):=by
  have hsum:=sum_dyadic_min_le B_log (U:=(P:E)^3)
   (V:=4*10^11*(N:E)^2*(H:E)^2/(P:E)^6) (by positivity) (by positivity)
  have hterm:∀ k∈Finset.range B_log,2*(2:E)^k*((layer k).card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
           (4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k):=by
   intro k _;have h1:(2:E)^k*((layer k).card:E)<=(2:E)^k*(P:E)^3 :=mul_le_mul_of_nonneg_left (hlayer_triv k) (by positivity)
   have h2:(2:E)^k*((layer k).card:E) ≤ 4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k:=by
     have h:=mul_le_mul_of_nonneg_left (hlayer_2A k) (by positivity:(0:E)<=(2:E)^k);have hrew:(2:E)^k*(4*10^11*(N:E)^2*(H:E)^2/((P:E)^6*((2:E)^k)^2)) = 4*10^11*(N:E)^2*(H:E)^2/(P:E)^6/(2:E)^k:=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
     linarith
   linarith [le_min h1 h2]
  have hle1:∑ t∈R2_main,((sextupleFiber N H P D D' t).card:E) ≤ 8*((P:E)^3*(4*10^11*(N:E)^2*(H:E)^2/(P:E)^6))^(1/2:E):=by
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
   ∑ t∈R2_main,((sextupleFiber N H P D D' t).card:E)
      ≤ 8*(10^6*((N:E)*(H:E)/(P:E)^(3/2:E))) :=
     hle1.trans (mul_le_mul_of_nonneg_left hsimp (by norm_num))
   _ = (8*10^6:E)*((N:E)*(H:E)/(P:E)^(3/2:E)):=by ring
   _ <= (10^7:E)*((N:E)*(H:E)/(P:E)^(3/2:E)) :=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
   _ = 10^7*(N:E)*(H:E)/(P:E)^(3/2:E):=by ring
 have hmain_2B:∑ t∈R2_main,((sextupleFiber N H P D D' t).card:E) ≤ 4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E):=by
  have hsum:=sum_dyadic_min_le B_log (U:=(P:E)^3)
   (V:=2*10^7*(N:E)*(H:E)^3/(P:E)^2) (by positivity) (by positivity)
  have hterm:∀ k∈Finset.range B_log,2*(2:E)^k*((layer k).card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
           (2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k):=by
   intro k _;have h1:(2:E)^k*((layer k).card:E)<=(2:E)^k*(P:E)^3 :=mul_le_mul_of_nonneg_left (hlayer_triv k) (by positivity)
   have h2:(2:E)^k*((layer k).card:E) ≤ 2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k:=by
     have h:=mul_le_mul_of_nonneg_left (hlayer_2B k) (by positivity:(0:E)<=(2:E)^k);have hrew:(2:E)^k*(2*10^7*(N:E)*(H:E)^3/((P:E)^2*((2:E)^k)^2)) = 2*10^7*(N:E)*(H:E)^3/(P:E)^2/(2:E)^k:=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
     linarith
   linarith [le_min h1 h2]
  have hle1:∑ t∈R2_main,((sextupleFiber N H P D D' t).card:E) ≤ 8*((P:E)^3*(2*10^7*(N:E)*(H:E)^3/(P:E)^2))^(1/2:E):=by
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
   ∑ t∈R2_main,((sextupleFiber N H P D D' t).card:E)
      ≤ 8*(5000*((N:E)^(1/2:E)*((H:E)^(3/2:E)*(P:E)^(1/2:E)))) :=
     hle1.trans (mul_le_mul_of_nonneg_left hsimp (by norm_num))
   _ = 4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E):=by ring
 have hmain_min:=le_min hmain_2A hmain_2B;linarith
set_option maxHeartbeats 400000 in
lemma rank1_fiber_primitive {N H P D D':ℕ} {t:ℕ × ℕ × ℕ}
  (hrk1:FiberRank1 (sextupleFiber N H P D D' t)) :
  ∃ r1 r2 r3 d0:ℕ,1<=r1/\1<=r2/\1<=r3 ∧ (sextupleFiber N H P D D' t).card<=d0/\d0<=D ∧ (d0*r1,d0*r2,d0*r3)∈sextupleFiber N H P D D' t:=by
 let Q:=sextupleFiber N H P D D' t;rcases hrk1 with ⟨⟨q0,hq0⟩,hno3,hno2⟩
 have hprop:∀ a∈Q,∀ b∈Q,a.2.1*b.2.2=a.2.2*b.2.1/\a.2.2*b.1=a.1*b.2.2/\a.1*b.2.1=a.2.1*b.1:=by
  intro a ha b hb
  have hnot:¬ ((toIntTriple a).2.1*(toIntTriple b).2.2-(toIntTriple a).2.2*(toIntTriple b).2.1≠0 ∨ (toIntTriple a).2.2*(toIntTriple b).1-(toIntTriple a).1*(toIntTriple b).2.2≠0 ∨ (toIntTriple a).1*(toIntTriple b).2.1-(toIntTriple a).2.1*(toIntTriple b).1≠0) := fun h=>hno2 ⟨hno3,a,ha,b,hb,h⟩
  push Not at hnot
  dsimp [toIntTriple] at hnot;exact ⟨by exact_mod_cast (sub_eq_zero.mp hnot.1),by exact_mod_cast (sub_eq_zero.mp hnot.2.1),by exact_mod_cast (sub_eq_zero.mp hnot.2.2)⟩
 let g0:=Nat.gcd (Nat.gcd q0.1 q0.2.1) q0.2.2
 have hq0_pos:1<=q0.1/\1<=q0.2.1/\1<=q0.2.2:=by
  have hprod:=mem_product.mp (mem_filter.mp hq0).1;have hprod2:=mem_product.mp hprod.2;exact ⟨(Finset.mem_Icc.mp hprod.1).1,(Finset.mem_Icc.mp hprod2.1).1,(Finset.mem_Icc.mp hprod2.2).1⟩
 have hg0_pos:0 < g0:=Nat.gcd_pos_of_pos_right _ (by omega);let r1:=q0.1/g0;let r2:=q0.2.1/g0;let r3:=q0.2.2/g0;have hr1_mul:g0*r1=q0.1:=Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
 have hr2_mul:g0*r2=q0.2.1:=Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _));have hr3_mul:g0*r3=q0.2.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
 have hr_pos:1<=r1/\1<=r2/\1<=r3:=by
  refine ⟨?_,?_,?_⟩
  · by_contra h;push Not at h;have h0:r1=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at hr1_mul;omega
  · by_contra h;push Not at h;have h0:r2=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at hr2_mul;omega
  · by_contra h;push Not at h;have h0:r3=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at hr3_mul;omega
 have hmul_all:∀ q∈Q,
   let d:=Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2
   q=(d*r1,d*r2,d*r3)/\1<=d/\d<=D:=by
  intro q hq
  have hq_pos:1<=q.1/\1<=q.2.1/\1<=q.2.2:=by
   have hprod:=mem_product.mp (mem_filter.mp hq).1;have hprod2:=mem_product.mp hprod.2;exact ⟨(Finset.mem_Icc.mp hprod.1).1,(Finset.mem_Icc.mp hprod2.1).1,(Finset.mem_Icc.mp hprod2.2).1⟩
  set d:=Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2;have hd_pos:1<=d:=Nat.gcd_pos_of_pos_right _ (by omega);have hd_le:d<=D:=(mem_filter.mp hq).2.2.2.2.2.2.2.2.2.2.1;have hp:=hprop q0 hq0 q hq;let s1:=q.1/d;let s2:=q.2.1/d;let s3:=q.2.2/d
  have hs1_mul:d*s1=q.1:=Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _));have hs2_mul:d*s2=q.2.1:=Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hs3_mul:d*s3=q.2.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hprim_r:Nat.gcd (Nat.gcd r1 r2) r3=1:=by
   set k:=Nat.gcd (Nat.gcd r1 r2) r3;have hk1:g0*k∣q0.1:=hr1_mul ▸ mul_dvd_mul_left g0 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _));have hk2:g0*k∣q0.2.1:=hr2_mul ▸ mul_dvd_mul_left g0 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
   have hk3:g0*k∣q0.2.2:=hr3_mul ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_right _ _);have hkg:g0*k∣g0:=Nat.dvd_gcd (Nat.dvd_gcd hk1 hk2) hk3;have hle:g0*k<=g0:=Nat.le_of_dvd hg0_pos hkg;have hk_pos:0 < k:=Nat.gcd_pos_of_pos_right _ (by omega);nlinarith
  have hprim_s:Nat.gcd (Nat.gcd s1 s2) s3=1:=by
   set k:=Nat.gcd (Nat.gcd s1 s2) s3;have hk1:d*k∣q.1:=hs1_mul ▸ mul_dvd_mul_left d ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _));have hk2:d*k∣q.2.1:=hs2_mul ▸ mul_dvd_mul_left d ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
   have hk3:d*k∣q.2.2:=hs3_mul ▸ mul_dvd_mul_left d (Nat.gcd_dvd_right _ _);have hkd:d*k∣d:=Nat.dvd_gcd (Nat.dvd_gcd hk1 hk2) hk3;have hle:d*k<=d:=Nat.le_of_dvd (by omega) hkd
   have hs3_pos:1<=s3:=by
    by_contra h;push Not at h
    have hs0:s3=0:=Nat.lt_one_iff.mp h;rw [hs0,mul_zero] at hs3_mul;omega
   have hk_pos:0 < k:=Nat.gcd_pos_of_pos_right _ (by omega);nlinarith
  have hsr12:r1*s2=r2*s1:=by
   have:(g0*d)*(r1*s2)=(g0*d)*(r2*s1):=by
    calc
     (g0*d)*(r1*s2)=(g0*r1)*(d*s2):=by ring
     _ = q0.1*q.2.1:=by rw [hr1_mul,hs2_mul]
     _ = q0.2.1*q.1:=hp.2.2
     _ = (g0*r2)*(d*s1):=by rw [hr2_mul,hs1_mul]
     _ = (g0*d)*(r2*s1):=by ring
   exact mul_left_cancel₀ (by positivity) this
  have hsr13:r1*s3=r3*s1:=by
   have:(g0*d)*(r1*s3)=(g0*d)*(r3*s1):=by
    calc
     (g0*d)*(r1*s3)=(g0*r1)*(d*s3):=by ring
     _ = q0.1*q.2.2:=by rw [hr1_mul,hs3_mul]
     _ = q0.2.2*q.1:=hp.2.1.symm
     _ = (g0*r3)*(d*s1):=by rw [hr3_mul,hs1_mul]
     _ = (g0*d)*(r3*s1):=by ring
   exact mul_left_cancel₀ (by positivity) this
  have hr1_eq_s1:r1=s1:=by
   have h1:Nat.gcd (Nat.gcd (r1*s1) (r1*s2)) (r1*s3)=r1:=by rw [Nat.gcd_mul_left,Nat.gcd_mul_left,hprim_s,mul_one]
   have h2:Nat.gcd (Nat.gcd (s1*r1) (s1*r2)) (s1*r3)=s1:=by rw [Nat.gcd_mul_left,Nat.gcd_mul_left,hprim_r,mul_one]
   calc
    r1=Nat.gcd (Nat.gcd (r1*s1) (r1*s2)) (r1*s3):=h1.symm
    _ = Nat.gcd (Nat.gcd (s1*r1) (s1*r2)) (s1*r3):=by rw [mul_comm r1 s1,hsr12,hsr13,mul_comm r2 s1,mul_comm r3 s1]
    _ = s1:=h2
  have hr2_eq_s2:r2=s2:=by
   have:r1*s2=r1*r2:=by rw [hsr12,← hr1_eq_s1,mul_comm]
   exact (mul_left_cancel₀ (by omega) this).symm
  have hr3_eq_s3:r3=s3:=by
   have:r1*s3=r1*r3:=by rw [hsr13,← hr1_eq_s1,mul_comm]
   exact (mul_left_cancel₀ (by omega) this).symm
  refine ⟨?_,hd_pos,hd_le⟩;rcases q with ⟨q1,q2,q3⟩;simp only [Prod.mk.injEq];exact ⟨by rw [hr1_eq_s1,hs1_mul],by rw [hr2_eq_s2,hs2_mul],by rw [hr3_eq_s3,hs3_mul]⟩
 let dSet:=Q.image (fun q=>Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2);have hdSet_ne:dSet.Nonempty:=⟨_,Finset.mem_image_of_mem _ hq0⟩;let d0:=dSet.max' hdSet_ne;rcases Finset.mem_image.mp (Finset.max'_mem dSet hdSet_ne) with ⟨qm,hqm,hd0_eq⟩
 have hd0_eq':Nat.gcd (Nat.gcd qm.1 qm.2.1) qm.2.2=d0:=hd0_eq;have hqm_spec:=hmul_all qm hqm
 have hcard_le_d0:Q.card<=d0:=by
  have hinj:Set.InjOn (fun q:ℕ × ℕ × ℕ=>Nat.gcd (Nat.gcd q.1 q.2.1) q.2.2) Q:=by
   intro a ha b hb heq;dsimp only at heq;rw [(hmul_all a ha).1,(hmul_all b hb).1,heq]
  have hsub:dSet⊆Finset.Icc 1 d0:=by
   intro d hd;rcases Finset.mem_image.mp hd with ⟨q,hq,rfl⟩;exact Finset.mem_Icc.mpr ⟨(hmul_all q hq).2.1,Finset.le_max' dSet _ hd⟩
  calc
   Q.card=dSet.card:=(Finset.card_image_iff.mpr hinj).symm
   _ <= (Finset.Icc 1 d0).card:=Finset.card_le_card hsub
   _ = d0:=by rw [Nat.card_Icc];omega
 refine ⟨r1,r2,r3,d0,hr_pos.1,hr_pos.2.1,hr_pos.2.2,hcard_le_d0,hd0_eq' ▸ hqm_spec.2.2,?_⟩;rw [← hd0_eq',← hqm_spec.1];exact hqm
set_option maxHeartbeats 2000000 in
lemma sum_rank1_fibers_le {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P)
  (hHP:H<=4*P) (hD:1<=D) (hDH:D<=H) (hD':1<=D') :
  (∑ t∈(PrimeTriples P).filter (fun t=>FiberRank1 (sextupleFiber N H P D D' t)),((sextupleFiber N H P D D' t).card:E)) ≤ 300*(N:E)^(3/5:E)*(H:E)^(6/5:E) + 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
 classical
 let R1:=(PrimeTriples P).filter (fun t=>FiberRank1 (sextupleFiber N H P D D' t));have hP_pos:(0:E) < (P:E):=by exact_mod_cast (show 0 < P by omega)
 have hN_pos:(0:E) < (N:E):=by exact_mod_cast hN
 have hH_pos:(0:E) < (H:E):=by exact_mod_cast hH
 have hD'_pos:(0:E) < (D':E):=by exact_mod_cast hD'
 let B1:ℕ:=Nat.log 2 D+2
 let T1:ℕ->Finset (ℕ × ℕ × ℕ):=fun k =>
  R1.filter (fun t=>2^k<=(sextupleFiber N H P D D' t).card ∧ (sextupleFiber N H P D D' t).card < 2^(k+1))
 have hR1_layers:∑ t∈R1,((sextupleFiber N H P D D' t).card:E) ≤ ∑ k∈Finset.range B1,(2*(2:E)^k*((T1 k).card:E)):=by
  have hcov:R1=(Finset.range B1).biUnion T1:=by
   ext t;simp only [Finset.mem_biUnion,Finset.mem_range,T1,mem_filter];constructor
   ·
    intro ht;have hrk1:=(mem_filter.mp ht).2;obtain ⟨_,_,_,d0,_,_,_,hcd0,hd0D,_⟩:=rank1_fiber_primitive hrk1;have hpos:1<=(sextupleFiber N H P D D' t).card:=Finset.card_pos.mpr hrk1.1;have hleD:(sextupleFiber N H P D D' t).card<=D:=hcd0.trans hd0D
    let k:=Nat.log 2 (sextupleFiber N H P D D' t).card;refine ⟨k,?_,ht,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) _⟩
    have:=Nat.log_mono_right (b:=2) hleD;dsimp [B1];omega
   · rintro ⟨_,_,ht,_,_⟩;exact ht
  have hdisj:Set.PairwiseDisjoint (↑(Finset.range B1):Set ℕ) T1:=by
   intro k1 _ k2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro t ht1 ht2;have h1:=(mem_filter.mp ht1).2;have h2:=(mem_filter.mp ht2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
   · have:2^(k1+1)<=2^k2:=Nat.pow_le_pow_right (by norm_num) (by omega);omega
   · have:2^(k2+1)<=2^k1:=Nat.pow_le_pow_right (by norm_num) (by omega);omega
  rw [hcov,Finset.sum_biUnion hdisj];apply sum_le_sum;intro k _
  calc
   ∑ t∈T1 k,((sextupleFiber N H P D D' t).card:E)
      ≤ ∑ _t∈T1 k,(2*(2:E)^k):=by
    apply sum_le_sum;intro t ht
    have:((sextupleFiber N H P D D' t).card:E)<=(2:E)^(k+1):=by exact_mod_cast (mem_filter.mp ht).2.2.le
    rw [pow_succ'] at this;linarith
   _ = 2*(2:E)^k*((T1 k).card:E):=by simp;ring
 let PrimePairs:Finset (ℕ × ℕ) := ((Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))).filter (fun p =>
   Nat.Prime p.1/\Nat.Prime p.2/\p.1≠p.2)
 have hPP_card:(PrimePairs.card:E)<=(P:E)^2:=by
  have h1:PrimePairs.card<=((Finset.Ico P (2*P))×ˢ(Finset.Ico P (2*P))).card :=Finset.card_filter_le _ _;simp only [Finset.card_product,Nat.card_Ico] at h1;have h2P:2*P-P=P:=by omega
  rw [h2P] at h1
  have:(PrimePairs.card:E)<=(P:E)*(P:E):=by exact_mod_cast h1
  linarith
 let pairFiber:ℕ->(ℕ × ℕ)->Finset (ℕ × ℕ):=fun k p =>
  let K:=2^k;let Rmax:=2*N/(K*P^2)
  ((Finset.Icc 1 Rmax)×ˢ(Finset.Icc 1 Rmax)).filter (fun r =>
   K*(p.1^2*r.1)<=2*N/\K*(p.2^2*r.2)<=2*N ∧
   1 ≤ |((p.1:ℤ)^2*(r.1:ℤ)-(p.2:ℤ)^2*(r.2:ℤ))| ∧
   (K:ℤ) * |((p.1:ℤ)^2*(r.1:ℤ)-(p.2:ℤ)^2*(r.2:ℤ))| < (H:ℤ) ∧
   Nat.gcd r.1 r.2<=D')
 let pairRank2:ℕ->(ℕ × ℕ)->Prop:=fun k p =>
  ∃ u∈pairFiber k p,∃ v∈pairFiber k p,(u.1:ℤ)*(v.2:ℤ)-(u.2:ℤ)*(v.1:ℤ)≠0
 have hT1_bound:∀ k∈Finset.range B1,2*(2:E)^k*((T1 k).card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) +
    6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)):=by
  intro k _
  by_cases hne:(T1 k).Nonempty
  ·
   have hK_le_H:2^k<=H:=by
    rcases hne with ⟨t0,ht0⟩;rcases mem_filter.mp ht0 with ⟨ht0_R1,hge,_⟩;obtain ⟨_,_,_,d0,_,_,_,hcd0,hd0D,_⟩:=rank1_fiber_primitive (mem_filter.mp ht0_R1).2;omega
   let K:=2^k;have hKR_pos:(0:E) < (K:E):=by positivity
   have hex_prim:∀ t∈T1 k,∃ r:ℕ × ℕ × ℕ,(r.1,r.2.1)∈pairFiber k (t.1,t.2.1) ∧ (K:ℤ) * |((t.1:ℤ)^2*(r.1:ℤ)-(t.2.2:ℤ)^2*(r.2.2:ℤ))| < (H:ℤ) ∧ IsMinPrimeSqDiv P t.2.2 (t.2.2^2*r.2.2):=by
    intro t ht;rcases mem_filter.mp ht with ⟨ht_R1,hge,_⟩;have ht_pr:=(mem_filter.mp ht_R1).1;have hfl_pr:=mem_filter.mp ht_pr;obtain ⟨r1,r2,r3,d0,hr1,hr2,hr3,hcd0,_,hmem⟩ :=rank1_fiber_primitive (mem_filter.mp ht_R1).2;have hK_le_d0:K<=d0:=hge.trans hcd0
    have hfl:=(mem_filter.mp hmem).2;have hp1_ge:P<=t.1:=(Finset.mem_Ico.mp (mem_product.mp hfl_pr.1).1).1;have hp2_ge:P<=t.2.1:=(Finset.mem_Ico.mp (mem_product.mp (mem_product.mp hfl_pr.1).2).1).1
    have h1_le:K*(t.1^2*r1)<=2*N:=by
      calc
        K*(t.1^2*r1)<=d0*(t.1^2*r1):=Nat.mul_le_mul_right _ hK_le_d0
        _ = t.1^2*(d0*r1):=by ring
        _ <= 2*N:=hfl.1
    have h2_le:K*(t.2.1^2*r2)<=2*N:=by
      calc
        K*(t.2.1^2*r2)<=d0*(t.2.1^2*r2):=Nat.mul_le_mul_right _ hK_le_d0
        _ = t.2.1^2*(d0*r2):=by ring
        _ <= 2*N:=hfl.2.1
    have hr1_le:r1<=2*N/(K*P^2):=by
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      calc
        r1*(K*P^2)=K*(P^2*r1):=by ring
        _ <= K*(t.1^2*r1):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp1_ge 2))
        _ <= 2*N:=h1_le
    have hr2_le:r2<=2*N/(K*P^2):=by
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      calc
        r2*(K*P^2)=K*(P^2*r2):=by ring
        _ <= K*(t.2.1^2*r2):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp2_ge 2))
        _ <= 2*N:=h2_le
    have h12_ne:(t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ)≠0:=by
      intro h0
      have heqN:t.1^2*(d0*r1)=t.2.1^2*(d0*r2):=by
        have:(t.1:ℤ)^2*((d0:ℤ)*(r1:ℤ))=(t.2.1:ℤ)^2*((d0:ℤ)*(r2:ℤ)):=by linear_combination (d0:ℤ)*h0
        exact_mod_cast this
      have hmin1:=hfl.2.2.2.2.2.2.1;have hmin2:=hfl.2.2.2.2.2.2.2.1;rw [heqN] at hmin1;exact hfl_pr.2.2.2.2.1 (isMinPrimeSqDiv_unique hmin1 hmin2)
    have h12_lt:(K:ℤ) * |((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ))| < (H:ℤ):=by
      have h:=hfl.2.2.2.2.2.1;have hrew:(t.1:ℤ)^2*((d0*r1:ℕ):ℤ)-(t.2.1:ℤ)^2*((d0*r2:ℕ):ℤ) = (d0:ℤ)*((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ)):=by push_cast;ring
      rw [hrew,abs_mul,abs_of_nonneg (Nat.cast_nonneg d0)] at h;have hKd:(K:ℤ)<=(d0:ℤ):=by exact_mod_cast hK_le_d0
      nlinarith [abs_nonneg ((t.1:ℤ)^2*(r1:ℤ)-(t.2.1:ℤ)^2*(r2:ℤ))]
    have h13_lt:(K:ℤ) * |((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ))| < (H:ℤ):=by
      have h:=hfl.2.2.2.1;have hrew:(t.1:ℤ)^2*((d0*r1:ℕ):ℤ)-(t.2.2:ℤ)^2*((d0*r3:ℕ):ℤ) = (d0:ℤ)*((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ)):=by push_cast;ring
      rw [hrew,abs_mul,abs_of_nonneg (Nat.cast_nonneg d0)] at h;have hKd:(K:ℤ)<=(d0:ℤ):=by exact_mod_cast hK_le_d0
      nlinarith [abs_nonneg ((t.1:ℤ)^2*(r1:ℤ)-(t.2.2:ℤ)^2*(r3:ℤ))]
    have hgcd12:Nat.gcd r1 r2<=D':=by
      have h:=hfl.2.2.2.2.2.2.2.2.2.2;rw [Nat.gcd_mul_left] at h;have hd0_pos:1<=d0:=by omega
      nlinarith
    refine ⟨(r1,r2,r3),?_,h13_lt,isMinPrimeSqDiv_of_mul_dvd hfl.2.2.2.2.2.2.2.2.1⟩;simp only [pairFiber,mem_filter,mem_product,Finset.mem_Icc];exact ⟨⟨⟨hr1,hr1_le⟩,⟨hr2,hr2_le⟩⟩,h1_le,h2_le,Int.one_le_abs h12_ne,h12_lt,hgcd12⟩
   let rOf:(ℕ × ℕ × ℕ)->ℕ × ℕ × ℕ:=fun t=>if h:t∈T1 k then Classical.choose (hex_prim t h) else (0,0,0)
   have hrOf_spec:∀ t∈T1 k,((rOf t).1,(rOf t).2.1)∈pairFiber k (t.1,t.2.1) ∧ (K:ℤ) * |((t.1:ℤ)^2*((rOf t).1:ℤ)-(t.2.2:ℤ)^2*((rOf t).2.2:ℤ))| < (H:ℤ) ∧ IsMinPrimeSqDiv P t.2.2 (t.2.2^2*(rOf t).2.2):=by
    intro t ht;simp only [rOf,ht,↓reduceDIte];exact Classical.choose_spec (hex_prim t ht)
   let T1_rk2:=(T1 k).filter (fun t=>pairRank2 k (t.1,t.2.1));let T1_rk1:=(T1 k).filter (fun t=>¬ pairRank2 k (t.1,t.2.1));have hT1_split:(T1 k).card=T1_rk2.card+T1_rk1.card :=(Finset.card_filter_add_card_filter_not _).symm
   have hproj:∀ (U:Finset (ℕ × ℕ × ℕ)) (PP_sub:Finset (ℕ × ℕ)),U⊆T1 k->(∀ t∈U,(t.1,t.2.1)∈PP_sub) → (U.card:E)<=(3*(H:E)/(K:E))*∑ p∈PP_sub,((pairFiber k p).card:E):=by
    intro U PP_sub hU_sub hU_pp;let proj:(ℕ × ℕ × ℕ)->(ℕ × ℕ) × (ℕ × ℕ):=fun t=>((t.1,t.2.1),((rOf t).1,(rOf t).2.1));let target:Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=PP_sub.biUnion (fun p=>(pairFiber k p).image (fun r=>(p,r)))
    have hproj_mem:∀ t∈U,proj t∈target:=by
      intro t ht;refine Finset.mem_biUnion.mpr ⟨(t.1,t.2.1),hU_pp t ht,?_⟩;exact Finset.mem_image_of_mem _ (hrOf_spec t (hU_sub ht)).1
    have hfib_proj:∀ w∈target,((U.filter (fun t=>proj t=w)).card:E)<=3*(H:E)/(K:E):=by
      intro w _;let F:=U.filter (fun t=>proj t=w);let mOf:(ℕ × ℕ × ℕ)->ℤ:=fun t=>((t.2.2^2*(rOf t).2.2:ℕ):ℤ)
      have hm_inj:Set.InjOn mOf F:=by
        intro t1 ht1 t2 ht2 heq;have h1:=mem_filter.mp ht1;have h2:=mem_filter.mp ht2;have hmeq:t1.2.2^2*(rOf t1).2.2=t2.2.2^2*(rOf t2).2.2:=by dsimp [mOf] at heq;exact_mod_cast heq
        have hm1:=(hrOf_spec t1 (hU_sub h1.1)).2.2;have hm2:=(hrOf_spec t2 (hU_sub h2.1)).2.2;rw [hmeq] at hm1;have hp3_eq:t1.2.2=t2.2.2:=isMinPrimeSqDiv_unique hm1 hm2;have hpeq:proj t1=proj t2:=h1.2.trans h2.2.symm
        rcases t1 with ⟨a1,b1,c1⟩;rcases t2 with ⟨a2,b2,c2⟩;simp only [proj,Prod.mk.injEq] at hpeq hp3_eq ⊢;exact ⟨hpeq.1.1,hpeq.1.2,hp3_eq⟩
      let center:ℤ:=(w.1.1:ℤ)^2*(w.2.1:ℤ);let rad:ℤ:=(H/K:ℕ)
      have hm_sub:F.image mOf⊆Finset.Icc (center-rad) (center+rad):=by
        intro m hm;rcases Finset.mem_image.mp hm with ⟨t,htF,rfl⟩;have hfl:=mem_filter.mp htF;have hlt:=(hrOf_spec t (hU_sub hfl.1)).2.1;have hp1:t.1=w.1.1:=congrArg (fun x=>x.1.1) hfl.2;have hr1:(rOf t).1=w.2.1:=congrArg (fun x=>x.2.1) hfl.2
        rw [hp1,hr1] at hlt
        have habs_le:|(center-mOf t)| ≤ rad:=by
          have h1:(K:ℤ) * |center-mOf t| < (H:ℤ):=by dsimp [center,mOf];exact hlt
          have hdiv:|center-mOf t| ≤ (H:ℤ)/(K:ℤ) :=Int.le_ediv_of_mul_le (by exact_mod_cast (show 0 < K by positivity)) (by linarith);dsimp [rad];exact_mod_cast hdiv
        have hbd:=abs_le.mp habs_le;exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have hcard:F.card<=2*(H/K)+1:=by
        calc
          F.card=(F.image mOf).card:=(Finset.card_image_iff.mpr hm_inj).symm
          _ <= (Finset.Icc (center-rad) (center+rad)).card:=Finset.card_le_card hm_sub
          _ = 2*(H/K)+1:=by rw [Int.card_Icc];dsimp [rad];omega
      have hdiv_le:((H/K:ℕ):E)<=(H:E)/(K:E):=by rw [le_div_iff₀ hKR_pos];exact_mod_cast Nat.div_mul_le_self H K
      have h1_le:(1:E)<=(H:E)/(K:E):=(one_le_div hKR_pos).mpr (by exact_mod_cast hK_le_H);have hcast:(F.card:E)<=2*((H/K:ℕ):E)+1:=by exact_mod_cast hcard
      change (F.card:E)<=3*(H:E)/(K:E);have h3:3*(H:E)/(K:E)=3*((H:E)/(K:E)):=by ring
      linarith
    have hpart:U.card=∑ w∈target,(U.filter (fun t=>proj t=w)).card:=by
      rw [← card_biUnion]
      ·
        congr 1;ext t;simp only [Finset.mem_biUnion,mem_filter];constructor
        · intro ht;exact ⟨proj t,hproj_mem t ht,ht,rfl⟩
        · rintro ⟨_,_,ht,_⟩;exact ht
      ·
        intro w1 _ w2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro t h1 h2;exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have htarget_card:(target.card:E)<=∑ p∈PP_sub,((pairFiber k p).card:E):=by
      have h1:target.card<=∑ p∈PP_sub,((pairFiber k p).image (fun r=>(p,r))).card :=Finset.card_biUnion_le
      have h2:∑ p∈PP_sub,((pairFiber k p).image (fun r=>(p,r))).card = ∑ p∈PP_sub,(pairFiber k p).card:=by
        apply sum_congr rfl;intro p _;exact Finset.card_image_of_injective _ (fun a b h=>(Prod.mk.inj h).2)
      exact_mod_cast (h2 ▸ h1)
    rw [hpart,Nat.cast_sum]
    calc
      _ <= ∑ _w∈target,(3*(H:E)/(K:E)):=sum_le_sum hfib_proj
      _ = (3*(H:E)/(K:E))*(target.card:E):=by simp;ring
      _ <= (3*(H:E)/(K:E))*∑ p∈PP_sub,((pairFiber k p).card:E) :=mul_le_mul_of_nonneg_left htarget_card (by positivity)
   have hT1_rk2_triv:(T1_rk2.card:E)<=(P:E)^3:=by
    have hnat:T1_rk2.card<=(PrimeTriples P).card :=((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (Finset.card_filter_le _ _);exact (by exact_mod_cast hnat:(T1_rk2.card:E)<=((PrimeTriples P).card:E)).trans (card_primeTriples_le P)
   have hT1_rk2_lat:(T1_rk2.card:E)<=600*(N:E)*(H:E)^2/((K:E)^3*(P:E)^2):=by
    let PP2:=PrimePairs.filter (fun p=>pairRank2 k p)
    have h1:=hproj T1_rk2 PP2 (Finset.filter_subset _ _) (by
      intro t ht;rcases mem_filter.mp ht with ⟨ht_T1,hrk2⟩;have ht_pr:=(mem_filter.mp (mem_filter.mp ht_T1).1).1;have hfl:=mem_filter.mp ht_pr;have hp:=mem_product.mp hfl.1;have hp2:=mem_product.mp hp.2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp.1,hp2.1⟩,hfl.2.1,hfl.2.2.1,hfl.2.2.2.2.1⟩,hrk2⟩)
    have hfib2:∀ p∈PP2,((pairFiber k p).card:E)<=200*(N:E)*(H:E)/((K:E)^2*(P:E)^4):=by
      intro p hp;rcases mem_filter.mp hp with ⟨hp_PP,u,hu,v,hv,hdet2⟩;have hfl_p:=mem_filter.mp hp_PP;have hp1_ge:P<=p.1:=(Finset.mem_Ico.mp (mem_product.mp hfl_p.1).1).1;have hp2_ge:P<=p.2:=(Finset.mem_Ico.mp (mem_product.mp hfl_p.1).2).1
      let S2:Finset (ℤ × ℤ):=(pairFiber k p).image (fun r=>((r.1:ℤ),(r.2:ℤ)))
      have hinj2:Function.Injective (fun r:ℕ × ℕ=>((r.1:ℤ),(r.2:ℤ))):=by
        intro a b h;simp only [Prod.mk.injEq,Nat.cast_inj] at h;ext <;> [exact h.1;exact h.2]
      have hcard2:((pairFiber k p).card:E)=(S2.card:E):=by exact_mod_cast (Finset.card_image_of_injective _ hinj2).symm
      have hS2_bd:∀ z∈S2,
          |((p.1:E)^2)*(z.1:E)| ≤ 2*(N:E)/(K:E) ∧
          |((p.1:E)^2)*(z.1:E)-((p.2:E)^2)*(z.2:E)| ≤ (H:E)/(K:E):=by
        intro z hz;rcases Finset.mem_image.mp hz with ⟨r,hr,rfl⟩;have hfl:=(mem_filter.mp hr).2;refine ⟨?_,?_⟩
        ·
          dsimp only;rw [abs_of_nonneg (by positivity),le_div_iff₀ hKR_pos]
          have:(K:E)*((p.1:E)^2*(r.1:E))<=2*(N:E):=by exact_mod_cast hfl.1
          push_cast;linarith
        ·
          dsimp only;rw [le_div_iff₀ hKR_pos]
          have:(K:E) * |((p.1:E)^2*(r.1:E)-(p.2:E)^2*(r.2:E))| ≤ (H:E):=by exact_mod_cast hfl.2.2.2.1.le
          push_cast;linarith
      have hbox2:=card_rank2_box_le (p1:=(p.1:E)^2) (p2:=(p.2:E)^2)
        (A:=2*(N:E)/(K:E)) (B:=(H:E)/(K:E))
        (pow_pos (by exact_mod_cast (show 0 < p.1 by omega)) 2)
        (pow_pos (by exact_mod_cast (show 0 < p.2 by omega)) 2)
        (by positivity) (by positivity) S2 hS2_bd
        ⟨((u.1:ℤ),(u.2:ℤ)),Finset.mem_image_of_mem _ hu,((v.1:ℤ),(v.2:ℤ)),Finset.mem_image_of_mem _ hv,hdet2⟩
      rw [hcard2]
      have hden:(P:E)^4<=(p.1:E)^2*(p.2:E)^2:=by
        calc
          (P:E)^4=(P:E)^2*(P:E)^2:=by ring
          _ <= (p.1:E)^2*(p.2:E)^2 := mul_le_mul (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp1_ge) 2)
            (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2_ge) 2) (by positivity) (by positivity)
      calc
        (S2.card:E)<=100*(2*(N:E)/(K:E))*((H:E)/(K:E))/((p.1:E)^2*(p.2:E)^2):=hbox2
        _ = (200*(N:E)*(H:E)/(K:E)^2)/((p.1:E)^2*(p.2:E)^2):=by ring
        _ <= (200*(N:E)*(H:E)/(K:E)^2)/(P:E)^4 :=div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos 4) hden
        _ = 200*(N:E)*(H:E)/((K:E)^2*(P:E)^4):=by ring
    have hsum2:∑ p∈PP2,((pairFiber k p).card:E)<=200*(N:E)*(H:E)/((K:E)^2*(P:E)^2):=by
      calc
        _ <= ∑ _p∈PP2,(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=sum_le_sum hfib2
        _ = (PP2.card:E)*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=by simp
        _ <= (P:E)^2*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^4)):=by
          have hle:(PP2.card:E)<=(PrimePairs.card:E):=by exact_mod_cast Finset.card_filter_le _ _
          exact mul_le_mul_of_nonneg_right (hle.trans hPP_card) (by positivity)
        _ = 200*(N:E)*(H:E)/((K:E)^2*(P:E)^2):=by field_simp [hP_pos.ne']
    calc
      (T1_rk2.card:E)<=(3*(H:E)/(K:E))*(200*(N:E)*(H:E)/((K:E)^2*(P:E)^2)) :=h1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ = 600*(N:E)*(H:E)^2/((K:E)^3*(P:E)^2):=by ring
   let PP1:=PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p)
   have hT1_rk1:(T1_rk1.card:E)<=(3*(H:E)/(K:E))*∑ p∈PP1,((pairFiber k p).card:E) := hproj T1_rk1 PP1 (Finset.filter_subset _ _) (by
      intro t ht;rcases mem_filter.mp ht with ⟨ht_T1,hnot2⟩;have ht_pr:=(mem_filter.mp (mem_filter.mp ht_T1).1).1;have hfl:=mem_filter.mp ht_pr;have hp:=mem_product.mp hfl.1;have hp2:=mem_product.mp hp.2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp.1,hp2.1⟩,hfl.2.1,hfl.2.2.1,hfl.2.2.2.2.1⟩,⟨_,(hrOf_spec t ht_T1).1⟩,hnot2⟩)
   have hK_cast:(K:E)=(2:E)^k:=by dsimp [K];push_cast;rfl
   have h2K_rk2:2*(2:E)^k*(T1_rk2.card:E) ≤ 2*min ((2:E)^k*(P:E)^3)
            (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)):=by
    have h1:(2:E)^k*(T1_rk2.card:E)<=(2:E)^k*(P:E)^3 :=mul_le_mul_of_nonneg_left hT1_rk2_triv (by positivity)
    have h2:(2:E)^k*(T1_rk2.card:E) ≤ 600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2):=by
      rw [hK_cast] at hT1_rk2_lat;have h:=mul_le_mul_of_nonneg_left hT1_rk2_lat (by positivity:(0:E)<=(2:E)^k)
      have hrew:(2:E)^k*(600*(N:E)*(H:E)^2/(((2:E)^k)^3*(P:E)^2)) = 600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2):=by field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)]
      linarith
    linarith [le_min h1 h2]
   have h2K_rk1:2*(2:E)^k*(T1_rk1.card:E) ≤ 6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E):=by
    rw [hK_cast] at hT1_rk1;have h:=mul_le_mul_of_nonneg_left hT1_rk1 (by positivity:(0:E)<=2*(2:E)^k)
    have hrew:2*(2:E)^k*(3*(H:E)/(2:E)^k*∑ p∈PP1,((pairFiber k p).card:E)) = 6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E):=by
      generalize ∑ p∈PP1,((pairFiber k p).card:E)=S
      field_simp [pow_ne_zero k (by norm_num:(2:E)≠0)];ring
    linarith
   have hsplitR:((T1 k).card:E)=(T1_rk2.card:E)+(T1_rk1.card:E):=by exact_mod_cast hT1_split
   dsimp only [PP1] at h2K_rk1;rw [hsplitR];linarith
  ·
   rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero,mul_zero]
   have hmin_nn:0<=min ((2:E)^k*(P:E)^3)
      (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) :=
    le_min (by positivity) (by positivity)
   have hsum_nn:0<=∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E):=Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _);exact add_nonneg (mul_nonneg (by norm_num) hmin_nn) (mul_nonneg (by positivity) hsum_nn)
 have hS1b:∑ k∈Finset.range B1,2*min ((2:E)^k*(P:E)^3)
          (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) ≤
   300*(N:E)^(3/5:E)*(H:E)^(6/5:E):=by
  have hterm:∀ k∈Finset.range B1,2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2)) ≤
      2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E)):=by
   intro k _
   have hm:=min_le_weighted_rpow (A:=(2:E)^k*(P:E)^3)
    (B:=600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))
    (θ:=2/5) (by positivity) (by positivity) (by norm_num) (by norm_num)
   have hK_pos:(0:E) < (2:E)^k:=by positivity
   have hA_exp:((2:E)^k*(P:E)^3)^(2/5:E) = ((2:E)^k)^(2/5:E)*(P:E)^(6/5:E):=by
    rw [mul_rpow hK_pos.le (by positivity),← rpow_natCast (P:E) 3,← rpow_mul hP_pos.le];norm_num
   have hB_exp:(600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))^(1-2/5:E) = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(6/5:E))*(P:E)^(-(6/5:E)):=by
    norm_num
    rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num) hN_pos.le,mul_rpow (by positivity) (by positivity),← rpow_natCast (H:E) 2,← rpow_mul hH_pos.le,← rpow_natCast ((2:E)^k) 2,← rpow_mul hK_pos.le,← rpow_natCast (P:E) 2,← rpow_mul hP_pos.le]
    norm_num;rw [div_eq_mul_inv,mul_inv,← rpow_neg hK_pos.le,← rpow_neg hP_pos.le];ring
   rw [hA_exp,hB_exp] at hm;have hP_cancel:(P:E)^(6/5:E)*(P:E)^(-(6/5:E))=1:=by rw [← rpow_add hP_pos];simp
   have hK_comb:((2:E)^k)^(2/5:E)*((2:E)^k)^(-(6/5:E)) = ((2:E)^k)^(-(4/5:E)):=by rw [← rpow_add hK_pos];norm_num
   have hprod_eq:((2:E)^k)^(2/5:E)*(P:E)^(6/5:E) * ((600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(6/5:E))*(P:E)^(-(6/5:E))) = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E)):=by
    calc
      _ = (600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * (((2:E)^k)^(2/5:E)*((2:E)^k)^(-(6/5:E))) * ((P:E)^(6/5:E)*(P:E)^(-(6/5:E))):=by ring
      _ = _:=by rw [hK_comb,hP_cancel,mul_one]
   rw [hprod_eq] at hm;linarith
  have hgeom:=sum_dyadic_inv_rpow_le B1 (α:=4/5) (by norm_num)
  have hgeom_le:1/(1-(2:E)^(-(4/5:E)))<=3:=by
   have h2:(2:E)^(-(4/5:E))<=2/3:=by
    rw [rpow_neg (by norm_num)]
    have hle:(3/2:E)<=(2:E)^(4/5:E):=by
      have h5:(3/2:E)^5<=(2:E)^4:=by norm_num
      have hrp:=rpow_le_rpow (by positivity) h5 (by norm_num:(0:E)<=1/5);rw [← rpow_natCast (3/2:E) 5,← rpow_mul (by norm_num),← rpow_natCast (2:E) 4,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
    have hinv:=inv_anti₀ (by norm_num:(0:E) < 3/2) hle;norm_num at hinv;exact hinv
   have hpos:0 < 1-(2:E)^(-(4/5:E)):=by linarith
   rw [div_le_iff₀ hpos];linarith
  have h600:(600:E)^(3/5:E)<=50:=by
   have hle:(600:E)^3<=(50:E)^5:=by norm_num
   have hrp:=rpow_le_rpow (by positivity) hle (by norm_num:(0:E)<=1/5);rw [← rpow_natCast (600:E) 3,← rpow_mul (by norm_num),← rpow_natCast (50:E) 5,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
  calc
   _ <= ∑ k∈Finset.range B1,(2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E) * ((2:E)^k)^(-(4/5:E))):=sum_le_sum hterm
   _ = (2*(600:E)^(3/5:E)*(N:E)^(3/5:E)*(H:E)^(6/5:E)) * ∑ k∈Finset.range B1,((2:E)^k)^(-(4/5:E)):=(Finset.mul_sum _ _ _).symm
   _ <= (2*50*(N:E)^(3/5:E)*(H:E)^(6/5:E))*3:=by
    apply mul_le_mul _ (hgeom.trans hgeom_le) (by positivity) (by positivity)
    have:0<=(N:E)^(3/5:E)*(H:E)^(6/5:E):=by positivity
    nlinarith
   _ = 300*(N:E)^(3/5:E)*(H:E)^(6/5:E):=by ring
 have hS1a_k:∀ k∈Finset.range B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)) ≤ 260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
  intro k _;let K:=2^k;have hKR_pos:(0:E) < (K:E):=by positivity
  let PP1:=PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p)
  have hpair_prim:∀ p∈PP1,∃ t u e0:ℕ,1<=t/\1<=u ∧ (pairFiber k p).card<=e0/\e0<=D'/\(e0*t,e0*u)∈pairFiber k p:=by
   intro p hp;rcases mem_filter.mp hp with ⟨_,⟨r0,hr0⟩,hno2⟩
   have hprop:∀ a∈pairFiber k p,∀ b∈pairFiber k p,a.1*b.2=a.2*b.1:=by
    intro a ha b hb;have h:¬ ((a.1:ℤ)*(b.2:ℤ)-(a.2:ℤ)*(b.1:ℤ)≠0):=fun hne=>hno2 ⟨a,ha,b,hb,hne⟩
    push Not at h;exact_mod_cast (sub_eq_zero.mp h)
   have hr0_pos:1<=r0.1/\1<=r0.2:=by
    have h:=mem_product.mp (mem_filter.mp hr0).1;exact ⟨(Finset.mem_Icc.mp h.1).1,(Finset.mem_Icc.mp h.2).1⟩
   let g0:=Nat.gcd r0.1 r0.2;have hg0_pos:0 < g0:=Nat.gcd_pos_of_pos_left _ (by omega);let t:=r0.1/g0;let u:=r0.2/g0;have ht_mul:g0*t=r0.1:=Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _);have hu_mul:g0*u=r0.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
   have htu_pos:1<=t/\1<=u := ⟨by by_contra h;push Not at h;have h0:t=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at ht_mul;omega,by by_contra h;push Not at h;have h0:u=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at hu_mul;omega⟩
   have hprim_tu:Nat.gcd t u=1:=by
    set d:=Nat.gcd t u;have h1:g0*d∣r0.1:=ht_mul ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_left _ _);have h2:g0*d∣r0.2:=hu_mul ▸ mul_dvd_mul_left g0 (Nat.gcd_dvd_right _ _);have hle:g0*d<=g0:=Nat.le_of_dvd hg0_pos (Nat.dvd_gcd h1 h2)
    have hd_pos:0 < d:=Nat.gcd_pos_of_pos_left _ (by omega);nlinarith
   have hmul_all:∀ r∈pairFiber k p,
      let e:=Nat.gcd r.1 r.2
      r=(e*t,e*u)/\1<=e/\e<=D':=by
    intro r hr
    have hr_pos:1<=r.1/\1<=r.2:=by
      have h:=mem_product.mp (mem_filter.mp hr).1;exact ⟨(Finset.mem_Icc.mp h.1).1,(Finset.mem_Icc.mp h.2).1⟩
    set e:=Nat.gcd r.1 r.2;have he_pos:1<=e:=Nat.gcd_pos_of_pos_left _ (by omega);have he_le:e<=D':=(mem_filter.mp hr).2.2.2.2.2;let s1:=r.1/e;let s2:=r.2/e;have hs1:e*s1=r.1:=Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hs2:e*s2=r.2:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hs_pos:1<=s1/\1<=s2 := ⟨by by_contra h;push Not at h;have h0:s1=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at hs1;omega,by by_contra h;push Not at h;have h0:s2=0:=Nat.lt_one_iff.mp h;rw [h0,mul_zero] at hs2;omega⟩
    have hprim_s:Nat.gcd s1 s2=1:=by
      set d:=Nat.gcd s1 s2;have h1:e*d∣r.1:=hs1 ▸ mul_dvd_mul_left e (Nat.gcd_dvd_left _ _);have h2:e*d∣r.2:=hs2 ▸ mul_dvd_mul_left e (Nat.gcd_dvd_right _ _);have hle:e*d<=e:=Nat.le_of_dvd (by omega) (Nat.dvd_gcd h1 h2)
      have hd_pos:0 < d:=Nat.gcd_pos_of_pos_left _ (by omega);nlinarith
    have hts:t*s2=u*s1:=by
      have:(g0*e)*(t*s2)=(g0*e)*(u*s1):=by
        calc
          (g0*e)*(t*s2)=(g0*t)*(e*s2):=by ring
          _ = r0.1*r.2:=by rw [ht_mul,hs2]
          _ = r0.2*r.1:=hprop r0 hr0 r hr
          _ = (g0*u)*(e*s1):=by rw [hu_mul,hs1]
          _ = (g0*e)*(u*s1):=by ring
      exact mul_left_cancel₀ (by positivity) this
    have ht_eq:t=s1:=by
      have h1:Nat.gcd (t*s1) (t*s2)=t:=by rw [Nat.gcd_mul_left,hprim_s,mul_one]
      have h2:Nat.gcd (s1*t) (s1*u)=s1:=by rw [Nat.gcd_mul_left,hprim_tu,mul_one]
      calc
        t=Nat.gcd (t*s1) (t*s2):=h1.symm
        _ = Nat.gcd (s1*t) (s1*u):=by rw [mul_comm t s1,hts,mul_comm u s1]
        _ = s1:=h2
    have hu_eq:u=s2:=by
      have:t*s2=t*u:=by rw [hts,← ht_eq,mul_comm]
      exact (mul_left_cancel₀ (by omega) this).symm
    refine ⟨?_,he_pos,he_le⟩;rcases r with ⟨a,b⟩;simp only [Prod.mk.injEq];exact ⟨by rw [ht_eq,hs1],by rw [hu_eq,hs2]⟩
   let eSet:=(pairFiber k p).image (fun r=>Nat.gcd r.1 r.2);have heSet_ne:eSet.Nonempty:=⟨_,Finset.mem_image_of_mem _ hr0⟩;let e0:=eSet.max' heSet_ne;rcases Finset.mem_image.mp (Finset.max'_mem eSet heSet_ne) with ⟨rm,hrm,he0_eq⟩
   have he0_eq':Nat.gcd rm.1 rm.2=e0:=he0_eq;have hrm_spec:=hmul_all rm hrm
   have hcard_le:(pairFiber k p).card<=e0:=by
    have hinj:Set.InjOn (fun r:ℕ × ℕ=>Nat.gcd r.1 r.2) (pairFiber k p):=by
      intro a ha b hb heq;dsimp only at heq;rw [(hmul_all a ha).1,(hmul_all b hb).1,heq]
    have hsub:eSet⊆Finset.Icc 1 e0:=by
      intro e he;rcases Finset.mem_image.mp he with ⟨r,hr,rfl⟩;exact Finset.mem_Icc.mpr ⟨(hmul_all r hr).2.1,Finset.le_max' eSet _ he⟩
    calc
      (pairFiber k p).card=eSet.card:=(Finset.card_image_iff.mpr hinj).symm
      _ <= (Finset.Icc 1 e0).card:=Finset.card_le_card hsub
      _ = e0:=by rw [Nat.card_Icc];omega
   refine ⟨t,u,e0,htu_pos.1,htu_pos.2,hcard_le,he0_eq' ▸ hrm_spec.2.2,?_⟩;rw [← he0_eq',← hrm_spec.1];exact hrm
  let B2:ℕ:=Nat.log 2 D'+1
  let Llay:ℕ->Finset (ℕ × ℕ):=fun s =>
   PP1.filter (fun p=>2^s<=(pairFiber k p).card/\(pairFiber k p).card < 2^(s+1))
  have hPP1_layers:∑ p∈PP1,((pairFiber k p).card:E) ≤ ∑ s∈Finset.range B2,(2*(2:E)^s*((Llay s).card:E)):=by
   have hcov:PP1=(Finset.range B2).biUnion Llay:=by
    ext p;simp only [Finset.mem_biUnion,Finset.mem_range,Llay,mem_filter];constructor
    ·
      intro hp;obtain ⟨_,_,e0,_,_,hce,heD',_⟩:=hpair_prim p hp;have hpos:1<=(pairFiber k p).card:=Finset.card_pos.mpr (mem_filter.mp hp).2.1;have hleD':(pairFiber k p).card<=D':=hce.trans heD';let s:=Nat.log 2 (pairFiber k p).card
      refine ⟨s,?_,hp,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) _⟩
      have:=Nat.log_mono_right (b:=2) hleD';dsimp [B2];omega
    · rintro ⟨_,_,hp,_,_⟩;exact hp
   have hdisj:Set.PairwiseDisjoint (↑(Finset.range B2):Set ℕ) Llay:=by
    intro s1 _ s2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro p hp1 hp2;have h1:=(mem_filter.mp hp1).2;have h2:=(mem_filter.mp hp2).2;rcases lt_or_gt_of_ne hne with hlt | hgt
    · have:2^(s1+1)<=2^s2:=Nat.pow_le_pow_right (by norm_num) (by omega);omega
    · have:2^(s2+1)<=2^s1:=Nat.pow_le_pow_right (by norm_num) (by omega);omega
   rw [hcov,Finset.sum_biUnion hdisj];apply sum_le_sum;intro s _
   calc
    ∑ p∈Llay s,((pairFiber k p).card:E)<=∑ _p∈Llay s,(2*(2:E)^s):=by
      apply sum_le_sum;intro p hp
      have:((pairFiber k p).card:E)<=(2:E)^(s+1):=by exact_mod_cast (mem_filter.mp hp).2.2.le
      rw [pow_succ'] at this;linarith
    _ = 2*(2:E)^s*((Llay s).card:E):=by simp;ring
  have hLlay_bound:∀ s∈Finset.range B2,((Llay s).card:E) ≤ 80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4) + 640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2):=by
   intro s _;let L:ℕ:=2^s;have hLR_pos:(0:E) < (L:E):=by positivity
   let Tmax:ℕ:=2*N/(K*L*P^2);let Δ:E:=(H:E)/((K:E)*(L:E))
   have hex_tu:∀ p∈Llay s,∃ tu:ℕ × ℕ,1<=tu.1/\tu.1<=Tmax/\1<=tu.2/\tu.2<=20*tu.1 ∧
      |((p.1:E)^2*(tu.1:E)-(p.2:E)^2*(tu.2:E))| < Δ:=by
    intro p hp;rcases mem_filter.mp hp with ⟨hp_PP1,hLge,_⟩;obtain ⟨t,u,e0,ht1,hu1,hce,_,hmem⟩:=hpair_prim p hp_PP1;have hL_le_e0:L<=e0:=hLge.trans hce;have hfl:=(mem_filter.mp hmem).2;have hp_PP:=(mem_filter.mp hp_PP1).1
    have hp_prod:=mem_product.mp (mem_filter.mp hp_PP).1;have hp1_ico:=Finset.mem_Ico.mp hp_prod.1;have hp2_ico:=Finset.mem_Ico.mp hp_prod.2
    have ht_le:t<=Tmax:=by
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      calc
        t*(K*L*P^2)<=t*(K*e0*p.1^2) :=Nat.mul_le_mul_left t (Nat.mul_le_mul (Nat.mul_le_mul_left K hL_le_e0) (Nat.pow_le_pow_left hp1_ico.1 2))
        _ = K*(p.1^2*(e0*t)):=by ring
        _ <= 2*N:=hfl.1
    have hdiff_lt:|((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))| < Δ:=by
      have h1:(K:ℤ) * |((p.1:ℤ)^2*((e0*t:ℕ):ℤ)-(p.2:ℤ)^2*((e0*u:ℕ):ℤ))| < (H:ℤ) :=hfl.2.2.2.1;have hrew:(p.1:ℤ)^2*((e0*t:ℕ):ℤ)-(p.2:ℤ)^2*((e0*u:ℕ):ℤ) = (e0:ℤ)*((p.1:ℤ)^2*(t:ℤ)-(p.2:ℤ)^2*(u:ℤ)):=by push_cast;ring
      rw [hrew,abs_mul,abs_of_nonneg (Nat.cast_nonneg e0)] at h1;have h1R:(K:E)*((e0:E) * |((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))|) < (H:E):=by exact_mod_cast h1
      have hKL:(K:E)*(L:E)<=(K:E)*(e0:E) :=mul_le_mul_of_nonneg_left (by exact_mod_cast hL_le_e0) hKR_pos.le;have h2:(K:E)*(L:E) * |((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))| < (H:E):=by nlinarith [abs_nonneg ((p.1:E)^2*(t:E)-(p.2:E)^2*(u:E))]
      dsimp [Δ];rw [lt_div_iff₀ (by positivity)];linarith
    have hu_le:u<=20*t:=by
      have h1:(p.2:E)^2*(u:E)<=(p.1:E)^2*(t:E)+Δ:=by linarith [(abs_le.mp hdiff_lt.le).1]
      have hP2u:(P:E)^2*(u:E)<=(p.2:E)^2*(u:E) :=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2_ico.1) 2) (Nat.cast_nonneg u)
      have hp1t:(p.1:E)^2*(t:E)<=4*(P:E)^2*(t:E):=by
        have h1p:(p.1:E)<=2*(P:E):=by exact_mod_cast hp1_ico.2.le
        have hsq:(p.1:E)^2<=4*(P:E)^2:=by nlinarith [(Nat.cast_nonneg p.1:(0:E)<=p.1)]
        exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg t)
      have hΔ_le:Δ<=(P:E)^2*(t:E):=by
        have hKL_ge1:(1:E)<=(K:E)*(L:E):=by
          have:1<=K*L:=Nat.mul_pos (pow_pos (by norm_num:0 < 2) k) (pow_pos (by norm_num:0 < 2) s)
          exact_mod_cast this
        have hΔH:Δ<=(H:E):=div_le_self hH_pos.le hKL_ge1;have hHP_R:(H:E)<=4*(P:E):=by exact_mod_cast hHP
        have h4P:4*(P:E)<=(P:E)^2:=by
          have:(4:E)<=(P:E):=by exact_mod_cast hP
          nlinarith
        have htR:(1:E)<=(t:E):=by exact_mod_cast ht1
        nlinarith [sq_nonneg (P:E)]
      have:(P:E)^2*(u:E)<=20*(P:E)^2*(t:E):=by linarith [mul_nonneg (sq_nonneg (P:E)) (Nat.cast_nonneg t)]
      have huR:(u:E)<=20*(t:E):=by nlinarith [sq_pos_of_pos hP_pos]
      exact_mod_cast huR
    exact ⟨(t,u),ht1,ht_le,hu1,hu_le,hdiff_lt⟩
   let tuOf:(ℕ × ℕ)->ℕ × ℕ:=fun p=>if h:p∈Llay s then Classical.choose (hex_tu p h) else (1,1)
   have htu_spec:∀ p∈Llay s,1<=(tuOf p).1/\(tuOf p).1<=Tmax/\1<=(tuOf p).2/\(tuOf p).2<=20*(tuOf p).1 ∧
      |((p.1:E)^2*((tuOf p).1:E)-(p.2:E)^2*((tuOf p).2:E))| < Δ:=by
    intro p hp;simp only [tuOf,hp,↓reduceDIte];exact Classical.choose_spec (hex_tu p hp)
   let TUset:Finset (ℕ × ℕ) :=(Finset.Icc 1 Tmax).biUnion (fun t=>(Finset.Icc 1 (20*t)).image (fun u=>(t,u)))
   have hfib_tu:∀ tu∈TUset,(((Llay s).filter (fun p=>tuOf p=tu)).card:E)<=1+16*Δ/(tu.1:E):=by
    intro tu htu;rcases Finset.mem_biUnion.mp htu with ⟨t0,ht0,htu_img⟩;rcases Finset.mem_image.mp htu_img with ⟨u0,hu0,rfl⟩;dsimp only;have ht0_pos:(0:E) < (t0:E):=by exact_mod_cast (Finset.mem_Icc.mp ht0).1
    let F:=(Llay s).filter (fun p=>tuOf p=(t0,u0));let α0:E:=Real.sqrt ((u0:E)/(t0:E))
    have hF_bd:∀ p∈F,|(p.1:E)/(p.2:E)-α0| ≤ 2*Δ/((P:E)^2*(t0:E)):=by
      intro p hp;rcases mem_filter.mp hp with ⟨hp_L,htu_eq⟩;have hsp:=htu_spec p hp_L;rw [htu_eq] at hsp;have hp_PP:=(mem_filter.mp (mem_filter.mp hp_L).1).1;have hp_prod:=mem_product.mp (mem_filter.mp hp_PP).1;have hp1_ico:=Finset.mem_Ico.mp hp_prod.1
      have hp2_ico:=Finset.mem_Ico.mp hp_prod.2;have hp1_pos:(0:E) < (p.1:E):=by exact_mod_cast (show 0 < p.1 by omega)
      have hp2_pos:(0:E) < (p.2:E):=by exact_mod_cast (show 0 < p.2 by omega)
      have hsum_ge:(1/2:E)<=(p.1:E)/(p.2:E)+α0:=by
        have h1:(1/2:E)<=(p.1:E)/(p.2:E):=by
          rw [div_le_div_iff₀ (by norm_num) hp2_pos];have h1':(P:E)<=(p.1:E):=by exact_mod_cast hp1_ico.1
          have h2':(p.2:E)<=2*(P:E):=by exact_mod_cast hp2_ico.2.le
          linarith
        linarith [Real.sqrt_nonneg ((u0:E)/(t0:E))]
      have hdiff_sq:((p.1:E)/(p.2:E)-α0)*((p.1:E)/(p.2:E)+α0) = ((p.1:E)^2*(t0:E)-(p.2:E)^2*(u0:E))/((p.2:E)^2*(t0:E)):=by
        have hsq:α0^2=(u0:E)/(t0:E):=Real.sq_sqrt (by positivity);have h1:((p.1:E)/(p.2:E)-α0)*((p.1:E)/(p.2:E)+α0) = ((p.1:E)/(p.2:E))^2-α0^2:=by ring
        rw [h1,hsq];field_simp [hp2_pos.ne',ht0_pos.ne']
      have hmul_abs:|(p.1:E)/(p.2:E)-α0| * ((p.1:E)/(p.2:E)+α0) ≤ Δ/((P:E)^2*(t0:E)):=by
        dsimp only at hsp;rw [← abs_of_pos (by linarith:0 < (p.1:E)/(p.2:E)+α0),← abs_mul,hdiff_sq,abs_div,abs_of_pos (mul_pos (sq_pos_of_pos hp2_pos) ht0_pos)]
        have hden:(P:E)^2*(t0:E)<=(p.2:E)^2*(t0:E) :=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP_pos.le (by exact_mod_cast hp2_ico.1) 2) ht0_pos.le;exact div_le_div₀ (by positivity) hsp.2.2.2.2.le (by positivity) hden
      have hhalf:(1/2:E) * |(p.1:E)/(p.2:E)-α0| ≤ Δ/((P:E)^2*(t0:E)):=by
        calc
          (1/2:E) * |(p.1:E)/(p.2:E)-α0|
            = |(p.1:E)/(p.2:E)-α0| * (1/2):=mul_comm _ _
          _ <= |(p.1:E)/(p.2:E)-α0| * ((p.1:E)/(p.2:E)+α0) :=mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
          _ <= Δ/((P:E)^2*(t0:E)):=hmul_abs
      have h2Δ:2*Δ/((P:E)^2*(t0:E))=2*(Δ/((P:E)^2*(t0:E))):=by ring
      linarith
    have hF_sep:∀ p1∈F,∀ p2∈F,p1≠p2 → 1/(4*(P:E)^2) ≤ |(p1.1:E)/(p1.2:E)-(p2.1:E)/(p2.2:E)|:=by
      intro p1 hp1 p2 hp2 hne;have hfl1:=mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp1).1).1).1;have hfl2:=mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp2).1).1).1;have hp12_ico:=Finset.mem_Ico.mp (mem_product.mp hfl1.1).2
      have hp22_ico:=Finset.mem_Ico.mp (mem_product.mp hfl2.1).2
      have hnum_ne:(p1.1:ℤ)*(p2.2:ℤ)-(p2.1:ℤ)*(p1.2:ℤ)≠0:=by
        intro h0;have heqN:p1.1*p2.2=p2.1*p1.2:=by exact_mod_cast (sub_eq_zero.mp h0)
        have hd1:p1.1∣p2.1*p1.2:=⟨p2.2,by linarith⟩;rcases hfl1.2.1.dvd_mul.mp hd1 with h11 | h12
        ·
          have hp1_eq:p1.1=p2.1:=(Nat.prime_dvd_prime_iff_eq hfl1.2.1 hfl2.2.1).mp h11
          have hp2_eq:p1.2=p2.2:=by
           rw [hp1_eq] at heqN;exact (mul_left_cancel₀ hfl2.2.1.ne_zero heqN).symm
          exact hne (Prod.ext hp1_eq hp2_eq)
        · exact hfl1.2.2.2 ((Nat.prime_dvd_prime_iff_eq hfl1.2.1 hfl1.2.2.1).mp h12)
      have hnum_ge1:(1:E) ≤ |(p1.1:E)*(p2.2:E)-(p2.1:E)*(p1.2:E)|:=by exact_mod_cast Int.one_le_abs hnum_ne
      have hp12_pos:(0:E) < (p1.2:E):=by exact_mod_cast hfl1.2.2.1.pos
      have hp22_pos:(0:E) < (p2.2:E):=by exact_mod_cast hfl2.2.2.1.pos
      have heq:(p1.1:E)/(p1.2:E)-(p2.1:E)/(p2.2:E) = ((p1.1:E)*(p2.2:E)-(p2.1:E)*(p1.2:E))/((p1.2:E)*(p2.2:E)):=by field_simp [hp12_pos.ne',hp22_pos.ne']
      rw [heq,abs_div,abs_of_pos (mul_pos hp12_pos hp22_pos)]
      have hden:(p1.2:E)*(p2.2:E)<=4*(P:E)^2:=by
        have h1:(p1.2:E)<=2*(P:E):=by exact_mod_cast hp12_ico.2.le
        have h2:(p2.2:E)<=2*(P:E):=by exact_mod_cast hp22_ico.2.le
        calc
          _ <= (2*(P:E))*(2*(P:E)):=mul_le_mul h1 h2 hp22_pos.le (by positivity)
          _ = 4*(P:E)^2:=by ring
      exact div_le_div₀ (by norm_num) hnum_ge1 (mul_pos hp12_pos hp22_pos) hden
    have hsep:=card_separated_interval_le F (fun p=>(p.1:E)/(p.2:E))
      (by positivity) (by positivity) hF_bd hF_sep
    have hrew:1+2*(2*Δ/((P:E)^2*(t0:E)))/(1/(4*(P:E)^2)) = 1+16*Δ/(t0:E):=by field_simp [hP_pos.ne',ht0_pos.ne'];ring
    linarith
   have hpart:(Llay s).card=∑ tu∈TUset,((Llay s).filter (fun p=>tuOf p=tu)).card:=by
    rw [← card_biUnion]
    ·
      congr 1;ext p;simp only [Finset.mem_biUnion,mem_filter];constructor
      ·
        intro hp;have hsp:=htu_spec p hp;refine ⟨tuOf p,?_,hp,rfl⟩;exact Finset.mem_biUnion.mpr ⟨(tuOf p).1,Finset.mem_Icc.mpr ⟨hsp.1,hsp.2.1⟩,Finset.mem_image.mpr ⟨(tuOf p).2,Finset.mem_Icc.mpr ⟨hsp.2.2.1,hsp.2.2.2.1⟩,Prod.mk.eta⟩⟩
      · rintro ⟨_,_,hp,_⟩;exact hp
    ·
      intro a _ b _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro p h1 h2;exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
   have hsum_TU:∑ tu∈TUset,(1+16*Δ/(tu.1:E)) ≤ 20*(Tmax:E)^2+320*(Tmax:E)*Δ:=by
    have hdisj:Set.PairwiseDisjoint (↑(Finset.Icc 1 Tmax):Set ℕ)
        (fun t=>(Finset.Icc 1 (20*t)).image (fun u=>(t,u))):=by
      intro t1 _ t2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro x hx1 hx2;rcases Finset.mem_image.mp hx1 with ⟨u1,_,rfl⟩;rcases Finset.mem_image.mp hx2 with ⟨u2,_,heq⟩;exact hne (congrArg Prod.fst heq).symm
    rw [Finset.sum_biUnion hdisj]
    have hinner:∀ t∈Finset.Icc 1 Tmax,∑ tu∈(Finset.Icc 1 (20*t)).image (fun u=>(t,u)),(1+16*Δ/(tu.1:E)) = 20*(t:E)+320*Δ:=by
      intro t ht;have ht_pos:(0:E) < (t:E):=by exact_mod_cast (Finset.mem_Icc.mp ht).1
      rw [Finset.sum_image (fun a _ b _ h=>(Prod.mk.inj h).2)];simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul];push_cast;field_simp [ht_pos.ne'];ring
    rw [sum_congr rfl hinner,sum_add_distrib]
    have hs1:∑ t∈Finset.Icc 1 Tmax,(20*(t:E))<=20*(Tmax:E)^2:=by
      calc
        _ <= ∑ _t∈Finset.Icc 1 Tmax,(20*(Tmax:E)):=by
          apply sum_le_sum;intro t ht
          have:(t:E)<=(Tmax:E):=by exact_mod_cast (Finset.mem_Icc.mp ht).2
          linarith
        _ = ((Finset.Icc 1 Tmax).card:E)*(20*(Tmax:E)):=by simp
        _ = 20*(Tmax:E)^2:=by rw [Nat.card_Icc];simp only [Nat.add_sub_cancel];ring
    have hs2:∑ _t∈Finset.Icc 1 Tmax,(320*Δ)=320*(Tmax:E)*Δ:=by simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul];ring
    linarith
   have hTmax_le:(Tmax:E)<=2*(N:E)/((K:E)*(L:E)*(P:E)^2):=by
    rw [le_div_iff₀ (by positivity)]
    have:Tmax*(K*L*P^2)<=2*N:=Nat.div_mul_le_self (2*N) (K*L*P^2)
    exact_mod_cast this
   have hKL_cast:(K:E)*(L:E)=(2:E)^k*(2:E)^s:=by dsimp [K,L];push_cast;rfl
   calc
    ((Llay s).card:E)=∑ tu∈TUset,(((Llay s).filter (fun p=>tuOf p=tu)).card:E):=by rw [hpart,Nat.cast_sum]
    _ <= ∑ tu∈TUset,(1+16*Δ/(tu.1:E)):=sum_le_sum hfib_tu
    _ <= 20*(Tmax:E)^2+320*(Tmax:E)*Δ:=hsum_TU
    _ <= 20*(2*(N:E)/((K:E)*(L:E)*(P:E)^2))^2 + 320*(2*(N:E)/((K:E)*(L:E)*(P:E)^2))*((H:E)/((K:E)*(L:E))):=by
      have:=pow_le_pow_left₀ (Nat.cast_nonneg Tmax) hTmax_le 2
      dsimp [Δ];gcongr
    _ = 80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4) + 640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2):=by rw [hKL_cast];ring
  have hLlay_bal:∀ s∈Finset.range B2,12*(H:E)*(2:E)^s*((Llay s).card:E) ≤ 52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E) + 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
   intro s hs
   have htriv:((Llay s).card:E)<=(P:E)^2 := (by exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)) :
      ((Llay s).card:E)<=(PrimePairs.card:E)).trans hPP_card
   have hbd:=hLlay_bound s hs;let X1:E:=80*(N:E)^2/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^4);let X2:E:=640*(N:E)*(H:E)/(((2:E)^k)^2*((2:E)^s)^2*(P:E)^2)
   have hmin_sum:((Llay s).card:E)<=min ((P:E)^2) X1+min ((P:E)^2) X2:=by
    have h1:min ((P:E)^2) (X1+X2)<=min ((P:E)^2) X1+min ((P:E)^2) X2:=by
      rcases le_total ((P:E)^2) X1 with h1 | h1 <;> rcases le_total ((P:E)^2) X2 with h2 | h2
      · rw [min_eq_left h1,min_eq_left h2];linarith [min_le_left ((P:E)^2) (X1+X2),sq_nonneg (P:E)]
      · rw [min_eq_left h1,min_eq_right h2];linarith [min_le_left ((P:E)^2) (X1+X2),show 0<=X2 by positivity]
      · rw [min_eq_right h1,min_eq_left h2];linarith [min_le_left ((P:E)^2) (X1+X2),show 0<=X1 by positivity]
      · rw [min_eq_right h1,min_eq_right h2];exact min_le_right _ _
    exact (le_min htriv hbd).trans h1
   have hK_pos:(0:E) < (2:E)^k:=by positivity
   have hL_pos:(0:E) < (2:E)^s:=by positivity
   have hm1:min ((P:E)^2) X1<=(80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E)):=by
    have h:=min_le_weighted_rpow (A:=(P:E)^2) (B:=X1) (θ:=2/3)
      (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hA:((P:E)^2)^(2/3:E)=(P:E)^(4/3:E):=by rw [← rpow_natCast (P:E) 2,← rpow_mul hP_pos.le];norm_num
    have hB:X1^(1-2/3:E)=(80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))*(P:E)^(-(4/3:E)):=by
      dsimp [X1];norm_num
      rw [div_rpow (by positivity) (by positivity),mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),← rpow_natCast (N:E) 2,← rpow_mul hN_pos.le,← rpow_natCast ((2:E)^k) 2,← rpow_mul hK_pos.le,← rpow_natCast ((2:E)^s) 2,← rpow_mul hL_pos.le,← rpow_natCast (P:E) 4,← rpow_mul hP_pos.le]
      norm_num;rw [div_eq_mul_inv,mul_inv,mul_inv,← rpow_neg hK_pos.le,← rpow_neg hL_pos.le,← rpow_neg hP_pos.le];ring
    rw [hA,hB] at h;have hPc:(P:E)^(4/3:E)*(P:E)^(-(4/3:E))=1:=by rw [← rpow_add hP_pos];simp
    have hre:(P:E)^(4/3:E)*((80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))*(P:E)^(-(4/3:E))) = (80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E)):=by
      calc
        _ = (80:E)^(1/3:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s)^(-(2/3:E))*((P:E)^(4/3:E)*(P:E)^(-(4/3:E))):=by ring
        _ = _:=by rw [hPc,mul_one]
    rwa [hre] at h
   have hm2:min ((P:E)^2) X2<=(640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E)):=by
    have h:=min_le_weighted_rpow (A:=(P:E)^2) (B:=X2) (θ:=1/2)
      (by positivity) (by positivity) (by norm_num) (by norm_num)
    have hA:((P:E)^2)^(1/2:E)=(P:E):=by rw [← rpow_natCast (P:E) 2,← rpow_mul hP_pos.le];norm_num
    have hB:X2^(1-1/2:E)=(640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*(P:E)⁻¹:=by
      dsimp [X2];norm_num
      rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) hH_pos.le,mul_rpow (by norm_num) hN_pos.le,mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),← rpow_natCast ((2:E)^k) 2,← rpow_mul hK_pos.le,← rpow_natCast ((2:E)^s) 2,← rpow_mul hL_pos.le,← rpow_natCast (P:E) 2,← rpow_mul hP_pos.le]
      norm_num;rw [div_eq_mul_inv,mul_inv,mul_inv,Real.rpow_neg_one,Real.rpow_neg_one];ring
    rw [hA,hB] at h;have hPc:(P:E)*(P:E)⁻¹=1:=mul_inv_cancel₀ hP_pos.ne'
    have hre:(P:E)*((640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*(P:E)⁻¹) = (640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E)):=by
      calc
        _ = (640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))*((P:E)*(P:E)⁻¹):=by ring
        _ = _:=by rw [hPc,mul_one]
    rwa [hre] at h
   have h80:12*(80:E)^(1/3:E)<=52:=by
    have hle:(80:E)<=(52/12:E)^3:=by norm_num
    have hrp:=rpow_le_rpow (by norm_num) hle (by norm_num:(0:E)<=1/3);rw [← rpow_natCast (52/12:E) 3,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;linarith
   have h640:12*(640:E)^(1/2:E)<=310:=by
    have hle:(640:E)<=(310/12:E)^2:=by norm_num
    have hrp:=rpow_le_rpow (by norm_num) hle (by norm_num:(0:E)<=1/2);rw [← rpow_natCast (310/12:E) 2,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;linarith
   have hL13:(2:E)^s*((2:E)^s)^(-(2/3:E))=((2:E)^s)^(1/3:E):=by
    conv_lhs=>arg 1;rw [← rpow_one ((2:E)^s)]
    rw [← rpow_add hL_pos];norm_num
   have hL0:(2:E)^s*((2:E)^s)^(-(1:E))=1:=by rw [Real.rpow_neg_one];exact mul_inv_cancel₀ hL_pos.ne'
   have hH32:(H:E)*(H:E)^(1/2:E)=(H:E)^(3/2:E):=by
    conv_lhs=>arg 1;rw [← rpow_one (H:E)]
    rw [← rpow_add hH_pos];norm_num
   have ht1:12*(H:E)*(2:E)^s*min ((P:E)^2) X1 ≤ 52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E):=by
    calc
      _ <= 12*(H:E)*(2:E)^s*((80:E)^(1/3:E)*(N:E)^(2/3:E) * ((2:E)^k)^(-(2/3:E))*((2:E)^s)^(-(2/3:E))) :=mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = (12*(80:E)^(1/3:E))*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s*((2:E)^s)^(-(2/3:E)))):=by ring
      _ = (12*(80:E)^(1/3:E))*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) * ((2:E)^s)^(1/3:E)):=by rw [hL13]
      _ <= 52*((H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E)) :=mul_le_mul_of_nonneg_right h80 (by positivity)
      _ = _:=by ring
   have ht2:12*(H:E)*(2:E)^s*min ((P:E)^2) X2 ≤ 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
    calc
      _ <= 12*(H:E)*(2:E)^s*((640:E)^(1/2:E)*(N:E)^(1/2:E)*(H:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s)^(-(1:E))) :=mul_le_mul_of_nonneg_left hm2 (by positivity)
      _ = (12*(640:E)^(1/2:E))*(((H:E)*(H:E)^(1/2:E))*(N:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*((2:E)^s*((2:E)^s)^(-(1:E)))):=by ring
      _ = (12*(640:E)^(1/2:E))*((H:E)^(3/2:E)*(N:E)^(1/2:E) * ((2:E)^k)^(-(1:E))*1):=by rw [hH32,hL0]
      _ <= 310*((H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))):=by rw [mul_one];exact mul_le_mul_of_nonneg_right h640 (by positivity)
      _ = _:=by ring
   have hmul:=mul_le_mul_of_nonneg_left hmin_sum (by positivity:(0:E)<=12*(H:E)*(2:E)^s);linarith
  have h2s_le:∀ s∈Finset.range B2,(2:E)^s<=(D':E):=by
   intro s hs;have hs':s<=Nat.log 2 D':=by have:=Finset.mem_range.mp hs;dsimp [B2] at this;omega
   have h1:2^s<=2^(Nat.log 2 D'):=Nat.pow_le_pow_right (by norm_num) hs';have h2:2^(Nat.log 2 D')<=D':=Nat.pow_log_le_self 2 (by omega);exact_mod_cast h1.trans h2
  have hsum_L13:∑ s∈Finset.range B2,((2:E)^s)^(1/3:E)<=5*(D':E)^(1/3:E):=by
   have h:=sum_dyadic_rpow_le hD'_pos (by norm_num:(0:E) < 1/3) h2s_le
   have hc:1/(1-(2:E)^(-(1/3:E)))<=5:=by
    have h2:(2:E)^(-(1/3:E))<=4/5:=by
      rw [rpow_neg (by norm_num)]
      have hle:(5/4:E)<=(2:E)^(1/3:E):=by
        have h3:(5/4:E)^3<=(2:E):=by norm_num
        have hrp:=rpow_le_rpow (by positivity) h3 (by norm_num:(0:E)<=1/3);rw [← rpow_natCast (5/4:E) 3,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
      have hinv:=inv_anti₀ (by norm_num:(0:E) < 5/4) hle;norm_num at hinv;exact hinv
    have hpos:0 < 1-(2:E)^(-(1/3:E)):=by linarith
    rw [div_le_iff₀ hpos];linarith
   exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hB2_le:(B2:E)<=3*(D':E)^(1/3:E):=by
   have h1:∀ m:ℕ,(m+1:E)<=3*((2:E)^m)^(1/3:E):=by
    intro m
    have hpow:((m+1:ℕ):E)^3<=27*(2:E)^m:=by
      have hnat:(m+1)^3<=27*2^m:=by
        induction m with
        | zero=>norm_num
        | succ n ih =>
          by_cases hn:n<=2
          · interval_cases n <;> norm_num
          ·
           have hn3:3<=n:=by omega
           have hstep:(n+2)^3<=2*(n+1)^3:=by
            have h1:(n+1)^3=n^3+3*n^2+3*n+1:=by ring
            have h2:(n+2)^3=n^3+6*n^2+12*n+8:=by ring
            have h3:3*n^2<=n^3:=by nlinarith
            have h4:9*n+7<=3*n^2+3*n+1:=by nlinarith
            omega
           calc
            (n+2)^3<=2*(n+1)^3:=hstep
            _ <= 2*(27*2^n):=Nat.mul_le_mul_left 2 ih
            _ = 27*2^(n+1):=by rw [pow_succ];ring
      exact_mod_cast hnat
    have hrp:=rpow_le_rpow (by positivity) hpow (by norm_num:(0:E)<=1/3);rw [← rpow_natCast _ 3,← rpow_mul (by positivity),mul_rpow (by norm_num) (by positivity)] at hrp;norm_num at hrp;exact hrp
   have h2:=h1 (Nat.log 2 D');have h3:((2:E)^(Nat.log 2 D'))^(1/3:E)<=(D':E)^(1/3:E) :=rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)) (by norm_num);have hB2_eq:(B2:E)=(Nat.log 2 D':E)+1:=by dsimp [B2];push_cast;rfl
   linarith
  calc
   6*(H:E)*∑ p∈PP1,((pairFiber k p).card:E)
      ≤ 6*(H:E)*∑ s∈Finset.range B2,(2*(2:E)^s*((Llay s).card:E)) :=
    mul_le_mul_of_nonneg_left hPP1_layers (by positivity)
   _ = ∑ s∈Finset.range B2,(12*(H:E)*(2:E)^s*((Llay s).card:E)):=by rw [Finset.mul_sum];apply sum_congr rfl;intro s _;ring
   _ <= ∑ s∈Finset.range B2,(52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))*((2:E)^s)^(1/3:E) + 310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) :=sum_le_sum hLlay_bal
   _ = (52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E))) * (∑ s∈Finset.range B2,((2:E)^s)^(1/3:E)) + (B2:E)*(310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))):=by rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul]
   _ <= (52*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)))*(5*(D':E)^(1/3:E)) + (3*(D':E)^(1/3:E))*(310*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) := add_le_add (mul_le_mul_of_nonneg_left hsum_L13 (by positivity))
             (mul_le_mul_of_nonneg_right hB2_le (by positivity))
   _ <= 260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by
    have:0<=(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E)):=by positivity
    linarith
 have hS1a:∑ k∈Finset.range B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E)) ≤ 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
  have hgeom23:∑ k∈Finset.range B1,((2:E)^k)^(-(2/3:E))<=3:=by
   have h:=sum_dyadic_inv_rpow_le B1 (α:=2/3) (by norm_num)
   have hc:1/(1-(2:E)^(-(2/3:E)))<=3:=by
    have h2:(2:E)^(-(2/3:E))<=2/3:=by
      rw [rpow_neg (by norm_num)]
      have hle:(3/2:E)<=(2:E)^(2/3:E):=by
        have h3:(3/2:E)^3<=(2:E)^2:=by norm_num
        have hrp:=rpow_le_rpow (by positivity) h3 (by norm_num:(0:E)<=1/3);rw [← rpow_natCast (3/2:E) 3,← rpow_mul (by norm_num),← rpow_natCast (2:E) 2,← rpow_mul (by norm_num)] at hrp;norm_num at hrp;exact hrp
      have hinv:=inv_anti₀ (by norm_num:(0:E) < 3/2) hle;norm_num at hinv;exact hinv
    have hpos:0 < 1-(2:E)^(-(2/3:E)):=by linarith
    rw [div_le_iff₀ hpos];linarith
   exact h.trans hc
  have hgeom1:∑ k∈Finset.range B1,((2:E)^k)^(-(1:E))<=2:=by
   have h:=sum_dyadic_inv_rpow_le B1 (α:=1) (by norm_num);norm_num at h;exact h
  calc
   _ <= ∑ k∈Finset.range B1,(260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)*((2:E)^k)^(-(2/3:E)) + 950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)*((2:E)^k)^(-(1:E))) :=sum_le_sum hS1a_k
   _ = (260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E)) * (∑ k∈Finset.range B1,((2:E)^k)^(-(2/3:E))) + (950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E)) * (∑ k∈Finset.range B1,((2:E)^k)^(-(1:E))):=by rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
   _ <= (260*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E))*3 + (950*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E))*2 := add_le_add (mul_le_mul_of_nonneg_left hgeom23 (by positivity))
             (mul_le_mul_of_nonneg_left hgeom1 (by positivity))
   _ <= 800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) + 2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
    have h1:0<=(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E):=by positivity
    have h2:0<=(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by positivity
    linarith
 have hsum_comb:∑ k∈Finset.range B1,(2*(2:E)^k*((T1 k).card:E)) ≤ (∑ k∈Finset.range B1,2*min ((2:E)^k*(P:E)^3)
           (600*(N:E)*(H:E)^2/(((2:E)^k)^2*(P:E)^2))) +
   (∑ k∈Finset.range B1,6*(H:E)*(∑ p∈PrimePairs.filter (fun p=>(pairFiber k p).Nonempty/\¬ pairRank2 k p),((pairFiber k p).card:E))):=by
  rw [← sum_add_distrib];exact sum_le_sum hT1_bound
 linarith
theorem sextupleCount_le {N H P D D':ℕ} (hN:1<=N) (hH:1<=H) (hP:4<=P)
  (hHP:H<=4*P) (hD:1<=D) (hDH:D<=H) (hD':1<=D') :
  (sextupleCount N H P D D':E) ≤ 6000*(N:E)*(H:E)^2/(P:E)^3 + 200*(N:E)*(H:E)/(P:E)^3 + 200000*(H:E)^3 + min (10^7*(N:E)*(H:E)/(P:E)^(3/2:E))
     (4*10^4*(N:E)^(1/2:E)*(H:E)^(3/2:E)*(P:E)^(1/2:E)) +
   300*(N:E)^(3/5:E)*(H:E)^(6/5:E) +
   800*(D':E)^(1/3:E)*(H:E)*(N:E)^(2/3:E) +
   2000*(D':E)^(1/3:E)*(H:E)^(3/2:E)*(N:E)^(1/2:E):=by
 classical
 let R3:=(PrimeTriples P).filter (fun t=>FiberRank3 (sextupleFiber N H P D D' t));let R2:=(PrimeTriples P).filter (fun t=>FiberRank2 (sextupleFiber N H P D D' t));let R1:=(PrimeTriples P).filter (fun t=>FiberRank1 (sextupleFiber N H P D D' t))
 let R0:=(PrimeTriples P).filter (fun t=>sextupleFiber N H P D D' t=∅)
 have hpart:(sextupleCount N H P D D':E) = (∑ t∈R3,((sextupleFiber N H P D D' t).card:E)) + (∑ t∈R2,((sextupleFiber N H P D D' t).card:E)) + (∑ t∈R1,((sextupleFiber N H P D D' t).card:E)):=by
  unfold sextupleCount;rw [Nat.cast_sum]
  have h1:=(Finset.sum_filter_add_sum_filter_not (PrimeTriples P)
   (fun t=>FiberRank3 (sextupleFiber N H P D D' t))
   (fun t=>((sextupleFiber N H P D D' t).card:E))).symm
  let Rest1:=(PrimeTriples P).filter (fun t=>¬ FiberRank3 (sextupleFiber N H P D D' t))
  have h2:=(Finset.sum_filter_add_sum_filter_not Rest1
   (fun t=>FiberRank2 (sextupleFiber N H P D D' t))
   (fun t=>((sextupleFiber N H P D D' t).card:E))).symm
  let Rest2:=Rest1.filter (fun t=>¬ FiberRank2 (sextupleFiber N H P D D' t))
  have hR2_eq:Rest1.filter (fun t=>FiberRank2 (sextupleFiber N H P D D' t))=R2:=by
   ext t;simp only [Rest1,R2,mem_filter];constructor
   · rintro ⟨⟨ht,_⟩,h2⟩;exact ⟨ht,h2⟩
   · rintro ⟨ht,h2⟩;exact ⟨⟨ht,h2.1⟩,h2⟩
  have hRest2_eq:∑ t∈Rest2,((sextupleFiber N H P D D' t).card:E) = ∑ t∈R1,((sextupleFiber N H P D D' t).card:E):=by
   have h3:=(Finset.sum_filter_add_sum_filter_not Rest2
    (fun t=>(sextupleFiber N H P D D' t).Nonempty)
    (fun t=>((sextupleFiber N H P D D' t).card:E))).symm
   have hR1_eq:Rest2.filter (fun t=>(sextupleFiber N H P D D' t).Nonempty)=R1:=by
    ext t;simp only [Rest2,Rest1,R1,mem_filter];dsimp only [FiberRank1];tauto
   have hemp0:∑ t∈Rest2.filter (fun t=>¬ (sextupleFiber N H P D D' t).Nonempty),((sextupleFiber N H P D D' t).card:E)=0:=by
    apply Finset.sum_eq_zero;intro t ht;have hemp:=Finset.not_nonempty_iff_eq_empty.mp (mem_filter.mp ht).2;rw [hemp,Finset.card_empty,Nat.cast_zero]
   rw [h3,hR1_eq,hemp0,add_zero]
  rw [h1,h2,hR2_eq,hRest2_eq];ring
 have h3:=sum_rank3_fibers_le (D:=D) (D':=D') hN hH (by omega:1<=P);have h2:=sum_rank2_fibers_le (D:=D) (D':=D') hN hH hP hHP;have h1:=sum_rank1_fibers_le hN hH hP hHP hD hDH hD';linarith
end
section
open Classical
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
set_option maxHeartbeats 800000 in
lemma card_badDyadicPrime_le_sextupleCount {N H P L₀ D D':ℕ}
  (_hN:1<=N) (hH:1<=H) (hHN:H<=N) (hP_sq:H<=P^2)
  (hL₀:10<=L₀) (hD:2<=D) (hD':2<=D')
  (hD_big:8*(H:E)^3/(D:E)^2<=(L₀:E)^3/8)
  (hD'_big:4*(L₀:E)*(H:E)^2/(D':E)<=(L₀:E)^3/8) :
  ((badDyadicPrime N H P L₀).card:E) ≤ 4*(H:E)/(L₀:E)^3*(sextupleCount N H P D D':E):=by
 let B:=badDyadicPrime N H P L₀
 let Jv:ℕ->Finset ℕ:=fun v =>
  (Finset.Ioo 0 H).filter (fun j=>∃ p∈Finset.Ico P (2*P),Nat.Prime p/\p^2∣v+j)
 have hexA:∀ v∈B,∃ A⊆Jv v,A.card=L₀:=fun v hv =>
  Finset.exists_subset_card_eq (mem_filter.mp hv).2
 let Av:ℕ->Finset ℕ:=fun v=>if h:v∈B then Classical.choose (hexA v h) else ∅;have hAv_sub:∀ v∈B,Av v⊆Jv v:=fun v hv=>by simp only [Av,hv,↓reduceDIte];exact (Classical.choose_spec (hexA v hv)).1
 have hAv_card:∀ v∈B,(Av v).card=L₀:=fun v hv=>by simp only [Av,hv,↓reduceDIte];exact (Classical.choose_spec (hexA v hv)).2
 let minP:ℕ->ℕ:=fun n =>
  let S:=(Finset.Ico P (2*P)).filter (fun p=>Nat.Prime p/\p^2∣n)
  if h:S.Nonempty then S.min' h else 0
 have hminP_spec:∀ n,(∃ p∈Finset.Ico P (2*P),Nat.Prime p/\p^2∣n) → IsMinPrimeSqDiv P (minP n) n:=by
  intro n hex;let S:=(Finset.Ico P (2*P)).filter (fun p=>Nat.Prime p/\p^2∣n)
  have hne:S.Nonempty:=by
    rcases hex with ⟨p,hp1,hp2,hp3⟩;exact ⟨p,mem_filter.mpr ⟨hp1,hp2,hp3⟩⟩
  have heq:minP n=S.min' hne:=dif_pos hne;rw [heq];have hmem:=mem_filter.mp (Finset.min'_mem S hne);refine ⟨hmem.1,hmem.2.1,hmem.2.2,?_⟩;intro q hq1 hq2 hq3;exact Finset.min'_le S q (mem_filter.mpr ⟨hq1,hq2,hq3⟩)
 let qOf:ℕ->ℕ:=fun n=>n/(minP n)^2
 have hminP_inj:∀ v∈B,∀ j1∈Av v,∀ j2∈Av v,j1≠j2->minP (v+j1)≠minP (v+j2):=by
  intro v hv j1 hj1 j2 hj2 hne heq;have hm1:=hminP_spec (v+j1) (mem_filter.mp (hAv_sub v hv hj1)).2;have hm2:=hminP_spec (v+j2) (mem_filter.mp (hAv_sub v hv hj2)).2;have hp_ge:P<=minP (v+j1):=(Finset.mem_Ico.mp hm1.1).1
  have hp_sq_ge:H<=(minP (v+j1))^2:=hP_sq.trans (Nat.pow_le_pow_left hp_ge 2);have hd1:(minP (v+j1))^2∣v+j1:=hm1.2.2.1;have hd2:(minP (v+j1))^2∣v+j2:=heq ▸ hm2.2.2.1;have hj1_ioo:=Finset.mem_Ioo.mp (mem_filter.mp (hAv_sub v hv hj1)).1
  have hj2_ioo:=Finset.mem_Ioo.mp (mem_filter.mp (hAv_sub v hv hj2)).1;rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
    have hsub:(minP (v+j1))^2∣j2-j1:=by
     have:v+j2=(v+j1)+(j2-j1):=by omega
     exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
    have hle:=Nat.le_of_dvd (by omega) hsub;omega
  ·
    have hsub:(minP (v+j1))^2∣j1-j2:=by
     have:v+j1=(v+j2)+(j1-j2):=by omega
     exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
    have hle:=Nat.le_of_dvd (by omega) hsub;omega
 let Triples:ℕ->Finset (ℕ × ℕ × ℕ):=fun v =>
  (Av v×ˢAv v×ˢAv v).filter (fun x=>x.1≠x.2.1/\x.1≠x.2.2/\x.2.1≠x.2.2)
 let Good:ℕ->Finset (ℕ × ℕ × ℕ):=fun v =>
  (Triples v).filter (fun x =>
    Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))<=D ∧
    Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))<=D')
 have hGood_lb:∀ v∈B,(L₀:E)^3/4<=((Good v).card:E):=by
  intro v hv
  have hTriples_card:(Triples v).card=L₀*(L₀-1)*(L₀-2):=by
    have h1:(Triples v).card=∑ a∈Av v,∑ b∈(Av v).erase a,(((Av v).erase a).erase b).card:=by
     let F1:ℕ->Finset (ℕ × ℕ × ℕ):=fun a =>
      ((Av v).erase a).biUnion (fun b=>(((Av v).erase a).erase b).image (fun c=>(a,b,c)))
     have heq:Triples v=(Av v).biUnion F1:=by
      ext ⟨a,b,c⟩;simp only [Triples,F1,mem_filter,mem_product,Finset.mem_biUnion,mem_erase,Finset.mem_image,Prod.mk.injEq];constructor
      ·
       rintro ⟨⟨ha,hb,hc⟩,hab,hac,hbc⟩;exact ⟨a,ha,b,⟨hab.symm,hb⟩,c,⟨hbc.symm,hac.symm,hc⟩,rfl,rfl,rfl⟩
      ·
       rintro ⟨a',ha',b',⟨hba',hb'⟩,c',⟨hcb',hca',hc'⟩,rfl,rfl,rfl⟩;exact ⟨⟨ha',hb',hc'⟩,hba'.symm,hca'.symm,hcb'.symm⟩
     rw [heq,card_biUnion]
     ·
      apply sum_congr rfl;intro a _;rw [card_biUnion]
      ·
       apply sum_congr rfl;intro b _;exact Finset.card_image_of_injective _ (fun c1 c2 h=>by simpa using h)
      ·
       intro b1 _ b2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro x hx1 hx2;rcases Finset.mem_image.mp hx1 with ⟨c1,_,rfl⟩;rcases Finset.mem_image.mp hx2 with ⟨c2,_,h⟩;exact hne (congrArg (fun p=>p.2.1) h).symm
     ·
      intro a1 _ a2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro x hx1 hx2;rcases Finset.mem_biUnion.mp hx1 with ⟨b1,_,h1⟩;rcases Finset.mem_image.mp h1 with ⟨c1,_,rfl⟩;rcases Finset.mem_biUnion.mp hx2 with ⟨b2,_,h2⟩
      rcases Finset.mem_image.mp h2 with ⟨c2,_,h⟩;exact hne (congrArg Prod.fst h).symm
    rw [h1];have hcardA:=hAv_card v hv
    calc
     ∑ a∈Av v,∑ b∈(Av v).erase a,(((Av v).erase a).erase b).card
       = ∑ a∈Av v,∑ _b∈(Av v).erase a,(L₀-2):=by
      apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;rw [card_erase_of_mem hb,card_erase_of_mem ha,hcardA];omega
     _ = ∑ a∈Av v,(L₀-1)*(L₀-2):=by
      apply sum_congr rfl;intro a ha;rw [sum_const,smul_eq_mul,card_erase_of_mem ha,hcardA]
     _ = L₀*((L₀-1)*(L₀-2)):=by rw [sum_const,smul_eq_mul,hcardA]
     _ = L₀*(L₀-1)*(L₀-2):=by ring
  have hTriples_ge:(L₀:E)^3/2<=((Triples v).card:E):=by
    have hL₀R:(10:E)<=(L₀:E):=by exact_mod_cast hL₀
    have hcast:((Triples v).card:E)=(L₀:E)*((L₀:E)-1)*((L₀:E)-2):=by
     rw [hTriples_card];push_cast [Nat.cast_sub (by omega:1<=L₀),Nat.cast_sub (by omega:2<=L₀)];ring
    rw [hcast];nlinarith [sq_nonneg ((L₀:E)-5)]
  let Bad1:=(Triples v).filter (fun x =>
    D < Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2)))
  have hBad1_le:(Bad1.card:E)<=(L₀:E)^3/8:=by
    let Md:ℕ->Finset ℕ:=fun d=>(Finset.Ioo 0 H).filter (fun j=>d∣v+j)
    have hsub1:Bad1⊆(Finset.Icc (D+1) H).biUnion (fun d=>Md d×ˢMd d×ˢMd d):=by
     intro x hx;rcases mem_filter.mp hx with ⟨hxT,hgtD⟩;rcases mem_filter.mp hxT with ⟨hxP,h12,_,_⟩;have hx1:=(mem_product.mp hxP).1;have hx2:=(mem_product.mp (mem_product.mp hxP).2).1;have hx3:=(mem_product.mp (mem_product.mp hxP).2).2
     set d:=Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))
     have hq_dvd:∀ j∈Av v,qOf (v+j)∣v+j:=by
      intro j hj;have hm:=hminP_spec (v+j) (mem_filter.mp (hAv_sub v hv hj)).2;exact ⟨(minP (v+j))^2,(Nat.mul_div_cancel' hm.2.2.1).symm.trans (mul_comm _ _)⟩
     have hd1:d∣v+x.1 :=((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans (hq_dvd x.1 hx1);have hd2:d∣v+x.2.1 :=((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)).trans (hq_dvd x.2.1 hx2)
     have hd3:d∣v+x.2.2 :=(Nat.gcd_dvd_right _ _).trans (hq_dvd x.2.2 hx3);have hj1_ioo:=(mem_filter.mp (hAv_sub v hv hx1)).1;have hj2_ioo:=(mem_filter.mp (hAv_sub v hv hx2)).1;have hj3_ioo:=(mem_filter.mp (hAv_sub v hv hx3)).1
     have hd_le_H:d<=H:=by
      have hb1:=Finset.mem_Ioo.mp hj1_ioo;have hb2:=Finset.mem_Ioo.mp hj2_ioo;rcases lt_or_gt_of_ne h12 with hlt | hgt
      ·
       have hsub:d∣x.2.1-x.1:=by
         have:v+x.2.1=(v+x.1)+(x.2.1-x.1):=by omega
         exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
       exact le_trans (Nat.le_of_dvd (by omega) hsub) (by omega)
      ·
       have hsub:d∣x.1-x.2.1:=by
         have:v+x.1=(v+x.2.1)+(x.1-x.2.1):=by omega
         exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
       exact le_trans (Nat.le_of_dvd (by omega) hsub) (by omega)
     refine Finset.mem_biUnion.mpr ⟨d,Finset.mem_Icc.mpr ⟨by omega,hd_le_H⟩,mem_product.mpr ⟨mem_filter.mpr ⟨hj1_ioo,hd1⟩,mem_product.mpr ⟨mem_filter.mpr ⟨hj2_ioo,hd2⟩,mem_filter.mpr ⟨hj3_ioo,hd3⟩⟩⟩⟩
    have hcard1:(Bad1.card:E)<=∑ d∈Finset.Icc (D+1) H,((Md d).card:E)^3:=by
     have hnat:Bad1.card<=∑ d∈Finset.Icc (D+1) H,(Md d).card^3:=by
      calc
       Bad1.card<=((Finset.Icc (D+1) H).biUnion (fun d=>Md d×ˢMd d×ˢMd d)).card :=Finset.card_le_card hsub1
       _ <= ∑ d∈Finset.Icc (D+1) H,(Md d×ˢMd d×ˢMd d).card:=Finset.card_biUnion_le
       _ = ∑ d∈Finset.Icc (D+1) H,(Md d).card^3:=by
         apply sum_congr rfl;intro d _;simp only [Finset.card_product];ring
     have:(Bad1.card:E)<=((∑ d∈Finset.Icc (D+1) H,(Md d).card^3:ℕ):E):=by exact_mod_cast hnat
     simpa [Nat.cast_sum,Nat.cast_pow] using this
    calc
     (Bad1.card:E)<=∑ d∈Finset.Icc (D+1) H,(8*(H:E)^3*((1:E)/(d:E)^3)):=by
      refine hcard1.trans (sum_le_sum (fun d hd=>?_));have hd_bounds:=Finset.mem_Icc.mp hd;have hd_pos:0 < d:=by omega
      have hMd:=card_dvd_in_Ioo_le v H d hd_pos;have hdR_pos:(0:E) < (d:E):=by exact_mod_cast hd_pos
      have h1_le:(1:E)<=(H:E)/(d:E):=(one_le_div hdR_pos).mpr (by exact_mod_cast hd_bounds.2)
      have hMd2:((Md d).card:E)<=2*(H:E)/(d:E):=by
       have:2*(H:E)/(d:E)=2*((H:E)/(d:E)):=by ring
       linarith
      calc
       ((Md d).card:E)^3<=(2*(H:E)/(d:E))^3 :=pow_le_pow_left₀ (Nat.cast_nonneg _) hMd2 3
       _ = 8*(H:E)^3*((1:E)/(d:E)^3):=by ring
     _ = 8*(H:E)^3*∑ d∈Finset.Icc (D+1) H,(1:E)/(d:E)^3 :=(Finset.mul_sum _ _ _).symm
     _ <= 8*(H:E)^3*(1/(((D+1:ℕ):E)-1)^2) :=mul_le_mul_of_nonneg_left (sum_inv_cube_Icc_le (D+1) H (by omega)) (by positivity)
     _ = 8*(H:E)^3/(D:E)^2:=by push_cast;ring
     _ <= (L₀:E)^3/8:=hD_big
  let Bad2:=(Triples v).filter (fun x=>D' < Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1)))
  have hBad2_le:(Bad2.card:E)<=(L₀:E)^3/8:=by
    let Md:ℕ->Finset ℕ:=fun d=>(Finset.Ioo 0 H).filter (fun j=>d∣v+j)
    have hsub2:Bad2⊆(Finset.Icc (D'+1) H).biUnion (fun d=>Md d×ˢMd d×ˢAv v):=by
     intro x hx;rcases mem_filter.mp hx with ⟨hxT,hgtD'⟩;rcases mem_filter.mp hxT with ⟨hxP,h12,_,_⟩;have hx1:=(mem_product.mp hxP).1;have hx2:=(mem_product.mp (mem_product.mp hxP).2).1;have hx3:=(mem_product.mp (mem_product.mp hxP).2).2
     set d:=Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))
     have hq_dvd:∀ j∈Av v,qOf (v+j)∣v+j:=by
      intro j hj;have hm:=hminP_spec (v+j) (mem_filter.mp (hAv_sub v hv hj)).2;exact ⟨(minP (v+j))^2,(Nat.mul_div_cancel' hm.2.2.1).symm.trans (mul_comm _ _)⟩
     have hd1:d∣v+x.1:=(Nat.gcd_dvd_left _ _).trans (hq_dvd x.1 hx1);have hd2:d∣v+x.2.1:=(Nat.gcd_dvd_right _ _).trans (hq_dvd x.2.1 hx2);have hj1_ioo:=(mem_filter.mp (hAv_sub v hv hx1)).1;have hj2_ioo:=(mem_filter.mp (hAv_sub v hv hx2)).1
     have hd_le_H:d<=H:=by
      have hb1:=Finset.mem_Ioo.mp hj1_ioo;have hb2:=Finset.mem_Ioo.mp hj2_ioo;rcases lt_or_gt_of_ne h12 with hlt | hgt
      ·
       have hsub:d∣x.2.1-x.1:=by
         have:v+x.2.1=(v+x.1)+(x.2.1-x.1):=by omega
         exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
       exact le_trans (Nat.le_of_dvd (by omega) hsub) (by omega)
      ·
       have hsub:d∣x.1-x.2.1:=by
         have:v+x.1=(v+x.2.1)+(x.1-x.2.1):=by omega
         exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
       exact le_trans (Nat.le_of_dvd (by omega) hsub) (by omega)
     refine Finset.mem_biUnion.mpr ⟨d,Finset.mem_Icc.mpr ⟨by omega,hd_le_H⟩,mem_product.mpr ⟨mem_filter.mpr ⟨hj1_ioo,hd1⟩,mem_product.mpr ⟨mem_filter.mpr ⟨hj2_ioo,hd2⟩,hx3⟩⟩⟩
    have hcard2:(Bad2.card:E)<=∑ d∈Finset.Icc (D'+1) H,((Md d).card:E)^2*(L₀:E):=by
     have hnat:Bad2.card<=∑ d∈Finset.Icc (D'+1) H,(Md d).card^2*L₀:=by
      calc
       Bad2.card<=((Finset.Icc (D'+1) H).biUnion (fun d=>Md d×ˢMd d×ˢAv v)).card :=Finset.card_le_card hsub2
       _ <= ∑ d∈Finset.Icc (D'+1) H,(Md d×ˢMd d×ˢAv v).card:=Finset.card_biUnion_le
       _ = ∑ d∈Finset.Icc (D'+1) H,(Md d).card^2*L₀:=by
         apply sum_congr rfl;intro d _;simp only [Finset.card_product,hAv_card v hv];ring
     have:(Bad2.card:E)<=((∑ d∈Finset.Icc (D'+1) H,(Md d).card^2*L₀:ℕ):E):=by exact_mod_cast hnat
     simpa [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using this
    calc
     (Bad2.card:E)<=∑ d∈Finset.Icc (D'+1) H,(4*(L₀:E)*(H:E)^2*((1:E)/(d:E)^2)):=by
      refine hcard2.trans (sum_le_sum (fun d hd=>?_));have hd_bounds:=Finset.mem_Icc.mp hd;have hd_pos:0 < d:=by omega
      have hMd:=card_dvd_in_Ioo_le v H d hd_pos;have hdR_pos:(0:E) < (d:E):=by exact_mod_cast hd_pos
      have h1_le:(1:E)<=(H:E)/(d:E):=(one_le_div hdR_pos).mpr (by exact_mod_cast hd_bounds.2)
      have hMd2:((Md d).card:E)<=2*(H:E)/(d:E):=by
       have:2*(H:E)/(d:E)=2*((H:E)/(d:E)):=by ring
       linarith
      calc
       ((Md d).card:E)^2*(L₀:E)<=(2*(H:E)/(d:E))^2*(L₀:E) :=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hMd2 2) (Nat.cast_nonneg L₀)
       _ = 4*(L₀:E)*(H:E)^2*((1:E)/(d:E)^2):=by ring
     _ = 4*(L₀:E)*(H:E)^2*∑ d∈Finset.Icc (D'+1) H,(1:E)/(d:E)^2 :=(Finset.mul_sum _ _ _).symm
     _ <= 4*(L₀:E)*(H:E)^2*(1/(((D'+1:ℕ):E)-1)) :=mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (D'+1) H (by omega)) (by positivity)
     _ = 4*(L₀:E)*(H:E)^2/(D':E):=by push_cast;ring
     _ <= (L₀:E)^3/8:=hD'_big
  have hcov:Triples v⊆Good v∪(Bad1∪Bad2):=by
    intro x hx
    by_cases h1:Nat.gcd (Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))) (qOf (v+x.2.2))<=D
    ·
     by_cases h2:Nat.gcd (qOf (v+x.1)) (qOf (v+x.2.1))<=D'
     · exact Finset.mem_union_left _ (mem_filter.mpr ⟨hx,h1,h2⟩)
     · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_filter.mpr ⟨hx,by omega⟩))
  have hcard_cov:(Triples v).card<=(Good v).card+Bad1.card+Bad2.card:=by
    calc
     (Triples v).card<=(Good v∪(Bad1∪Bad2)).card:=Finset.card_le_card hcov
     _ <= (Good v).card+(Bad1∪Bad2).card:=Finset.card_union_le _ _
     _ <= (Good v).card+(Bad1.card+Bad2.card):=Nat.add_le_add_left (Finset.card_union_le _ _) _
     _ = (Good v).card+Bad1.card+Bad2.card:=by omega
  have hcast_cov:((Triples v).card:E)<=((Good v).card:E)+(Bad1.card:E)+(Bad2.card:E):=by exact_mod_cast hcard_cov
  linarith
 let Pairs:Finset (ℕ × (ℕ × ℕ × ℕ)):=B.biUnion (fun v=>(Good v).image (fun x=>(v,x)))
 have hPairs_lb:(B.card:E)*((L₀:E)^3/4)<=(Pairs.card:E):=by
  have hcard_eq:Pairs.card=∑ v∈B,(Good v).card:=by
    rw [card_biUnion]
    ·
     apply sum_congr rfl;intro v _;exact Finset.card_image_of_injective _ (fun a b h=>by simpa using h)
    ·
     intro v1 _ v2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro p hp1 hp2;rcases Finset.mem_image.mp hp1 with ⟨x1,_,rfl⟩;rcases Finset.mem_image.mp hp2 with ⟨x2,_,h⟩;exact hne (congrArg Prod.fst h).symm
  rw [hcard_eq,Nat.cast_sum]
  calc
    (B.card:E)*((L₀:E)^3/4)=∑ _v∈B,((L₀:E)^3/4):=by simp
    _ <= ∑ v∈B,((Good v).card:E):=sum_le_sum hGood_lb
 let AllSext:Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=(PrimeTriples P).biUnion (fun t=>(sextupleFiber N H P D D' t).image (fun q=>(t,q)))
 have hAllSext_card:AllSext.card=sextupleCount N H P D D':=by
  unfold sextupleCount;rw [card_biUnion]
  ·
    apply sum_congr rfl;intro t _;exact Finset.card_image_of_injective _ (fun a b h=>by simpa using h)
  ·
    intro t1 _ t2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro w hw1 hw2;rcases Finset.mem_image.mp hw1 with ⟨q1,_,rfl⟩;rcases Finset.mem_image.mp hw2 with ⟨q2,_,h⟩;exact hne (congrArg Prod.fst h).symm
 let Φ:(ℕ × (ℕ × ℕ × ℕ))->((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)):=fun vx =>
  let v:=vx.1;let x:=vx.2
  ((minP (v+x.1),minP (v+x.2.1),minP (v+x.2.2)),(qOf (v+x.1),qOf (v+x.2.1),qOf (v+x.2.2)))
 have hΦ_mem:∀ vx∈Pairs,Φ vx∈AllSext:=by
  intro vx hvx;rcases Finset.mem_biUnion.mp hvx with ⟨v,hvB,hximg⟩;rcases Finset.mem_image.mp hximg with ⟨x,hxGood,rfl⟩;rcases mem_filter.mp hxGood with ⟨hxT,hgcd3,hgcd2⟩;rcases mem_filter.mp hxT with ⟨hxP,h12,h13,h23⟩;have hx1:=(mem_product.mp hxP).1
  have hx2:=(mem_product.mp (mem_product.mp hxP).2).1;have hx3:=(mem_product.mp (mem_product.mp hxP).2).2;have hm1:=hminP_spec (v+x.1) (mem_filter.mp (hAv_sub v hvB hx1)).2;have hm2:=hminP_spec (v+x.2.1) (mem_filter.mp (hAv_sub v hvB hx2)).2
  have hm3:=hminP_spec (v+x.2.2) (mem_filter.mp (hAv_sub v hvB hx3)).2;have hp12:=hminP_inj v hvB x.1 hx1 x.2.1 hx2 h12;have hp13:=hminP_inj v hvB x.1 hx1 x.2.2 hx3 h13;have hp23:=hminP_inj v hvB x.2.1 hx2 x.2.2 hx3 h23
  have ht_mem:(minP (v+x.1),minP (v+x.2.1),minP (v+x.2.2))∈PrimeTriples P := mem_filter.mpr ⟨mem_product.mpr ⟨hm1.1,mem_product.mpr ⟨hm2.1,hm3.1⟩⟩,hm1.2.1,hm2.2.1,hm3.2.1,hp12,hp13,hp23⟩;refine Finset.mem_biUnion.mpr ⟨_,ht_mem,Finset.mem_image.mpr ⟨_,?_,rfl⟩⟩
  have hv_lt:v < N:=(Finset.mem_Ico.mp (mem_filter.mp hvB).1).2;have hj1:=Finset.mem_Ioo.mp (mem_filter.mp (hAv_sub v hvB hx1)).1;have hj2:=Finset.mem_Ioo.mp (mem_filter.mp (hAv_sub v hvB hx2)).1
  have hj3:=Finset.mem_Ioo.mp (mem_filter.mp (hAv_sub v hvB hx3)).1;have heq1:(minP (v+x.1))^2*qOf (v+x.1)=v+x.1:=Nat.mul_div_cancel' hm1.2.2.1;have heq2:(minP (v+x.2.1))^2*qOf (v+x.2.1)=v+x.2.1:=Nat.mul_div_cancel' hm2.2.2.1
  have heq3:(minP (v+x.2.2))^2*qOf (v+x.2.2)=v+x.2.2:=Nat.mul_div_cancel' hm3.2.2.1
  have hq_range:∀ (p q j:ℕ),P<=p->0 < j->j < H->p^2*q=v+j → q∈Finset.Icc 1 (2*N/P^2):=by
    intro p q j hp hj0 hjH heq
    have hq1:1<=q:=by
     by_contra h0;push Not at h0
     have hq0:q=0:=Nat.lt_one_iff.mp h0;rw [hq0,mul_zero] at heq;omega
    have hP2_pos:0 < P^2:=by omega
    have hP2_le:P^2*q<=2*N:=by
     have h1:P^2*q<=p^2*q:=Nat.mul_le_mul_right q (Nat.pow_le_pow_left hp 2);omega
    have hq_le:q<=2*N/P^2:=(Nat.le_div_iff_mul_le hP2_pos).mpr (by rw [mul_comm];exact hP2_le);exact Finset.mem_Icc.mpr ⟨hq1,hq_le⟩
  unfold sextupleFiber;simp only [mem_filter,mem_product]
  refine ⟨⟨hq_range _ _ _ (Finset.mem_Ico.mp hm1.1).1 hj1.1 hj1.2 heq1,hq_range _ _ _ (Finset.mem_Ico.mp hm2.1).1 hj2.1 hj2.2 heq2,hq_range _ _ _ (Finset.mem_Ico.mp hm3.1).1 hj3.1 hj3.2 heq3⟩,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,hgcd3,hgcd2⟩
  ·
    have h1:((minP (v+x.1):ℤ)^2*(qOf (v+x.1):ℤ))=(v:ℤ)+(x.1:ℤ):=by exact_mod_cast heq1
    have h3:((minP (v+x.2.2):ℤ)^2*(qOf (v+x.2.2):ℤ))=(v:ℤ)+(x.2.2:ℤ):=by exact_mod_cast heq3
    rw [h1,h3,abs_lt];omega
  ·
    have h2:((minP (v+x.2.1):ℤ)^2*(qOf (v+x.2.1):ℤ))=(v:ℤ)+(x.2.1:ℤ):=by exact_mod_cast heq2
    have h3:((minP (v+x.2.2):ℤ)^2*(qOf (v+x.2.2):ℤ))=(v:ℤ)+(x.2.2:ℤ):=by exact_mod_cast heq3
    rw [h2,h3,abs_lt];omega
  ·
    have h1:((minP (v+x.1):ℤ)^2*(qOf (v+x.1):ℤ))=(v:ℤ)+(x.1:ℤ):=by exact_mod_cast heq1
    have h2:((minP (v+x.2.1):ℤ)^2*(qOf (v+x.2.1):ℤ))=(v:ℤ)+(x.2.1:ℤ):=by exact_mod_cast heq2
    rw [h1,h2,abs_lt];omega
  · rwa [heq1]
  · rwa [heq2]
  · rwa [heq3]
 have hfib_le:∀ w∈AllSext,(Pairs.filter (fun vx=>Φ vx=w)).card<=H:=by
  intro w _;let F:=Pairs.filter (fun vx=>Φ vx=w)
  have hinj:Set.InjOn (fun vx:ℕ × (ℕ × ℕ × ℕ)=>vx.2.1) F:=by
    intro a ha b hb heq;have ha_fl:=mem_filter.mp ha;have hb_fl:=mem_filter.mp hb;have hΦeq:Φ a=Φ b:=ha_fl.2.trans hb_fl.2.symm
    have extract_eq:∀ vx∈Pairs,(minP (vx.1+vx.2.1))^2*qOf (vx.1+vx.2.1)=vx.1+vx.2.1 ∧ (minP (vx.1+vx.2.2.1))^2*qOf (vx.1+vx.2.2.1)=vx.1+vx.2.2.1 ∧ (minP (vx.1+vx.2.2.2))^2*qOf (vx.1+vx.2.2.2)=vx.1+vx.2.2.2:=by
     intro vx hvx;rcases Finset.mem_biUnion.mp hvx with ⟨v,hvB,hximg⟩;rcases Finset.mem_image.mp hximg with ⟨x,hxGood,rfl⟩;have hxP:=(mem_filter.mp (mem_filter.mp hxGood).1).1;have hx1:=(mem_product.mp hxP).1;have hx2:=(mem_product.mp (mem_product.mp hxP).2).1
     have hx3:=(mem_product.mp (mem_product.mp hxP).2).2;have hm1:=hminP_spec (v+x.1) (mem_filter.mp (hAv_sub v hvB hx1)).2;have hm2:=hminP_spec (v+x.2.1) (mem_filter.mp (hAv_sub v hvB hx2)).2
     have hm3:=hminP_spec (v+x.2.2) (mem_filter.mp (hAv_sub v hvB hx3)).2;exact ⟨Nat.mul_div_cancel' hm1.2.2.1,Nat.mul_div_cancel' hm2.2.2.1,Nat.mul_div_cancel' hm3.2.2.1⟩
    have ha_eq:=extract_eq a ha_fl.1;have hb_eq:=extract_eq b hb_fl.1;dsimp only [Φ] at hΦeq;simp only [Prod.mk.injEq] at hΦeq;have h1:a.1+a.2.1=b.1+b.2.1:=by rw [← ha_eq.1,← hb_eq.1,hΦeq.1.1,hΦeq.2.1]
    have h2:a.1+a.2.2.1=b.1+b.2.2.1:=by rw [← ha_eq.2.1,← hb_eq.2.1,hΦeq.1.2.1,hΦeq.2.2.1]
    have h3:a.1+a.2.2.2=b.1+b.2.2.2:=by rw [← ha_eq.2.2,← hb_eq.2.2,hΦeq.1.2.2,hΦeq.2.2.2]
    dsimp only at heq;rcases a with ⟨va,xa1,xa2,xa3⟩;rcases b with ⟨vb,xb1,xb2,xb3⟩;simp only [Prod.mk.injEq] at h1 h2 h3 heq ⊢;omega
  have hsub_ioo:F.image (fun vx=>vx.2.1)⊆Finset.Ioo 0 H:=by
    intro j hj;rcases Finset.mem_image.mp hj with ⟨vx,hvx,rfl⟩;rcases Finset.mem_biUnion.mp (mem_filter.mp hvx).1 with ⟨v,hvB,hximg⟩;rcases Finset.mem_image.mp hximg with ⟨x,hxGood,rfl⟩;have hx1:=(mem_product.mp (mem_filter.mp (mem_filter.mp hxGood).1).1).1
    exact (mem_filter.mp (hAv_sub v hvB hx1)).1
  calc
    F.card=(F.image (fun vx=>vx.2.1)).card:=(Finset.card_image_iff.mpr hinj).symm
    _ <= (Finset.Ioo 0 H).card:=Finset.card_le_card hsub_ioo
    _ = H-1:=Nat.card_Ioo 0 H
    _ <= H:=Nat.sub_le H 1
 have hPairs_ub:(Pairs.card:E)<=(sextupleCount N H P D D':E)*(H:E):=by
  have hpart:Pairs.card=∑ w∈AllSext,(Pairs.filter (fun vx=>Φ vx=w)).card:=by
    rw [← card_biUnion]
    ·
     congr 1;ext vx;simp only [Finset.mem_biUnion,mem_filter];constructor
     · intro h;exact ⟨Φ vx,hΦ_mem vx h,h,rfl⟩
     · rintro ⟨_,_,h,_⟩;exact h
    ·
     intro w1 _ w2 _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro vx h1 h2;exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hnat:Pairs.card<=AllSext.card*H:=by
    rw [hpart]
    calc
     _ <= ∑ _w∈AllSext,H:=sum_le_sum hfib_le
     _ = AllSext.card*H:=by simp
  rw [hAllSext_card] at hnat;exact_mod_cast hnat
 have hcomb:(B.card:E)*((L₀:E)^3/4)<=(sextupleCount N H P D D':E)*(H:E) :=hPairs_lb.trans hPairs_ub;have hL₀_pos:(0:E) < (L₀:E):=by exact_mod_cast (show 0 < L₀ by omega)
 have h4:(B.card:E)*(L₀:E)^3<=4*(H:E)*(sextupleCount N H P D D':E):=by linarith
 have hdiv:(B.card:E)<=(4*(H:E)*(sextupleCount N H P D D':E))/(L₀:E)^3 :=(le_div_iff₀ (pow_pos hL₀_pos 3)).mpr h4;have hrew:(4*(H:E)*(sextupleCount N H P D D':E))/(L₀:E)^3 = 4*(H:E)/(L₀:E)^3*(sextupleCount N H P D D':E):=by ring
 linarith
end
end Sextuple

section ElementaryCRT
open Filter Finset Classical
open scoped Topology BigOperators

/-- Number of integers in Icc 1 H whose shift by v is divisible by d > 0 is at most H / d + 1. -/
private lemma card_filter_dvd_add_le (v H d : ℕ) (_hd : 0 < d) :
    ((Icc 1 H).filter (fun j => d ∣ v + j)).card ≤ H / d + 1 := by
  set S := (Icc 1 H).filter (fun j => d ∣ v + j)
  by_cases hne : S.Nonempty
  · let j0 := S.min' hne
    have hj0_mem : j0 ∈ S := min'_mem S hne
    have hj0_dvd : d ∣ v + j0 := (mem_filter.mp hj0_mem).2
    have hcard : S.card ≤ (range (H / d + 1)).card := by
      refine card_le_card_of_injOn (fun j => (j - j0) / d) ?_ ?_
      · intro j hj
        have hj_le : j ≤ H := (mem_Icc.mp (mem_filter.mp hj).1).2
        have hsub : j - j0 ≤ H := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro j1 hj1 j2 hj2 heq
        dsimp only at heq
        have hj1_dvd : d ∣ v + j1 := (mem_filter.mp hj1).2
        have hj2_dvd : d ∣ v + j2 := (mem_filter.mp hj2).2
        have hle1 : j0 ≤ j1 := min'_le S j1 hj1
        have hle2 : j0 ≤ j2 := min'_le S j2 hj2
        have hd1 : d ∣ j1 - j0 := by
          have hsub : (v + j1) - (v + j0) = j1 - j0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hj1_dvd hj0_dvd
        have hd2 : d ∣ j2 - j0 := by
          have hsub : (v + j2) - (v + j0) = j2 - j0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hj2_dvd hj0_dvd
        have h1 : j1 - j0 = d * ((j1 - j0) / d) := (Nat.mul_div_cancel' hd1).symm
        have h2 : j2 - j0 = d * ((j2 - j0) / d) := (Nat.mul_div_cancel' hd2).symm
        have hdiff : j1 - j0 = j2 - j0 := by rw [h1, h2, heq]
        omega
    simpa [card_range] using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Telescoping bound on the sum of 1/n^2 over Icc (P + 1) M for P >= 1. -/
private lemma sum_inv_sq_Icc_le (P M : ℕ) (hP : 1 ≤ P) :
    ∑ n ∈ Icc (P + 1) M, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (P : ℚ) := by
  have htel : ∀ K : ℕ, P ≤ K →
      ∑ n ∈ Icc (P + 1) K, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) =
        1 / (P : ℚ) - 1 / (K : ℚ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      by_cases hk : P ≤ k
      · have hIcc : Icc (P + 1) (k + 1) = insert (k + 1) (Icc (P + 1) k) := by
          ext n
          simp only [mem_Icc, mem_insert]
          omega
        have hnot : k + 1 ∉ Icc (P + 1) k := by simp
        rw [hIcc, sum_insert hnot, ih hk]
        push_cast
        ring
      · have hkeq : k + 1 = P := by omega
        have hemp : Icc (P + 1) (k + 1) = ∅ := by
          ext n
          simp only [mem_Icc, notMem_empty, iff_false]
          omega
        rw [hemp, sum_empty, hkeq, sub_self]
  by_cases hPM : P ≤ M
  · have hterm : ∀ n ∈ Icc (P + 1) M,
        (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / ((n : ℚ) - 1) - 1 / (n : ℚ) := by
      intro n hn
      have hn2 : 2 ≤ n := by
        have := (mem_Icc.mp hn).1
        omega
      have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
      have hnm_pos : (0 : ℚ) < (n : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
        linarith
      rw [div_sub_div _ _ hnm_pos.ne' hn_pos.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc
      ∑ n ∈ Icc (P + 1) M, (1 : ℚ) / (n : ℚ) ^ 2
          ≤ ∑ n ∈ Icc (P + 1) M, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) := sum_le_sum hterm
      _ = 1 / (P : ℚ) - 1 / (M : ℚ) := htel M hPM
      _ ≤ 1 / (P : ℚ) := by
        have hM_nonneg : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
        linarith
  · have hemp : Icc (P + 1) M = ∅ := by
      ext n
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    positivity

/-- Telescoping bound in R for the sum of 1/n^2 over Ioo P B when P >= 1. -/
private lemma sum_inv_sq_Ioo_real_le (P B : ℕ) (hP : 1 ≤ P) :
    ∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  have hsub : Ioo P B ⊆ Icc (P + 1) B := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioo.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hq : ∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (P : ℚ) := by
    calc
      ∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2
          ≤ ∑ n ∈ Icc (P + 1) B, (1 : ℚ) / (n : ℚ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 / (P : ℚ) := sum_inv_sq_Icc_le P B hP
  have hqr : ((∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2 : ℚ) : ℝ) ≤ ((1 / (P : ℚ) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hq
  simpa using hqr

/-- Elementary prime reciprocal square sum bound: sum over primes <= R of 1/p^2 is at most 1/2. -/
private lemma sum_inv_sq_primes_le_half (R : ℕ) :
    ∑ p ∈ (Icc 1 R).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 2 := by
  let S := (Icc 1 R).filter Nat.Prime
  have hsplit := sum_filter_add_sum_filter_not S (fun p => p ≤ 23)
    (fun p => (1 : ℚ) / (p : ℚ) ^ 2)
  have hsmall_sub : S.filter (fun p => p ≤ 23) ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
    have h23 : (Icc 1 23).filter Nat.Prime = ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
      decide
    rw [← h23]
    intro p hp
    have hpS := (mem_filter.mp hp).1
    have hp23 := (mem_filter.mp hp).2
    have hp1 := (mem_Icc.mp (mem_filter.mp hpS).1).1
    have hprime := (mem_filter.mp hpS).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, hp23⟩, hprime⟩
  have hbig_sub : S.filter (fun p => ¬ p ≤ 23) ⊆ Icc 24 (max R 24) := by
    intro p hp
    have hpS := (mem_filter.mp hp).1
    have hpgt := (mem_filter.mp hp).2
    have hpR := (mem_Icc.mp (mem_filter.mp hpS).1).2
    exact mem_Icc.mpr ⟨by omega, le_trans hpR (le_max_left R 24)⟩
  have h1 : ∑ p ∈ S.filter (fun p => p ≤ 23), (1 : ℚ) / (p : ℚ) ^ 2 ≤
      ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hsmall_sub (fun _ _ _ => by positivity)
  have h2 : ∑ p ∈ S.filter (fun p => ¬ p ≤ 23), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (23 : ℚ) := by
    calc
      ∑ p ∈ S.filter (fun p => ¬ p ≤ 23), (1 : ℚ) / (p : ℚ) ^ 2
          ≤ ∑ n ∈ Icc 24 (max R 24), (1 : ℚ) / (n : ℚ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hbig_sub (fun _ _ _ => by positivity)
      _ ≤ 1 / (23 : ℚ) := sum_inv_sq_Icc_le 23 (max R 24) (by decide)
  have hnum :
      (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2) +
        1 / (23 : ℚ) ≤ 1 / 2 := by
    norm_num
  linarith

/-- Chebyshev prime count bound on one dyadic block [2^j, 2^(j+1)) via primorial_le_four_pow. -/
private lemma prime_block_card (j : ℕ) :
    ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card * j ≤ 4 * 2 ^ j := by
  let B := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (B.card * j) = ∏ _p ∈ B, 2 ^ j := by rw [prod_const, ← pow_mul, mul_comm]
    _ ≤ ∏ p ∈ B, p := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1)
    _ ≤ ∏ p ∈ (range (2 ^ (j + 1) + 1)).filter Nat.Prime, p := by
        refine prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.one_le)
        intro p hp
        have hlt := (mem_Ico.mp (mem_filter.mp hp).1).2
        have hpr := (mem_filter.mp hp).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩
    _ = primorial (2 ^ (j + 1)) := rfl
    _ ≤ 4 ^ (2 ^ (j + 1)) := primorial_le_four_pow _
    _ = 2 ^ (4 * 2 ^ j) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ 2 j]
        congr 1
        ring

/-- Inductive dyadic sum bound for Chebyshev prime blocks. -/
private lemma dyadic_sum_bound (J : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ Icc 1 J, (4 * (2 : ℚ) ^ j) / (j : ℚ) ≤ 16 * (2 : ℚ) ^ J / (J : ℚ) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    have hIcc : Icc 1 1 = {1} := by decide
    rw [hIcc, sum_singleton]
    norm_num
  | succ k hk ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, sum_insert hnot]
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : Icc 1 1 = {1} := by decide
      rw [h1, sum_singleton]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hstep :
          4 * (2 : ℚ) ^ (k + 1) / ((k + 1 : ℕ) : ℚ) + 16 * (2 : ℚ) ^ k / (k : ℚ) ≤
            16 * (2 : ℚ) ^ (k + 1) / ((k + 1 : ℕ) : ℚ) := by
        have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
        have hk1_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
        have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
        have hk2q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
        rw [pow_succ]
        have hdiff :
            16 * ((2 : ℚ) ^ k * 2) / ((k + 1 : ℕ) : ℚ) -
              (4 * ((2 : ℚ) ^ k * 2) / ((k + 1 : ℕ) : ℚ) + 16 * (2 : ℚ) ^ k / (k : ℚ)) =
            (2 : ℚ) ^ k * (8 * (k : ℚ) - 16) / ((k : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
          push_cast
          field_simp
          ring
        have hnonneg :
            (0 : ℚ) ≤ (2 : ℚ) ^ k * (8 * (k : ℚ) - 16) / ((k : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
          apply div_nonneg
          · exact mul_nonneg h2k_pos.le (by linarith)
          · positivity
        linarith
      linarith

/-- Chebyshev upper bound on pi(P0) for P0 >= 2. -/
private lemma prime_count_le (P₀ : ℕ) (hP₀ : 2 ≤ P₀) :
    ((Icc 1 P₀).filter Nat.Prime).card * Nat.log 2 P₀ ≤ 16 * P₀ := by
  let J := Nat.log 2 P₀
  have hJ1 : 1 ≤ J := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hP₀)
  have hsub : (Icc 1 P₀).filter Nat.Prime ⊆
      (Icc 1 J).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have hp_le : p ≤ P₀ := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hlog1 : 1 ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hprime.two_le)
    have hlogJ : Nat.log 2 p ≤ J := Nat.log_mono_right hp_le
    refine mem_biUnion.mpr ⟨Nat.log 2 p, mem_Icc.mpr ⟨hlog1, hlogJ⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hprime.ne_zero,
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) p⟩, hprime⟩
  have hcard_nat : ((Icc 1 P₀).filter Nat.Prime).card ≤
      ∑ j ∈ Icc 1 J, ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcard_q : (((Icc 1 P₀).filter Nat.Prime).card : ℚ) ≤ 16 * (2 : ℚ) ^ J / (J : ℚ) := by
    calc
      (((Icc 1 P₀).filter Nat.Prime).card : ℚ)
          ≤ ∑ j ∈ Icc 1 J, (((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℚ) := by
            exact_mod_cast hcard_nat
      _ ≤ ∑ j ∈ Icc 1 J, (4 * (2 : ℚ) ^ j) / (j : ℚ) := by
            apply sum_le_sum
            intro j hj
            have hj_pos : (0 : ℚ) < (j : ℚ) := by
              have : 1 ≤ j := (mem_Icc.mp hj).1
              positivity
            rw [le_div_iff₀ hj_pos]
            exact_mod_cast prime_block_card j
      _ ≤ 16 * (2 : ℚ) ^ J / (J : ℚ) := dyadic_sum_bound J hJ1
  have hJ_pos : (0 : ℚ) < (J : ℚ) := by positivity
  have hmul_q : (((Icc 1 P₀).filter Nat.Prime).card : ℚ) * (J : ℚ) ≤ 16 * (2 : ℚ) ^ J :=
    (le_div_iff₀ hJ_pos).mp hcard_q
  have hpow_le : (2 : ℚ) ^ J ≤ (P₀ : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hfin_q : (((Icc 1 P₀).filter Nat.Prime).card : ℚ) * (J : ℚ) ≤ 16 * (P₀ : ℚ) :=
    hmul_q.trans (by linarith)
  exact_mod_cast hfin_q

/-- Elementary quadratic-vs-exponential inequality (j + 1)^2 <= 4 * 2^j for all j. -/
private lemma sq_succ_le_four_mul_pow2 : ∀ j : ℕ, (j + 1) ^ 2 ≤ 4 * 2 ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> norm_num
    · have hk3 : 3 ≤ k := by omega
      have hstep : (k + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
      calc
        (k + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := hstep
        _ ≤ 2 * (4 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Any positive integer satisfying n < A * (log2 n + 1) with A >= 1 is below 16 * A^2. -/
private lemma smooth_lt_sixteen_sq {A n : ℕ} (hA : 1 ≤ A) (hn : 1 ≤ n)
    (h : n < A * (Nat.log 2 n + 1)) : n < 16 * A ^ 2 := by
  by_contra hle
  have hge : 16 * A ^ 2 ≤ n := Nat.le_of_not_lt hle
  let j := Nat.log 2 n
  have hlt_pow : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hpow_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h8A : 8 * A ^ 2 ≤ 2 ^ j := by
    rw [pow_succ] at hlt_pow
    omega
  have hsq : 2 * (A * (j + 1)) ^ 2 ≤ n ^ 2 := by
    calc
      2 * (A * (j + 1)) ^ 2 = 2 * A ^ 2 * (j + 1) ^ 2 := by ring
      _ ≤ 2 * A ^ 2 * (4 * 2 ^ j) := Nat.mul_le_mul_left _ (sq_succ_le_four_mul_pow2 j)
      _ = (8 * A ^ 2) * 2 ^ j := by ring
      _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ h8A
      _ = (2 ^ j) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hpow_le 2
  have hle_sq : (A * (j + 1)) ^ 2 ≤ n ^ 2 := by omega
  have hle_lin : A * (j + 1) ≤ n := by nlinarith
  exact Nat.not_lt_of_ge hle_lin h

/-- Small-prime coverage bound: for log2 H >= 2568 and P0 = 20 * H, primes <= P0 cover <= 3*H/4. -/
private lemma small_prime_cover_le (v H : ℕ) (hlogH : 2568 ≤ Nat.log 2 H) :
    4 * ((Icc 1 H).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ 20 * H ∧ p ^ 2 ∣ v + j)).card ≤
      3 * H := by
  let P₀ := 20 * H
  let R := Nat.sqrt H
  let S := (Icc 1 H).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ P₀ ∧ p ^ 2 ∣ v + j)
  let S1 := ((Icc 1 R).filter Nat.Prime).biUnion
    (fun p => (Icc 1 H).filter (fun j => p ^ 2 ∣ v + j))
  let S2 := ((Icc (R + 1) P₀).filter Nat.Prime).biUnion
    (fun p => (Icc 1 H).filter (fun j => p ^ 2 ∣ v + j))
  have hH_pos : 0 < H := by
    by_contra h0
    have hHz : H = 0 := by omega
    rw [hHz, Nat.log_zero_right] at hlogH
    omega
  have hsub : S ⊆ S1 ∪ S2 := by
    intro j hj
    have hjIcc : j ∈ Icc 1 H := (mem_filter.mp hj).1
    obtain ⟨p, hp, hpP₀, hdvd⟩ := (mem_filter.mp hj).2
    by_cases hpR : p ≤ R
    · exact mem_union_left S2 (mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hp.one_le, hpR⟩, hp⟩, mem_filter.mpr ⟨hjIcc, hdvd⟩⟩)
    · exact mem_union_right S1 (mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, hpP₀⟩, hp⟩, mem_filter.mpr ⟨hjIcc, hdvd⟩⟩)
  have hS_le : S.card ≤ S1.card + S2.card := (card_le_card hsub).trans (card_union_le S1 S2)
  have hH256 : 256 ≤ H := by
    calc
      256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ Nat.log 2 H := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ H := Nat.pow_log_le_self 2 hH_pos.ne'
  have h16R : 16 * R ≤ H := by
    have hRsq : R * R ≤ H := Nat.sqrt_le H
    have hsq : (16 * R) ^ 2 ≤ H ^ 2 := by nlinarith
    nlinarith
  have hS1_q : (S1.card : ℚ) ≤ (9 / 16 : ℚ) * (H : ℚ) := by
    have hbi : S1.card ≤ ∑ p ∈ (Icc 1 R).filter Nat.Prime,
        ((Icc 1 H).filter (fun j => p ^ 2 ∣ v + j)).card := card_biUnion_le
    have hbi2 : S1.card ≤ ∑ p ∈ (Icc 1 R).filter Nat.Prime, (H / p ^ 2 + 1) := by
      refine hbi.trans (sum_le_sum fun p hp => ?_)
      exact card_filter_dvd_add_le v H (p ^ 2) (pow_pos (mem_filter.mp hp).2.pos 2)
    have hcard_R : ((Icc 1 R).filter Nat.Prime).card ≤ R := by
      calc
        ((Icc 1 R).filter Nat.Prime).card ≤ (Icc 1 R).card := card_filter_le _ _
        _ = R := by simp
    have h16R_q : (R : ℚ) ≤ (1 / 16 : ℚ) * (H : ℚ) := by
      have : (16 : ℚ) * (R : ℚ) ≤ (H : ℚ) := by exact_mod_cast h16R
      linarith
    calc
      (S1.card : ℚ)
          ≤ ∑ p ∈ (Icc 1 R).filter Nat.Prime, ((H / p ^ 2 : ℕ) + (1 : ℚ)) := by
            exact_mod_cast hbi2
      _ ≤ ∑ p ∈ (Icc 1 R).filter Nat.Prime, ((H : ℚ) / (p : ℚ) ^ 2 + 1) := by
            apply sum_le_sum
            intro p hp
            have hdiv : ((H / p ^ 2 : ℕ) : ℚ) ≤ (H : ℚ) / (p : ℚ) ^ 2 := by
              have hp2 : (0 : ℚ) < (p : ℚ) ^ 2 := by
                have := (mem_filter.mp hp).2.pos
                positivity
              rw [le_div_iff₀ hp2]
              exact_mod_cast Nat.div_mul_le_self H (p ^ 2)
            linarith
      _ = (H : ℚ) * (∑ p ∈ (Icc 1 R).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2) +
            (((Icc 1 R).filter Nat.Prime).card : ℚ) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
            congr 1
            apply sum_congr rfl
            intro p _
            ring
      _ ≤ (H : ℚ) * (1 / 2) + (R : ℚ) := by
            have h1 := mul_le_mul_of_nonneg_left (sum_inv_sq_primes_le_half R)
              (show (0 : ℚ) ≤ (H : ℚ) by positivity)
            have h2 : (((Icc 1 R).filter Nat.Prime).card : ℚ) ≤ (R : ℚ) := by
              exact_mod_cast hcard_R
            linarith
      _ ≤ (9 / 16 : ℚ) * (H : ℚ) := by linarith
  have hS2_nat : 8 * S2.card ≤ H := by
    have hbi : S2.card ≤ ∑ p ∈ (Icc (R + 1) P₀).filter Nat.Prime,
        ((Icc 1 H).filter (fun j => p ^ 2 ∣ v + j)).card := card_biUnion_le
    have hbi1 : S2.card ≤ ∑ _p ∈ (Icc (R + 1) P₀).filter Nat.Prime, 1 := by
      refine hbi.trans (sum_le_sum fun p hp => ?_)
      have hp_gt : R + 1 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hH_lt : H < p ^ 2 := by
        have h1 : H < (R + 1) * (R + 1) := Nat.lt_succ_sqrt H
        have h2 : (R + 1) * (R + 1) ≤ p * p := Nat.mul_le_mul hp_gt hp_gt
        have h3 : p * p = p ^ 2 := by ring
        omega
      have hdiv0 : H / p ^ 2 = 0 := Nat.div_eq_of_lt hH_lt
      have hbd := card_filter_dvd_add_le v H (p ^ 2) (pow_pos (mem_filter.mp hp).2.pos 2)
      omega
    have hS2_pi : S2.card ≤ ((Icc 1 P₀).filter Nat.Prime).card := by
      have hsub2 : (Icc (R + 1) P₀).filter Nat.Prime ⊆ (Icc 1 P₀).filter Nat.Prime := by
        intro p hp
        have h1 := mem_Icc.mp (mem_filter.mp hp).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h1.2⟩, (mem_filter.mp hp).2⟩
      calc
        S2.card ≤ ((Icc (R + 1) P₀).filter Nat.Prime).card := by simpa using hbi1
        _ ≤ ((Icc 1 P₀).filter Nat.Prime).card := card_le_card hsub2
    have hlog_ge : 2568 ≤ Nat.log 2 P₀ :=
      hlogH.trans (Nat.log_mono_right (by dsimp [P₀]; omega))
    have hP₀_2 : 2 ≤ P₀ := by dsimp [P₀]; omega
    have hcheb := prime_count_le P₀ hP₀_2
    have hmul : S2.card * 2560 ≤ 16 * P₀ := by
      calc
        S2.card * 2560 ≤ ((Icc 1 P₀).filter Nat.Prime).card * Nat.log 2 P₀ :=
          Nat.mul_le_mul hS2_pi (by omega)
        _ ≤ 16 * P₀ := hcheb
    dsimp [P₀] at hmul
    omega
  have h16S_q : (16 : ℚ) * (S.card : ℚ) ≤ (12 : ℚ) * (H : ℚ) := by
    have hS_q : (S.card : ℚ) ≤ (S1.card : ℚ) + (S2.card : ℚ) := by exact_mod_cast hS_le
    have hS2_q : (8 : ℚ) * (S2.card : ℚ) ≤ (H : ℚ) := by exact_mod_cast hS2_nat
    linarith
  have h4S_q : (4 : ℚ) * (S.card : ℚ) ≤ (3 : ℚ) * (H : ℚ) := by linarith
  exact_mod_cast h4S_q

/-- Cardinality of injective functions Fin r -> s equals s.card.descFactorial r. -/
private lemma card_filter_injective_piFinset {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) (s : Finset α),
      ((Fintype.piFinset (fun _ : Fin r => s)).filter Function.Injective).card =
        s.card.descFactorial r := by
  intro r
  induction r with
  | zero =>
    intro s
    have hcard : ((Fintype.piFinset (fun _ : Fin 0 => s)).filter Function.Injective).card = 1 := by
      have heq : (Fintype.piFinset (fun _ : Fin 0 => s)).filter Function.Injective =
          {Fin.elim0} := by
        ext f
        simp only [mem_filter, Fintype.mem_piFinset, mem_singleton]
        constructor
        · intro _
          ext i
          exact Fin.elim0 i
        · rintro rfl
          exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      rw [heq, card_singleton]
    simpa using hcard
  | succ r ih =>
    intro s
    let LHS := (Fintype.piFinset (fun _ : Fin (r + 1) => s)).filter Function.Injective
    let RHS := s.sigma (fun x =>
      (Fintype.piFinset (fun _ : Fin r => s.erase x)).filter Function.Injective)
    have hbij : LHS.card = RHS.card := by
      refine card_bij (fun f _ => ⟨f 0, fun i : Fin r => f i.succ⟩) ?_ ?_ ?_
      · intro f hf
        have hf_pi : ∀ i : Fin (r + 1), f i ∈ s :=
          Fintype.mem_piFinset.mp (mem_filter.mp hf).1
        have hf_inj : Function.Injective f := (mem_filter.mp hf).2
        refine mem_sigma.mpr ⟨hf_pi 0, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
        · intro i
          refine mem_erase.mpr ⟨?_, hf_pi i.succ⟩
          intro heq
          have := hf_inj heq
          exact Fin.succ_ne_zero i this
        · intro i j hij
          exact Fin.succ_injective r (hf_inj hij)
      · intro f1 _ f2 _ heq
        have h0 : f1 0 = f2 0 := congrArg Sigma.fst heq
        have htail : (fun i : Fin r => f1 i.succ) = (fun i : Fin r => f2 i.succ) := by
          simpa using (Sigma.mk.inj_iff.mp heq).2
        ext i
        refine Fin.cases h0 (fun j => congrFun htail j) i
      · intro p hp
        rcases p with ⟨x, g⟩
        have hx : x ∈ s := (mem_sigma.mp hp).1
        have hg_mem := (mem_sigma.mp hp).2
        have hg_pi : ∀ i : Fin r, g i ∈ s.erase x :=
          Fintype.mem_piFinset.mp (mem_filter.mp hg_mem).1
        have hg_inj : Function.Injective g := (mem_filter.mp hg_mem).2
        refine ⟨Fin.cons x g, ?_, ?_⟩
        · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
          · intro i
            refine Fin.cases hx (fun j => (mem_erase.mp (hg_pi j)).2) i
          · intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j' =>
                exfalso
                exact (mem_erase.mp (hg_pi j')).1 (by simpa using hij.symm)
            | succ i' =>
              cases j using Fin.cases with
              | zero =>
                exfalso
                exact (mem_erase.mp (hg_pi i')).1 (by simpa using hij)
              | succ j' =>
                exact congrArg Fin.succ (hg_inj (by simpa using hij))
        · simp
    rw [hbij, card_sigma]
    have hsum : ∑ x ∈ s,
        ((Fintype.piFinset (fun _ : Fin r => s.erase x)).filter Function.Injective).card =
        ∑ _x ∈ s, (s.card - 1).descFactorial r := by
      apply sum_congr rfl
      intro x hx
      rw [ih (s.erase x), card_erase_of_mem hx]
    rw [hsum, sum_const, smul_eq_mul]
    cases hs : s.card with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_descFactorial_succ]
    | succ n =>
      simpa [Nat.succ_sub_one] using (Nat.succ_descFactorial_succ n r).symm

/-- Generalized falling factorial comparison: H <= K * c and K^2 * r <= H implies
    H.descFactorial r <= (K + 1)^r * c.descFactorial r and 0 < c.descFactorial r. -/
private lemma descFactorial_le_pow_mul (H c r K : ℕ) (hK : 1 ≤ K)
    (hKc : H ≤ K * c) (hbig : K ^ 2 * r ≤ H) :
    H.descFactorial r ≤ (K + 1) ^ r * c.descFactorial r ∧ 0 < c.descFactorial r := by
  have hKr_le_c : K * r ≤ c := by
    have h1 : K * (K * r) ≤ K * c := by
      calc
        K * (K * r) = K ^ 2 * r := by ring
        _ ≤ H := hbig
        _ ≤ K * c := hKc
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have haux : ∀ t : ℕ, t ≤ r →
      H.descFactorial t ≤ (K + 1) ^ t * c.descFactorial t ∧ 0 < c.descFactorial t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro htr
      obtain ⟨hle, hpos⟩ := ih (by omega)
      have hKt_le_c : K * t ≤ c := by
        calc
          K * t ≤ K * r := Nat.mul_le_mul_left K (by omega)
          _ ≤ c := hKr_le_c
      have hct_pos : 0 < c - t := by
        have ht_lt_c : t < c := by
          have : 1 * (t + 1) ≤ K * r := Nat.mul_le_mul hK (by omega)
          omega
        omega
      have hfactor : H - t ≤ (K + 1) * (c - t) := by
        have ht_le_c : t ≤ c := by omega
        have ht_le_H : t ≤ H := by
          have : 1 * r ≤ K ^ 2 * r := Nat.mul_le_mul_right r (Nat.one_le_pow 2 K hK)
          omega
        zify [ht_le_c, ht_le_H]
        nlinarith
      constructor
      · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
        calc
          (H - t) * H.descFactorial t
              ≤ ((K + 1) * (c - t)) * ((K + 1) ^ t * c.descFactorial t) :=
                Nat.mul_le_mul hfactor hle
          _ = (K + 1) ^ t * (K + 1) * ((c - t) * c.descFactorial t) := by ring
      · rw [Nat.descFactorial_succ]
        exact Nat.mul_pos hct_pos hpos
  exact haux r le_rfl

/-- Product of pairwise coprime natural numbers divides a common multiple. -/
private lemma nat_prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (d : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ d) :
    (∏ i ∈ s, f i) ∣ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j) :=
      fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hdvd_s : ∀ i ∈ s, f i ∣ d := fun i hi => hdvd i (mem_insert_of_mem hi)
    have hprod_dvd : (∏ i ∈ s, f i) ∣ d := ih hcop_s hdvd_s
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      exact hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s)) hprod_dvd

/-- CRT fiber bound: elements v in range N solving simultaneous prime-square congruences. -/
private lemma crt_fiber_card_le {r N : ℕ} (j : Fin r → ℕ) (p : Fin r → ℕ)
    (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ((range N).filter (fun v => ∀ i : Fin r, (p i) ^ 2 ∣ v + j i)).card ≤
      N / (∏ i : Fin r, (p i) ^ 2) + 1 := by
  let M := ∏ i : Fin r, (p i) ^ 2
  have hMpos : 0 < M := prod_pos fun i _ => pow_pos (hprime i).pos 2
  set F := (range N).filter (fun v => ∀ i : Fin r, (p i) ^ 2 ∣ v + j i)
  by_cases hne : F.Nonempty
  · let v0 := F.min' hne
    have hv0_mem : v0 ∈ F := min'_mem F hne
    have hv0_dvd : ∀ i : Fin r, (p i) ^ 2 ∣ v0 + j i := (mem_filter.mp hv0_mem).2
    have hcard : F.card ≤ (range (N / M + 1)).card := by
      refine card_le_card_of_injOn (fun v => (v - v0) / M) ?_ ?_
      · intro v hv
        have hv_lt : v < N := mem_range.mp (mem_filter.mp hv).1
        have hsub : v - v0 ≤ N := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro v1 hv1 v2 hv2 heq
        dsimp only at heq
        have hle1 : v0 ≤ v1 := min'_le F v1 hv1
        have hle2 : v0 ≤ v2 := min'_le F v2 hv2
        have hv1_dvd : ∀ i : Fin r, (p i) ^ 2 ∣ v1 + j i := (mem_filter.mp hv1).2
        have hv2_dvd : ∀ i : Fin r, (p i) ^ 2 ∣ v2 + j i := (mem_filter.mp hv2).2
        have hcop : ∀ i ∈ (univ : Finset (Fin r)), ∀ l ∈ (univ : Finset (Fin r)),
            i ≠ l → Nat.Coprime ((p i) ^ 2) ((p l) ^ 2) := by
          intro i _ l _ hil
          exact ((Nat.coprime_primes (hprime i) (hprime l)).mpr (fun h => hil (hinj h))).pow 2 2
        have hM1 : M ∣ v1 - v0 := by
          refine nat_prod_dvd_of_pairwise_coprime univ (fun i => (p i) ^ 2) (v1 - v0) hcop ?_
          intro i _
          have hsub : (v1 + j i) - (v0 + j i) = v1 - v0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub (hv1_dvd i) (hv0_dvd i)
        have hM2 : M ∣ v2 - v0 := by
          refine nat_prod_dvd_of_pairwise_coprime univ (fun i => (p i) ^ 2) (v2 - v0) hcop ?_
          intro i _
          have hsub : (v2 + j i) - (v0 + j i) = v2 - v0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub (hv2_dvd i) (hv0_dvd i)
        have h1 : v1 - v0 = M * ((v1 - v0) / M) := (Nat.mul_div_cancel' hM1).symm
        have h2 : v2 - v0 = M * ((v2 - v0) / M) := (Nat.mul_div_cancel' hM2).symm
        have hdiff : v1 - v0 = v2 - v0 := by rw [h1, h2, heq]
        omega
    simpa [card_range] using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Abstract r-tuple double-counting CRT bound with general ratio K. -/
private lemma double_count_crt_bound (r N H P₀ B M c K : ℕ)
    (W S : Finset ℕ)
    (hK : 1 ≤ K)
    (hB_pos : 1 ≤ B)
    (hH_lt_P₀ : H < P₀)
    (hKc : H ≤ K * c)
    (hbig : K ^ 2 * r ≤ H)
    (hW_prime : ∀ p ∈ W, p.Prime ∧ P₀ < p)
    (hW_card : W.card ≤ M)
    (hW_inv : ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B : ℝ))
    (hS_sub : S ⊆ range N)
    (hSv_card : ∀ v ∈ S,
      c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)).card) :
    (S.card : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) ^ r * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := by
  let Sv (v : ℕ) : Finset ℕ := (Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)
  let wit (v j : ℕ) : ℕ :=
    if h : ∃ p ∈ W, p ^ 2 ∣ v + j then Classical.choose h else 0
  have hwit_spec : ∀ v j, j ∈ Sv v → wit v j ∈ W ∧ (wit v j) ^ 2 ∣ v + j := by
    intro v j hj
    have hex : ∃ p ∈ W, p ^ 2 ∣ v + j := (mem_filter.mp hj).2
    simpa [wit, hex] using Classical.choose_spec hex
  have hwit_inj : ∀ v j1 j2, j1 ∈ Sv v → j2 ∈ Sv v → wit v j1 = wit v j2 → j1 = j2 := by
    intro v j1 j2 hj1 hj2 heq
    have h1 := hwit_spec v j1 hj1
    have h2 := hwit_spec v j2 hj2
    rw [heq] at h1
    set p := wit v j2
    have hp_gt : P₀ < p := (hW_prime p h2.1).2
    have hj1_Icc := mem_Icc.mp (mem_filter.mp hj1).1
    have hj2_Icc := mem_Icc.mp (mem_filter.mp hj2).1
    have hH_lt_p2 : H < p ^ 2 := by
      have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ^ 2 ∣ j2 - j1 := by
        have hsub : (v + j2) - (v + j1) = j2 - j1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub h2.2 h1.2
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hdvd : p ^ 2 ∣ j1 - j2 := by
        have hsub : (v + j1) - (v + j2) = j1 - j2 := by omega
        rw [← hsub]
        exact Nat.dvd_sub h1.2 h2.2
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  let InjJ := (Fintype.piFinset (fun _ : Fin r => Icc 1 H)).filter Function.Injective
  let InjJv (v : ℕ) := (Fintype.piFinset (fun _ : Fin r => Sv v)).filter Function.Injective
  let InjW := (Fintype.piFinset (fun _ : Fin r => W)).filter Function.Injective
  let Fiber (j p : Fin r → ℕ) := (range N).filter (fun v => ∀ i : Fin r, (p i) ^ 2 ∣ v + j i)
  let LHS := S.sigma InjJv
  let RHS := InjJ.sigma (fun j => InjW.sigma (fun p => Fiber j p))
  have hcount : LHS.card ≤ RHS.card := by
    refine card_le_card_of_injOn (fun x => ⟨x.2, ⟨fun i => wit x.1 (x.2 i), x.1⟩⟩) ?_ ?_
    · rintro ⟨v, j⟩ hmem
      have hv : v ∈ S := (mem_sigma.mp hmem).1
      have hj_mem : j ∈ InjJv v := (mem_sigma.mp hmem).2
      have hj_pi : ∀ i : Fin r, j i ∈ Sv v :=
        Fintype.mem_piFinset.mp (mem_filter.mp hj_mem).1
      have hj_inj : Function.Injective j := (mem_filter.mp hj_mem).2
      refine mem_sigma.mpr ⟨?_, mem_sigma.mpr ⟨?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (fun i => (mem_filter.mp (hj_pi i)).1), hj_inj⟩
      · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (fun i => (hwit_spec v (j i) (hj_pi i)).1), ?_⟩
        intro i1 i2 heq
        exact hj_inj (hwit_inj v (j i1) (j i2) (hj_pi i1) (hj_pi i2) heq)
      · exact mem_filter.mpr ⟨hS_sub hv, fun i => (hwit_spec v (j i) (hj_pi i)).2⟩
    · rintro ⟨v1, j1⟩ _ ⟨v2, j2⟩ _ heq
      have hj : j1 = j2 := congrArg Sigma.fst heq
      have hv : v1 = v2 := congrArg (fun z => z.2.2) heq
      cases hj
      cases hv
      rfl
  have hLHS_lb : S.card * c.descFactorial r ≤ LHS.card := by
    rw [card_sigma]
    calc
      S.card * c.descFactorial r = ∑ _v ∈ S, c.descFactorial r := by
        rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S, (InjJv v).card := by
        apply sum_le_sum
        intro v hv
        rw [card_filter_injective_piFinset r (Sv v)]
        exact Nat.descFactorial_le r (hSv_card v hv)
  have hRHS_ub : (RHS.card : ℝ) ≤
      (H.descFactorial r : ℝ) * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := by
    have hsigma : RHS.card = ∑ j ∈ InjJ, ∑ p ∈ InjW, (Fiber j p).card := by
      simp only [RHS, card_sigma]
    have hInjJ_card : InjJ.card = H.descFactorial r := by
      rw [card_filter_injective_piFinset r (Icc 1 H), Nat.card_Icc]
      simp
    have hinner : ∀ j ∈ InjJ,
        (∑ p ∈ InjW, ((Fiber j p).card : ℝ)) ≤
          (N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r := by
      intro j _
      have hterm : ∀ p ∈ InjW,
          ((Fiber j p).card : ℝ) ≤
            (N : ℝ) * (∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) + 1 := by
        intro p hp
        have hp_pi : ∀ i : Fin r, p i ∈ W :=
          Fintype.mem_piFinset.mp (mem_filter.mp hp).1
        have hp_inj : Function.Injective p := (mem_filter.mp hp).2
        have hp_prime : ∀ i : Fin r, (p i).Prime :=
          fun i => (hW_prime (p i) (hp_pi i)).1
        have hcrt := crt_fiber_card_le (N := N) j p hp_prime hp_inj
        have hcrt_r : ((Fiber j p).card : ℝ) ≤
            ((N / (∏ i : Fin r, (p i) ^ 2) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hcrt
        have hM_pos : (0 : ℝ) < (∏ i : Fin r, ((p i : ℝ) ^ 2)) :=
          prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hp_prime i).pos) 2
        have hdiv_le : ((N / (∏ i : Fin r, (p i) ^ 2) : ℕ) : ℝ) ≤
            (N : ℝ) / (∏ i : Fin r, ((p i : ℝ) ^ 2)) := by
          rw [le_div_iff₀ hM_pos]
          have h1 : (N / (∏ i : Fin r, (p i) ^ 2)) * (∏ i : Fin r, (p i) ^ 2) ≤ N :=
            Nat.div_mul_le_self N _
          exact_mod_cast h1
        have hprod_eq : (N : ℝ) / (∏ i : Fin r, ((p i : ℝ) ^ 2)) =
            (N : ℝ) * (∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) := by
          rw [div_eq_mul_inv, ← prod_inv_distrib]
          congr 1
          apply prod_congr rfl
          intro i _
          ring
        linarith
      calc
        ∑ p ∈ InjW, ((Fiber j p).card : ℝ)
            ≤ ∑ p ∈ InjW, ((N : ℝ) * (∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) + 1) :=
              sum_le_sum hterm
        _ = (N : ℝ) * (∑ p ∈ InjW, ∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) + (InjW.card : ℝ) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (N : ℝ) * (∑ p ∈ Fintype.piFinset (fun _ : Fin r => W),
              ∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) +
              ((Fintype.piFinset (fun _ : Fin r => W)).card : ℝ) := by
              have h1 : (∑ p ∈ InjW, ∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) ≤
                  ∑ p ∈ Fintype.piFinset (fun _ : Fin r => W),
                    ∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2 :=
                sum_le_sum_of_subset_of_nonneg
                  (filter_subset Function.Injective (Fintype.piFinset (fun _ : Fin r => W)))
                  (fun p _ _ => prod_nonneg fun i _ => by positivity)
              have h2 : (InjW.card : ℝ) ≤ ((Fintype.piFinset (fun _ : Fin r => W)).card : ℝ) :=
                Nat.cast_le.mpr (card_filter_le _ _)
              have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
              linarith
        _ = (N : ℝ) * (∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2) ^ r + (W.card : ℝ) ^ r := by
              have hsp := Finset.sum_pow' (s := W) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) (n := r)
              rw [← hsp, Fintype.card_piFinset_const, Nat.cast_pow]
        _ ≤ (N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r := by
              have h1 : (∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2) ^ r ≤ (1 / (B : ℝ)) ^ r :=
                pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hW_inv r
              have h2 : (W.card : ℝ) ^ r ≤ (M : ℝ) ^ r :=
                pow_le_pow_left₀ (Nat.cast_nonneg W.card) (Nat.cast_le.mpr hW_card) r
              have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
              linarith
    rw [hsigma, Nat.cast_sum]
    calc
      ∑ j ∈ InjJ, ((∑ p ∈ InjW, (Fiber j p).card : ℕ) : ℝ)
          = ∑ j ∈ InjJ, ∑ p ∈ InjW, ((Fiber j p).card : ℝ) := by
            apply sum_congr rfl
            intro j _
            rw [Nat.cast_sum]
      _ ≤ ∑ _j ∈ InjJ, ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) :=
            sum_le_sum hinner
      _ = (InjJ.card : ℝ) * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := by
            rw [sum_const, nsmul_eq_mul]
      _ = (H.descFactorial r : ℝ) * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := by
            rw [hInjJ_card]
  obtain ⟨hdesc_le, hc_pos⟩ := descFactorial_le_pow_mul H c r K hK hKc hbig
  have hc_pos_r : (0 : ℝ) < (c.descFactorial r : ℝ) := Nat.cast_pos.mpr hc_pos
  have h1 : (S.card : ℝ) * (c.descFactorial r : ℝ) ≤ (RHS.card : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (hLHS_lb.trans hcount)
  have h2 : (H.descFactorial r : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ r * (c.descFactorial r : ℝ) := by
    have h2' := Nat.cast_le (α := ℝ).mpr hdesc_le
    simpa only [Nat.cast_mul, Nat.cast_pow] using h2'
  have hnn : (0 : ℝ) ≤ (N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r := by positivity
  have h3 : (S.card : ℝ) * (c.descFactorial r : ℝ) ≤
      (((K + 1 : ℕ) : ℝ) ^ r * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r)) *
        (c.descFactorial r : ℝ) := by
    calc
      (S.card : ℝ) * (c.descFactorial r : ℝ)
          ≤ (H.descFactorial r : ℝ) *
              ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := h1.trans hRHS_ub
      _ ≤ (((K + 1 : ℕ) : ℝ) ^ r * (c.descFactorial r : ℝ)) *
              ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_right h2 hnn
      _ = (((K + 1 : ℕ) : ℝ) ^ r * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r)) *
            (c.descFactorial r : ℝ) := by ring
  exact le_of_mul_le_mul_right h3 hc_pos_r

/-- Zero-error r = 1 double-counting bound for primes p > B. -/
private lemma top_bucket_bound (N H B c K : ℕ)
    (W S : Finset ℕ)
    (hB_pos : 1 ≤ B)
    (hc_pos : 0 < c)
    (hKc : H ≤ K * c)
    (hW_pos : ∀ p ∈ W, 0 < p)
    (hW_inv : ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B : ℝ))
    (hS_sub : S ⊆ range N)
    (hSv_card : ∀ v ∈ S,
      c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)).card) :
    (S.card : ℝ) ≤ (K : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ) := by
  let Sv (v : ℕ) : Finset ℕ := (Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)
  let wit (v j : ℕ) : ℕ :=
    if h : ∃ p ∈ W, p ^ 2 ∣ v + j then Classical.choose h else 0
  have hwit_spec : ∀ v j, j ∈ Sv v → wit v j ∈ W ∧ (wit v j) ^ 2 ∣ v + j := by
    intro v j hj
    have hex : ∃ p ∈ W, p ^ 2 ∣ v + j := (mem_filter.mp hj).2
    simpa [wit, hex] using Classical.choose_spec hex
  let Fiber (j p : ℕ) := (range N).filter (fun v => p ^ 2 ∣ v + j)
  let LHS := S.sigma Sv
  let RHS := (Icc 1 H).sigma (fun j => W.sigma (fun p => Fiber j p))
  have hcount : LHS.card ≤ RHS.card := by
    refine card_le_card_of_injOn (fun x => ⟨x.2, ⟨wit x.1 x.2, x.1⟩⟩) ?_ ?_
    · rintro ⟨v, j⟩ hmem
      have hv : v ∈ S := (mem_sigma.mp hmem).1
      have hj : j ∈ Sv v := (mem_sigma.mp hmem).2
      have hspec := hwit_spec v j hj
      refine mem_sigma.mpr ⟨(mem_filter.mp hj).1, mem_sigma.mpr ⟨hspec.1, ?_⟩⟩
      exact mem_filter.mpr ⟨hS_sub hv, hspec.2⟩
    · rintro ⟨v1, j1⟩ _ ⟨v2, j2⟩ _ heq
      have hj : j1 = j2 := congrArg Sigma.fst heq
      have hv : v1 = v2 := congrArg (fun z => z.2.2) heq
      cases hj
      cases hv
      rfl
  have hLHS : S.card * c ≤ LHS.card := by
    rw [card_sigma]
    calc
      S.card * c = ∑ _v ∈ S, c := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S, (Sv v).card := sum_le_sum hSv_card
  have hfiber_le : ∀ j ∈ Icc 1 H, ∀ p ∈ W, (Fiber j p).card ≤ (N + H) / p ^ 2 := by
    intro j hj p hp
    have hj_pos : 1 ≤ j := (mem_Icc.mp hj).1
    have hj_le : j ≤ H := (mem_Icc.mp hj).2
    have hp2_pos : 0 < p ^ 2 := pow_pos (hW_pos p hp) 2
    have hcard : (Fiber j p).card ≤ (range ((N + H) / p ^ 2)).card := by
      refine card_le_card_of_injOn (fun v => (v + j) / p ^ 2 - 1) ?_ ?_
      · intro v hv
        have hv_lt : v < N := mem_range.mp (mem_filter.mp hv).1
        have hdvd : p ^ 2 ∣ v + j := (mem_filter.mp hv).2
        have hq_pos : 1 ≤ (v + j) / p ^ 2 := by
          have : 0 < (v + j) / p ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp2_pos
          omega
        have hq_le : (v + j) / p ^ 2 ≤ (N + H) / p ^ 2 :=
          Nat.div_le_div_right (by omega)
        exact mem_range.mpr (by dsimp only; omega)
      · intro v1 hv1 v2 hv2 heq
        dsimp only at heq
        have hdvd1 : p ^ 2 ∣ v1 + j := (mem_filter.mp hv1).2
        have hdvd2 : p ^ 2 ∣ v2 + j := (mem_filter.mp hv2).2
        have hq1_pos : 1 ≤ (v1 + j) / p ^ 2 := by
          have : 0 < (v1 + j) / p ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd1) hp2_pos
          omega
        have hq2_pos : 1 ≤ (v2 + j) / p ^ 2 := by
          have : 0 < (v2 + j) / p ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd2) hp2_pos
          omega
        have hq_eq : (v1 + j) / p ^ 2 = (v2 + j) / p ^ 2 := by omega
        have h1 : v1 + j = p ^ 2 * ((v1 + j) / p ^ 2) := (Nat.mul_div_cancel' hdvd1).symm
        have h2 : v2 + j = p ^ 2 * ((v2 + j) / p ^ 2) := (Nat.mul_div_cancel' hdvd2).symm
        rw [hq_eq] at h1
        omega
    simpa [card_range] using hcard
  have hRHS_r : (RHS.card : ℝ) ≤ (H : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ) := by
    have hsigma : RHS.card = ∑ j ∈ Icc 1 H, ∑ p ∈ W, (Fiber j p).card := by
      simp only [RHS, card_sigma]
    have hinner : ∀ j ∈ Icc 1 H,
        (∑ p ∈ W, ((Fiber j p).card : ℝ)) ≤ ((N + H : ℕ) : ℝ) / (B : ℝ) := by
      intro j hj
      calc
        ∑ p ∈ W, ((Fiber j p).card : ℝ)
            ≤ ∑ p ∈ W, (((N + H) / p ^ 2 : ℕ) : ℝ) := by
              apply sum_le_sum
              intro p hp
              exact_mod_cast hfiber_le j hj p hp
        _ ≤ ∑ p ∈ W, ((N + H : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              apply sum_le_sum
              intro p hp
              have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (hW_pos p hp)) 2
              have hdiv : (((N + H) / p ^ 2 : ℕ) : ℝ) ≤ ((N + H : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
                rw [le_div_iff₀ hp2]
                exact_mod_cast Nat.div_mul_le_self (N + H) (p ^ 2)
              simpa [div_eq_mul_inv] using hdiv
        _ = ((N + H : ℕ) : ℝ) * ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [← mul_sum]
        _ ≤ ((N + H : ℕ) : ℝ) * (1 / (B : ℝ)) :=
              mul_le_mul_of_nonneg_left hW_inv (Nat.cast_nonneg _)
        _ = ((N + H : ℕ) : ℝ) / (B : ℝ) := by ring
    rw [hsigma, Nat.cast_sum]
    calc
      ∑ j ∈ Icc 1 H, ((∑ p ∈ W, (Fiber j p).card : ℕ) : ℝ)
          = ∑ j ∈ Icc 1 H, ∑ p ∈ W, ((Fiber j p).card : ℝ) := by
            apply sum_congr rfl
            intro j _
            rw [Nat.cast_sum]
      _ ≤ ∑ _j ∈ Icc 1 H, (((N + H : ℕ) : ℝ) / (B : ℝ)) := sum_le_sum hinner
      _ = ((Icc 1 H).card : ℝ) * (((N + H : ℕ) : ℝ) / (B : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
      _ = (H : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ) := by
            rw [Nat.card_Icc]
            simp [mul_div_assoc]
  have h1 : (S.card : ℝ) * (c : ℝ) ≤ (H : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ) := by
    have hnat : (S.card : ℝ) * (c : ℝ) ≤ (RHS.card : ℝ) := by
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (hLHS.trans hcount)
    exact hnat.trans hRHS_r
  have hH_le : (H : ℝ) ≤ (K : ℝ) * (c : ℝ) := by exact_mod_cast hKc
  have hnn : (0 : ℝ) ≤ ((N + H : ℕ) : ℝ) / (B : ℝ) := by positivity
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have h2 : (S.card : ℝ) * (c : ℝ) ≤
      ((K : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ)) * (c : ℝ) := by
    calc
      (S.card : ℝ) * (c : ℝ)
          ≤ (H : ℝ) * (((N + H : ℕ) : ℝ) / (B : ℝ)) := by simpa [mul_div_assoc] using h1
      _ ≤ ((K : ℝ) * (c : ℝ)) * (((N + H : ℕ) : ℝ) / (B : ℝ)) :=
            mul_le_mul_of_nonneg_right hH_le hnn
      _ = ((K : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ)) * (c : ℝ) := by ring
  exact le_of_mul_le_mul_right h2 hc_pos_r


/-- Elementary exponential dominance: n <= 2 ^ (n / 100 + 8) for all n. -/
private lemma nat_le_two_pow_div100 (n : ℕ) : n ≤ 2 ^ (n / 100 + 8) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 200
    · have h1 : n ≤ 2 ^ 8 := by omega
      exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
    · have hge : 200 ≤ n := Nat.le_of_not_lt hlt
      have hih : n - 100 ≤ 2 ^ ((n - 100) / 100 + 8) := ih (n - 100) (by omega)
      have hdiv : n / 100 + 8 = ((n - 100) / 100 + 8) + 1 := by omega
      rw [hdiv, pow_succ]
      omega

/-- No power of 2 with exponent >= 2 is prime. -/
private lemma two_pow_not_prime {n : ℕ} (hn : 2 ≤ n) : ¬ (2 ^ n).Prime := by
  intro hp
  have hdvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2
  · omega
  · have h4 : 4 ≤ 2 ^ n :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
    omega

/-- Covering of (B(m), B(3)] by consecutive intervals (B(r), B(r - 1)] for r in Icc 4 m. -/
private lemma exists_mid_bucket4 {m : ℕ} (hm : 4 ≤ m) (B : ℕ → ℕ) {p : ℕ}
    (hlo : B m < p) (hhi : p ≤ B 3) :
    ∃ r ∈ Icc 4 m, B r < p ∧ p ≤ B (r - 1) := by
  have haux : ∀ n : ℕ, 4 ≤ n → B n < p → p ≤ B 3 →
      ∃ r ∈ Icc 4 n, B r < p ∧ p ≤ B (r - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro h4 h3
      exact ⟨4, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, h4, h3⟩
    | succ n hn ih =>
      intro hlo' hhi'
      by_cases hmid : p ≤ B n
      · exact ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, hlo', by simpa using hmid⟩
      · obtain ⟨r, hr, h1, h2⟩ := ih (Nat.lt_of_not_le hmid) hhi'
        have hrb := mem_Icc.mp hr
        exact ⟨r, mem_Icc.mpr ⟨hrb.1, by omega⟩, h1, h2⟩
  exact haux m hm hlo hhi

/-- Pigeonhole helper: m * ((c0 + m - 1) / m - 1) < c0 when m >= 1 and quotient >= 1. -/
private lemma mul_pred_div_lt_m (c₀ m : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ (c₀ + m - 1) / m) :
    m * ((c₀ + m - 1) / m - 1) < c₀ := by
  have hdm := Nat.div_add_mod (c₀ + m - 1) m
  have hmod : (c₀ + m - 1) % m < m := Nat.mod_lt _ (by omega)
  have h1 : m * ((c₀ + m - 1) / m - 1) + m = m * ((c₀ + m - 1) / m) := by
    rw [← mul_add_one, Nat.sub_add_cancel hc]
  omega


/-- Elementary monotonicity inversion for Nat powers. -/
private lemma nat_le_of_pow_le {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  have hpow : b ^ n < a ^ n := Nat.pow_lt_pow_left (Nat.lt_of_not_le hlt) hn
  omega

/-- Scale threshold K0 m for the sharp sextuple-sieve and multi-bucket CRT regime. -/
def K0 (m : ℕ) : ℕ := 2 ^ 85 + 2 ^ 30 * m ^ 10

/-- Tight prime-shell split exponent sVal m k between W_mid3 and W_sex. -/
private def sVal (m k : ℕ) : ℕ :=
  (m * k + 2) / 3 + 10 + 3 * m + 2 * (Nat.log 2 (k + 1) + 1)

/-- Unified sharp lower-bound predicate for m = 3, m = 4, and m >= 5. -/
def SharpLB (m k : ℕ) (x : ℝ) : Prop :=
  (m = 3 → 2 ^ (19 * k) * (k + 1) ^ 45 ≤ ⌊x⌋₊ ^ 3) ∧
  (m = 4 → 2 ^ (28 * k) ≤ ⌊x⌋₊ ^ 3) ∧
  (5 ≤ m → 2 ^ ((3 * m - 3) * k) * (k + 1) ^ 21 ≤ ⌊x⌋₊)

private lemma K0_ge_pow85 {m k : ℕ} (hk : K0 m ≤ k) : 2 ^ 85 ≤ k := by
  dsimp [K0] at hk
  exact le_trans (Nat.le_add_right _ _) hk

private lemma K0_ge_m10 {m k : ℕ} (hk : K0 m ≤ k) : 2 ^ 30 * m ^ 10 ≤ k := by
  dsimp [K0] at hk
  exact le_trans (Nat.le_add_left _ _) hk

private lemma K0_ge_pow20 {m k : ℕ} (hk : K0 m ≤ k) : 2 ^ 20 ≤ k :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 20 ≤ 85)) (K0_ge_pow85 hk)

private lemma K0_ge_2600 {m k : ℕ} (_hm : 3 ≤ m) (hk : K0 m ≤ k) : 2600 + 100 * m ≤ k := by
  have h1 : 2600 ≤ 2 ^ 85 :=
    le_trans (by norm_num : 2600 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by norm_num : 12 ≤ 85))
  have h2 : 100 * m ≤ 2 ^ 30 * m ^ 10 := by
    have hm10 : m ≤ m ^ 10 := Nat.le_self_pow (by norm_num : 10 ≠ 0) m
    exact Nat.mul_le_mul (by norm_num : 100 ≤ 2 ^ 30) hm10
  dsimp [K0] at hk
  exact le_trans (Nat.add_le_add h1 h2) hk

private lemma pow_k_le_two_pow_k {k d : ℕ} (hk : 2 ^ 20 ≤ k) (hd : d ≤ 90) :
    k ^ d ≤ 2 ^ k := by
  have h1 : k ≤ 2 ^ (k / 100 + 8) := nat_le_two_pow_div100 k
  have h2 : k ^ d ≤ 2 ^ (d * (k / 100 + 8)) := by
    calc
      k ^ d ≤ (2 ^ (k / 100 + 8)) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ (d * (k / 100 + 8)) := by rw [← pow_mul, mul_comm]
  have hexp : d * (k / 100 + 8) ≤ k := by
    have h90 : d * (k / 100 + 8) ≤ 90 * (k / 100 + 8) := Nat.mul_le_mul_right _ hd
    have hk_num : 1048576 ≤ k := le_trans (by norm_num : 1048576 ≤ 2 ^ 20) hk
    omega
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) hexp)

private lemma log_succ_le_div100 (k : ℕ) : Nat.log 2 (k + 1) ≤ (k + 1) / 100 + 8 := by
  calc
    Nat.log 2 (k + 1) ≤ Nat.log 2 (2 ^ ((k + 1) / 100 + 8)) :=
      Nat.log_mono_right (nat_le_two_pow_div100 (k + 1))
    _ = (k + 1) / 100 + 8 := Nat.log_pow (by norm_num : 1 < 2) _

private lemma sVal_ge_k {m k : ℕ} (hm : 3 ≤ m) : k ≤ sVal m k := by
  dsimp [sVal]
  have h3k : k * 3 ≤ m * k + 2 := by nlinarith
  have hdiv : k ≤ (m * k + 2) / 3 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr h3k
  omega

private lemma sVal_lt_mk {m k : ℕ} (hm : 3 ≤ m) (hk : K0 m ≤ k) : sVal m k < m * k := by
  have h2600 := K0_ge_2600 hm hk
  have hlog := log_succ_le_div100 k
  have hdiv : 3 * ((m * k + 2) / 3) ≤ m * k + 2 := Nat.mul_div_le (m * k + 2) 3
  have hdiv100 : 100 * ((k + 1) / 100) ≤ k + 1 := Nat.mul_div_le (k + 1) 100
  have hmk_ge : 3 * k ≤ m * k := Nat.mul_le_mul_right k hm
  have h3s : 3 * sVal m k < 3 * (m * k) := by
    dsimp [sVal]
    nlinarith
  omega

private lemma sharpLB_cube_pow {m k : ℕ} {x : ℝ} (_hm : 3 ≤ m) (hLB : SharpLB m k x) :
    (m = 3 → 2 ^ (19 * k) ≤ ⌊x⌋₊ ^ 3) ∧
    (m = 4 → 2 ^ (28 * k) ≤ ⌊x⌋₊ ^ 3) ∧
    (5 ≤ m → 2 ^ ((9 * m - 9) * k) ≤ ⌊x⌋₊ ^ 3) := by
  refine ⟨fun hm3 => ?_, hLB.2.1, fun hm5 => ?_⟩
  · have h1 := hLB.1 hm3
    have hpos : 1 ≤ (k + 1) ^ 45 := Nat.one_le_pow _ _ (by omega)
    exact le_trans (Nat.le_mul_of_pos_right _ hpos) h1
  · have h1 := hLB.2.2 hm5
    have hpos : 1 ≤ (k + 1) ^ 21 := Nat.one_le_pow _ _ (by omega)
    have hle : 2 ^ ((3 * m - 3) * k) ≤ ⌊x⌋₊ :=
      le_trans (Nat.le_mul_of_pos_right _ hpos) h1
    have hcube := Nat.pow_le_pow_left hle 3
    rw [← pow_mul] at hcube
    have hexp : (3 * m - 3) * k * 3 = (9 * m - 9) * k := by
      zify [show 3 ≤ 3 * m by omega, show 9 ≤ 9 * m by omega]
      ring
    rwa [hexp] at hcube

private lemma sharpLB_ge_m2 {m k : ℕ} {x : ℝ} (hm : 3 ≤ m) (hLB : SharpLB m k x) :
    2 ^ ((m + 2) * k) ≤ ⌊x⌋₊ := by
  apply nat_le_of_pow_le (by norm_num : 3 ≠ 0)
  rw [← pow_mul]
  have hcube := sharpLB_cube_pow hm hLB
  by_cases hm3 : m = 3
  · subst hm3
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hcube.1 rfl)
  · by_cases hm4 : m = 4
    · subst hm4
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hcube.2.1 rfl)
    · have hm5 : 5 ≤ m := by omega
      have hexp : (m + 2) * k * 3 ≤ (9 * m - 9) * k := by
        have h1 : 3 * (m + 2) ≤ 9 * m - 9 := by omega
        have := Nat.mul_le_mul_right k h1
        linarith
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp) (hcube.2.2 hm5)

private lemma mid_bucket3_sharp_le {m k : ℕ} {x : ℝ} (hm : 3 ≤ m) (hk : K0 m ≤ k)
    (hLB : SharpLB m k x) :
    2 ^ (m * k) * (2 ^ sVal m k) ^ 3 ≤ ⌊x⌋₊ := by
  apply nat_le_of_pow_le (by norm_num : 3 ≠ 0)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  have h2600 := K0_ge_2600 hm hk
  have hlog := log_succ_le_div100 k
  have hdiv : 3 * ((m * k + 2) / 3) ≤ m * k + 2 := Nat.mul_div_le (m * k + 2) 3
  have hdiv100 : 100 * ((k + 1) / 100) ≤ k + 1 := Nat.mul_div_le (k + 1) 100
  have hexp : m * k * 3 + sVal m k * (3 * 3) ≤ (6 * m + 1) * k := by
    dsimp [sVal]
    nlinarith
  have hcube := sharpLB_cube_pow hm hLB
  by_cases hm3 : m = 3
  · subst hm3
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hcube.1 rfl)
  · by_cases hm4 : m = 4
    · subst hm4
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hcube.2.1 rfl)
    · have hm5 : 5 ≤ m := by omega
      have hle : (6 * m + 1) * k ≤ (9 * m - 9) * k :=
        Nat.mul_le_mul_right k (by omega)
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (hexp.trans hle)) (hcube.2.2 hm5)

/-- Arithmetic helper for r >= 4 CRT exponent bound when m >= 5 (sharp 3 * m - 3 cutoff). -/
private lemma mid_bucket_exp_le5 {m r k : ℕ} (hm : 5 ≤ m) (hr : 4 ≤ r) :
    m * k + r * ((m * k + (r - 1) - 1) / (r - 1)) ≤ (3 * m - 3) * k + r := by
  set e := (m * k + (r - 1) - 1) / (r - 1)
  have he_le : (r - 1) * e ≤ m * k + r - 2 := by
    have h1 : (r - 1) * e ≤ m * k + (r - 1) - 1 := by
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    omega
  have hmul : (r - 1) * (m * k + r * e) ≤ (r - 1) * ((3 * m - 3) * k + r) := by
    zify [show 1 ≤ r by omega, show 3 ≤ 3 * m by omega, show 2 ≤ m * k + r by omega] at he_le ⊢
    have h1 : ((r : ℤ) - 1) * ((r : ℤ) * (e : ℤ)) ≤
        (r : ℤ) * ((m : ℤ) * (k : ℤ) + (r : ℤ) - 2) := by
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      have hmul' := mul_le_mul_of_nonneg_left he_le hr0
      linarith
    have h2 : (0 : ℤ) ≤ (((r : ℤ) - 2) * ((m : ℤ) - 3) - 3) * (k : ℤ) := by
      have hrm : (0 : ℤ) ≤ ((r : ℤ) - 2) * ((m : ℤ) - 3) - 3 := by
        have hr2 : (2 : ℤ) ≤ (r : ℤ) - 2 := by omega
        have hm3 : (2 : ℤ) ≤ (m : ℤ) - 3 := by omega
        nlinarith
      exact mul_nonneg hrm (Nat.cast_nonneg k)
    have h3 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
    linarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Exact r = 4 CRT error bound at m = 4 with 2^(28 * k) <= floor x ^ 3. -/
private lemma mid_bucket4_err_m4 {k : ℕ} {x : ℝ} (h4 : 2 ^ (28 * k) ≤ ⌊x⌋₊ ^ 3) :
    2 ^ (4 * k) * (2 ^ ((4 * k + (4 - 1) - 1) / (4 - 1))) ^ 4 ≤ 2 ^ 4 * ⌊x⌋₊ := by
  apply nat_le_of_pow_le (by norm_num : 3 ≠ 0)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  have hdiv : 3 * ((4 * k + 2) / 3) ≤ 4 * k + 2 := Nat.mul_div_le (4 * k + 2) 3
  have hexp : 4 * k * 3 + (4 * k + (4 - 1) - 1) / (4 - 1) * (4 * 3) ≤ 28 * k + 12 := by
    have hsimp : (4 * k + (4 - 1) - 1) / (4 - 1) = (4 * k + 2) / 3 := by congr 1
    rw [hsimp]
    omega
  calc
    2 ^ (4 * k * 3 + (4 * k + (4 - 1) - 1) / (4 - 1) * (4 * 3))
        ≤ 2 ^ (28 * k + 12) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 2 ^ (4 * 3) * 2 ^ (28 * k) := by rw [pow_add, mul_comm]
    _ ≤ 2 ^ (4 * 3) * ⌊x⌋₊ ^ 3 := Nat.mul_le_mul_left _ h4

/-- Elementary rpow comparison helper: if C <= x^(1 - theta), then C * x^theta <= x. -/
private lemma rpow_term_bound {C_real x θ : ℝ}
    (hx : 1 ≤ x) (hA : C_real ≤ x ^ (1 - θ)) :
    C_real * x ^ θ ≤ x := by
  have hx_pos : (0 : ℝ) < x := by linarith
  calc
    C_real * x ^ θ ≤ x ^ (1 - θ) * x ^ θ :=
      mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hx_pos.le θ)
    _ = x ^ ((1 - θ) + θ) := (Real.rpow_add hx_pos (1 - θ) θ).symm
    _ = x ^ (1 : ℝ) := by congr 1; ring
    _ = x := Real.rpow_one x

/-- Exact integer-power reduction for A * x^(p/q) <= x. -/
private lemma rpow_frac_bound {A x : ℝ} {p q : ℕ}
    (hx : 1 ≤ x) (hA : 0 ≤ A) (hq : 0 < q) (hpq : p ≤ q)
    (hpow : A ^ q ≤ x ^ (q - p)) :
    A * x ^ ((p : ℝ) / (q : ℝ)) ≤ x := by
  have hx_pos : (0 : ℝ) < x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hA_le : A ≤ x ^ (1 - (p : ℝ) / (q : ℝ)) := by
    have hrp : (A ^ q) ^ (1 / (q : ℝ)) ≤ (x ^ (q - p)) ^ (1 / (q : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hA q) hpow (by positivity)
    have hL : (A ^ q) ^ (1 / (q : ℝ)) = A := by
      rw [← Real.rpow_natCast A q, ← Real.rpow_mul hA, mul_one_div_cancel hq_pos.ne',
        Real.rpow_one]
    have hR : (x ^ (q - p)) ^ (1 / (q : ℝ)) = x ^ (1 - (p : ℝ) / (q : ℝ)) := by
      rw [← Real.rpow_natCast x (q - p), ← Real.rpow_mul hx_pos.le]
      congr 1
      rw [Nat.cast_sub hpq]
      field_simp [hq_pos.ne']
    linarith only [hrp, hL, hR]
  exact rpow_term_bound hx hA_le

/-- Algebra helper: (2^m)^k / (2^(k-1))^2 = 4 * 2^((m - 2) * k). -/
private lemma pow_div_H_sq_eq (m k H_ioo : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hH_eq : H_ioo = 2 ^ (k - 1)) :
    ((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2 = 4 * (2 : ℝ) ^ ((m - 2) * k) := by
  have hH_r : (H_ioo : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (k - 1)) := by
    rw [hH_eq]
    push_cast
    rw [← pow_mul, mul_comm]
  have hsplit : m * k = (m - 2) * k + (2 * (k - 1) + 2) := by
    zify [hm, hk]
    ring
  have hne : (2 : ℝ) ^ (2 * (k - 1)) ≠ 0 := by positivity
  rw [hH_r, ← pow_mul, hsplit, pow_add, pow_add]
  have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h22]
  calc
    (2 : ℝ) ^ ((m - 2) * k) * ((2 : ℝ) ^ (2 * (k - 1)) * 4) / (2 : ℝ) ^ (2 * (k - 1))
        = (4 * (2 : ℝ) ^ ((m - 2) * k)) * (2 : ℝ) ^ (2 * (k - 1)) / (2 : ℝ) ^ (2 * (k - 1)) := by
          ring
    _ = 4 * (2 : ℝ) ^ ((m - 2) * k) := mul_div_cancel_right₀ _ hne

/-- Weighted geometric mean bound for the min term in sextupleCount_le. -/
private lemma min_term4_le {N_i H_ioo P : ℝ} (hN : 0 < N_i) (hH : 0 < H_ioo) (hP : 0 < P) :
    min (10 ^ 7 * N_i * H_ioo / P ^ (3 / 2 : ℝ))
        (4 * 10 ^ 4 * N_i ^ (1 / 2 : ℝ) * H_ioo ^ (3 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) ≤
      10 ^ 7 * N_i ^ (5 / 8 : ℝ) * H_ioo ^ (11 / 8 : ℝ) := by
  have h1 := Sextuple.min_le_weighted_rpow
    (A := 10 ^ 7 * N_i * H_ioo / P ^ (3 / 2 : ℝ))
    (B := 4 * 10 ^ 4 * N_i ^ (1 / 2 : ℝ) * H_ioo ^ (3 / 2 : ℝ) * P ^ (1 / 2 : ℝ))
    (θ := 1 / 4) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have hA_eq : (10 ^ 7 * N_i * H_ioo / P ^ (3 / 2 : ℝ)) ^ (1 / 4 : ℝ) =
      ((10 : ℝ) ^ 7) ^ (1 / 4 : ℝ) * N_i ^ (1 / 4 : ℝ) * H_ioo ^ (1 / 4 : ℝ) /
        P ^ (3 / 8 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hP.le]
    norm_num
  have hB_eq : (4 * 10 ^ 4 * N_i ^ (1 / 2 : ℝ) * H_ioo ^ (3 / 2 : ℝ) *
      P ^ (1 / 2 : ℝ)) ^ (1 - 1 / 4 : ℝ) =
      (4 * (10 : ℝ) ^ 4) ^ (3 / 4 : ℝ) * N_i ^ (3 / 8 : ℝ) * H_ioo ^ (9 / 8 : ℝ) *
        P ^ (3 / 8 : ℝ) := by
    have h34 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
    rw [h34, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hH.le, ← Real.rpow_mul hP.le]
    norm_num
  have hP38_ne : P ^ (3 / 8 : ℝ) ≠ 0 := by positivity
  have hprod_eq : ((10 : ℝ) ^ 7) ^ (1 / 4 : ℝ) * N_i ^ (1 / 4 : ℝ) *
      H_ioo ^ (1 / 4 : ℝ) / P ^ (3 / 8 : ℝ) *
      ((4 * (10 : ℝ) ^ 4) ^ (3 / 4 : ℝ) * N_i ^ (3 / 8 : ℝ) *
        H_ioo ^ (9 / 8 : ℝ) * P ^ (3 / 8 : ℝ)) =
      (((10 : ℝ) ^ 7) ^ (1 / 4 : ℝ) * (4 * (10 : ℝ) ^ 4) ^ (3 / 4 : ℝ)) *
        N_i ^ (5 / 8 : ℝ) * H_ioo ^ (11 / 8 : ℝ) := by
    have hN58 : N_i ^ (1 / 4 : ℝ) * N_i ^ (3 / 8 : ℝ) = N_i ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add hN]; norm_num
    have hH118 : H_ioo ^ (1 / 4 : ℝ) * H_ioo ^ (9 / 8 : ℝ) = H_ioo ^ (11 / 8 : ℝ) := by
      rw [← Real.rpow_add hH]; norm_num
    calc
      _ = (((10 : ℝ) ^ 7) ^ (1 / 4 : ℝ) * (4 * (10 : ℝ) ^ 4) ^ (3 / 4 : ℝ)) *
          (N_i ^ (1 / 4 : ℝ) * N_i ^ (3 / 8 : ℝ)) *
          (H_ioo ^ (1 / 4 : ℝ) * H_ioo ^ (9 / 8 : ℝ)) *
          (P ^ (3 / 8 : ℝ) / P ^ (3 / 8 : ℝ)) := by ring
      _ = _ := by rw [hN58, hH118, div_self hP38_ne, mul_one]
  have hconst : ((10 : ℝ) ^ 7) ^ (1 / 4 : ℝ) * (4 * (10 : ℝ) ^ 4) ^ (3 / 4 : ℝ) ≤ 10 ^ 7 := by
    have hle1 : (4 * (10 : ℝ) ^ 4) ^ (3 / 4 : ℝ) ≤ ((10 : ℝ) ^ 7) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    calc
      ((10 : ℝ) ^ 7) ^ (1 / 4 : ℝ) * (4 * (10 : ℝ) ^ 4) ^ (3 / 4 : ℝ)
          ≤ ((10 : ℝ) ^ 7) ^ (1 / 4 : ℝ) * ((10 : ℝ) ^ 7) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = ((10 : ℝ) ^ 7) ^ ((1 / 4 : ℝ) + 3 / 4) := (Real.rpow_add (by positivity) _ _).symm
      _ = 10 ^ 7 := by norm_num
  rw [hA_eq, hB_eq, hprod_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity))
    (by positivity))

/-- Helper: N_i ^ a <= 6 * x ^ a when 0 <= N_i <= 6 * x and 0 <= a <= 1. -/
private lemma rpow_six_le {N_i x a : ℝ} (hx : 0 < x) (hN0 : 0 ≤ N_i) (hN_le : N_i ≤ 6 * x)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    N_i ^ a ≤ 6 * x ^ a := by
  have h1 : N_i ^ a ≤ (6 * x) ^ a := Real.rpow_le_rpow hN0 hN_le ha0
  rw [Real.mul_rpow (by norm_num) hx.le] at h1
  have h6 : (6 : ℝ) ^ a ≤ 6 := by
    calc
      (6 : ℝ) ^ a ≤ (6 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
      _ = 6 := Real.rpow_one 6
  exact h1.trans (mul_le_mul_of_nonneg_right h6 (by positivity))

/-- Independent T4 bound for sextuple_single_shell_bound. -/
private lemma shell_T4_le {m k : ℕ} {Pre N_i H_ioo P x : ℝ}
    (hm : 3 ≤ m) (hk : K0 m ≤ k) (hx : 5 ≤ x) (hLB : SharpLB m k x)
    (hPre_eq : Pre = ((2048 * m ^ 8 * k ^ 5 : ℕ) : ℝ))
    (hN_pos : 0 < N_i) (hN_le : N_i ≤ 6 * x)
    (hH_pos : 0 < H_ioo) (hH_le : H_ioo ≤ (2 : ℝ) ^ k) (hP_pos : 0 < P) :
    Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
      min (10 ^ 7 * N_i * H_ioo / P ^ (3 / 2 : ℝ))
          (4 * 10 ^ 4 * N_i ^ (1 / 2 : ℝ) * H_ioo ^ (3 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) ≤ x := by
  set Pre_nat : ℕ := 2048 * m ^ 8 * k ^ 5
  have hk20 : 2 ^ 20 ≤ k := K0_ge_pow20 hk
  have hk85 : 2 ^ 85 ≤ k := K0_ge_pow85 hk
  have hkm10 : 2 ^ 30 * m ^ 10 ≤ k := K0_ge_m10 hk
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcube := sharpLB_cube_pow hm hLB
  have hmin := min_term4_le hN_pos hH_pos hP_pos
  have hN58 : N_i ^ (5 / 8 : ℝ) ≤ 6 * x ^ (5 / 8 : ℝ) :=
    rpow_six_le hx_pos hN_pos.le hN_le (by norm_num) (by norm_num)
  have hH118 : H_ioo ^ (11 / 8 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (11 / 8 : ℝ) :=
    Real.rpow_le_rpow hH_pos.le hH_le (by norm_num)
  let A4 : ℝ := Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) * (10 ^ 7 * 6 * ((2 : ℝ) ^ k) ^ (11 / 8 : ℝ))
  have hPre_nn : 0 ≤ Pre := by rw [hPre_eq]; positivity
  have hT4_step : Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
      (10 ^ 7 * N_i ^ (5 / 8 : ℝ) * H_ioo ^ (11 / 8 : ℝ)) ≤
      A4 * x ^ ((5 : ℝ) / (8 : ℝ)) := by
    have h1 : 10 ^ 7 * N_i ^ (5 / 8 : ℝ) * H_ioo ^ (11 / 8 : ℝ) ≤
        10 ^ 7 * (6 * x ^ (5 / 8 : ℝ)) * ((2 : ℝ) ^ k) ^ (11 / 8 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN58 (by positivity)) hH118 (by positivity) (by positivity)
    calc
      Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (10 ^ 7 * N_i ^ (5 / 8 : ℝ) * H_ioo ^ (11 / 8 : ℝ))
          ≤ Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
            (10 ^ 7 * (6 * x ^ (5 / 8 : ℝ)) * ((2 : ℝ) ^ k) ^ (11 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A4 * x ^ ((5 : ℝ) / (8 : ℝ)) := by dsimp [A4]; norm_num; ring
  have hA4_nat : (Pre_nat * (24 * 10 ^ 7)) ^ 8 * 2 ^ ((8 * m - 5) * k) ≤ ⌊x⌋₊ ^ 3 := by
    by_cases hm3 : m = 3
    · subst hm3
      have hc3 : Pre_nat * (24 * 10 ^ 7) ≤ 2 ^ 52 * k ^ 5 := by
        dsimp [Pre_nat]
        have hnum : 2048 * 3 ^ 8 * (24 * 10 ^ 7) ≤ 2 ^ 52 := by norm_num
        calc
          2048 * 3 ^ 8 * k ^ 5 * (24 * 10 ^ 7)
              = (2048 * 3 ^ 8 * (24 * 10 ^ 7)) * k ^ 5 := by ring
          _ ≤ 2 ^ 52 * k ^ 5 := Nat.mul_le_mul_right _ hnum
      have h416 : 2 ^ 416 ≤ k ^ 5 := by
        calc
          2 ^ 416 ≤ 2 ^ 425 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          _ = (2 ^ 85) ^ 5 := by rw [← pow_mul]
          _ ≤ k ^ 5 := Nat.pow_le_pow_left hk85 5
      have hpow8 : (Pre_nat * (24 * 10 ^ 7)) ^ 8 ≤ (k + 1) ^ 45 := by
        calc
          (Pre_nat * (24 * 10 ^ 7)) ^ 8 ≤ (2 ^ 52 * k ^ 5) ^ 8 := Nat.pow_le_pow_left hc3 8
          _ = 2 ^ 416 * k ^ 40 := by rw [mul_pow, ← pow_mul, ← pow_mul]
          _ ≤ k ^ 5 * k ^ 40 := Nat.mul_le_mul_right _ h416
          _ = k ^ 45 := by rw [← pow_add]
          _ ≤ (k + 1) ^ 45 := Nat.pow_le_pow_left (by omega) 45
      calc
        (Pre_nat * (24 * 10 ^ 7)) ^ 8 * 2 ^ ((8 * 3 - 5) * k)
            ≤ (k + 1) ^ 45 * 2 ^ (19 * k) := Nat.mul_le_mul_right _ hpow8
        _ = 2 ^ (19 * k) * (k + 1) ^ 45 := by ring
        _ ≤ ⌊x⌋₊ ^ 3 := hLB.1 rfl
    · have hcoeff : Pre_nat * (24 * 10 ^ 7) ≤ k ^ 7 := by
        have hnum : 2048 * (24 * 10 ^ 7) ≤ k :=
          le_trans (by norm_num : 2048 * (24 * 10 ^ 7) ≤ 2 ^ 39)
            (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 39 ≤ 85)) hk85)
        have hm8 : m ^ 8 ≤ k :=
          le_trans (Nat.pow_le_pow_right (by omega) (by norm_num : 8 ≤ 10))
            (le_trans (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2 ^ 30)) hkm10)
        calc
          Pre_nat * (24 * 10 ^ 7) = (2048 * (24 * 10 ^ 7)) * m ^ 8 * k ^ 5 := by
            dsimp [Pre_nat]; ring
          _ ≤ k * k * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnum hm8)
          _ = k ^ 7 := by ring
      have hpow8 : (Pre_nat * (24 * 10 ^ 7)) ^ 8 ≤ 2 ^ k := by
        calc
          (Pre_nat * (24 * 10 ^ 7)) ^ 8 ≤ (k ^ 7) ^ 8 := Nat.pow_le_pow_left hcoeff 8
          _ = k ^ 56 := by rw [← pow_mul]
          _ ≤ 2 ^ k := pow_k_le_two_pow_k hk20 (by norm_num)
      by_cases hm4 : m = 4
      · subst hm4
        calc
          (Pre_nat * (24 * 10 ^ 7)) ^ 8 * 2 ^ ((8 * 4 - 5) * k)
              ≤ 2 ^ k * 2 ^ (27 * k) := Nat.mul_le_mul_right _ hpow8
          _ = 2 ^ (28 * k) := by rw [← pow_add]; congr 1; ring
          _ ≤ ⌊x⌋₊ ^ 3 := hcube.2.1 rfl
      · have hm5 : 5 ≤ m := by omega
        have hexp : k + (8 * m - 5) * k ≤ (9 * m - 9) * k := by
          have h1 : 1 + (8 * m - 5) ≤ 9 * m - 9 := by omega
          have := Nat.mul_le_mul_right k h1
          linarith
        calc
          (Pre_nat * (24 * 10 ^ 7)) ^ 8 * 2 ^ ((8 * m - 5) * k)
              ≤ 2 ^ k * 2 ^ ((8 * m - 5) * k) := Nat.mul_le_mul_right _ hpow8
          _ = 2 ^ (k + (8 * m - 5) * k) := by rw [← pow_add]
          _ ≤ 2 ^ ((9 * m - 9) * k) := Nat.pow_le_pow_right (by norm_num) hexp
          _ ≤ ⌊x⌋₊ ^ 3 := hcube.2.2 hm5
  have hA4_pow : A4 ^ 8 ≤ x ^ (8 - 5) := by
    have h2_rpow : (((2 : ℝ) ^ k) ^ (11 / 8 : ℝ)) ^ 8 = (2 : ℝ) ^ (11 * k) := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [← pow_mul, mul_comm]
    have hexp8 : 8 * ((m - 2) * k) + 11 * k = (8 * m - 5) * k := by
      zify [show 2 ≤ m by omega, show 5 ≤ 8 * m by omega]
      ring
    have hA4_eq : A4 ^ 8 = (((Pre_nat * (24 * 10 ^ 7)) ^ 8 * 2 ^ ((8 * m - 5) * k) : ℕ) : ℝ) := by
      dsimp [A4]
      rw [hPre_eq]
      have hre : (Pre_nat : ℝ) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (10 ^ 7 * 6 * ((2 : ℝ) ^ k) ^ (11 / 8 : ℝ)) =
          ((Pre_nat : ℝ) * (24 * 10 ^ 7)) * ((2 : ℝ) ^ ((m - 2) * k) *
            ((2 : ℝ) ^ k) ^ (11 / 8 : ℝ)) := by ring
      rw [hre, mul_pow, mul_pow ((2 : ℝ) ^ ((m - 2) * k)), h2_rpow, ← pow_mul,
        mul_comm ((m - 2) * k) 8, ← pow_add, hexp8]
      push_cast
      ring
    rw [hA4_eq]
    calc
      (((Pre_nat * (24 * 10 ^ 7)) ^ 8 * 2 ^ ((8 * m - 5) * k) : ℕ) : ℝ)
          ≤ ((⌊x⌋₊ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hA4_nat
      _ = (⌊x⌋₊ : ℝ) ^ (8 - 5) := by push_cast; rfl
      _ ≤ x ^ (8 - 5) := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le _
  exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans
    (hT4_step.trans (rpow_frac_bound hx1 (by dsimp [A4]; positivity) (by norm_num) (by norm_num) hA4_pow))

/-- Independent T5 bound for sextuple_single_shell_bound. -/
private lemma shell_T5_le {m k : ℕ} {Pre N_i H_ioo x : ℝ}
    (hm : 3 ≤ m) (hk : K0 m ≤ k) (hx : 5 ≤ x) (hLB : SharpLB m k x)
    (hPre_eq : Pre = ((2048 * m ^ 8 * k ^ 5 : ℕ) : ℝ))
    (hN_pos : 0 < N_i) (hN_le : N_i ≤ 6 * x)
    (hH_pos : 0 < H_ioo) (hH_le : H_ioo ≤ (2 : ℝ) ^ k) :
    Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
      (300 * N_i ^ (3 / 5 : ℝ) * H_ioo ^ (6 / 5 : ℝ)) ≤ x := by
  set Pre_nat : ℕ := 2048 * m ^ 8 * k ^ 5
  have hk20 : 2 ^ 20 ≤ k := K0_ge_pow20 hk
  have hkm10 : 2 ^ 30 * m ^ 10 ≤ k := K0_ge_m10 hk
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcube := sharpLB_cube_pow hm hLB
  have hN35 : N_i ^ (3 / 5 : ℝ) ≤ 6 * x ^ (3 / 5 : ℝ) :=
    rpow_six_le hx_pos hN_pos.le hN_le (by norm_num) (by norm_num)
  have hH65 : H_ioo ^ (6 / 5 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (6 / 5 : ℝ) :=
    Real.rpow_le_rpow hH_pos.le hH_le (by norm_num)
  let A5 : ℝ := Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) * (300 * 6 * ((2 : ℝ) ^ k) ^ (6 / 5 : ℝ))
  have hPre_nn : 0 ≤ Pre := by rw [hPre_eq]; positivity
  have hT5_step : Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
      (300 * N_i ^ (3 / 5 : ℝ) * H_ioo ^ (6 / 5 : ℝ)) ≤
      A5 * x ^ ((3 : ℝ) / (5 : ℝ)) := by
    have h1 : 300 * N_i ^ (3 / 5 : ℝ) * H_ioo ^ (6 / 5 : ℝ) ≤
        300 * (6 * x ^ (3 / 5 : ℝ)) * ((2 : ℝ) ^ k) ^ (6 / 5 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN35 (by positivity)) hH65 (by positivity) (by positivity)
    calc
      Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (300 * N_i ^ (3 / 5 : ℝ) * H_ioo ^ (6 / 5 : ℝ))
          ≤ Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
            (300 * (6 * x ^ (3 / 5 : ℝ)) * ((2 : ℝ) ^ k) ^ (6 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A5 * x ^ ((3 : ℝ) / (5 : ℝ)) := by dsimp [A5]; norm_num; ring
  have hA5_nat : (Pre_nat * 7200) ^ 5 * 2 ^ ((5 * m - 4) * k) ≤ ⌊x⌋₊ ^ 2 := by
    apply nat_le_of_pow_le (by norm_num : 3 ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have hcoeff : Pre_nat * 7200 ≤ k ^ 6 := by
      have hm8 : m ^ 8 ≤ m ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h1 : 2048 * 7200 * m ^ 8 ≤ k :=
        le_trans (Nat.mul_le_mul (by norm_num : 2048 * 7200 ≤ 2 ^ 30) hm8) hkm10
      calc
        Pre_nat * 7200 = (2048 * 7200 * m ^ 8) * k ^ 5 := by dsimp [Pre_nat]; ring
        _ ≤ k * k ^ 5 := Nat.mul_le_mul_right _ h1
        _ = k ^ 6 := by ring
    have hpow15 : (Pre_nat * 7200) ^ (5 * 3) ≤ 2 ^ k := by
      calc
        (Pre_nat * 7200) ^ 15 ≤ (k ^ 6) ^ 15 := Nat.pow_le_pow_left hcoeff 15
        _ = k ^ 90 := by rw [← pow_mul]
        _ ≤ 2 ^ k := pow_k_le_two_pow_k hk20 (by norm_num)
    have hfl6 : (⌊x⌋₊ ^ 3) ^ 2 = ⌊x⌋₊ ^ (2 * 3) := by rw [← pow_mul]
    rw [← hfl6]
    by_cases hm3 : m = 3
    · subst hm3
      rw [show (5 * 3 - 4) * k * 3 = 33 * k by ring]
      calc
        (Pre_nat * 7200) ^ (5 * 3) * 2 ^ (33 * k)
            ≤ 2 ^ k * 2 ^ (33 * k) := Nat.mul_le_mul_right _ hpow15
        _ = 2 ^ (34 * k) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ (38 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2 ^ (19 * k)) ^ 2 := by rw [← pow_mul]; congr 1; ring
        _ ≤ (⌊x⌋₊ ^ 3) ^ 2 := Nat.pow_le_pow_left (hcube.1 rfl) 2
    · by_cases hm4 : m = 4
      · subst hm4
        rw [show (5 * 4 - 4) * k * 3 = 48 * k by ring]
        calc
          (Pre_nat * 7200) ^ (5 * 3) * 2 ^ (48 * k)
              ≤ 2 ^ k * 2 ^ (48 * k) := Nat.mul_le_mul_right _ hpow15
          _ = 2 ^ (49 * k) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (56 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (2 ^ (28 * k)) ^ 2 := by rw [← pow_mul]; congr 1; ring
          _ ≤ (⌊x⌋₊ ^ 3) ^ 2 := Nat.pow_le_pow_left (hcube.2.1 rfl) 2
      · have hm5 : 5 ≤ m := by omega
        have hexp : k + (5 * m - 4) * k * 3 ≤ (9 * m - 9) * k * 2 := by
          have h1 : 1 + 3 * (5 * m - 4) ≤ 2 * (9 * m - 9) := by omega
          have := Nat.mul_le_mul_right k h1
          linarith
        calc
          (Pre_nat * 7200) ^ (5 * 3) * 2 ^ ((5 * m - 4) * k * 3)
              ≤ 2 ^ k * 2 ^ ((5 * m - 4) * k * 3) := Nat.mul_le_mul_right _ hpow15
          _ = 2 ^ (k + (5 * m - 4) * k * 3) := by rw [← pow_add]
          _ ≤ 2 ^ ((9 * m - 9) * k * 2) := Nat.pow_le_pow_right (by norm_num) hexp
          _ = (2 ^ ((9 * m - 9) * k)) ^ 2 := by rw [← pow_mul]
          _ ≤ (⌊x⌋₊ ^ 3) ^ 2 := Nat.pow_le_pow_left (hcube.2.2 hm5) 2
  have hA5_pow : A5 ^ 5 ≤ x ^ (5 - 3) := by
    have h2_rpow : (((2 : ℝ) ^ k) ^ (6 / 5 : ℝ)) ^ 5 = (2 : ℝ) ^ (6 * k) := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [← pow_mul, mul_comm]
    have hexp5 : 5 * ((m - 2) * k) + 6 * k = (5 * m - 4) * k := by
      zify [show 2 ≤ m by omega, show 4 ≤ 5 * m by omega]
      ring
    have hA5_eq : A5 ^ 5 = (((Pre_nat * 7200) ^ 5 * 2 ^ ((5 * m - 4) * k) : ℕ) : ℝ) := by
      dsimp [A5]
      rw [hPre_eq]
      have hre : (Pre_nat : ℝ) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (300 * 6 * ((2 : ℝ) ^ k) ^ (6 / 5 : ℝ)) =
          ((Pre_nat : ℝ) * 7200) * ((2 : ℝ) ^ ((m - 2) * k) *
            ((2 : ℝ) ^ k) ^ (6 / 5 : ℝ)) := by ring
      rw [hre, mul_pow, mul_pow ((2 : ℝ) ^ ((m - 2) * k)), h2_rpow, ← pow_mul,
        mul_comm ((m - 2) * k) 5, ← pow_add, hexp5]
      push_cast
      ring
    rw [hA5_eq]
    calc
      (((Pre_nat * 7200) ^ 5 * 2 ^ ((5 * m - 4) * k) : ℕ) : ℝ)
          ≤ ((⌊x⌋₊ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hA5_nat
      _ = (⌊x⌋₊ : ℝ) ^ (5 - 3) := by push_cast; rfl
      _ ≤ x ^ (5 - 3) := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le _
  exact hT5_step.trans
    (rpow_frac_bound hx1 (by dsimp [A5]; positivity) (by norm_num) (by norm_num) hA5_pow)

/-- Independent T6 bound for sextuple_single_shell_bound. -/
private lemma shell_T6_le {m k : ℕ} {Pre D'r N_i H_ioo x : ℝ}
    (hm : 3 ≤ m) (hk : K0 m ≤ k) (hx : 5 ≤ x) (hLB : SharpLB m k x)
    (hPre_nn : 0 ≤ Pre) (hD'_nn : 0 ≤ D'r)
    (hPreD_le : Pre * D'r ≤ ((32768 * m ^ 10 * k ^ 6 : ℕ) : ℝ))
    (hN_pos : 0 < N_i) (hN_le : N_i ≤ 6 * x)
    (hH_pos : 0 < H_ioo) (hH_le : H_ioo ≤ (2 : ℝ) ^ k) :
    Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) * (800 * D'r * H_ioo * N_i ^ (2 / 3 : ℝ)) ≤ x := by
  set PreD_nat : ℕ := 32768 * m ^ 10 * k ^ 6
  have hk20 : 2 ^ 20 ≤ k := K0_ge_pow20 hk
  have hkm10 : 2 ^ 30 * m ^ 10 ≤ k := K0_ge_m10 hk
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcube := sharpLB_cube_pow hm hLB
  have hN23 : N_i ^ (2 / 3 : ℝ) ≤ 6 * x ^ (2 / 3 : ℝ) :=
    rpow_six_le hx_pos hN_pos.le hN_le (by norm_num) (by norm_num)
  let A6 : ℝ := (PreD_nat : ℝ) * (4 * (2 : ℝ) ^ ((m - 2) * k)) * (800 * 6 * (2 : ℝ) ^ k)
  have hT6_step : Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
      (800 * D'r * H_ioo * N_i ^ (2 / 3 : ℝ)) ≤
      A6 * x ^ ((2 : ℝ) / (3 : ℝ)) := by
    have hrew : Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
        (800 * D'r * H_ioo * N_i ^ (2 / 3 : ℝ)) =
        (Pre * D'r) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (800 * N_i ^ (2 / 3 : ℝ) * H_ioo) := by ring
    rw [hrew]
    have h1 : 800 * N_i ^ (2 / 3 : ℝ) * H_ioo ≤
        800 * (6 * x ^ (2 / 3 : ℝ)) * (2 : ℝ) ^ k :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN23 (by positivity)) hH_le (by positivity) (by positivity)
    calc
      (Pre * D'r) * (4 * (2 : ℝ) ^ ((m - 2) * k)) * (800 * N_i ^ (2 / 3 : ℝ) * H_ioo)
          ≤ (PreD_nat : ℝ) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
            (800 * (6 * x ^ (2 / 3 : ℝ)) * (2 : ℝ) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hPreD_le (by positivity)) h1
          (by positivity) (by positivity)
      _ = A6 * x ^ ((2 : ℝ) / (3 : ℝ)) := by dsimp [A6]; norm_num; ring
  have hcoeff6 : PreD_nat * 19200 ≤ k ^ 7 := by
    have h1 : 32768 * 19200 * m ^ 10 ≤ k :=
      le_trans (Nat.mul_le_mul_right _ (by norm_num : 32768 * 19200 ≤ 2 ^ 30)) hkm10
    calc
      PreD_nat * 19200 = (32768 * 19200 * m ^ 10) * k ^ 6 := by dsimp [PreD_nat]; ring
      _ ≤ k * k ^ 6 := Nat.mul_le_mul_right _ h1
      _ = k ^ 7 := by ring
  have hA6_nat : (PreD_nat * 19200) ^ 3 * 2 ^ ((3 * m - 3) * k) ≤ ⌊x⌋₊ := by
    by_cases hm5 : 5 ≤ m
    · have hpow3 : (PreD_nat * 19200) ^ 3 ≤ (k + 1) ^ 21 := by
        calc
          (PreD_nat * 19200) ^ 3 ≤ (k ^ 7) ^ 3 := Nat.pow_le_pow_left hcoeff6 3
          _ = k ^ 21 := by rw [← pow_mul]
          _ ≤ (k + 1) ^ 21 := Nat.pow_le_pow_left (by omega) 21
      calc
        (PreD_nat * 19200) ^ 3 * 2 ^ ((3 * m - 3) * k)
            ≤ (k + 1) ^ 21 * 2 ^ ((3 * m - 3) * k) := Nat.mul_le_mul_right _ hpow3
        _ = 2 ^ ((3 * m - 3) * k) * (k + 1) ^ 21 := by ring
        _ ≤ ⌊x⌋₊ := hLB.2.2 hm5
    · apply nat_le_of_pow_le (by norm_num : 3 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have hpow9 : (PreD_nat * 19200) ^ (3 * 3) ≤ 2 ^ k := by
        calc
          (PreD_nat * 19200) ^ 9 ≤ (k ^ 7) ^ 9 := Nat.pow_le_pow_left hcoeff6 9
          _ = k ^ 63 := by rw [← pow_mul]
          _ ≤ 2 ^ k := pow_k_le_two_pow_k hk20 (by norm_num)
      by_cases hm3 : m = 3
      · subst hm3
        rw [show (3 * 3 - 3) * k * 3 = 18 * k by ring]
        calc
          (PreD_nat * 19200) ^ (3 * 3) * 2 ^ (18 * k)
              ≤ 2 ^ k * 2 ^ (18 * k) := Nat.mul_le_mul_right _ hpow9
          _ = 2 ^ (19 * k) := by rw [← pow_add]; congr 1; ring
          _ ≤ ⌊x⌋₊ ^ 3 := hcube.1 rfl
      · have hm4 : m = 4 := by omega
        subst hm4
        rw [show (3 * 4 - 3) * k * 3 = 27 * k by ring]
        calc
          (PreD_nat * 19200) ^ (3 * 3) * 2 ^ (27 * k)
              ≤ 2 ^ k * 2 ^ (27 * k) := Nat.mul_le_mul_right _ hpow9
          _ = 2 ^ (28 * k) := by rw [← pow_add]; congr 1; ring
          _ ≤ ⌊x⌋₊ ^ 3 := hcube.2.1 rfl
  have hA6_pow : A6 ^ 3 ≤ x ^ (3 - 2) := by
    have hexp6 : 3 * ((m - 2) * k) + 3 * k = (3 * m - 3) * k := by
      zify [show 2 ≤ m by omega, show 3 ≤ 3 * m by omega]
      ring
    have hA6_eq : A6 ^ 3 = (((PreD_nat * 19200) ^ 3 * 2 ^ ((3 * m - 3) * k) : ℕ) : ℝ) := by
      dsimp [A6]
      have hre : (PreD_nat : ℝ) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (800 * 6 * (2 : ℝ) ^ k) =
          ((PreD_nat : ℝ) * 19200) * ((2 : ℝ) ^ ((m - 2) * k) * (2 : ℝ) ^ k) := by ring
      rw [hre, mul_pow, mul_pow ((2 : ℝ) ^ ((m - 2) * k)), ← pow_mul, ← pow_mul,
        mul_comm ((m - 2) * k) 3, mul_comm k 3, ← pow_add, hexp6]
      push_cast
      ring
    rw [hA6_eq]
    calc
      (((PreD_nat * 19200) ^ 3 * 2 ^ ((3 * m - 3) * k) : ℕ) : ℝ)
          ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hA6_nat
      _ ≤ x := hfl_le
      _ = x ^ (3 - 2) := by simp
  exact hT6_step.trans
    (rpow_frac_bound hx1 (by dsimp [A6]; positivity) (by norm_num) (by norm_num) hA6_pow)

/-- Independent T7 bound for sextuple_single_shell_bound. -/
private lemma shell_T7_le {m k : ℕ} {Pre D'r N_i H_ioo x : ℝ}
    (hm : 3 ≤ m) (hk : K0 m ≤ k) (hx : 5 ≤ x) (hLB : SharpLB m k x)
    (hPre_nn : 0 ≤ Pre) (hD'_nn : 0 ≤ D'r)
    (hPreD_le : Pre * D'r ≤ ((32768 * m ^ 10 * k ^ 6 : ℕ) : ℝ))
    (hN_pos : 0 < N_i) (hN_le : N_i ≤ 6 * x)
    (hH_pos : 0 < H_ioo) (hH_le : H_ioo ≤ (2 : ℝ) ^ k) :
    Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
      (2000 * D'r * H_ioo ^ (3 / 2 : ℝ) * N_i ^ (1 / 2 : ℝ)) ≤ x := by
  set PreD_nat : ℕ := 32768 * m ^ 10 * k ^ 6
  have hk20 : 2 ^ 20 ≤ k := K0_ge_pow20 hk
  have hk85 : 2 ^ 85 ≤ k := K0_ge_pow85 hk
  have hkm10 : 2 ^ 30 * m ^ 10 ≤ k := K0_ge_m10 hk
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcube := sharpLB_cube_pow hm hLB
  have hN12 : N_i ^ (1 / 2 : ℝ) ≤ 6 * x ^ (1 / 2 : ℝ) :=
    rpow_six_le hx_pos hN_pos.le hN_le (by norm_num) (by norm_num)
  have hH32 : H_ioo ^ (3 / 2 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hH_pos.le hH_le (by norm_num)
  let A7 : ℝ := (PreD_nat : ℝ) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
    (2000 * 6 * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ))
  have hT7_step : Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
      (2000 * D'r * H_ioo ^ (3 / 2 : ℝ) * N_i ^ (1 / 2 : ℝ)) ≤
      A7 * x ^ ((1 : ℝ) / (2 : ℝ)) := by
    have hrew : Pre * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
        (2000 * D'r * H_ioo ^ (3 / 2 : ℝ) * N_i ^ (1 / 2 : ℝ)) =
        (Pre * D'r) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (2000 * N_i ^ (1 / 2 : ℝ) * H_ioo ^ (3 / 2 : ℝ)) := by ring
    rw [hrew]
    have h1 : 2000 * N_i ^ (1 / 2 : ℝ) * H_ioo ^ (3 / 2 : ℝ) ≤
        2000 * (6 * x ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN12 (by positivity)) hH32 (by positivity) (by positivity)
    calc
      (Pre * D'r) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (2000 * N_i ^ (1 / 2 : ℝ) * H_ioo ^ (3 / 2 : ℝ))
          ≤ (PreD_nat : ℝ) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
            (2000 * (6 * x ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hPreD_le (by positivity)) h1
          (by positivity) (by positivity)
      _ = A7 * x ^ ((1 : ℝ) / (2 : ℝ)) := by dsimp [A7]; norm_num; ring
  have hA7_nat : (PreD_nat * 48000) ^ 2 * 2 ^ ((2 * m - 1) * k) ≤ ⌊x⌋₊ := by
    have hcoeff7 : PreD_nat * 48000 ≤ k ^ 8 := by
      have hnum : 32768 * 48000 ≤ k :=
        le_trans (by norm_num : 32768 * 48000 ≤ 2 ^ 31)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 31 ≤ 85)) hk85)
      have hm10 : m ^ 10 ≤ k :=
        le_trans (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2 ^ 30)) hkm10
      calc
        PreD_nat * 48000 = (32768 * 48000) * m ^ 10 * k ^ 6 := by dsimp [PreD_nat]; ring
        _ ≤ k * k * k ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnum hm10)
        _ = k ^ 8 := by ring
    have hpow2 : (PreD_nat * 48000) ^ 2 ≤ 2 ^ k := by
      calc
        (PreD_nat * 48000) ^ 2 ≤ (k ^ 8) ^ 2 := Nat.pow_le_pow_left hcoeff7 2
        _ = k ^ 16 := by rw [← pow_mul]
        _ ≤ 2 ^ k := pow_k_le_two_pow_k hk20 (by norm_num)
    have hle2m : (PreD_nat * 48000) ^ 2 * 2 ^ ((2 * m - 1) * k) ≤ 2 ^ (2 * m * k) := by
      calc
        (PreD_nat * 48000) ^ 2 * 2 ^ ((2 * m - 1) * k)
            ≤ 2 ^ k * 2 ^ ((2 * m - 1) * k) := Nat.mul_le_mul_right _ hpow2
        _ = 2 ^ (k + (2 * m - 1) * k) := by rw [← pow_add]
        _ = 2 ^ (2 * m * k) := by
          congr 1
          zify [show 1 ≤ 2 * m by omega]
          ring
    apply hle2m.trans
    apply nat_le_of_pow_le (by norm_num : 3 ≠ 0)
    rw [← pow_mul]
    by_cases hm3 : m = 3
    · subst hm3
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hcube.1 rfl)
    · by_cases hm4 : m = 4
      · subst hm4
        exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hcube.2.1 rfl)
      · have hm5 : 5 ≤ m := by omega
        have hexp : 2 * m * k * 3 ≤ (9 * m - 9) * k := by
          have := Nat.mul_le_mul_right k (show 6 * m ≤ 9 * m - 9 by omega)
          linarith
        exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp) (hcube.2.2 hm5)
  have hA7_pow : A7 ^ 2 ≤ x ^ (2 - 1) := by
    have h2_rpow : (((2 : ℝ) ^ k) ^ (3 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ (3 * k) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [← pow_mul, mul_comm]
    have hexp7 : 2 * ((m - 2) * k) + 3 * k = (2 * m - 1) * k := by
      zify [show 2 ≤ m by omega, show 1 ≤ 2 * m by omega]
      ring
    have hA7_eq : A7 ^ 2 = (((PreD_nat * 48000) ^ 2 * 2 ^ ((2 * m - 1) * k) : ℕ) : ℝ) := by
      dsimp [A7]
      have hre : (PreD_nat : ℝ) * (4 * (2 : ℝ) ^ ((m - 2) * k)) *
          (2000 * 6 * ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ)) =
          ((PreD_nat : ℝ) * 48000) * ((2 : ℝ) ^ ((m - 2) * k) *
            ((2 : ℝ) ^ k) ^ (3 / 2 : ℝ)) := by ring
      rw [hre, mul_pow, mul_pow ((2 : ℝ) ^ ((m - 2) * k)), h2_rpow, ← pow_mul,
        mul_comm ((m - 2) * k) 2, ← pow_add, hexp7]
      push_cast
      ring
    rw [hA7_eq]
    calc
      (((PreD_nat * 48000) ^ 2 * 2 ^ ((2 * m - 1) * k) : ℕ) : ℝ)
          ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hA7_nat
      _ ≤ x := hfl_le
      _ = x ^ (2 - 1) := by simp
  have hfin : A7 * x ^ ((1 : ℝ) / (2 : ℝ)) ≤ x := by
    have h := rpow_frac_bound (p := 1) (q := 2) hx1 (by dsimp [A7]; positivity)
      (by norm_num) (by norm_num) hA7_pow
    simpa only [Nat.cast_one, Nat.cast_ofNat] using h
  exact hT7_step.trans hfin

/-- Single dyadic (v-block, prime-shell) bound from sextupleCount_le at the sharp thresholds. -/
private lemma sextuple_single_shell_bound
    (m k N_i H_ioo P L₀ D D' M_sex : ℕ) (x : ℝ)
    (hm : 3 ≤ m) (hk : K0 m ≤ k)
    (hx : 5 ≤ x) (hLB : SharpLB m k x)
    (hH_eq : H_ioo = 2 ^ (k - 1))
    (hNi_ge : H_ioo ≤ N_i) (hNi_le : (N_i : ℝ) ≤ 6 * x)
    (hs_le_P : 2 ^ sVal m k ≤ P)
    (hL0_ge : 10 ≤ L₀) (hM_sex_eq : M_sex = 8 * m ^ 2 * k)
    (hH_le_ML : H_ioo ≤ M_sex * L₀)
    (hD_eq : D = 8 * M_sex ^ 2) (hD'_eq : D' = 32 * M_sex ^ 2) :
    ((2 : ℝ) ^ m) ^ k * ((Sextuple.badDyadicPrime N_i H_ioo P L₀).card : ℝ) ≤
      7 * x / ((m * k : ℕ) : ℝ) ^ 2 := by
  set s := sVal m k
  have hk20 : 2 ^ 20 ≤ k := K0_ge_pow20 hk
  have hkm10 : 2 ^ 30 * m ^ 10 ≤ k := K0_ge_m10 hk
  have hk2600 : 2600 + 100 * m ≤ k := K0_ge_2600 hm hk
  have hx_pos : (0 : ℝ) < x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hmk_pos_nat : 0 < m * k := Nat.mul_pos (by omega) (by omega)
  have hmk_pos : (0 : ℝ) < ((m * k : ℕ) : ℝ) := Nat.cast_pos.mpr hmk_pos_nat
  have hH_pos_nat : 1 ≤ H_ioo := by
    rw [hH_eq]
    exact Nat.one_le_pow _ _ (by norm_num)
  have hH_pos : (0 : ℝ) < (H_ioo : ℝ) := Nat.cast_pos.mpr hH_pos_nat
  have hNi_pos_nat : 1 ≤ N_i := le_trans hH_pos_nat hNi_ge
  have hNi_pos : (0 : ℝ) < (N_i : ℝ) := Nat.cast_pos.mpr hNi_pos_nat
  have hk_le_s : k ≤ s := sVal_ge_k hm
  have h2k_le_P : 2 ^ k ≤ P :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hk_le_s) hs_le_P
  have hH_lt_P : H_ioo ≤ P := by
    rw [hH_eq]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2k_le_P
  have hP4 : 4 ≤ P := by
    have : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_le_4P : H_ioo ≤ 4 * P := by omega
  have hH_le_P2 : H_ioo ≤ P ^ 2 := le_trans hH_lt_P (Nat.le_self_pow (by norm_num : 2 ≠ 0) P)
  have hM_sex_pos : 1 ≤ M_sex := by
    rw [hM_sex_eq]
    have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
    nlinarith
  have hD_ge2 : 2 ≤ D := by
    rw [hD_eq]
    have : 1 ≤ M_sex ^ 2 := Nat.one_le_pow 2 M_sex hM_sex_pos
    omega
  have hD'_ge2 : 2 ≤ D' := by
    rw [hD'_eq]
    have : 1 ≤ M_sex ^ 2 := Nat.one_le_pow 2 M_sex hM_sex_pos
    omega
  have hD_le_H : D ≤ H_ioo := by
    rw [hD_eq, hM_sex_eq, hH_eq]
    have h512 : 512 * m ^ 4 ≤ k := by
      have hm4 : m ^ 4 ≤ m ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact le_trans (Nat.mul_le_mul (by norm_num : 512 ≤ 2 ^ 30) hm4) hkm10
    have h1 : 8 * (8 * m ^ 2 * k) ^ 2 ≤ k ^ 3 := by
      calc
        8 * (8 * m ^ 2 * k) ^ 2 = (512 * m ^ 4) * k ^ 2 := by ring
        _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ h512
        _ = k ^ 3 := by ring
    have h2 : k ^ 3 ≤ 2 ^ (k - 1) := by
      have h3 := nat_le_two_pow_div100 k
      calc
        k ^ 3 ≤ (2 ^ (k / 100 + 8)) ^ 3 := Nat.pow_le_pow_left h3 3
        _ = 2 ^ (3 * (k / 100 + 8)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact h1.trans h2
  have hD_big : 8 * (H_ioo : ℝ) ^ 3 / (D : ℝ) ^ 2 ≤ (L₀ : ℝ) ^ 3 / 8 := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (pow_pos hD_pos 2) (by norm_num : (0 : ℝ) < 8)]
    have hnat : 64 * H_ioo ^ 3 ≤ D ^ 2 * L₀ ^ 3 := by
      have h1 : H_ioo ^ 3 ≤ (M_sex * L₀) ^ 3 := Nat.pow_le_pow_left hH_le_ML 3
      have h2 : M_sex ^ 3 ≤ M_sex ^ 4 := Nat.pow_le_pow_right hM_sex_pos (by norm_num)
      calc
        64 * H_ioo ^ 3 ≤ 64 * (M_sex * L₀) ^ 3 := Nat.mul_le_mul_left 64 h1
        _ = 64 * M_sex ^ 3 * L₀ ^ 3 := by ring
        _ ≤ 64 * M_sex ^ 4 * L₀ ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 h2)
        _ = (8 * M_sex ^ 2) ^ 2 * L₀ ^ 3 := by ring
        _ = D ^ 2 * L₀ ^ 3 := by rw [hD_eq]
    have hr : (64 : ℝ) * (H_ioo : ℝ) ^ 3 ≤ (D : ℝ) ^ 2 * (L₀ : ℝ) ^ 3 := by exact_mod_cast hnat
    linarith
  have hD'_big : 4 * (L₀ : ℝ) * (H_ioo : ℝ) ^ 2 / (D' : ℝ) ≤ (L₀ : ℝ) ^ 3 / 8 := by
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hD'_pos (by norm_num : (0 : ℝ) < 8)]
    have hnat : 32 * L₀ * H_ioo ^ 2 ≤ L₀ ^ 3 * D' := by
      have h1 : H_ioo ^ 2 ≤ (M_sex * L₀) ^ 2 := Nat.pow_le_pow_left hH_le_ML 2
      calc
        32 * L₀ * H_ioo ^ 2 ≤ 32 * L₀ * (M_sex * L₀) ^ 2 := Nat.mul_le_mul_left _ h1
        _ = L₀ ^ 3 * (32 * M_sex ^ 2) := by ring
        _ = L₀ ^ 3 * D' := by rw [hD'_eq]
    have hr : (32 : ℝ) * (L₀ : ℝ) * (H_ioo : ℝ) ^ 2 ≤ (L₀ : ℝ) ^ 3 * (D' : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hL0_pos : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoeff_le : 4 * (H_ioo : ℝ) / (L₀ : ℝ) ^ 3 ≤ 4 * (M_sex : ℝ) ^ 3 / (H_ioo : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hL0_pos 3) (pow_pos hH_pos 2)]
    have hnat : H_ioo ^ 3 ≤ (M_sex * L₀) ^ 3 := Nat.pow_le_pow_left hH_le_ML 3
    have hr : (H_ioo : ℝ) ^ 3 ≤ ((M_sex : ℝ) * (L₀ : ℝ)) ^ 3 := by exact_mod_cast hnat
    nlinarith only [hr, mul_pow (M_sex : ℝ) (L₀ : ℝ) 3]
  set Pre_nat : ℕ := 2048 * m ^ 8 * k ^ 5
  set PreD_nat : ℕ := 32768 * m ^ 10 * k ^ 6
  let Pre : ℝ := ((m * k : ℕ) : ℝ) ^ 2 * (4 * (M_sex : ℝ) ^ 3)
  have hPre_eq : Pre = (Pre_nat : ℝ) := by
    dsimp [Pre, Pre_nat]
    rw [hM_sex_eq]
    push_cast
    ring
  have hPre_nonneg : 0 ≤ Pre := by rw [hPre_eq]; positivity
  have hD'_third : (D' : ℝ) ^ (1 / 3 : ℝ) ≤ 16 * (m : ℝ) ^ 2 * (k : ℝ) := by
    have hD'_cube : (D' : ℝ) ≤ (16 * (m : ℝ) ^ 2 * (k : ℝ)) ^ 3 := by
      have hnat : D' ≤ (16 * m ^ 2 * k) ^ 3 := by
        rw [hD'_eq, hM_sex_eq]
        have hm46 : m ^ 4 ≤ m ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have hk23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        calc
          32 * (8 * m ^ 2 * k) ^ 2 = 2048 * (m ^ 4 * k ^ 2) := by ring
          _ ≤ 4096 * (m ^ 6 * k ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul hm46 hk23)
          _ = (16 * m ^ 2 * k) ^ 3 := by ring
      exact_mod_cast hnat
    calc
      (D' : ℝ) ^ (1 / 3 : ℝ) ≤ ((16 * (m : ℝ) ^ 2 * (k : ℝ)) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hD'_cube (by norm_num)
      _ = (16 * (m : ℝ) ^ 2 * (k : ℝ)) ^ ((3 : ℝ) * (1 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        norm_num
      _ = 16 * (m : ℝ) ^ 2 * (k : ℝ) := by norm_num
  have hPreD_le : Pre * (D' : ℝ) ^ (1 / 3 : ℝ) ≤ (PreD_nat : ℝ) := by
    rw [hPre_eq]
    calc
      (Pre_nat : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ)
          ≤ (Pre_nat : ℝ) * (16 * (m : ℝ) ^ 2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hD'_third (Nat.cast_nonneg _)
      _ = (PreD_nat : ℝ) := by dsimp [Pre_nat, PreD_nat]; push_cast; ring
  have hH_le_2k : (H_ioo : ℝ) ≤ (2 : ℝ) ^ k := by
    rw [hH_eq]
    have hnat : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hnat
  have hS_eq : ((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2 = 4 * (2 : ℝ) ^ ((m - 2) * k) :=
    pow_div_H_sq_eq m k H_ioo (by omega) (by omega) hH_eq
  -- Bound T1: 6000 * N_i * H_ioo^2 / P^3
  have hT1 : Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
      (6000 * (N_i : ℝ) * (H_ioo : ℝ) ^ 2 / (P : ℝ) ^ 3) ≤ x := by
    have hcancel : (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
        (6000 * (N_i : ℝ) * (H_ioo : ℝ) ^ 2 / (P : ℝ) ^ 3) =
        6000 * (N_i : ℝ) * (2 : ℝ) ^ (m * k) / (P : ℝ) ^ 3 := by
      rw [← pow_mul]
      field_simp [hH_pos.ne']
    rw [mul_assoc, hcancel]
    have hP3_ge : (2 : ℝ) ^ (3 * s) ≤ (P : ℝ) ^ 3 := by
      have h1 : (2 : ℝ) ^ s ≤ (P : ℝ) := by exact_mod_cast hs_le_P
      calc
        (2 : ℝ) ^ (3 * s) = ((2 : ℝ) ^ s) ^ 3 := by rw [← pow_mul, mul_comm]
        _ ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have hT1_nat : 36000 * Pre_nat * 2 ^ (m * k) ≤ 2 ^ (3 * s) := by
      have hm_le : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
      have hm8 : m ^ 8 ≤ 2 ^ (8 * m) := by
        calc
          m ^ 8 ≤ (2 ^ m) ^ 8 := Nat.pow_le_pow_left hm_le 8
          _ = 2 ^ (8 * m) := by rw [← pow_mul, mul_comm]
      have hk5 : k ^ 5 ≤ 2 ^ (6 * (Nat.log 2 (k + 1) + 1)) := by
        have hlt : k + 1 < 2 ^ (Nat.log 2 (k + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (k + 1)
        calc
          k ^ 5 ≤ (2 ^ (Nat.log 2 (k + 1) + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          _ = 2 ^ (5 * (Nat.log 2 (k + 1) + 1)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (6 * (Nat.log 2 (k + 1) + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmk_div : m * k ≤ 3 * ((m * k + 2) / 3) := by
        have hdm := Nat.div_add_mod (m * k + 2) 3
        have hmod : (m * k + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        omega
      calc
        36000 * Pre_nat * 2 ^ (m * k)
            = (36000 * 2048) * m ^ 8 * k ^ 5 * 2 ^ (m * k) := by dsimp [Pre_nat]; ring
        _ ≤ 2 ^ 27 * 2 ^ (8 * m) * 2 ^ (6 * (Nat.log 2 (k + 1) + 1)) * 2 ^ (m * k) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul (by norm_num) hm8
          · exact hk5
        _ = 2 ^ (27 + 8 * m + 6 * (Nat.log 2 (k + 1) + 1) + m * k) := by
          rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (3 * s) := Nat.pow_le_pow_right (by norm_num) (by dsimp [s, sVal]; omega)
    have hT1_r : Pre * 36000 * (2 : ℝ) ^ (m * k) ≤ (2 : ℝ) ^ (3 * s) := by
      rw [hPre_eq]
      have hr : ((36000 * Pre_nat * 2 ^ (m * k) : ℕ) : ℝ) ≤ ((2 ^ (3 * s) : ℕ) : ℝ) := by
        exact_mod_cast hT1_nat
      push_cast at hr
      linarith only [hr]
    calc
      Pre * (6000 * (N_i : ℝ) * (2 : ℝ) ^ (m * k) / (P : ℝ) ^ 3)
          ≤ Pre * (6000 * (6 * x) * (2 : ℝ) ^ (m * k) / (2 : ℝ) ^ (3 * s)) := by
        apply mul_le_mul_of_nonneg_left _ hPre_nonneg
        apply div_le_div₀ (by positivity) _ (by positivity) hP3_ge
        nlinarith only [hNi_le, show (0 : ℝ) ≤ (2 : ℝ) ^ (m * k) by positivity]
      _ = (Pre * 36000 * (2 : ℝ) ^ (m * k) / (2 : ℝ) ^ (3 * s)) * x := by ring
      _ ≤ 1 * x := by
        apply mul_le_mul_of_nonneg_right _ hx_pos.le
        exact (div_le_one (by positivity)).mpr hT1_r
      _ = x := one_mul x
  -- Bound T2: 200 * N_i * H_ioo / P^3 <= T1
  have hT2 : Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
      (200 * (N_i : ℝ) * (H_ioo : ℝ) / (P : ℝ) ^ 3) ≤ x := by
    have hH1 : (1 : ℝ) ≤ (H_ioo : ℝ) := by exact_mod_cast hH_pos_nat
    have hHsq : (H_ioo : ℝ) ≤ (H_ioo : ℝ) ^ 2 := by nlinarith only [hH1]
    have hle : 200 * (N_i : ℝ) * (H_ioo : ℝ) / (P : ℝ) ^ 3 ≤
        6000 * (N_i : ℝ) * (H_ioo : ℝ) ^ 2 / (P : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [hHsq, hNi_pos, hH_pos]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hT1
  -- Bound T3: 200000 * H_ioo^3
  have hT3 : Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) * (200000 * (H_ioo : ℝ) ^ 3) ≤ x := by
    have hcancel : (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) * (200000 * (H_ioo : ℝ) ^ 3) =
        200000 * (2 : ℝ) ^ (m * k) * (H_ioo : ℝ) := by
      rw [← pow_mul]
      field_simp [hH_pos.ne']
    rw [mul_assoc, hcancel, hPre_eq]
    have hT3_nat : Pre_nat * 200000 * 2 ^ ((m + 1) * k) ≤ ⌊x⌋₊ := by
      have hm8 : m ^ 8 ≤ m ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hcoeff : 2048 * 200000 * m ^ 8 ≤ k :=
        le_trans (Nat.mul_le_mul (by norm_num : 2048 * 200000 ≤ 2 ^ 30) hm8) hkm10
      have h1 : Pre_nat * 200000 ≤ k ^ 6 := by
        calc
          Pre_nat * 200000 = (2048 * 200000 * m ^ 8) * k ^ 5 := by dsimp [Pre_nat]; ring
          _ ≤ k * k ^ 5 := Nat.mul_le_mul_right _ hcoeff
          _ = k ^ 6 := by ring
      have h2 : k ^ 6 ≤ 2 ^ k := pow_k_le_two_pow_k hk20 (by norm_num)
      calc
        Pre_nat * 200000 * 2 ^ ((m + 1) * k)
            ≤ 2 ^ k * 2 ^ ((m + 1) * k) := Nat.mul_le_mul_right _ (h1.trans h2)
        _ = 2 ^ ((m + 2) * k) := by rw [← pow_add]; congr 1; ring
        _ ≤ ⌊x⌋₊ := sharpLB_ge_m2 hm hLB
    have hT3_r : (Pre_nat : ℝ) * (200000 * (2 : ℝ) ^ (m * k) * (2 : ℝ) ^ k) ≤ (⌊x⌋₊ : ℝ) := by
      have hr : ((Pre_nat * 200000 * 2 ^ ((m + 1) * k) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast hT3_nat
      push_cast at hr
      rw [show (m + 1) * k = m * k + k by ring, pow_add] at hr
      linarith only [hr]
    calc
      (Pre_nat : ℝ) * (200000 * (2 : ℝ) ^ (m * k) * (H_ioo : ℝ))
          ≤ (Pre_nat : ℝ) * (200000 * (2 : ℝ) ^ (m * k) * (2 : ℝ) ^ k) := by gcongr
      _ ≤ (⌊x⌋₊ : ℝ) := hT3_r
      _ ≤ x := hfl_le
  -- Bounds T4, T5, T6, T7 via modular helpers
  have hT4 : Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
      min (10 ^ 7 * (N_i : ℝ) * (H_ioo : ℝ) / (P : ℝ) ^ (3 / 2 : ℝ))
          (4 * 10 ^ 4 * (N_i : ℝ) ^ (1 / 2 : ℝ) * (H_ioo : ℝ) ^ (3 / 2 : ℝ) *
            (P : ℝ) ^ (1 / 2 : ℝ)) ≤ x := by
    rw [hS_eq]
    exact shell_T4_le hm hk hx hLB hPre_eq hNi_pos hNi_le hH_pos hH_le_2k hP_pos
  have hT5 : Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
      (300 * (N_i : ℝ) ^ (3 / 5 : ℝ) * (H_ioo : ℝ) ^ (6 / 5 : ℝ)) ≤ x := by
    rw [hS_eq]
    exact shell_T5_le hm hk hx hLB hPre_eq hNi_pos hNi_le hH_pos hH_le_2k
  have hT6 : Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
      (800 * (D' : ℝ) ^ (1 / 3 : ℝ) * (H_ioo : ℝ) * (N_i : ℝ) ^ (2 / 3 : ℝ)) ≤ x := by
    rw [hS_eq]
    exact shell_T6_le hm hk hx hLB hPre_nonneg (by positivity) hPreD_le hNi_pos hNi_le hH_pos hH_le_2k
  have hT7 : Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
      (2000 * (D' : ℝ) ^ (1 / 3 : ℝ) * (H_ioo : ℝ) ^ (3 / 2 : ℝ) * (N_i : ℝ) ^ (1 / 2 : ℝ)) ≤ x := by
    rw [hS_eq]
    exact shell_T7_le hm hk hx hLB hPre_nonneg (by positivity) hPreD_le hNi_pos hNi_le hH_pos hH_le_2k
  -- Combine all 7 terms
  have hcard_le := Sextuple.card_badDyadicPrime_le_sextupleCount
    hNi_pos_nat hH_pos_nat hNi_ge hH_le_P2 hL0_ge hD_ge2 hD'_ge2 hD_big hD'_big
  have hsext_le := Sextuple.sextupleCount_le
    hNi_pos_nat hH_pos_nat hP4 hH_le_4P (by omega : 1 ≤ D) hD_le_H (by omega : 1 ≤ D')
  have hcomb : ((m * k : ℕ) : ℝ) ^ 2 *
      (((2 : ℝ) ^ m) ^ k * ((Sextuple.badDyadicPrime N_i H_ioo P L₀).card : ℝ)) ≤ 7 * x := by
    have hstep1 : ((m * k : ℕ) : ℝ) ^ 2 *
        (((2 : ℝ) ^ m) ^ k * ((Sextuple.badDyadicPrime N_i H_ioo P L₀).card : ℝ)) ≤
        Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
          (Sextuple.sextupleCount N_i H_ioo P D D' : ℝ) := by
      calc
        ((m * k : ℕ) : ℝ) ^ 2 *
            (((2 : ℝ) ^ m) ^ k * ((Sextuple.badDyadicPrime N_i H_ioo P L₀).card : ℝ))
            ≤ ((m * k : ℕ) : ℝ) ^ 2 *
              (((2 : ℝ) ^ m) ^ k * (4 * (H_ioo : ℝ) / (L₀ : ℝ) ^ 3 *
                (Sextuple.sextupleCount N_i H_ioo P D D' : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_le (by positivity))
            (by positivity)
        _ ≤ ((m * k : ℕ) : ℝ) ^ 2 *
              (((2 : ℝ) ^ m) ^ k * (4 * (M_sex : ℝ) ^ 3 / (H_ioo : ℝ) ^ 2 *
                (Sextuple.sextupleCount N_i H_ioo P D D' : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _)) (by positivity))
            (by positivity)
        _ = Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
              (Sextuple.sextupleCount N_i H_ioo P D D' : ℝ) := by
          dsimp [Pre]; ring
    have hstep2 : Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) *
        (Sextuple.sextupleCount N_i H_ioo P D D' : ℝ) ≤ 7 * x := by
      have hmul := mul_le_mul_of_nonneg_left hsext_le
        (show (0 : ℝ) ≤ Pre * (((2 : ℝ) ^ m) ^ k / (H_ioo : ℝ) ^ 2) by positivity)
      linarith only [hmul, hT1, hT2, hT3, hT4, hT5, hT6, hT7]
    exact hstep1.trans hstep2
  rw [le_div_iff₀ (pow_pos hmk_pos 2), mul_comm]
  exact hcomb

/-- Sextuple-sieve bucket bound on W_sex = {max P0 (2^s) <= p < 2^(m * k)}. -/
private lemma bucket_sex_bound
    (m k N₀ H H_ioo c K : ℕ) (x : ℝ)
    (hm : 3 ≤ m) (hk : K0 m ≤ k)
    (hx5 : 5 ≤ x)
    (hLB : SharpLB m k x)
    (hN₀_eq : N₀ = 2 * ⌊x⌋₊ + 5) (hN₀_le_3x : (N₀ : ℝ) ≤ 3 * x)
    (hH_ioo_eq : H_ioo = 2 ^ (k - 1)) (hH_eq : H = H_ioo - 1)
    (hIoo_eq : Ioo 0 H_ioo = Icc 1 H)
    (hK_eq : K = 4 * m) (hKc : H ≤ K * c)
    (W_sex S_sex : Finset ℕ)
    (hWsex_spec : ∀ p ∈ W_sex, p.Prime ∧ 2 ^ sVal m k ≤ p ∧ p < 2 ^ (m * k))
    (hSsex_sub : S_sex ⊆ range N₀)
    (hSsex_cov : ∀ v ∈ S_sex,
      c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W_sex, p ^ 2 ∣ v + j)).card) :
    ((2 : ℝ) ^ m) ^ k * (S_sex.card : ℝ) ≤ 13 * x := by
  set s := sVal m k
  set L₀ := (c + m * k - 1) / (m * k)
  set M_sex := 8 * m ^ 2 * k
  set D := 8 * M_sex ^ 2
  set D' := 32 * M_sex ^ 2
  set J := Nat.log 2 N₀ + 1
  have hk2600 : 2600 + 100 * m ≤ k := K0_ge_2600 hm hk
  have hkm10 : 2 ^ 30 * m ^ 10 ≤ k := K0_ge_m10 hk
  have hmk_pos : 1 ≤ m * k := by nlinarith
  have hH_ge : 2 ^ (k - 2) ≤ H := by
    rw [hH_eq, hH_ioo_eq]
    have h1 : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, pow_succ, mul_two]
    have h2 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hL0_ge10 : 10 ≤ L₀ := by
    dsimp [L₀]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < m * k)).mpr
    have h1 : 10 * (m * k) * K ≤ 2 ^ (k - 2) := by
      rw [hK_eq]
      have h40 : 40 * m ^ 2 ≤ k := by
        have hm2 : m ^ 2 ≤ m ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
        exact le_trans (Nat.mul_le_mul (by norm_num : 40 ≤ 2 ^ 30) hm2) hkm10
      have hk2 : k ^ 2 ≤ 2 ^ (k - 2) := by
        have h3 := nat_le_two_pow_div100 k
        calc
          k ^ 2 ≤ (2 ^ (k / 100 + 8)) ^ 2 := Nat.pow_le_pow_left h3 2
          _ = 2 ^ (2 * (k / 100 + 8)) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        10 * (m * k) * (4 * m) = (40 * m ^ 2) * k := by ring
        _ ≤ k * k := Nat.mul_le_mul_right _ h40
        _ = k ^ 2 := by ring
        _ ≤ 2 ^ (k - 2) := hk2
    have h2 : K * (10 * (m * k)) ≤ K * c := by
      calc
        K * (10 * (m * k)) = 10 * (m * k) * K := by ring
        _ ≤ 2 ^ (k - 2) := h1
        _ ≤ H := hH_ge
        _ ≤ K * c := hKc
    have h3 : 10 * (m * k) ≤ c := Nat.le_of_mul_le_mul_left h2 (by rw [hK_eq]; omega)
    omega
  have hH_le_ML : H_ioo ≤ M_sex * L₀ := by
    have hc_le : c ≤ m * k * L₀ := by
      dsimp [L₀]
      have hdm := Nat.div_add_mod (c + m * k - 1) (m * k)
      have hmod : (c + m * k - 1) % (m * k) < m * k := Nat.mod_lt _ (by omega)
      omega
    have h1 : H_ioo ≤ 2 * H := by
      have : 1 ≤ H := by
        have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
        omega
      omega
    calc
      H_ioo ≤ 2 * H := h1
      _ ≤ 2 * (K * c) := Nat.mul_le_mul_left 2 hKc
      _ ≤ 2 * (K * (m * k * L₀)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K hc_le)
      _ = M_sex * L₀ := by rw [hK_eq]; dsimp [M_sex]; ring
  have hN0_ge : 2 ^ ((m + 2) * k) ≤ N₀ := by
    have hfl := sharpLB_ge_m2 hm hLB
    omega
  have hJ_ge : (m + 2) * k + 1 ≤ J := by
    dsimp [J]
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN0_ge
    omega
  have hmk_le_J : m * k ≤ J := by
    have : m * k ≤ (m + 2) * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hN0_lt_2J : N₀ < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N₀
  have h2J_le_2N0 : 2 ^ J ≤ 2 * N₀ := by
    dsimp [J]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega : N₀ ≠ 0))
  have h2J_le_6x : (2 : ℝ) ^ J ≤ 6 * x := by
    have h1 : (2 : ℝ) ^ J ≤ 2 * (N₀ : ℝ) := by exact_mod_cast h2J_le_2N0
    linarith
  have hs_lt_mk : s < m * k := sVal_lt_mk hm hk
  -- Partition S_sex into small v < 2^(J - m*k) and dyadic (v-block, prime-shell) badDyadicPrime sets
  have hsub : S_sex ⊆ range (2 ^ (J - m * k)) ∪
      (range (m * k)).biUnion (fun i =>
        (Ico s (m * k)).biUnion (fun e =>
          Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀)) := by
    intro v hv
    by_cases hv_sm : v < 2 ^ (J - m * k)
    · exact mem_union_left _ (mem_range.mpr hv_sm)
    · apply mem_union_right
      have hv_ge : 2 ^ (J - m * k) ≤ v := Nat.le_of_not_lt hv_sm
      have hv_lt : v < 2 ^ J := lt_trans (mem_range.mp (hSsex_sub hv)) hN0_lt_2J
      have hv_pos : 1 ≤ v := le_trans (Nat.one_le_pow _ _ (by norm_num)) hv_ge
      let u := Nat.log 2 v
      have hu_ge : J - m * k ≤ u := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hv_ge
      have hu_lt : u < J := by
        by_contra hge
        have h1 : 2 ^ J ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
        have h2 : 2 ^ u ≤ v := Nat.pow_log_le_self 2 (by omega)
        omega
      let i := J - 1 - u
      have hi_lt : i < m * k := by dsimp [i]; omega
      have hJi : J - i = u + 1 := by dsimp [i]; omega
      have hv_Ico : v ∈ Ico (2 ^ (J - i) / 2) (2 ^ (J - i)) := by
        rw [hJi, pow_succ]
        have hhalf : 2 ^ u * 2 / 2 = 2 ^ u := by omega
        rw [hhalf]
        exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v⟩
      let covE (e : ℕ) : Finset ℕ := (Ioo 0 H_ioo).filter
        (fun j => ∃ p ∈ Ico (2 ^ e) (2 * 2 ^ e), p.Prime ∧ p ^ 2 ∣ v + j)
      have hcov_sub : (Icc 1 H).filter (fun j => ∃ p ∈ W_sex, p ^ 2 ∣ v + j) ⊆
          (Ico s (m * k)).biUnion covE := by
        intro j hj
        have hjIoo : j ∈ Ioo 0 H_ioo := by rw [hIoo_eq]; exact (mem_filter.mp hj).1
        obtain ⟨p, hpW, hdvd⟩ := (mem_filter.mp hj).2
        have hspec := hWsex_spec p hpW
        let e := Nat.log 2 p
        have he_ge : s ≤ e := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hspec.2.1
        have he_lt : e < m * k := by
          by_contra hge
          have h1 : 2 ^ (m * k) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
          have h2 : 2 ^ e ≤ p := Nat.pow_log_le_self 2 hspec.1.ne_zero
          omega
        refine mem_biUnion.mpr ⟨e, mem_Ico.mpr ⟨he_ge, he_lt⟩, ?_⟩
        simp only [covE, mem_filter]
        refine ⟨hjIoo, p, mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hspec.1.ne_zero, ?_⟩, hspec.1, hdvd⟩
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
        rw [pow_succ] at hlt
        change p < 2 ^ e * 2 at hlt
        omega
      have hex_e : ∃ e ∈ Ico s (m * k), L₀ ≤ (covE e).card := by
        by_contra hnot
        push Not at hnot
        have hsum : c ≤ (m * k) * (L₀ - 1) := by
          calc
            c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W_sex, p ^ 2 ∣ v + j)).card := hSsex_cov v hv
            _ ≤ ((Ico s (m * k)).biUnion covE).card := card_le_card hcov_sub
            _ ≤ ∑ e ∈ Ico s (m * k), (covE e).card := card_biUnion_le
            _ ≤ ∑ _e ∈ Ico s (m * k), (L₀ - 1) := sum_le_sum (fun e he => by
                have := hnot e he; omega)
            _ = (Ico s (m * k)).card * (L₀ - 1) := by rw [sum_const, smul_eq_mul]
            _ ≤ (m * k) * (L₀ - 1) := Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; omega)
        have hlt := mul_pred_div_lt_m c (m * k) hmk_pos (by omega : 1 ≤ L₀)
        change (m * k) * (L₀ - 1) < c at hlt
        omega
      obtain ⟨e, he_Ico, he_card⟩ := hex_e
      refine mem_biUnion.mpr ⟨i, mem_range.mpr hi_lt, mem_biUnion.mpr ⟨e, he_Ico, ?_⟩⟩
      unfold Sextuple.badDyadicPrime
      refine mem_filter.mpr ⟨hv_Ico, ?_⟩
      refine le_trans he_card (card_le_card fun j hj => ?_)
      simp only [covE, mem_filter] at hj ⊢
      exact hj
  have hcard_nat : S_sex.card ≤ 2 ^ (J - m * k) +
      ∑ i ∈ range (m * k), ∑ e ∈ Ico s (m * k),
        (Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card := by
    calc
      S_sex.card ≤ (range (2 ^ (J - m * k)) ∪
          (range (m * k)).biUnion (fun i =>
            (Ico s (m * k)).biUnion (fun e =>
              Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀))).card :=
        card_le_card hsub
      _ ≤ (range (2 ^ (J - m * k))).card +
          ((range (m * k)).biUnion (fun i =>
            (Ico s (m * k)).biUnion (fun e =>
              Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀))).card :=
        card_union_le _ _
      _ ≤ 2 ^ (J - m * k) + ∑ i ∈ range (m * k),
            ((Ico s (m * k)).biUnion (fun e =>
              Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀)).card := by
        rw [card_range]
        exact Nat.add_le_add_left card_biUnion_le _
      _ ≤ 2 ^ (J - m * k) + ∑ i ∈ range (m * k), ∑ e ∈ Ico s (m * k),
            (Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card :=
        Nat.add_le_add_left (sum_le_sum (fun _ _ => card_biUnion_le)) _
  have hcard_r : (S_sex.card : ℝ) ≤ ((2 ^ (J - m * k) : ℕ) : ℝ) +
      ∑ i ∈ range (m * k), ∑ e ∈ Ico s (m * k),
        ((Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℝ) := by
    have h1 : (S_sex.card : ℝ) ≤ ((2 ^ (J - m * k) +
        ∑ i ∈ range (m * k), ∑ e ∈ Ico s (m * k),
          (Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    simpa only [Nat.cast_add, Nat.cast_sum] using h1
  have hsmall_term : ((2 : ℝ) ^ m) ^ k * ((2 ^ (J - m * k) : ℕ) : ℝ) ≤ 6 * x := by
    have heq : ((2 : ℝ) ^ m) ^ k * ((2 ^ (J - m * k) : ℕ) : ℝ) = (2 : ℝ) ^ J := by
      rw [← pow_mul]
      push_cast
      rw [← pow_add, Nat.add_sub_of_le hmk_le_J]
    rw [heq]
    exact h2J_le_6x
  have hbig_term : ((2 : ℝ) ^ m) ^ k *
      (∑ i ∈ range (m * k), ∑ e ∈ Ico s (m * k),
        ((Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℝ)) ≤ 7 * x := by
    rw [mul_sum]
    calc
      ∑ i ∈ range (m * k), ((2 : ℝ) ^ m) ^ k *
          ∑ e ∈ Ico s (m * k),
            ((Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℝ)
          = ∑ i ∈ range (m * k), ∑ e ∈ Ico s (m * k),
              ((2 : ℝ) ^ m) ^ k *
                ((Sextuple.badDyadicPrime (2 ^ (J - i)) H_ioo (2 ^ e) L₀).card : ℝ) := by
        apply sum_congr rfl; intro i _; rw [mul_sum]
      _ ≤ ∑ _i ∈ range (m * k), ∑ _e ∈ Ico s (m * k), (7 * x / ((m * k : ℕ) : ℝ) ^ 2) := by
        apply sum_le_sum; intro i hi
        apply sum_le_sum; intro e he
        have hi_lt : i < m * k := mem_range.mp hi
        have he_ge : s ≤ e := (mem_Ico.mp he).1
        have hNi_ge : H_ioo ≤ 2 ^ (J - i) := by
          rw [hH_ioo_eq]
          apply Nat.pow_le_pow_right (by norm_num)
          have : (m + 2) * k = m * k + 2 * k := by ring
          omega
        have hNi_le : ((2 ^ (J - i) : ℕ) : ℝ) ≤ 6 * x := by
          have h1 : (2 : ℝ) ^ (J - i) ≤ (2 : ℝ) ^ J :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le J i)
          simpa using h1.trans h2J_le_6x
        have hs_le_P : 2 ^ s ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he_ge
        exact sextuple_single_shell_bound m k (2 ^ (J - i)) H_ioo (2 ^ e) L₀ D D' M_sex x
          hm hk hx5 hLB hH_ioo_eq hNi_ge hNi_le hs_le_P hL0_ge10 rfl hH_le_ML rfl rfl
      _ = ((m * k : ℕ) : ℝ) * (((Ico s (m * k)).card : ℝ) * (7 * x / ((m * k : ℕ) : ℝ) ^ 2)) := by
        simp [sum_const, nsmul_eq_mul]
      _ ≤ ((m * k : ℕ) : ℝ) * (((m * k : ℕ) : ℝ) * (7 * x / ((m * k : ℕ) : ℝ) ^ 2)) := by
        have hcard_e : ((Ico s (m * k)).card : ℝ) ≤ ((m * k : ℕ) : ℝ) := by
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le (m * k) s
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hcard_e (by positivity)
      _ = 7 * x := by
        have hne : ((m * k : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
  have hmul := mul_le_mul_of_nonneg_left hcard_r (show (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ k by positivity)
  linarith only [hmul, hsmall_term, hbig_term]

/-- Main multi-bucket CRT + sharp sextuple-sieve bound for k >= K0 m. -/
lemma sieve_bound_large_k (m k : ℕ) (hm : 3 ≤ m) (hk : K0 m ≤ k)
    (x : ℝ) (hx5 : 5 ≤ x) (hLB : SharpLB m k x)
    (smoothBad : Finset ℕ)
    (hsb_sub : smoothBad ⊆ range (2 * ⌊x⌋₊ + 5))
    (hsb_prop : ∀ v ∈ smoothBad, ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)) :
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤
      (4 * (4 * (m : ℝ)) + 13 +
        ((4 * m + 1 : ℕ) : ℝ) ^ 3 * 4 +
        (m : ℝ) * ((4 * m + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m)) * x := by
  let N := 2 * ⌊x⌋₊ + 5
  let H_ioo := 2 ^ (k - 1)
  let H := H_ioo - 1
  let P₀ := 20 * H
  let A := (2 ^ (k + 1)) ^ m
  let c₀ := (H + 3) / 4
  let c := (c₀ + m - 1) / m
  let K := 4 * m
  let s := sVal m k
  let B : ℕ → ℕ := fun r => 2 ^ ((m * k + r - 1) / r)
  have hk2600 : 2600 + 100 * m ≤ k := K0_ge_2600 hm hk
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_ge5 : 5 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx5)
  have hN_le_3x : (N : ℝ) ≤ 3 * x := by
    dsimp [N]
    push_cast
    linarith
  have hpow_half : 2 ^ k / 2 = 2 ^ (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    omega
  have hlogH : 2568 ≤ Nat.log 2 H := by
    apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
    have h1 : 2 ^ 2569 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ 2569 = 2 ^ 2568 + 2 ^ 2568 := by
      rw [show (2569 : ℕ) = 2568 + 1 by norm_num, pow_succ, mul_two]
    have h3 : 1 ≤ 2 ^ 2568 := Nat.one_le_pow _ _ (by norm_num)
    dsimp [H, H_ioo]
    omega
  have hH_ge_pow : 2 ^ (k - 2) ≤ H := by
    dsimp [H, H_ioo]
    have h1 : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, pow_succ, mul_two]
    have h2 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hH_lt_2k : H < 2 ^ k := by
    dsimp [H, H_ioo]
    have h1 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h2k_le_4H : 2 ^ k ≤ 4 * H := by
    have h1 : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have : k = (k - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    omega
  have hH_le_fl : H ≤ ⌊x⌋₊ := by
    have h1 : 2 ^ k ≤ 2 ^ ((m + 2) * k) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left k (by omega))
    have h2 := sharpLB_ge_m2 hm hLB
    omega
  have hNH_le_4fl : N + H ≤ 4 * ⌊x⌋₊ := by
    dsimp [N]
    omega
  have hNH_le_4x : ((N + H : ℕ) : ℝ) ≤ 4 * x := by
    have h1 : ((N + H : ℕ) : ℝ) ≤ 4 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hNH_le_4fl
    linarith
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  have hK_le_pow : K ≤ 2 ^ (m + 2) := by
    have h1 : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
    have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    dsimp [K]
    omega
  have hbig_m : K ^ 2 * m ≤ H := by
    have h1 : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
    have h2 : K ^ 2 * m ≤ 2 ^ (3 * m + 4) := by
      calc
        K ^ 2 * m ≤ (2 ^ (m + 2)) ^ 2 * 2 ^ m :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hK_le_pow 2) h1
        _ = 2 ^ (3 * m + 4) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have h3 : 2 ^ (3 * m + 4) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hKc : H ≤ K * c := by
    have h4c0 : H ≤ 4 * c₀ := by dsimp [c₀]; omega
    have hmc : c₀ ≤ m * c := by
      dsimp [c]
      have hdm := Nat.div_add_mod (c₀ + m - 1) m
      have hmod : (c₀ + m - 1) % m < m := Nat.mod_lt _ (by omega)
      omega
    dsimp [K]
    nlinarith
  have hc_pos : 0 < c := by
    have hH_pos : 0 < H := by
      have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    nlinarith
  have hH_lt_P₀ : H < P₀ := by
    have hH_pos : 0 < H := by
      have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    dsimp [P₀]
    omega
  have hBm_lt_P₀ : B m < P₀ := by
    have hBm_eq : B m = 2 ^ k := by
      dsimp [B]
      congr 1
      have : m * k + m - 1 = m * k + (m - 1) := by omega
      rw [this, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
    rw [hBm_eq]
    dsimp [P₀]
    omega
  have hIoo_eq : Ioo 0 H_ioo = Icc 1 H := by
    ext j
    simp only [mem_Ioo, mem_Icc]
    have hpos : 1 ≤ H_ioo := Nat.one_le_pow _ _ (by norm_num)
    dsimp [H]
    omega
  -- Define prime buckets covering all primes in (P0, 16 * A^2)
  let W_top := (range (16 * A ^ 2)).filter (fun p => p.Prime ∧ 2 ^ (m * k) < p)
  let W_sex := (range (2 ^ (m * k))).filter (fun p => p.Prime ∧ P₀ < p ∧ 2 ^ s ≤ p)
  let W_mid3 := (range (2 ^ s + 1)).filter (fun p => p.Prime ∧ max P₀ (B 3) < p)
  let W_mid (r : ℕ) := (range (B (r - 1) + 1)).filter (fun p => p.Prime ∧ max P₀ (B r) < p)
  let cov (W : Finset ℕ) (v : ℕ) : Finset ℕ :=
    (Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)
  let S_top := smoothBad.filter (fun v => c ≤ (cov W_top v).card)
  let S_sex := smoothBad.filter (fun v => c ≤ (cov W_sex v).card)
  let S_mid3 := smoothBad.filter (fun v => c ≤ (cov W_mid3 v).card)
  let S_mid (r : ℕ) := smoothBad.filter (fun v => c ≤ (cov (W_mid r) v).card)
  -- Pigeonhole decomposition of smoothBad into the m buckets
  have hdecomp : smoothBad ⊆ S_top ∪ S_sex ∪ S_mid3 ∪ (Icc 4 m).biUnion S_mid := by
    intro v hv
    let smallPred : ℕ → Prop := fun j => ∃ p : ℕ, p.Prime ∧ p ≤ P₀ ∧ p ^ 2 ∣ v + j
    let A_small := (Icc 1 H).filter smallPred
    let A_large := (Icc 1 H).filter (fun j => ¬ smallPred j)
    have hsplit : A_small.card + A_large.card = H := by
      have h := card_filter_add_card_filter_not (s := Icc 1 H) (p := smallPred)
      simpa [A_small, A_large, Nat.card_Icc] using h
    have hsm : 4 * A_small.card ≤ 3 * H := by
      have h0 := small_prime_cover_le v H hlogH
      have hcard_eq : A_small.card =
          ((Icc 1 H).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ 20 * H ∧ p ^ 2 ∣ v + j)).card := by
        apply congrArg Finset.card
        ext j
        simp only [A_small, smallPred, P₀, mem_filter]
      rw [hcard_eq]
      exact h0
    have hc0_le : c₀ ≤ A_large.card := by dsimp [c₀]; omega
    have hA_sub : A_large ⊆ cov W_top v ∪ cov W_sex v ∪ cov W_mid3 v ∪
        (Icc 4 m).biUnion (fun r => cov (W_mid r) v) := by
      intro j hj
      have hjIcc : j ∈ Icc 1 H := (mem_filter.mp hj).1
      have hjNot : ¬ smallPred j := (mem_filter.mp hj).2
      have hjIoo : j ∈ Ioo 0 (2 ^ k / 2) := by rw [hpow_half, hIoo_eq]; exact hjIcc
      obtain ⟨p, hp, hdvd, hsmooth⟩ := hsb_prop v hv j hjIoo
      have hP₀_lt : P₀ < p := by
        by_contra hle
        exact hjNot ⟨p, hp, Nat.le_of_not_lt hle, hdvd⟩
      have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))
      have hp_lt : p < 16 * A ^ 2 := smooth_lt_sixteen_sq hA1 hp.one_le hsmooth
      by_cases htop : 2 ^ (m * k) < p
      · apply mem_union_left
        apply mem_union_left
        apply mem_union_left
        exact mem_filter.mpr ⟨hjIcc, p, mem_filter.mpr ⟨mem_range.mpr hp_lt, hp, htop⟩, hdvd⟩
      · have hp_lt_mk : p < 2 ^ (m * k) := by
          have hle : p ≤ 2 ^ (m * k) := Nat.le_of_not_lt htop
          have hne : p ≠ 2 ^ (m * k) := by
            intro heq
            exact two_pow_not_prime (by nlinarith : 2 ≤ m * k) (heq ▸ hp)
          omega
        by_cases hsex : 2 ^ s ≤ p
        · apply mem_union_left
          apply mem_union_left
          apply mem_union_right
          exact mem_filter.mpr ⟨hjIcc, p, mem_filter.mpr
            ⟨mem_range.mpr hp_lt_mk, hp, hP₀_lt, hsex⟩, hdvd⟩
        · have hp_lt_s : p < 2 ^ s := Nat.lt_of_not_le hsex
          by_cases h3 : B 3 < p
          · apply mem_union_left
            apply mem_union_right
            exact mem_filter.mpr ⟨hjIcc, p, mem_filter.mpr
              ⟨mem_range.mpr (by omega), hp, max_lt hP₀_lt h3⟩, hdvd⟩
          · have hp_le_B3 : p ≤ B 3 := Nat.le_of_not_lt h3
            have hm4 : 4 ≤ m := by
              by_contra hlt4
              have hm3 : m = 3 := by omega
              subst hm3
              omega
            obtain ⟨r, hr, hBr_lt, hp_le_Br1⟩ :=
              exists_mid_bucket4 hm4 B (lt_trans hBm_lt_P₀ hP₀_lt) hp_le_B3
            apply mem_union_right
            refine mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hjIcc, p, ?_, hdvd⟩⟩
            exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, max_lt hP₀_lt hBr_lt⟩
    have hcard_sum : A_large.card ≤ (cov W_top v).card + (cov W_sex v).card +
        (cov W_mid3 v).card + ∑ r ∈ Icc 4 m, (cov (W_mid r) v).card := by
      calc
        A_large.card ≤ (cov W_top v ∪ cov W_sex v ∪ cov W_mid3 v ∪
            (Icc 4 m).biUnion (fun r => cov (W_mid r) v)).card := card_le_card hA_sub
        _ ≤ (cov W_top v ∪ cov W_sex v ∪ cov W_mid3 v).card +
            ((Icc 4 m).biUnion (fun r => cov (W_mid r) v)).card := card_union_le _ _
        _ ≤ (cov W_top v ∪ cov W_sex v).card + (cov W_mid3 v).card +
            ∑ r ∈ Icc 4 m, (cov (W_mid r) v).card := by
              have h1 := card_union_le (cov W_top v ∪ cov W_sex v) (cov W_mid3 v)
              have h2 : ((Icc 4 m).biUnion (fun r => cov (W_mid r) v)).card ≤
                  ∑ r ∈ Icc 4 m, (cov (W_mid r) v).card := card_biUnion_le
              omega
        _ ≤ (cov W_top v).card + (cov W_sex v).card + (cov W_mid3 v).card +
            ∑ r ∈ Icc 4 m, (cov (W_mid r) v).card := by
              have h1 := card_union_le (cov W_top v) (cov W_sex v)
              omega
    by_contra hnot
    simp only [mem_union, mem_biUnion, S_top, S_sex, S_mid3, S_mid, mem_filter, not_or,
      not_exists, not_and] at hnot
    have hlt_top : (cov W_top v).card < c := Nat.lt_of_not_le (fun h => hnot.1.1.1 hv h)
    have hlt_sex : (cov W_sex v).card < c := Nat.lt_of_not_le (fun h => hnot.1.1.2 hv h)
    have hlt_mid3 : (cov W_mid3 v).card < c := Nat.lt_of_not_le (fun h => hnot.1.2 hv h)
    have hlt_mid : ∀ r ∈ Icc 4 m, (cov (W_mid r) v).card ≤ c - 1 := by
      intro r hr
      have : ¬ c ≤ (cov (W_mid r) v).card := fun h => hnot.2 r hr hv h
      omega
    have hsum_mid : ∑ r ∈ Icc 4 m, (cov (W_mid r) v).card ≤ (m - 3) * (c - 1) := by
      have hcard_Icc : (Icc 4 m).card = m - 3 := by
        rw [Nat.card_Icc]
        omega
      calc
        ∑ r ∈ Icc 4 m, (cov (W_mid r) v).card ≤ ∑ _r ∈ Icc 4 m, (c - 1) := sum_le_sum hlt_mid
        _ = (Icc 4 m).card * (c - 1) := by rw [sum_const, smul_eq_mul]
        _ = (m - 3) * (c - 1) := by rw [hcard_Icc]
    have htot_lt : A_large.card ≤ m * (c - 1) := by
      have : m * (c - 1) = 3 * (c - 1) + (m - 3) * (c - 1) := by
        have h1 : m = 3 + (m - 3) := by omega
        conv_lhs => rw [h1, add_mul]
      omega
    have hbound_c : m * (c - 1) < c₀ := mul_pred_div_lt_m c₀ m (by omega) hc_pos
    omega
  -- Cardinality split across the m buckets
  have hcard_tot : (smoothBad.card : ℝ) ≤ (S_top.card : ℝ) + (S_sex.card : ℝ) +
      (S_mid3.card : ℝ) + ∑ r ∈ Icc 4 m, ((S_mid r).card : ℝ) := by
    have hnat : smoothBad.card ≤ S_top.card + S_sex.card + S_mid3.card +
        ∑ r ∈ Icc 4 m, (S_mid r).card := by
      calc
        smoothBad.card ≤ (S_top ∪ S_sex ∪ S_mid3 ∪ (Icc 4 m).biUnion S_mid).card :=
          card_le_card hdecomp
        _ ≤ (S_top ∪ S_sex ∪ S_mid3).card + ((Icc 4 m).biUnion S_mid).card := card_union_le _ _
        _ ≤ (S_top ∪ S_sex).card + S_mid3.card + ∑ r ∈ Icc 4 m, (S_mid r).card := by
              have h1 := card_union_le (S_top ∪ S_sex) S_mid3
              have h2 : ((Icc 4 m).biUnion S_mid).card ≤ ∑ r ∈ Icc 4 m, (S_mid r).card :=
                card_biUnion_le
              omega
        _ ≤ S_top.card + S_sex.card + S_mid3.card + ∑ r ∈ Icc 4 m, (S_mid r).card := by
              have h1 := card_union_le S_top S_sex
              omega
    exact_mod_cast hnat
  -- Bound 1: S_top (r = 1, zero +1 error term)
  have hbound_top : ((2 : ℝ) ^ m) ^ k * (S_top.card : ℝ) ≤ 4 * (K : ℝ) * x := by
    have hW_pos : ∀ p ∈ W_top, 0 < p := fun p hp => (mem_filter.mp hp).2.1.pos
    have hW_inv : ∑ p ∈ W_top, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((2 ^ (m * k) : ℕ) : ℝ) := by
      have hsubW : W_top ⊆ Ioo (2 ^ (m * k)) (16 * A ^ 2) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Ioo.mpr ⟨h.2.2, mem_range.mp h.1⟩
      calc
        ∑ p ∈ W_top, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ n ∈ Ioo ((2 : ℕ) ^ (m * k)) (16 * A ^ 2), (1 : ℝ) / (n : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsubW (fun _ _ _ => by positivity)
        _ ≤ 1 / ((2 ^ (m * k) : ℕ) : ℝ) :=
              sum_inv_sq_Ioo_real_le (2 ^ (m * k)) (16 * A ^ 2) (Nat.one_le_pow _ _ (by norm_num))
    have hbd := top_bucket_bound N H (2 ^ (m * k)) c K W_top S_top
      (Nat.one_le_pow _ _ (by norm_num)) hc_pos hKc hW_pos hW_inv
      (fun v hv => hsb_sub (mem_filter.mp hv).1) (fun v hv => (mem_filter.mp hv).2)
    have h2mk_pos : (0 : ℝ) < ((2 ^ (m * k) : ℕ) : ℝ) := by positivity
    have h2mk_eq : ((2 : ℝ) ^ m) ^ k = ((2 ^ (m * k) : ℕ) : ℝ) := by
      rw [← pow_mul]
      norm_cast
    calc
      ((2 : ℝ) ^ m) ^ k * (S_top.card : ℝ)
          ≤ ((2 : ℝ) ^ m) ^ k * ((K : ℝ) * ((N + H : ℕ) : ℝ) / ((2 ^ (m * k) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (K : ℝ) * ((N + H : ℕ) : ℝ) := by
            rw [h2mk_eq]
            field_simp [h2mk_pos.ne']
      _ ≤ (K : ℝ) * (4 * x) := mul_le_mul_of_nonneg_left hNH_le_4x (by positivity)
      _ = 4 * (K : ℝ) * x := by ring
  -- Bound 2: S_sex (sharp sextuple-sieve across dyadic shells and v-blocks)
  have hbound_sex : ((2 : ℝ) ^ m) ^ k * (S_sex.card : ℝ) ≤ 13 * x :=
    bucket_sex_bound m k N H H_ioo c K x hm hk hx5 hLB rfl hN_le_3x rfl rfl hIoo_eq rfl
      hKc W_sex S_sex
      (fun p hp => by
        have h := mem_filter.mp hp
        exact ⟨h.2.1, h.2.2.2, mem_range.mp h.1⟩)
      (fun v hv => hsb_sub (mem_filter.mp hv).1)
      (fun v hv => (mem_filter.mp hv).2)
  -- Bound 3: S_mid3 (r = 3 CRT double-counting)
  have hbound_mid3 : ((2 : ℝ) ^ m) ^ k * (S_mid3.card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ 3 * 4 * x := by
    have hB3_pos : 1 ≤ B 3 := Nat.one_le_pow _ _ (by norm_num)
    have hbig_3 : K ^ 2 * 3 ≤ H := le_trans (Nat.mul_le_mul_left (K ^ 2) hm) hbig_m
    have hW_prime : ∀ p ∈ W_mid3, p.Prime ∧ P₀ < p := by
      intro p hp
      have h := (mem_filter.mp hp).2
      exact ⟨h.1, lt_of_le_of_lt (le_max_left _ _) h.2⟩
    have hW_card : W_mid3.card ≤ 2 ^ s := by
      have hsubW : W_mid3 ⊆ Icc 1 (2 ^ s) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Icc.mpr ⟨h.2.1.one_le, by have := mem_range.mp h.1; omega⟩
      calc
        W_mid3.card ≤ (Icc 1 (2 ^ s)).card := card_le_card hsubW
        _ = 2 ^ s := by simp
    have hW_inv : ∑ p ∈ W_mid3, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B 3 : ℝ) := by
      have hsubW : W_mid3 ⊆ Ioo (B 3) (2 ^ s + 1) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Ioo.mpr ⟨lt_of_le_of_lt (le_max_right _ _) h.2.2, mem_range.mp h.1⟩
      calc
        ∑ p ∈ W_mid3, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ n ∈ Ioo (B 3) (2 ^ s + 1), (1 : ℝ) / (n : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsubW (fun _ _ _ => by positivity)
        _ ≤ 1 / (B 3 : ℝ) := sum_inv_sq_Ioo_real_le (B 3) (2 ^ s + 1) hB3_pos
    have hbd := double_count_crt_bound 3 N H P₀ (B 3) (2 ^ s) c K W_mid3 S_mid3
      hK_pos hB3_pos hH_lt_P₀ hKc hbig_3 hW_prime hW_card hW_inv
      (fun v hv => hsb_sub (mem_filter.mp hv).1) (fun v hv => (mem_filter.mp hv).2)
    have hB3_cube : 2 ^ (m * k) ≤ (B 3) ^ 3 := by
      dsimp [B]
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    have hmain_3 : ((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B 3 : ℝ)) ^ 3) ≤ 3 * x := by
      have hpos : (0 : ℝ) < (B 3 : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hB3_pos) 3
      have hle_3 : ((2 : ℝ) ^ m) ^ k ≤ (B 3 : ℝ) ^ 3 := by
        rw [← pow_mul]
        exact_mod_cast hB3_cube
      have hratio : ((2 : ℝ) ^ m) ^ k * (1 / (B 3 : ℝ)) ^ 3 ≤ 1 := by
        rw [one_div_pow, mul_one_div, div_le_one hpos]
        exact hle_3
      calc
        ((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B 3 : ℝ)) ^ 3)
            = (N : ℝ) * (((2 : ℝ) ^ m) ^ k * (1 / (B 3 : ℝ)) ^ 3) := by ring
        _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = (N : ℝ) := mul_one _
        _ ≤ 3 * x := hN_le_3x
    have herr_3 : ((2 : ℝ) ^ m) ^ k * ((2 ^ s : ℕ) : ℝ) ^ 3 ≤ x := by
      have hnat := mid_bucket3_sharp_le hm hk hLB
      have hreal : ((2 : ℝ) ^ m) ^ k * ((2 ^ s : ℕ) : ℝ) ^ 3 ≤ (⌊x⌋₊ : ℝ) := by
        rw [← pow_mul]
        exact_mod_cast hnat
      linarith only [hreal, hfl_le]
    calc
      ((2 : ℝ) ^ m) ^ k * (S_mid3.card : ℝ)
          ≤ ((2 : ℝ) ^ m) ^ k * (((K + 1 : ℕ) : ℝ) ^ 3 *
              ((N : ℝ) * (1 / (B 3 : ℝ)) ^ 3 + ((2 ^ s : ℕ) : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) ^ 3 *
            (((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B 3 : ℝ)) ^ 3) +
             ((2 : ℝ) ^ m) ^ k * ((2 ^ s : ℕ) : ℝ) ^ 3) := by ring
      _ ≤ ((K + 1 : ℕ) : ℝ) ^ 3 * (3 * x + x) :=
            mul_le_mul_of_nonneg_left (add_le_add hmain_3 herr_3) (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) ^ 3 * 4 * x := by ring
  -- Bound 4: S_mid r for r in Icc 4 m (multi-bucket CRT)
  have hbound_mid : ∀ r ∈ Icc 4 m,
      ((2 : ℝ) ^ m) ^ k * ((S_mid r).card : ℝ) ≤
        ((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x := by
    intro r hr
    have hr4 : 4 ≤ r := (mem_Icc.mp hr).1
    have hrm : r ≤ m := (mem_Icc.mp hr).2
    have hBr_pos : 1 ≤ B r := Nat.one_le_pow _ _ (by norm_num)
    have hbig_r : K ^ 2 * r ≤ H := le_trans (Nat.mul_le_mul_left (K ^ 2) hrm) hbig_m
    have hW_prime : ∀ p ∈ W_mid r, p.Prime ∧ P₀ < p := by
      intro p hp
      have h := (mem_filter.mp hp).2
      exact ⟨h.1, lt_of_le_of_lt (le_max_left _ _) h.2⟩
    have hW_card : (W_mid r).card ≤ B (r - 1) := by
      have hsubW : W_mid r ⊆ Icc 1 (B (r - 1)) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Icc.mpr ⟨h.2.1.one_le, by have := mem_range.mp h.1; omega⟩
      calc
        (W_mid r).card ≤ (Icc 1 (B (r - 1))).card := card_le_card hsubW
        _ = B (r - 1) := by simp
    have hW_inv : ∑ p ∈ W_mid r, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B r : ℝ) := by
      have hsubW : W_mid r ⊆ Ioo (B r) (B (r - 1) + 1) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Ioo.mpr ⟨lt_of_le_of_lt (le_max_right _ _) h.2.2, mem_range.mp h.1⟩
      calc
        ∑ p ∈ W_mid r, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ n ∈ Ioo (B r) (B (r - 1) + 1), (1 : ℝ) / (n : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsubW (fun _ _ _ => by positivity)
        _ ≤ 1 / (B r : ℝ) := sum_inv_sq_Ioo_real_le (B r) (B (r - 1) + 1) hBr_pos
    have hbd := double_count_crt_bound r N H P₀ (B r) (B (r - 1)) c K (W_mid r) (S_mid r)
      hK_pos hBr_pos hH_lt_P₀ hKc hbig_r hW_prime hW_card hW_inv
      (fun v hv => hsb_sub (mem_filter.mp hv).1) (fun v hv => (mem_filter.mp hv).2)
    have hBr_pow : 2 ^ (m * k) ≤ (B r) ^ r := by
      dsimp [B]
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      have hdm := Nat.div_add_mod (m * k + r - 1) r
      have hmod : (m * k + r - 1) % r < r := Nat.mod_lt _ (by omega)
      rw [mul_comm ((m * k + r - 1) / r) r]
      omega
    have hmain_r : ((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B r : ℝ)) ^ r) ≤ 3 * x := by
      have hpos : (0 : ℝ) < (B r : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hBr_pos) r
      have hle_r : ((2 : ℝ) ^ m) ^ k ≤ (B r : ℝ) ^ r := by
        rw [← pow_mul]
        exact_mod_cast hBr_pow
      have hratio : ((2 : ℝ) ^ m) ^ k * (1 / (B r : ℝ)) ^ r ≤ 1 := by
        rw [one_div_pow, mul_one_div, div_le_one hpos]
        exact hle_r
      calc
        ((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B r : ℝ)) ^ r)
            = (N : ℝ) * (((2 : ℝ) ^ m) ^ k * (1 / (B r : ℝ)) ^ r) := by ring
        _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = (N : ℝ) := mul_one _
        _ ≤ 3 * x := hN_le_3x
    have herr_r : ((2 : ℝ) ^ m) ^ k * (B (r - 1) : ℝ) ^ r ≤ (2 : ℝ) ^ m * x := by
      have hnat : 2 ^ (m * k) * (B (r - 1)) ^ r ≤ 2 ^ r * ⌊x⌋₊ := by
        by_cases hm4_eq : m = 4
        · have hr4_eq : r = 4 := by omega
          subst hm4_eq
          subst hr4_eq
          exact mid_bucket4_err_m4 (hLB.2.1 rfl)
        · have hm5 : 5 ≤ m := by omega
          have hBr1_exp := mid_bucket_exp_le5 hm5 hr4 (k := k)
          have hfl5 : 2 ^ ((3 * m - 3) * k) ≤ ⌊x⌋₊ :=
            le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) (hLB.2.2 hm5)
          dsimp [B]
          rw [← pow_mul, ← pow_add, mul_comm ((m * k + (r - 1) - 1) / (r - 1)) r]
          calc
            2 ^ (m * k + r * ((m * k + (r - 1) - 1) / (r - 1)))
                ≤ 2 ^ ((3 * m - 3) * k + r) := Nat.pow_le_pow_right (by norm_num) hBr1_exp
            _ = 2 ^ r * 2 ^ ((3 * m - 3) * k) := by rw [pow_add, mul_comm]
            _ ≤ 2 ^ r * ⌊x⌋₊ := Nat.mul_le_mul_left _ hfl5
      have hreal : ((2 : ℝ) ^ m) ^ k * (B (r - 1) : ℝ) ^ r ≤ (2 : ℝ) ^ r * (⌊x⌋₊ : ℝ) := by
        rw [← pow_mul]
        exact_mod_cast hnat
      have h2r_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hrm
      calc
        ((2 : ℝ) ^ m) ^ k * (B (r - 1) : ℝ) ^ r ≤ (2 : ℝ) ^ r * (⌊x⌋₊ : ℝ) := hreal
        _ ≤ (2 : ℝ) ^ m * x := mul_le_mul h2r_le hfl_le (Nat.cast_nonneg _) (by positivity)
    have hKpow : ((K + 1 : ℕ) : ℝ) ^ r ≤ ((K + 1 : ℕ) : ℝ) ^ m :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K + 1 by omega)) hrm
    calc
      ((2 : ℝ) ^ m) ^ k * ((S_mid r).card : ℝ)
          ≤ ((2 : ℝ) ^ m) ^ k * (((K + 1 : ℕ) : ℝ) ^ r *
              ((N : ℝ) * (1 / (B r : ℝ)) ^ r + (B (r - 1) : ℝ) ^ r)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) ^ r *
            (((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B r : ℝ)) ^ r) +
             ((2 : ℝ) ^ m) ^ k * (B (r - 1) : ℝ) ^ r) := by ring
      _ ≤ ((K + 1 : ℕ) : ℝ) ^ m * (3 * x + (2 : ℝ) ^ m * x) :=
            mul_le_mul hKpow (add_le_add hmain_r herr_r) (by positivity) (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x := by ring
  have hbound_mid_sum : ((2 : ℝ) ^ m) ^ k * (∑ r ∈ Icc 4 m, ((S_mid r).card : ℝ)) ≤
      (m : ℝ) * ((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x := by
    rw [mul_sum]
    calc
      ∑ r ∈ Icc 4 m, ((2 : ℝ) ^ m) ^ k * ((S_mid r).card : ℝ)
          ≤ ∑ _r ∈ Icc 4 m, (((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x) :=
            sum_le_sum hbound_mid
      _ = ((Icc 4 m).card : ℝ) * (((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x) := by
            have hle : ((Icc 4 m).card : ℝ) ≤ (m : ℝ) := by
              rw [Nat.card_Icc]
              exact_mod_cast (show m + 1 - 4 ≤ m by omega)
            exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (m : ℝ) * ((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x := by ring
  -- Combine all four bounds
  have hcomb : ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤
      ((2 : ℝ) ^ m) ^ k * (S_top.card : ℝ) + ((2 : ℝ) ^ m) ^ k * (S_sex.card : ℝ) +
      ((2 : ℝ) ^ m) ^ k * (S_mid3.card : ℝ) +
      ((2 : ℝ) ^ m) ^ k * ∑ r ∈ Icc 4 m, ((S_mid r).card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hcard_tot (show (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ k by positivity)
    linarith only [h1]
  have hK_eq : (K : ℝ) = 4 * (m : ℝ) := by
    dsimp [K]
    push_cast
    ring
  have hK1_eq : ((K + 1 : ℕ) : ℝ) = ((4 * m + 1 : ℕ) : ℝ) := rfl
  rw [hK_eq] at hbound_top
  rw [hK1_eq] at hbound_mid3 hbound_mid_sum
  linarith only [hcomb, hbound_top, hbound_sex, hbound_mid3, hbound_mid_sum]

end ElementaryCRT
end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open Filter Finset Classical in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro m hm
  let K_cut : ℕ := 2 ^ 85 + 2 ^ 30 * m ^ 10
  let C_small : ℝ := 3 * ((2 : ℝ) ^ m) ^ K_cut
  let C_large : ℝ :=
    4 * (4 * (m : ℝ)) + 13 +
      ((4 * m + 1 : ℕ) : ℝ) ^ 3 * 4 +
      (m : ℝ) * ((4 * m + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m)
  let C : ℝ := max C_small C_large
  refine ⟨C, by dsimp [C, C_small]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx5 k h3 h4 h5 _hhi
  dsimp only
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hgeneral : ∀ (S : Finset ℕ),
      S ⊆ range (2 * ⌊x⌋₊ + 5) →
      (∀ v ∈ S, ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)) →
      ((2 : ℝ) ^ m) ^ k * (S.card : ℝ) ≤ C * x := by
    intro S hS_sub hS_prop
    by_cases hk : k < K_cut
    · have hcard : (S.card : ℝ) ≤ 3 * x := by
        have h1 : S.card ≤ 2 * ⌊x⌋₊ + 5 := by
          calc
            S.card ≤ (range (2 * ⌊x⌋₊ + 5)).card := card_le_card hS_sub
            _ = 2 * ⌊x⌋₊ + 5 := card_range _
        have h2 : (S.card : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) + 5 := by exact_mod_cast h1
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
        linarith
      have hpow : ((2 : ℝ) ^ m) ^ k ≤ ((2 : ℝ) ^ m) ^ K_cut :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_of_lt hk)
      calc
        ((2 : ℝ) ^ m) ^ k * (S.card : ℝ)
            ≤ ((2 : ℝ) ^ m) ^ K_cut * (3 * x) :=
              mul_le_mul hpow hcard (by positivity) (by positivity)
        _ = C_small * x := by dsimp [C_small]; ring
        _ ≤ C * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
    · have hk_ge : K_cut ≤ k := Nat.le_of_not_lt hk
      have hbd := OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.sieve_bound_large_k
        m k hm hk_ge x hx5 ⟨h3, h4, h5⟩ S hS_sub hS_prop
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
  have hsub_any : ∀ (inst : DecidablePred (fun v => ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1))),
      ((2 : ℝ) ^ m) ^ k * ((@Finset.filter _ _ inst (range (2 * ⌊x⌋₊ + 5))).card : ℝ) ≤ C * x := by
    intro inst
    exact hgeneral (@Finset.filter _ _ inst (range (2 * ⌊x⌋₊ + 5)))
      (@Finset.filter_subset _ _ inst _)
      (fun _ hv => ((@Finset.mem_filter _ _ inst _ _).mp hv).2)
  exact hsub_any _

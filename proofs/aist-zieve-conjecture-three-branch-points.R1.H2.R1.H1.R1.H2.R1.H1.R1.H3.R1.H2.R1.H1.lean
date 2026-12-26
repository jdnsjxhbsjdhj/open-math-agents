import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (add_cons card_add card_cons card_eq_one card_eq_two card_le_card card_replicate card_zero cons_add cons_erase cons_le_cons count_add count_cons_of_ne count_eq_zero count_filter count_filter_of_pos count_pos count_replicate count_replicate_self count_sub dvd_gcd erase_le exists_mem_of_ne_zero filter_add_not filter_cons_of_pos filter_le filter_le_filter filter_zero gcd_dvd insert_eq_cons join_add join_cons le_add_right le_cons_self le_count_iff_replicate_le le_iff_count le_sum_of_mem map_cons map_le_map mem_add mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_le mem_of_mem_erase mem_replicate pair_comm replicate_add replicate_le_replicate replicate_succ replicate_zero singleton_add singleton_le sub_le_self sum_add sum_cons sum_replicate sum_singleton sum_zero)
open Finset (card_bij card_product card_univ mem_image mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure)

private lemma _aF {α β : Type*} [DecidableEq β]
   (s : Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h : f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _aX {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha : g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _aB {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham : a≤ m
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _aA {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma : m≤ a
     · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _q {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _ai {s : Multiset ℕ} (hs : s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0 : s.gcd=0:=by omega
 have hx0 : x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _ap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
   (hb2 : 2≤ b.card) (hc2 : 2≤ c.card)
   (hbsum : b.sum=d) (hcsum : c.sum=d) (hle : b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1 : b.card * x≤ d:=hbsum ▸ _q hxb;have h2 : c.card * x≤ d:=hcsum ▸ _q hxc
 have h3 : (b.card+c.card) * x≤ 2 * d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have hu4 : 4≤ u:=by omega
 have hf1 : 1≤ f:=by omega
 have hd_eq : d=u+f - 2:=by omega
 by_contra hgt
 have hxf : f+1≤ x:=by omega
 have hmul : u * (f+1)≤ u * x:=Nat.mul_le_mul_left u hxf
 have hbound2 : u * (f+1)+4≤ 2 * u+2 * f:=by omega
 zify at hu4 hf1 hbound2
 nlinarith

private lemma _H {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _d {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s≠ 0:=by
 rintro rfl;simp at h

private lemma _bv {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab : a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _E {m : Multiset ℕ} {v : ℕ}
   (hv : v ∈ m) (hodd : ¬ 2 ∣ v) (h2 : 2 ∈ m) : m.gcd=1:=by
 have hd2 : m.gcd ∣ 2:=gcd_dvd h2;have hdv : m.gcd ∣ v:=gcd_dvd hv;rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2eq
 · exact h1
 · rw [h2eq] at hdv;exact absurd hdv hodd

private lemma _a {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m,k≤ x) :
   k * m.card≤ m.sum:=by
 simpa [mul_comm] using _q h

private lemma _U {s t : Multiset ℕ} (h : s≤ t) : s.sum≤ t.sum:=by
 rw [← tsub_add_cancel_of_le h,sum_add];omega

private lemma _b {m : Multiset ℕ} (k : ℕ) :
   m.filter (· ≠ k)+Multiset.replicate (m.count k) k=m:=by
 induction m using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h : a=k
   · subst h
     rw [Multiset.filter_cons_of_neg t (by simp),Multiset.count_cons_self,
       replicate_succ,add_cons,ih]
   · rw [filter_cons_of_pos t h,count_cons_of_ne (Ne.symm h),
       cons_add,ih]

private lemma _b4 {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m,k≤ x) :
   (m.map (· - k)).sum+k * m.card=m.sum:=by
 induction m using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [map_cons,sum_cons,card_cons,Nat.mul_add,mul_one];clear * - ha ht;omega

private lemma _ag
   (mB mC : Multiset (Multiset ℕ))
   (wB dB wC eC : Multiset ℕ → ℕ)
   (X₀ Y₀ LX UX LY UY : ℕ)
   (hLU_X : LX≤ UX) (hLU_Y : LY≤ UY)
   (hX₀ : LX≤ X₀) (hY₀ : LY≤ Y₀)
   (hstepB : ∀ t ∈ mB,wB t≤ UX - LX+1)
   (hstepC : ∀ t ∈ mC,wC t≤ UY - LY+1)
   (hsupB : X₀ + (mC.map eC).sum≤ UX+(mB.map wB).sum)
   (hsupC : Y₀ + (mB.map dB).sum≤ UY+(mC.map wC).sum) :
   ∃ S Sc : Multiset (Multiset ℕ),S≤ mB∧Sc≤ mC ∧
     LX+(S.map wB).sum≤ X₀ + (Sc.map eC).sum ∧
     X₀ + (Sc.map eC).sum≤ UX+(S.map wB).sum ∧
     LY+(Sc.map wC).sum≤ Y₀ + (S.map dB).sum ∧
     Y₀ + (S.map dB).sum≤ UY+(Sc.map wC).sum:=by
 suffices h : ∀ n : ℕ,∀ S Sc : Multiset (Multiset ℕ),
     S≤ mB→ Sc≤ mC→ (mB - S).card+(mC - Sc).card=n →
     LX+(S.map wB).sum≤ X₀ + (Sc.map eC).sum →
     LY+(Sc.map wC).sum≤ Y₀ + (S.map dB).sum →
     ∃ S' Sc',S'≤ mB∧Sc'≤ mC ∧
       LX+(S'.map wB).sum≤ X₀ + (Sc'.map eC).sum ∧
       X₀ + (Sc'.map eC).sum≤ UX+(S'.map wB).sum ∧
       LY+(Sc'.map wC).sum≤ Y₀ + (S'.map dB).sum ∧
       Y₀ + (S'.map dB).sum≤ UY+(Sc'.map wC).sum by
   exact h (mB.card+mC.card) 0 0 (Multiset.zero_le _) (Multiset.zero_le _) (by simp)
     (by simpa using hX₀) (by simpa using hY₀)
 intro n
 induction n with
 | zero =>
   intro S Sc hSB hSC hn hLX hLY
   have hB0 : mB - S=0:=Multiset.card_eq_zero.mp (by omega)
   have hC0 : mC - Sc=0:=Multiset.card_eq_zero.mp (by omega)
   have hSeq : S=mB:=by have:=tsub_add_cancel_of_le hSB;rw [hB0,zero_add] at this;exact this
   have hSceq : Sc=mC:=by have:=tsub_add_cancel_of_le hSC;rw [hC0,zero_add] at this;exact this
   subst hSeq;subst hSceq;exact ⟨S,Sc,le_rfl,le_rfl,hLX,hsupB,hLY,hsupC⟩
 | succ n ih =>
   intro S Sc hSB hSC hn hLX hLY
   by_cases hUX : X₀ + (Sc.map eC).sum≤ UX+(S.map wB).sum
   · by_cases hUY : Y₀ + (S.map dB).sum≤ UY+(Sc.map wC).sum
     · exact ⟨S,Sc,hSB,hSC,hLX,hUX,hLY,hUY⟩
     · have hneC : mC - Sc≠ 0:=by
         intro h0
         have hSceq : Sc=mC:=by have:=tsub_add_cancel_of_le hSC;rw [h0,zero_add] at this;exact this
         have hS_le_dB : (S.map dB).sum≤ (mB.map dB).sum :=
           _U (map_le_map hSB)
         rw [hSceq] at hUY;omega
       rcases exists_mem_of_ne_zero hneC with ⟨t,ht⟩;have htC : t ∈ mC:=mem_of_le (sub_le_self mC Sc) ht
       have hSc'_le : t::ₘSc≤ mC:=by
         have h1 : ({t} : Multiset (Multiset ℕ))+Sc≤ (mC - Sc)+Sc :=
           add_le_add_left (singleton_le.mpr ht) Sc
         rw [tsub_add_cancel_of_le hSC,singleton_add] at h1;exact h1
       have hn' : (mB - S).card+(mC - (t::ₘSc)).card=n:=by
         have h1 : (mC - Sc).card+Sc.card=mC.card:=by
           have:=congrArg Multiset.card (tsub_add_cancel_of_le hSC);rw [card_add] at this;exact this
         have h2 : (mC - (t::ₘSc)).card+(t::ₘSc).card=mC.card:=by
           have:=congrArg Multiset.card (tsub_add_cancel_of_le hSc'_le);rw [card_add] at this;exact this
         simp only [card_cons] at h2;omega
       have hLY' : LY+((t::ₘSc).map wC).sum≤ Y₀ + (S.map dB).sum:=by
         simp only [map_cons,sum_cons];have:=hstepC t htC;clear * - hUY this hLY hLU_Y;omega
       have hLX' : LX+(S.map wB).sum≤ X₀ + ((t::ₘSc).map eC).sum:=by
         simp only [map_cons,sum_cons];clear * - hLX;omega
       exact ih S (t::ₘSc) hSB hSc'_le hn' hLX' hLY'
   · have hneB : mB - S≠ 0:=by
       intro h0
       have hSeq : S=mB:=by have:=tsub_add_cancel_of_le hSB;rw [h0,zero_add] at this;exact this
       have hSc_le_eC : (Sc.map eC).sum≤ (mC.map eC).sum :=
         _U (map_le_map hSC)
       rw [hSeq] at hUX;omega
     rcases exists_mem_of_ne_zero hneB with ⟨t,ht⟩;have htB : t ∈ mB:=mem_of_le (sub_le_self mB S) ht
     have hS'_le : t::ₘS≤ mB:=by
       have h1 : ({t} : Multiset (Multiset ℕ))+S≤ (mB - S)+S :=
         add_le_add_left (singleton_le.mpr ht) S
       rw [tsub_add_cancel_of_le hSB,singleton_add] at h1;exact h1
     have hn' : (mB - (t::ₘS)).card+(mC - Sc).card=n:=by
       have h1 : (mB - S).card+S.card=mB.card:=by
         have:=congrArg Multiset.card (tsub_add_cancel_of_le hSB);rw [card_add] at this;exact this
       have h2 : (mB - (t::ₘS)).card+(t::ₘS).card=mB.card:=by
         have:=congrArg Multiset.card (tsub_add_cancel_of_le hS'_le);rw [card_add] at this;exact this
       simp only [card_cons] at h2;omega
     have hLX' : LX+((t::ₘS).map wB).sum≤ X₀ + (Sc.map eC).sum:=by
       simp only [map_cons,sum_cons];have:=hstepB t htB;clear * - hUX this hLX hLU_X;omega
     have hLY' : LY+(Sc.map wC).sum≤ Y₀ + ((t::ₘS).map dB).sum:=by
       simp only [map_cons,sum_cons];clear * - hLY;omega
     exact ih (t::ₘS) Sc hS'_le hSC hn' hLX' hLY'

private lemma _ba (m : Multiset ℕ) :
   ∃ P : Multiset (Multiset ℕ),P.join≤ m∧(m - P.join).card≤ 1 ∧
     ∀ t ∈ P,t.card=2:=by
 suffices h : ∀ n : ℕ,∀ m : Multiset ℕ,m.card=n →
     ∃ P : Multiset (Multiset ℕ),P.join≤ m∧(m - P.join).card≤ 1 ∧ ∀ t ∈ P,t.card=2 by
   exact h m.card m rfl
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro m hm
   by_cases hle1 : n≤ 1
   · exact ⟨0,by simp,by simp [hm,hle1],by simp⟩
   · have hne : m≠ 0:=Multiset.card_pos.mp (by omega)
     rcases exists_mem_of_ne_zero hne with ⟨a,ha⟩;let m1:=m.erase a
     have hm1_card : m1.card=n - 1:=by rw [Multiset.card_erase_of_mem ha,hm,Nat.pred_eq_sub_one]
     have hne1 : m1≠ 0:=Multiset.card_pos.mp (by omega)
     rcases exists_mem_of_ne_zero hne1 with ⟨b,hb⟩;let m2:=m1.erase b
     have hm2_card : m2.card=n - 2:=by rw [Multiset.card_erase_of_mem hb,hm1_card,Nat.pred_eq_sub_one];omega
     rcases ih (n - 2) (by omega) m2 hm2_card with ⟨P,hP_le,hP_rem,hP_c2⟩
     have hm_eq : ({a,b} : Multiset ℕ)+m2=m:=by
       have h1 : b::ₘm2=m1:=cons_erase hb;have h2 : a::ₘm1=m:=cons_erase ha;rw [← h2,← h1];change (a::ₘb::ₘ0)+m2=a::ₘb::ₘm2;simp only [cons_add,zero_add]
     refine ⟨({a,b} : Multiset ℕ)::ₘP,?_,?_,?_⟩
     · rw [join_cons,← hm_eq];exact add_le_add le_rfl hP_le
     · rw [join_cons,← hm_eq,add_tsub_add_eq_tsub_left];exact hP_rem
     · intro t ht;rcases mem_cons.mp ht with rfl | htP
       · simp
       · exact hP_c2 t htP

private lemma _S (m : Multiset ℕ) (hm3 : ∀ x ∈ m,3≤ x) :
   ∃ C : Multiset (Multiset ℕ),C.join≤ m∧(m - C.join).card≤ 1 ∧
     (∀ t ∈ C,1≤ t.card∧t.card≤ 2∧2 ∣ t.sum ∧ ∀ x ∈ t,3≤ x):=by
 let ev:=m.filter (fun x => x % 2=0);let od:=m.filter (fun x => x % 2=1)
 have hsplit : ev+od=m:=by
   have h:=filter_add_not (fun x => x % 2=0) m
   have hnot : m.filter (fun x => ¬ x % 2=0)=od:=by
     apply Multiset.filter_congr;intro x _;omega
   rw [hnot] at h;exact h
 rcases _ba od with ⟨P,hP_le,hP_rem,hP_c2⟩;let Ce:=ev.map (fun x => ({x} : Multiset ℕ))
 have hCe_join : Ce.join=ev:=by
   have hjoin_sing : ∀ s : Multiset ℕ,(s.map (fun x => ({x} : Multiset ℕ))).join=s:=fun s => by
     induction s using Multiset.induction_on with
     | empty => simp
     | cons a t ih => simp [ih]
   exact hjoin_sing ev
 refine ⟨Ce+P,?_,?_,?_⟩
 · rw [join_add,hCe_join,← hsplit];exact add_le_add le_rfl hP_le
 · rw [join_add,hCe_join,← hsplit,add_tsub_add_eq_tsub_left];exact hP_rem
 · intro t ht;rcases mem_add.mp ht with htE | htP
   · rcases mem_map.mp htE with ⟨x,hx,rfl⟩;rcases Multiset.mem_filter.mp hx with ⟨hxm,hxev⟩
     refine ⟨by simp,by simp,by simp;omega,fun y hy => ?_⟩
     rw [Multiset.mem_singleton.mp hy];exact hm3 x hxm
   · have hc2 : t.card=2:=hP_c2 t htP;rcases card_eq_two.mp hc2 with ⟨a,b,rfl⟩
     have hab_le : ({a,b} : Multiset ℕ)≤ od :=
       le_trans (le_trans (by
         have h:=cons_erase htP
         rw [← h,join_cons];exact le_add_right _ _) hP_le) le_rfl
     have ha_od : a ∈ od:=mem_of_le hab_le (by simp)
     have hb_od : b ∈ od:=mem_of_le hab_le (by simp)
     rcases Multiset.mem_filter.mp ha_od with ⟨ham,ha1⟩;rcases Multiset.mem_filter.mp hb_od with ⟨hbm,hb1⟩
     refine ⟨by simp,by simp,by simp;omega,fun y hy => ?_⟩
     simp at hy;rcases hy with rfl | rfl
     · exact hm3 _ ham
     · exact hm3 _ hbm

private lemma _g (C : Multiset (Multiset ℕ)) :
   (C.map (fun t => t.sum+2 * t.card)).sum=C.join.sum+2 * C.join.card:=by
 induction C using Multiset.induction_on with
 | empty => simp
 | cons t s ih =>
   simp only [map_cons,sum_cons,join_cons,sum_add,
     card_add,ih]
   omega

private lemma _f (C : Multiset (Multiset ℕ))
   (hge : ∀ t ∈ C,2 * t.card≤ t.sum) :
   (C.map (fun t => t.sum - 2 * t.card)).sum+2 * C.join.card=C.join.sum:=by
 induction C using Multiset.induction_on with
 | empty => simp
 | cons t s ih =>
   have ht:=hge t (mem_cons_self _ _);have hs:=ih (fun u hu => hge u (mem_cons_of_mem hu))
   simp only [map_cons,sum_cons,join_cons,sum_add,
     card_add]
   clear * - ht hs;omega

private lemma _p (C : Multiset (Multiset ℕ))
   (hev : ∀ t ∈ C,2 ∣ t.sum) : 2 ∣ C.join.sum:=by
 induction C using Multiset.induction_on with
 | empty => simp
 | cons t s ih =>
   rw [join_cons,sum_add];exact dvd_add (hev t (mem_cons_self _ _)) (ih (fun u hu => hev u (mem_cons_of_mem hu)))

private lemma _k {s t : Multiset (Multiset ℕ)} (h : s≤ t) : s.join≤ t.join:=by
 have heq:=tsub_add_cancel_of_le h;rw [← heq,join_add];exact Multiset.le_add_left _ _

private noncomputable def _a1 {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
 (_a1 p a).card

private lemma _v {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
   x ∈ _a1 p a↔p.SameCycle a x:=by
 classical
 simp [_a1]

private lemma _bu {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   a ∈ _a1 p a :=
 _v.mpr (SameCycle.refl p a)

private lemma _aZ {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : _a1 p a=_a1 p b:=by
 ext x
 simp only [_v];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _aL {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (_a1 p a) (_a1 p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_v.mp ha).trans (_v.mp hb).symm)

private lemma _aO {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a=a) : _a1 p a={a}:=by
 ext x
 simp only [_v,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ao {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : _a1 p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_v,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _by {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bu p a⟩

private lemma _C {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc : (p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2 : 2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ao hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_aO h]

private lemma _aE {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ao h]

private lemma _j {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a=oL p b:=by
 simp [oL,_aZ h]

private lemma _bF {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb : _a1 p⁻¹ a=_a1 p a:=by
   ext x
   simp only [_v]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _ax {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _F {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _an {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _V {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
   (hk : (p ^ k) a=b) : p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _r {α : Type*} (p : Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _I {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(swap a b * p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q : Perm α := swap a b * p
 have hstep : ∀ u : α,∀ n : ℕ,(∀ k < n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero => intro _;rfl
   | succ n ih =>
     intro hr;have ihn : (q ^ n) u=(p ^ n) u:=ih (fun k hk => hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ihn]
     have hna : p ((p ^ n) u)≠ a:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_an p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb : p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_an p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1 : (p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_F p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) a=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1 : (p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_F p]
       exact _V h1
   exact _V (by rw [hstep a n hr,hn])
 have hqab : q.SameCycle a b:=by
   have hp : p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1 : q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2 : q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_F p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1 : (p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_F p]
       exact (_V h1).symm
     · intro h
       have h1 : (p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_F p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) b=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _V (by rw [hstep b n hr,hn])
 have hclosed : ∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1 : p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2 : p u=b
     · rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     · rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha | hb
       · exact Or.inl (sameCycle_apply_right.mpr ha)
       · exact Or.inr (sameCycle_apply_right.mpr hb)
 have hpow : ∀ n : ℕ,p.SameCycle a ((q ^ n) a)∨p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero => exact Or.inl (SameCycle.refl p a)
   | succ n ih => rw [pow_succ',Perm.mul_apply];exact hclosed _ ih
 intro x;constructor
 · intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact hpow n
 · intro hx;rcases hx with ha | hb
   · exact hqa x ha
   · exact hqab.trans (hqb x hb)

private lemma _aD {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (swap a b * p).SameCycle x y↔p.SameCycle x y:=by
 have hfix : ∀ z,p.SameCycle x z→ (swap a b * p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   · intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   · intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have hpow : ∀ k : ℕ,((swap a b * p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero => rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_V rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _V hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _V (by rw [hpow n,hn])

private lemma _i {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   ∀ x : α,(p * swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have hconj : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
     (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_F p]
 rw [h1]
 have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
   (_I p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_I p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _y {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   (p * swap a b).SameCycle x y↔p.SameCycle x y:=by
 have hconj : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [hconj]
 have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
     (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
   constructor
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;have:=congrArg (fun z => p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
   · rintro ⟨k,hk⟩
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_F p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aD p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aI {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb : _a1 (swap a b * p) a=_a1 p a ∪ _a1 p b:=by
   ext x
   simp only [_v,mem_union];exact _I p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aL hab)]

private lemma _a3 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb : _a1 (p * swap a b) a=_a1 p a ∪ _a1 p b:=by
   ext x
   simp only [_v,mem_union];exact _i p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aL hab)]

private lemma _aU {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb : _a1 (swap a b * p) x=_a1 p x:=by
   ext y
   simp only [_v];exact _aD p ha hb
 simp [oL,horb]

private lemma _G {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb : _a1 (p * swap a b) x=_a1 p x:=by
   ext y
   simp only [_v];exact _y p ha hb
 simp [oL,horb]

private def _A {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _N {m : ℕ} (p : Perm (Fin m)) : _A p 0=0:=rfl

private lemma _J {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   _A p i.succ=(p i).succ:=rfl

private lemma _bh {m : ℕ} : _A (1 : Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _aW {m : ℕ} (p q : Perm (Fin m)) : _A (p * q)=_A p * _A q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bA {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
   _A (p ^ k)=(_A p) ^ k:=by
 induction k with
 | zero => exact _bh
 | succ k ih => rw [pow_succ,pow_succ,_aW,ih]

private lemma _B {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
   (_A p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _bA,_J] at hk;exact _V (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _V (by rw [← _bA,_J,hk])

private lemma _K {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   ¬ (_A p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_N p);exact Fin.succ_ne_zero i this.symm

private lemma _aS {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
   (_A p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv : (_A p)⁻¹ = _A p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_N]
   · rw [Perm.inv_eq_iff_eq];simp [_J]
 have hpow : ∀ n : ℤ,(_A p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _J,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_J,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _ac {m : ℕ} (p : Perm (Fin m)) : oL (_A p) 0=1 :=
 (_C (_A p) 0).mpr (_N p)

private lemma _Q {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   oL (_A p) i.succ=oL p i:=by
 have hbij : _a1 (_A p) i.succ=(_a1 p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_v,_K]
   · simp only [_v,mem_image,_B,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bw {m : ℕ} (p : Perm (Fin m)) :
   (_A p).cycleType=p.cycleType:=by
 let f : Fin m ≃ {x : Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h : _A p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_N]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0 : Fin (m+1))) (by simp)
   · rw [_J]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _M {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (_A p * swap u.succ (0 : Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t : Perm (Fin (m+1)):=swap u.succ 0;let q : Perm (Fin (m+1)):=_A p * t
 have hq0 : q 0=(p u).succ:=by simp [q,t,_J]
 have hqu : q u.succ=0:=by simp [q,t,_N]
 have hqne : ∀ i : Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_J]
 have hstep : ∀ i : Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi : i=u
   · rw [hi];refine ⟨(2 : ℕ),?_⟩;rw [zpow_natCast,sq,Perm.mul_apply,hqu,hq0]
   · exact ⟨1,by simp [hqne i hi]⟩
 constructor
 · intro h
   by_contra hne
   have hinv : ∀ v : Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i : Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j : Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have hau : p.SameCycle a u:=h0 rfl;rw [hq0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact hau.trans ⟨1,rfl⟩⟩
     · intro _ hs;have hai : p.SameCycle a i:=hs i rfl
       by_cases hi : i=u
       · rw [hi,hqu];exact ⟨fun _ => hi ▸ hai,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [hqne i hi]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨1,rfl⟩⟩
   have hinv_back : ∀ v : Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i : Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j : Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have hqinv0 : q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact hqu.symm
     have hqinvpu : q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact hq0.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [hqinv0]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have hai : p.SameCycle a i:=hs i rfl
       by_cases hi : i=p u
       · subst hi;rw [hqinvpu]
         exact ⟨fun _ => hai.trans ⟨-1,by simp⟩,fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have hne' : p⁻¹ i≠ u:=fun heq => hi (by rw [← heq];simp)
         have hqinv : q⁻¹ i.succ=(p⁻¹ i).succ:=by
           rw [Perm.inv_eq_iff_eq];rw [hqne (p⁻¹ i) hne'];simp
         rw [hqinv]
         exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
           fun j hj => by rw [← Fin.succ_injective _ hj];exact hai.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have hpred : ∀ n : ℤ,
       ((q ^ n) a.succ=0→ p.SameCycle a u) ∧
       (∀ j : Fin m,(q ^ n) a.succ=j.succ→ p.SameCycle a j):=by
     intro n
     induction n using Int.induction_on with
     | zero =>
       simp only [zpow_zero,Perm.coe_one,id_eq]
       exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
         fun j hj => by rw [Fin.succ_injective _ hj]⟩
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact hinv _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       exact hinv_back _ ih.1 ih.2
   exact hne ((hpred k).2 b hk)
 · rintro ⟨k,hk⟩
   have hpow : ∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero => simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply]
       exact ih.trans (hstep ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply]
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_F] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _af {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (swap u.succ (0 : Fin (m+1)) * _A p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq : (swap u.succ (0 : Fin (m+1)) * _A p)⁻¹ = _A p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _r,hinv_eq,_M,_r]

private def _e {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _ae {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
   _e p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_e]

private lemma _av {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
   _e p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_e]

private lemma _bs {d₁ d₂ : ℕ} :
   _e (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_e]

private lemma _b5 {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _e (p₁ * q₁) (p₂ * q₂)=_e p₁ p₂ * _e q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_e]

private lemma _br {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_e p₁ p₂)⁻¹ = _e p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _b5,mul_inv_cancel,mul_inv_cancel,_bs])).symm

private lemma _aJ {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i : Fin d₁) :
   (_e p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_ae,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _br,_ae,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _aY {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j : Fin d₂) :
   (_e p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_av,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _br,_av,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _l {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₁) :
   (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aJ] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aJ p₁ p₂ k a⟩

private lemma _aH {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₂) :
   (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aY] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aY p₁ p₂ k a⟩

private lemma _h {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a : Fin d₁) (b : Fin d₂) :
   ¬ (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aJ] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _u {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
   oL (_e p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h : _a1 (_e p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_a1 p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_v,mem_image,_l];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_v,mem_image];constructor
     · intro hsc;exact absurd hsc (_h p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _P {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
   oL (_e p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h : _a1 (_e p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_a1 p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_v,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_h p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_v,mem_image,_aH];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _aq {d : ℕ} (p q : Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _O {d : ℕ} (p : Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _aM {d d' : ℕ} (h : d=d') {a b c : Multiset ℕ}
   (hr : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _W {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z=1) :
   Transitive x y z ↔ ∀ i j : Fin d,∃ g ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),g i=j:=by
 have heq : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) =
     Subgroup.closure ({y,z} : Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx : u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j : Fin d,∃ g ∈ Subgroup.closure ({x,y,z} : Set (Perm (Fin d))),g i=j)↔_;rw [heq]

private lemma _a5 {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_O,hx],by rw [_O,hz],
   by rw [_O,hy],?_,?_⟩
 · have h1 : y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
   have h2 : z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases htr i j with ⟨g,hg,hgj⟩;refine ⟨g,?_,hgj⟩
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹} : Set (Perm (Fin d)))))
   exact hsub hg

private lemma _ar {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne : a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_F p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_F p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab : ca.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_F p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_F p]
 have hdisj_ra : r.Disjoint ca:=by
   intro x
   by_cases hx : p.SameCycle a x
   · exact Or.inl (hr_a x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hdisj_rb : r.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle b x
   · exact Or.inl (hr_b x hx)
   · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have hp_eq : p=ca * cb * r:=by
   have h1 : ca * cb=cb * ca:=hdisj_ab.commute;have h2 : r * ca=ca * r:=hdisj_ra.commute;have h3 : r * cb=cb * r:=hdisj_rb.commute;have h4 : ca * cb⁻¹ = cb⁻¹ * ca:=hdisj_ab.inv_right.commute
   calc p=p * (ca⁻¹ * ca) * (cb⁻¹ * cb):=by simp
     _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by
       calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
         = p * ca⁻¹ * (ca * cb⁻¹) * cb:=by simp [mul_assoc]
         _=p * ca⁻¹ * (cb⁻¹ * ca) * cb:=by rw [h4]
         _=(p * ca⁻¹ * cb⁻¹) * (ca * cb):=by simp [mul_assoc]
         _=(p * ca⁻¹ * cb⁻¹) * (cb * ca):=by rw [h1]
         _=(p * ca⁻¹ * cb⁻¹) * cb * ca:=by simp [mul_assoc]
     _=r * cb * ca:=rfl
     _=cb * r * ca:=by rw [h3]
     _=cb * (r * ca):=by rw [mul_assoc]
     _=cb * (ca * r):=by rw [h2]
     _=(cb * ca) * r:=by rw [← mul_assoc]
     _=(ca * cb) * r:=by rw [h1]
 have horb_q : _a1 q a=_a1 p a ∪ _a1 p b:=by
   ext x
   simp only [_v,mem_union];exact _I p hab x
 have hqa_ne : q a≠ a:=by
   intro h;have hqab : q.SameCycle a b:=(_I p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc : qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card : qa.support.card=oL p a+oL p b:=by
   rw [← _ao hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_aL hab)]
   rfl
 have hdisj_qar : qa.Disjoint r:=by
   intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_I p hab x).mp h))
 have hq_eq : q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · have hrx : r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx : q.SameCycle a x:=(_I p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx : r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_I p hab (p x)).mp h with h1 | h2
       · exact hx.1 (sameCycle_apply_right.mp h1)
       · exact hx.2 (sameCycle_apply_right.mp h2)
     have hqapx : qa (p x)=p x:=cycleOf_apply_of_not_sameCycle hnq
     have hqx : q x=p x:=by
       change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
       · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
       · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
     change q x=qa (r x);rw [hrx,hqapx,hqx]
 have hq_ct : q.cycleType={oL p a+oL p b}+r.cycleType:=by
   rw [hq_eq,hdisj_qar.cycleType_mul,hqa_cyc.cycleType,hqa_card]
 have hp_ct : p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by
   have hdisj_abr : (ca * cb).Disjoint r:=hdisj_ra.symm.mul_left hdisj_rb.symm;rw [hp_eq,hdisj_abr.cycleType_mul,hdisj_ab.cycleType_mul]
 have hunit : ∀ u : Fin d,
     (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
     (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
   intro u
   by_cases hu : p u=u
   · have h1 : p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2 : oL p u=1:=(_C p u).mpr hu;simp [hu,h1,h2]
   · have h1 : (p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2 : oL p u=(p.cycleOf u).support.card:=_aE hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_ax q;have hple:=_ax p
 have hfix_cnt : (if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1 : q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [hq_ct];simp
   have h2 : p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [hp_ct];simp [add_assoc]
   have h3 : ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=hua.2;have h4 : cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=hub.2;omega
 have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← hfix_cnt,replicate_add,replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [hrep,hq_ct,hp_ct];have hpair : ({oL p a,oL p b} : Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [hpair,← hua.1,← hub.1];simp only [ca,cb];abel

private lemma _n {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_aq];exact _ar p hab

private lemma _Z {m : ℕ} (p : Perm (Fin m)) :
   fullCycleType (_A p)=fullCycleType p+{1}:=by
 have hle:=_ax p;simp only [fullCycleType,_bw]
 have hsub : m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _T {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_by p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u : Fin d => oL p u=1)).card
   have hct : (fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,count_replicate_self]
     have h0 : p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt : Finset.univ.filter (fun u : Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_C,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct : (fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1 : 1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aF];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi : Finset.univ.filter (fun u : Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne : p u≠ u:=fun hfix => by rw [(_C p u).mpr hfix] at ho;omega
       have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _aE hu_ne];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact hu_ne
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have hcu : c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have hu_ne : p u≠ u:=by rw [← hcu];exact Perm.mem_support.mp hu_in
       have hc_eq : p.cycleOf u=c:=by
         have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0 | h0
         · rw [Perm.cycleOf_apply_self] at h0;exact hu_ne h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_aE hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _o {d m : ℕ} {p : Perm (Fin d)}
   (hm : m ∈ fullCycleType p) : ∃ u : Fin d,oL p u=m:=by
 classical
 have hpos : 0 < (fullCycleType p).count m:=count_pos.mpr hm
 have hm_pos : 0 < m:=by
   by_contra h0
   have hm0 : m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
   rw [← _T];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(Finset.mem_filter.mp hu).2⟩

private lemma _bH {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_A x * ty;let y':=_A y;let z':=t * _A z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL y' e.succ=oL y e∧(∀ f : Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : ty * _A y=_A y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_N,_J]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_N,_J]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_J,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_A x * (ty * _A y) * (t * _A z):=by simp [x',y',z',mul_assoc]
     _=_A x * (_A y * t) * (t * _A z):=by rw [hty_conj]
     _=_A x * _A y * (t * t) * _A z:=by group
     _=_A x * _A y * _A z:=by simp [t]
     _=_A (x * y * z):=by rw [← _aW,← _aW]
     _=1:=by rw [hxyz,_bh]
 have htr' : Transitive x' y' z':=by
   rw [_W hmul];have htr_yz:=(_W hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : z' 0=u.succ:=by simp [z',t,_N]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz : z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_J,_N,haz]⟩
     · have hne : (z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_J,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin m))),
       ∀ a : Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h' : g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_an g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_A x).SameCycle (y u).succ 0:=_K x (y u);have hnz : ¬ (_A z).SameCycle u.succ 0:=_K z u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_n (_A x) hnx;rw [_Z,_Q,_ac] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'=fullCycleType y+{1}:=_Z y
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_ar (_A z) hnz;rw [_Z,_Q,_ac] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0 : z'.SameCycle u.succ 0 :=
   (_I (_A z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=1:=_ac y
 have hoL_z0 : oL z' 0=oL z u+1:=by
   rw [← _j hz_sc0,_aI (_A z) hnz,_Q,_ac]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_A z).SameCycle u.succ e.succ:=fun h =>
     hne ((_B z u e).mp h)
   have h2 : ¬ (_A z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _K z e h.symm
   refine ⟨by rw [_aU (_A z) h1 h2,_Q],fun hsc => ?_⟩
   rcases (_I (_A z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_A z).SameCycle u.succ e.succ:=(_B z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_I (_A z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_aI (_A z) hnz,_Q,_ac,
     _j hse]
 · intro e;exact ⟨_Q y e,fun f => _B y e f⟩

private lemma _bG {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let x':=t * _A x * t;let y':=t * _A y;let z':=_A z * t
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e : Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=t * _A x * (t * t) * _A y * _A z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_A x * _A y * _A z) * t:=by simp [t,mul_assoc]
     _=t * _A (x * y * z) * t:=by rw [← _aW,← _aW]
     _=1:=by rw [hxyz,_bh,mul_one];simp [t]
 have htr' : Transitive x' y' z':=by
   rw [_W hmul];have htr_yz:=(_W hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : y' 0=u.succ:=by simp [y',t,_N]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay : y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_J,_N,hay]⟩
       · have hne : (y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_J,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau : a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_N,_J]⟩
       · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_J]⟩
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin m))),
       ∀ a : Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact (hstep a).1
       · exact (hstep a).2
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h' : g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_an g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_A y).SameCycle u.succ 0:=_K y u;have hnz : ¬ (_A z).SameCycle u.succ 0:=_K z u
 have hfx : fullCycleType x'=fullCycleType x+{1}:=by
   have htinv : t=t⁻¹ := by simp [t]
   rw [show x'=t * _A x * t⁻¹ by rw [← htinv],_aq,_Z]
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_ar (_A y) hny;rw [_Z,_Q,_ac] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_n (_A z) hnz;rw [_Z,_Q,_ac] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_A y).SameCycle u.succ e.succ:=fun h =>
     hne ((_B y u e).mp h)
   have h2 : ¬ (_A y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _K y e h.symm
   refine ⟨by rw [_aU (_A y) h1 h2,_Q],fun hsc => ?_⟩
   rcases (_I (_A y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_A y).SameCycle u.succ e.succ:=(_B y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_I (_A y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_aI (_A y) hny,_Q,_ac,
     _j hse]
 · intro e hne
   have h1 : ¬ (_A z).SameCycle u.succ e.succ:=fun h =>
     hne ((_B z u e).mp h)
   have h2 : ¬ (_A z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _K z e h.symm
   refine ⟨by rw [_G (_A z) h1 h2,_Q],fun hsc => ?_⟩
   rcases (_i (_A z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_A z).SameCycle u.succ e.succ:=(_B z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_i (_A z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _j hsc,_a3 (_A z) hnz,_Q,_ac,
     _j hse]

private def _z (d : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g : Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u : Fin d,∃ w : Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u : Fin d,∃ w : Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _aa {d d' : ℕ} (h : d=d') {b c : Multiset ℕ}
   (ht : _z d b c) : _z d' b c:=by
 subst h;exact ht

private lemma _ad {d : ℕ} {b c : Multiset ℕ}
   (ht : _z d b c) : _z d c b:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hzi : z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hface_iff : ∀ w : Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_r,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv : oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_v];exact _r x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_O,hfx,add_comm]
 · rw [_O,hfz]
 · rw [_O,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_r z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_r y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bd : _z 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_aO (rfl : (1 : Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _be (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
   k≤ d →
   (∃ (x y z : Perm (Fin d)) (g u : Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     (∀ v : Fin d,∃ w : Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin d,∃ w : Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z : Perm (Fin (d+r))) (g u : Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero => intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bG hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x':=t * _A x * t;let y':=t * _A y;let z':=_A z * t;let g':=t g.succ
   have hsc_x' : ∀ a b : Fin (d+r+1),x'.SameCycle a b↔(_A x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x'=t * _A x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _A x * t⁻¹) ^ n=t * (_A x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _A x * t⁻¹) ^ n=t * (_A x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL' : oL x' g'=k:=by
     have hcard : (_a1 x' g').card=(_a1 (_A x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_v] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_v] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_v,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_Q,hgoL]
   have hfx'' : fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _A x * t)=_;rw [hfx',hfx]
     have hrep : Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy'' : fullCycleType y'=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy'
     have h1 : fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
       rw [hfy',show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hfz'' : fullCycleType z'=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz'
     have h1 : fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
       rw [hfz',show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h1
   have hy_face_lift : ∀ e : Fin (d+r),x.SameCycle g (y e)→ x'.SameCycle g' (y' e.succ):=by
     intro e he;rw [hsc_x']
     have h1 : t g'=g.succ:=by simp [g',t]
     have h2 : t (y' e.succ)=(y e).succ:=by simp [y',t,_J]
     rw [h1,h2,_aS];exact he
   have h0_y : y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_N]⟩
   have h0_z : z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_N]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_af y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_af y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_M z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_M z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _a0 {d m y0 : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmy : m < y0) (hk_le : b.card+c.card≤ d)
   (ht : _z d b ((y0 - m)::ₘc)) :
   _z (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem : y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _o hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - m:=by rw [← _j hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _j hu_face,hgoL]
 rcases _bH hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_A x * swap (y u).succ (0 : Fin (d+1));let y1:=_A y;let z1:=swap u.succ (0 : Fin (d+1)) * _A z;let g1 : Fin (d+1):=g.succ
 have hk_eq : b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1 : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_M x (y u) g (y u)).mpr hu_face;rw [_j hsc_gu];have hns : ¬ (_A x).SameCycle (y u).succ 0:=_K x (y u);have ho:=_a3 (_A x) hns;rw [_Q,_ac,hxu_oL,hk_eq] at ho;exact ho
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL,hk_eq] at hfx1
   have h1 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1]
     have hrep : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
     rw [hrep];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hfy1' : fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1' : fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h1 : fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have hx1_g0 : x1.SameCycle g1 0:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_M x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_N]⟩
 have hyf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_N] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_aS y e w).mpr hw1,
       by simpa [y1,_J] using (_M x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_N] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_af z u e w).mpr hw1,
       by simpa [y1,_J] using (_M x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d+1))) (g1 u1 : Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _be (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have h1m : 1+(m - 1)=m:=by omega
 have hy0m : y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq : (m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _aa hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bi {d g : ℕ} {b c : Multiset ℕ} (_hd : 1≤ d) (hg : 1≤ g)
   (ht : _z d b c) :
   _z (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases hg1 : g=1
 · subst hg1;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2 : 2≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 let z0 : Fin g:=⟨0,by omega⟩
 let glast : Fin g:=⟨g - 1,by omega⟩
 have hnot0 : ¬ (0 < z0.val):=by change ¬ (0 < 0);omega
 have hnot_glast : ¬ (glast.val+1 < g):=by change ¬ (g - 1+1 < g);omega
 let Xp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p => if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩ => by by_cases hk : k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩ => by by_cases hk : k=z0 <;> simp [hk] }
 let Yp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,glast)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_an,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_F,hkz] }
 let Zp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_an,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_F,hkl] }
 have hXYZ : Xp * Yp * Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk : 0 < k.val
   · have hZp_v : Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have hlt : k.val - 1+1 < g:=by omega
     have hkeq : (⟨k.val - 1+1,hlt⟩ : Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have hYp_v : Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by
       change (if h : k.val - 1+1 < g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos hlt,hkeq]
     have hne0 : k≠ z0:=fun h => by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have hXp_v : Xp (e,k)=(e,k):=by simp [Xp,hne0]
     rw [hZp_v,hYp_v,hXp_v]
   · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
     have hZp_v : Zp (e,k)=(z e,glast):=by simp [Zp,hk]
     have hYp_v : Yp (z e,glast)=(y (z e),z0):=by
       change (if h : glast.val+1 < g then (z e,⟨glast.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg hnot_glast]
     have hXp_v : Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have hxyz_e : x (y (z e))=e:=by
       have:=congrArg (fun p : Perm (Fin d) => p e) hxyz;simpa [Perm.mul_apply] using this
     rw [hZp_v,hYp_v,hXp_v,hxyz_e,hkz]
 have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have hYp_g : ∀ e : Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have hpow : Yp ^ g=Yp * Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply,hYp_pow e (g - 1) (by omega)]
   have hnot : ¬ (g - 1+1 < g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,hnot,↓reduceDIte]
 have hYp_mg : ∀ (e : Fin d) (n : ℤ),(Yp ^ (n * (g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2 : (n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hYp_g ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_F]
 have hZp_pow_down : ∀ (e : Fin d) (j : ℕ),j < g→ (Zp ^ j) (e,glast)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero => intro _;simp [glast]
   | succ j ih =>
     intro hj
     rw [pow_succ',Perm.mul_apply,ih (by omega)]
     have hpos : 0 < g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,hpos,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have hZp_g : ∀ e : Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have hpow : Zp ^ g=Zp ^ (g - 1) * Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [hpow,Perm.mul_apply]
   have hz_step : Zp (e,z0)=(z e,glast):=by
     simp only [Zp,Equiv.coe_fn_mk,hnot0,↓reduceDIte]
   rw [hz_step,hZp_pow_down (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have hZp_mg : ∀ (e : Fin d) (n : ℤ),(Zp ^ (n * (g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     have h1 : ((n : ℤ)+1) * (g : ℤ)=(g : ℤ)+(n : ℤ) * (g : ℤ):=by ring
     have h2 : (n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_one,Perm.mul_apply,zpow_natCast];exact hZp_g ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ)+(-(n : ℤ)) * (g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_F]
 have hYp_sc_k : ∀ (e : Fin d) (k : Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq : (⟨g - 1 - (g - 1 - k.val),by omega⟩ : Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [heq] using h⟩
 have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hred : Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
      fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq : m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0 : 0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg : r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hYp_mg] at hm;have hrn : r=(r.toNat : ℤ):=(Int.toNat_of_nonneg hr0).symm
     rw [hrn,zpow_natCast,hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
     have h1 : (y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hYp_mg,hn]⟩
 have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have hsc0 : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
   have hred : Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
      fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
   rw [hred];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have hm_eq : m=r+q * (g : ℤ):=by
       have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have hr0 : 0≤ r:=Int.emod_nonneg m (by positivity)
     have hrg : r < (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [hm_eq,zpow_add,Perm.mul_apply,hZp_mg] at hm
     by_cases hr_zero : r=0
     · rw [hr_zero,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have hr1 : r=(r.toNat - 1 : ℕ)+1:=by omega
       have hr_lt : r.toNat - 1 < g:=by omega
       rw [hr1,zpow_add_one,Perm.mul_apply] at hm
       have hz_s : Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),glast):=by simp [Zp,z0]
       rw [hz_s,zpow_natCast,hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm;have h2:=congrArg (fun p : Fin d × Fin g => p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n * (g : ℤ),by rw [hZp_mg,hn]⟩
 have hXp_pow : ∀ (e : Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       zpow_add,zpow_one,Perm.mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       zpow_add,zpow_neg_one,Perm.mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [hXp_pow] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [hXp_pow,hn]⟩
 have hXp_fix : ∀ (e : Fin d) (k : Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk => by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d * g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
   MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u => by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have hXYZ' : X * Y * Z=1:=by
   change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,hXYZ,map_one]
 have htr' : Transitive X Y Z:=by
   rw [_W hXYZ'];have htr_yz:=(_W hxyz).mp htr;let G:=Subgroup.closure ({Y,Z} : Set (Perm (Fin (d * g))))
   have hY_mem : Y ∈ G:=subset_closure (by simp)
   have hZ_mem : Z ∈ G:=subset_closure (by simp)
   have hlift_k : ∀ (e : Fin d) (k : Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem hY_mem _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,hYp_pow e k.val k.isLt]⟩
   have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),
       ∀ e : Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 hp0
     induction hp0 using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl | rfl
       · exact ⟨Y ^ g,G.pow_mem hY_mem _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hYp_g]⟩
       · exact ⟨Z ^ g,G.pow_mem hZ_mem _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,hZp_g]⟩
     | one => intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,hpb,hb⟩;rcases iha (b e) with ⟨pa,hpa,ha⟩
       exact ⟨pa * pb,G.mul_mem hpa hpb,by rw [Perm.mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,hpa,ha⟩;refine ⟨pa⁻¹,G.inv_mem hpa,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases hlift_k ei ki with ⟨p1,hp1,h1⟩;rcases htr_yz ei ej with ⟨p0,hp0,h0⟩;rcases hlift_yz p0 hp0 ei with ⟨p2,hp2,h2⟩;rcases hlift_k ej kj with ⟨p3,hp3,h3⟩;refine ⟨p3 * p2 * p1⁻¹,G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1),?_⟩;rw [Perm.mul_apply,Perm.mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_v] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_v,hsc_congr];exact _v.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb : _a1 Yp (e,k)=_a1 y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_v,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb : _a1 Zp (e,k)=_a1 z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_v,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e : Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_v,hXp_sc0] at h;exact _v.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_v,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_v.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_v.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_C Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m=0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _o h with ⟨u,hu⟩;exact (_by _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _o hq with ⟨u,hu⟩;have hq_pos : 0 < q:=hu ▸ _by p u
       exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_T]
   have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [Finset.mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=hoL_P (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← hoL_congr,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [Finset.mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [Finset.mem_filter];refine ⟨mem_univ _,?_⟩;rw [hoL_congr,hoL_P];exact hv.2
   rw [hcard_eq]
   by_cases hdvd : g ∣ m
   · rcases hdvd with ⟨q,rfl⟩
     have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=g * q) =
         (Finset.univ.filter (fun e : Fin d => oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega : g≠ 0)]
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _T]
     have hcnt : ((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0 : ((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx' : fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add : fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0 : m=0
     · subst hm0
       have h1 : (fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h => by
         rcases _o h with ⟨u,hu⟩;exact (_by _ u).ne' hu)
       have h2 : (fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _o h with ⟨u,hu⟩;exact (_by _ u).ne' hu)
       rw [h1,h2]
     have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_T,count_add,mul_add,_T]
     have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u=m)).card =
         (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [Finset.mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← hoL_congr];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [Finset.mem_filter] at hv
         exact ⟨φ v,Finset.mem_filter.mpr ⟨mem_univ _,by rw [hoL_congr];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [hcard_eq]
     by_cases hm1 : m=1
     · subst hm1
       have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=1) =
           ((Finset.univ.filter (fun e : Fin d => oL x e=1)) ×ˢ ({z0} : Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,mem_union,Finset.mem_product,
           Finset.mem_singleton,Finset.mem_erase]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         count_replicate_self,one_mul]
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,Finset.mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e : Fin d => oL x e=m)) ×ˢ ({z0} : Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_product,Finset.mem_singleton]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← replicate_add]
   congr 1
   have hkd : b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx : (fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_ax x;omega
     rw [hsumx] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have : d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg : d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map : (b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),hXYZ',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hcard_map,hoL_congr,hoL_X0,hgoL]
 · rw [hcard_map];exact hfx'
 · rw [← hfy];exact hmap_fct Yp y hoL_Y
 · rw [← hfz];exact hmap_fct Zp z hoL_Z
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hyf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw : Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases hzf e with ⟨w,hw1,hw2⟩;refine ⟨φ (w,glast),(hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1),?_⟩
   have hYw : Y (φ (w,glast)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : glast.val+1 < g then (w,⟨glast.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg hnot_glast]
   rw [hYw,hsc_congr,hXp_sc0];exact ⟨rfl,hw2⟩

private lemma _as {d xb yc : ℕ} {b c : Multiset ℕ}
   (hb3 : 3≤ b.card) (hc3 : 3≤ c.card)
   (hbpos : ∀ x ∈ b,0 < x) (hcpos : ∀ x ∈ c,0 < x)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hg1 : (b+c).gcd=1) (hle : b.card+c.card - 1≤ d)
   (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b,xb≤ y) (hxb_c : ∀ y ∈ c,xb≤ y)
   (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
   ∃ y ∈ c,xb < y ∧
     ((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd * (b.card+c.card - 2)≤ d - xb:=by
 set b_rest:=b.erase xb
 have hbr_sum : b_rest.sum=d - xb:=by
   have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
 have hbr_card : b_rest.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(b_rest+c1).gcd
 by_cases h1 : g1 * (b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,hyc_in,hxb_lt,h1⟩
 · have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
     _ap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2 : 2≤ g1:=by
     have hg1_pos : 0 < g1:=_ai (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (mem_of_mem_erase h)
       · rcases mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (mem_of_mem_erase h'))
     by_contra hlt;have hg1_1 : g1=1:=by omega
     rw [hg1_1,one_mul] at h1;omega
   have hce_ne : c.erase yc≠ 0:=by
     intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hyc_in] at this;simp at this;omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2,hy2_er⟩;have hy2_in : y2 ∈ c:=mem_of_mem_erase hy2_er;have hg1_dvd_br : ∀ z ∈ b_rest,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
   have hg1_dvd_sub1 : g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have hg1_ndvd_xb : ¬ g1 ∣ xb:=by
     intro hdvd
     have hdvd_yc : g1 ∣ yc:=by
       have : yc=(yc - xb)+xb:=by omega
       rw [this];exact Nat.dvd_add hg1_dvd_sub1 hdvd
     have hall : ∀ z ∈ b+c,g1 ∣ z:=by
       intro z hz;rcases mem_add.mp hz with h | h
       · by_cases hzx : z=xb;rwa [hzx];exact hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h)
       · by_cases hzy : z=yc;rwa [hzy];exact hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h)
     have h1' : g1 ∣ (b+c).gcd:=dvd_gcd.mpr hall
     rw [hg1] at h1';have:=Nat.le_of_dvd (by decide) h1';omega
   have hxb_lt2 : xb < y2:=by
     have hle2 : xb≤ y2:=hxb_c y2 hy2_in;have hne2 : y2≠ xb:=fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(b_rest+c2).gcd
   by_cases h2 : g2 * (b.card+c.card - 2)≤ d - xb
   · exact ⟨y2,hy2_in,hxb_lt2,h2⟩
   · exfalso
     have hg2_ge2 : 2≤ g2:=by
       have hg2_pos : 0 < g2:=_ai (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (mem_of_mem_erase h)
         · rcases mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (mem_of_mem_erase h'))
       by_contra hlt;have hg2_1 : g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
     have hcop : Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1 : p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2 : p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc : p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_bv hyc_in hy2_er))
       have hp_xb : p ∣ xb:=by
         have hsub : p ∣ yc - xb:=dvd_trans hp1 hg1_dvd_sub1
         have : xb=yc - (yc - xb):=by omega
         rw [this];exact Nat.dvd_sub hp_yc hsub
       have hall : ∀ z ∈ b+c,p ∣ z:=by
         intro z hz;rcases mem_add.mp hz with h | h
         · by_cases hzx : z=xb;rwa [hzx];exact dvd_trans hp1 (hg1_dvd_br z ((mem_erase_of_ne hzx).mpr h))
         · by_cases hzy : z=yc;rwa [hzy];exact dvd_trans hp1 (hg1_dvd_c1 z ((mem_erase_of_ne hzy).mpr h))
       rw [← hg1];exact dvd_gcd.mpr hall
     have hbr_ge : b_rest.card * (g1 * g2)≤ b_rest.sum:=by
       apply _q;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card : c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [Multiset.card_erase_of_mem hy2_er,Multiset.card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge : c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _q;intro z hz;have hz1 : z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc : z ∈ c:=mem_of_mem_erase hz1
       have hz2 : z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3' : c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',Multiset.cons_swap]
         have h4' : c.erase y2=yc::ₘc_rem:=by rw [h3',Multiset.erase_cons_head]
         rw [h4'];exact mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le : c_rem.sum+2≤ d - xb:=by
       have h1':=congrArg Multiset.sum (cons_erase hy2_er);have h2':=congrArg Multiset.sum (cons_erase hyc_in);rw [hcsum,sum_cons] at h2';rw [sum_cons] at h1';have hyc_pos:=hcpos yc hyc_in;dsimp only [c_rem];omega
     have hsum_ineq : (b.card+c.card - 3) * (g1 * g2)+2≤ 2 * (d - xb):=by
       have hA : (b.card - 1) * (g1 * g2)≤ d - xb:=by rwa [hbr_card,hbr_sum] at hbr_ge
       have hB : (c.card - 2) * (g1 * g2)+2≤ d - xb:=by
         rw [hcr_card] at hcr_ge;omega
       have hC : (b.card+c.card - 3) * (g1 * g2)=(b.card - 1) * (g1 * g2)+(c.card - 2) * (g1 * g2):=by
         rw [← Nat.add_mul];congr 1;omega
       omega
     have hne_g : g1≠ g2:=by
       intro heq
       have : g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
       rw [Nat.Coprime,← heq] at hcop;rw [hcop] at this
       have:=Nat.le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have hmn_pos : 0 < mn:=by omega
     have h3mn : 3 * mn≤ g1 * g2:=by
       by_cases hle' : g1≤ g2
       · have hmn_eq : mn=g1:=min_eq_left hle'
         have hg2_3 : 3≤ g2:=by omega
         rw [hmn_eq,mul_comm 3 g1];exact Nat.mul_le_mul_left g1 hg2_3
       · have hmn_eq : mn=g2:=min_eq_right (le_of_not_ge hle')
         have hg1_3 : 3≤ g1:=by omega
         rw [hmn_eq];exact Nat.mul_le_mul_right g2 hg1_3
     have hmn_lt : d - xb < mn * (b.card+c.card - 2):=by
       by_cases hle' : g1≤ g2
       · have hmn_eq : mn=g1:=min_eq_left hle';rw [hmn_eq];omega
       · have hmn_eq : mn=g2:=min_eq_right (le_of_not_ge hle');rw [hmn_eq];omega
     have hcontra : 3 * mn * (b.card+c.card - 3) < 2 * mn * (b.card+c.card - 2):=by
       have hL : (b.card+c.card - 3) * (3 * mn)≤ (b.card+c.card - 3) * (g1 * g2) :=
         Nat.mul_le_mul_left _ h3mn
       have hL' : 3 * mn * (b.card+c.card - 3)=(b.card+c.card - 3) * (3 * mn):=by ring
       have hR' : 2 * mn * (b.card+c.card - 2)=2 * (mn * (b.card+c.card - 2)):=by ring
       omega
     have hcontra2 : mn * (3 * (b.card+c.card - 3)) < mn * (2 * (b.card+c.card - 2)):=by
       calc mn * (3 * (b.card+c.card - 3))=3 * mn * (b.card+c.card - 3):=by ring
         _ < 2 * mn * (b.card+c.card - 2):=hcontra
         _=mn * (2 * (b.card+c.card - 2)):=by ring
     have hcontra3 : 3 * (b.card+c.card - 3) < 2 * (b.card+c.card - 2) :=
       Nat.lt_of_mul_lt_mul_left hcontra2
     omega

private lemma _a6 (n : ℕ) :
   ∀ {d : ℕ} {b c : Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _z d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _z d b c:=by
     intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle;have hb_pos_c : 1≤ b.card:=Multiset.card_pos.mpr hb0;have hc_pos_c : 1≤ c.card:=Multiset.card_pos.mpr hc0
     by_cases hb1 : b.card=1
     · rcases card_eq_one.mp hb1 with ⟨bv,rfl⟩
       have hbv : bv=d:=by simpa using hbsum
       subst bv
       have hn1 : 1+c.card=n:=by simpa using hn
       by_cases hc1 : c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv : cv=d:=by simpa using hcsum
         subst cv
         have hd1 : d=1:=by
           have hdvd : d ∣ ({d}+{d} : Multiset ℕ).gcd:=dvd_gcd.mpr (fun x hx => by
             simp only [mem_add,Multiset.mem_singleton] at hx
             rcases hx with rfl | rfl <;> exact dvd_refl _)
           rw [hgcd] at hdvd
           have hd_pos : 0 < d:=hbpos d (by simp)
           have:=Nat.le_of_dvd (by decide) hdvd
           omega
         subst hd1;exact _bd
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0,hc0_in⟩;set c_rest:=c.erase c0
         have hcr_ne : c_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hc0_in] at this;simp at this;omega
         have hcr_pos : ∀ x ∈ c_rest,0 < x:=fun x hx => hcpos x (mem_of_mem_erase hx)
         have hcr_sum : c_rest.sum=d - c0:=by
           have:=congrArg Multiset.sum (cons_erase hc0_in);rw [hcsum,sum_cons] at this;dsimp only [c_rest];omega
         have hc0_lt : c0 < d:=by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hcr_pos z hz;omega
         have hcr_card : c_rest.card=c.card - 1:=Multiset.card_erase_of_mem hc0_in
         have hgd' : ({d - c0}+c_rest).gcd * (({d - c0} : Multiset ℕ).card+c_rest.card - 1)≤ d - c0:=by
           have h1 : c_rest.card * ({d - c0}+c_rest).gcd≤ c_rest.sum :=
             _q (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [Multiset.card_singleton];rw [hcr_sum] at h1
           have : 1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_ad hsub
         have hcr_le : c_rest.card+(0 : Multiset ℕ).card≤ d - c0:=by
           have:=_q (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_a0 (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_ad (_aa (d':=d) (by omega) hatt)
         rwa [cons_erase hc0_in] at hres
     · by_cases hc1 : c.card=1
       · rcases card_eq_one.mp hc1 with ⟨cv,rfl⟩
         have hcv : cv=d:=by simpa using hcsum
         subst cv
         have hn1 : b.card+1=n:=by simpa using hn
         rcases exists_mem_of_ne_zero hb0 with ⟨b0,hb0_in⟩;set b_rest:=b.erase b0
         have hbr_ne : b_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hb0_in] at this;simp at this;omega
         have hbr_pos : ∀ x ∈ b_rest,0 < x:=fun x hx => hbpos x (mem_of_mem_erase hx)
         have hbr_sum : b_rest.sum=d - b0:=by
           have:=congrArg Multiset.sum (cons_erase hb0_in);rw [hbsum,sum_cons] at this;dsimp only [b_rest];omega
         have hb0_lt : b0 < d:=by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hbr_pos z hz;omega
         have hbr_card : b_rest.card=b.card - 1:=Multiset.card_erase_of_mem hb0_in
         have hgd' : (b_rest+{d - b0}).gcd * (b_rest.card+({d - b0} : Multiset ℕ).card - 1)≤ d - b0:=by
           have h1 : b_rest.card * (b_rest+{d - b0}).gcd≤ b_rest.sum :=
             _q (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [Multiset.card_singleton];rw [hbr_sum] at h1
           have : b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le : b_rest.card+(0 : Multiset ℕ).card≤ d - b0:=by
           have:=_q (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_a0 (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_aa (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2 : 2≤ b.card:=by omega
         have hc2 : 2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c' : Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _z d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2} : Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12 : u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'' : 2+c'.card=n:=by simpa using hn'
           have hle'' : 2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne : c'≠ 0:=Multiset.card_pos.mp (by omega)
           rcases _aA hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos : 0 < b1:=hb'pos b1 (by simp)
           have hb2_pos : 0 < b2:=hb'pos b2 (by simp)
           have hb12_sum : b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max : b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum : c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,sum_cons] at this;simp only [c2,c_er,sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (mem_of_mem_erase h')
             have hc2_card : c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,Multiset.card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2 : ({b2}+c2).gcd * (({b2} : Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1 : c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _q (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [Multiset.card_singleton];rw [hc2_sum] at h1
               have : 1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att : ({b2} : Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_q (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [Multiset.card_singleton];omega
             have hatt:=_a0 (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_aa (d':=d) (by omega) hatt
             have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _aB hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
             have hcer_ne : c_er≠ 0:=by
               intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hx_in] at this;simp at this;omega
             have hcer_pos : ∀ z ∈ c_er,0 < z:=fun z hz => hc'pos z (mem_of_mem_erase hz)
             have hcer_sum : c_er.sum=d - x:=by
               have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,sum_cons] at this;dsimp only [c_er];omega
             have hcer_card : c_er.card=c'.card - 1:=Multiset.card_erase_of_mem hx_in
             have hx_lt_b2 : x < b2:=by
               by_contra hge
               have hxe : x=b2:=by have:=hx_le cmax hcmax_in;omega
               have hb1e : b1=b2:=by have:=hx_le cmax hcmax_in;omega
               have hcall : ∀ z ∈ c',z=b2:=fun z hz => by
                 have:=hx_le z hz;have:=hcmax_ge z hz;omega
               have hcs : c'.sum=c'.card * b2:=by
                 have h1 : c'=Multiset.replicate c'.card b2:=Multiset.eq_replicate.mpr ⟨rfl,hcall⟩
                 conv_lhs => rw [h1];simp [smul_eq_mul]
               have hgcd_all : b2 ∣ ({b1,b2}+c').gcd:=dvd_gcd.mpr (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl
                   · rw [hb1e]
                   · exact dvd_refl _
                 · rw [hcall z h])
               rw [hgcd'] at hgcd_all
               have hb2_1 : b2=1:=by have:=Nat.le_of_dvd (by decide) hgcd_all;omega
               rw [hb2_1] at hb1e hcs hb12_sum hle';simp at hle' hcs hb12_sum;omega
             have hx_le_gap : x≤ d+2 - (2+c'.card) :=
               _ap (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _z d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_ad hsub;have hpair_sw : ({b1,b2 - x} : Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_a0 (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_ad (_aa (d':=d) (by omega) hatt)
               have hbe : (b2::ₘ({b1} : Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x} : Multiset ℕ)+c_er).gcd;have hgd1_gt : d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos : 0 < g1:=_ai (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge : c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _q (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
               have hg1_dvd_sum : g1 ∣ d - x:=by
                 have h1 : g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have h2 : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have : d - x=b1+(b2 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 h2
               have hcer_eq_g1 : d - x=c_er.card * g1:=by
                 rcases hg1_dvd_sum with ⟨q,hq⟩
                 have hq1 : c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg1_ge) hg1_pos
                 have hq2 : q < c_er.card+1:=by
                   have : g1 * q < g1 * (2+c_er.card - 1):=by rw [← hq];exact hgd1_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hqe : q=c_er.card:=by omega
                 rw [hq,hqe,mul_comm]
               have hall_g1 : ∀ z ∈ c_er,z=g1:=by
                 intro z hz;have hz_ge : g1≤ z:=Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                 by_contra hne
                 have hz_gt : g1+1≤ z:=by omega
                 have hrest:=_q (s:=c_er.erase z) (m:=g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (mem_of_mem_erase hw))
                     (hg1_dvd_cer w (mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have hc':=Multiset.card_erase_of_mem hz;rw [hc',Nat.pred_eq_sub_one] at hrest;rw [hcer_sum,hcer_eq_g1,sum_cons] at hs
                 have : c_er.card * g1=(c_er.card - 1) * g1+g1:=by
                   have h1 : 1≤ c_er.card:=Multiset.card_pos.mpr hcer_ne
                   conv_lhs => rw [(by omega : c_er.card=(c_er.card - 1)+1)]
                   rw [Nat.add_mul,one_mul]
                 omega
               have hg1_ndvd_x : ¬ g1 ∣ x:=by
                 intro hdx
                 have hdb1 : g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2 : g1 ∣ b2:=by
                   have : b2=(b2 - x)+x:=by omega
                   rw [this];exact Nat.dvd_add hdb2x hdx
                 have hall : ∀ z ∈ ({b1,b2} : Multiset ℕ)+c',g1 ∣ z:=by
                   intro z hz;rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl
                     · exact hdb1
                     · exact hdb2
                   · by_cases hzx : z=x
                     · rwa [hzx]
                     · exact hg1_dvd_cer z ((mem_erase_of_ne hzx).mpr h)
                 have h1:=dvd_gcd.mpr hall;rw [hgcd'] at h1
                 have hg1_1 : g1=1:=by have:=Nat.le_of_dvd (by decide) h1;omega
                 rw [hg1_1,one_mul] at hgd1_gt;omega
               have hx_lt_b1 : x < b1:=by
                 rcases exists_mem_of_ne_zero hcer_ne with ⟨z0,hz0⟩;have hz0_eq : z0=g1:=hall_g1 z0 hz0;have hz0_in : z0 ∈ c':=mem_of_mem_erase hz0;have hle1 : x≤ g1:=hz0_eq ▸ hx_le z0 hz0_in;have hne1 : x≠ g1:=fun h => hg1_ndvd_x (h ▸ dvd_refl g1);have hle2 : g1≤ b1:=le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max);omega
               set g2:=(({b2,b1 - x} : Multiset ℕ)+c_er).gcd
               have hgd2 : g2 * (2+c_er.card - 1)≤ d - x:=by
                 by_contra h2
                 have h2_gt : d - x < g2 * (2+c_er.card - 1):=Nat.lt_of_not_le h2;have hg2_dvd_cer : ∀ z ∈ c_er,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
                 have hg2_ge : c_er.card * g2≤ d - x:=by
                   rw [← hcer_sum];exact _q (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum : g2 ∣ d - x:=by
                   have h1 : g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2' : g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have : d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos : 0 < g2:=_ai (by simp) (fun z hz => by
                   rcases mem_add.mp hz with h | h
                   · simp at h;rcases h with rfl | rfl <;> omega
                   · exact hcer_pos z h)
                 have hq1 : c_er.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact hg2_ge) hg2_pos
                 have hq2 : q < c_er.card+1:=by
                   have : g2 * q < g2 * (2+c_er.card - 1):=by rw [← hq];exact h2_gt
                   have:=Nat.lt_of_mul_lt_mul_left this;omega
                 have hcer_eq_g2 : d - x=c_er.card * g2:=by rw [hq,(by omega : q=c_er.card),mul_comm]
                 have hg12 : g1=g2:=Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                 have hdb2 : g1 ∣ b2:=hg12 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have hdb2x : g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have : x=b2 - (b2 - x):=by omega
                 exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum
                 (by change g2 * (({b2,b1 - x} : Multiset ℕ).card+c_er.card - 1)≤ d - x;simpa using hgd2)
               have hsub_s:=_ad hsub;have hpair_sw : ({b2,b1 - x} : Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_a0 (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_ad (_aa (d':=d) (by omega) hatt)
               have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2' : b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2' : c.card=2
           · exact _ad (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3 : 3≤ b.card:=by omega
             have hc3 : 3≤ c.card:=by omega
             rcases _aB hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _aB hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _aA hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _aA hb0 with ⟨yb,hyb_in,hyb_ge⟩
             have hnot_all_eq : ¬ (yc≤ xb∧yb≤ xc):=by
               rintro ⟨h1,h2⟩
               have hall : ∀ z ∈ b+c,z=xb:=by
                 intro z hz;rcases mem_add.mp hz with h | h
                 · have:=hxb_le z h;have:=hyb_ge z h;have:=hxc_le yc hyc_in;omega
                 · have:=hxc_le z h;have:=hyc_ge z h;have:=hxb_le yb hyb_in;omega
               have hgd_xb : xb ∣ (b+c).gcd:=dvd_gcd.mpr (fun z hz => by rw [hall z hz])
               rw [hgcd] at hgd_xb
               have hxb1 : xb=1:=by
                 have:=hbpos xb hxb_in;have:=Nat.le_of_dvd (by decide) hgd_xb;omega
               have hbs : b.sum=b.card:=by
                 have h1' : b=Multiset.replicate b.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1'];simp
               have hcs : c.sum=c.card:=by
                 have h1' : c=Multiset.replicate c.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1'];simp
               omega
             by_cases hside : xb≤ xc∧xb < yc
             · rcases _as hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum : b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum : ((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
                 _ap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega : b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_a0 (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d : xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_aa (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2 : xc≤ xb∧xc < yb:=by
                 have h1 : xb≤ yb:=hxb_le yb hyb_in;have h2 : xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle' : xb≤ xc
                 · have : yc≤ xb:=by omega
                   omega
                 · omega
               rcases _as hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum : c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum : ((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hxc_in;have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxc_gap : xc≤ d+2 - (c.card+b.card) :=
                 _ap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega : c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_a0 (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d : xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_ad (_aa (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne : b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos : 0 < (b+c).gcd:=_ai hbc_ne hbc_pos
   have hd_pos : 1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1 : x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_aX hg_pos hgb;have hdc:=_aX hg_pos hgc
   have hdg : g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g);set c':=c.map (· / g);set d':=d / g
   have hb'sum : b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum : c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1 : (b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b+c,g * (b'+c').gcd ∣ x:=by
       intro x hx;have hgx : g ∣ x:=gcd_dvd hx
       have hx_in : x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5 : g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (dvd_gcd.mpr hdvd_all)
     have hpos' : 0 < (b'+c').gcd:=_ai (by simp [b',c',hb0]) (fun y hy => by
       rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
     have hle1 : (b'+c').gcd≤ 1:=Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b'+c').gcd≤ g * 1) hg_pos
     have heq1 : (b'+c').gcd=1:=by omega
     rw [heq1]
   have hd'_pos : 1≤ d':=Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
   have hle' : b'.card+c'.card - 1≤ d':=by
     rw [Multiset.card_map,Multiset.card_map]
     have : g * (b.card+c.card - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
     exact Nat.le_of_mul_le_mul_left this hg_pos
   have ht':=h_gcd1 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',hb0]) (by simp [c',hc0])
     hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
   have hinf:=_bi hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _aa (Nat.div_mul_cancel hdg) hinf

private lemma _t {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_e p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm : m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p : Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_T,_T,_T]
   have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (_e p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_u]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_P]
       constructor
       · intro hj;right;exact ⟨j,hj,rfl⟩
       · rintro (⟨k,_,hkeq⟩ | ⟨k,hk,hkeq⟩)
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
         · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have hdisj : Disjoint
       ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)))
       ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j))):=by
     rw [Finset.disjoint_left];intro x hx1 hx2;rcases mem_image.mp hx1 with ⟨i,_,rfl⟩;rcases mem_image.mp hx2 with ⟨j,_,heq⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
   rw [hpart,Finset.card_union_of_disjoint hdisj,
     Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _aj {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_e x₁ x₂ * swap j₁ j₂) * (_e y₁ y₂ * swap i₁ i₂) * _e z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm : swap j₁ j₂ * _e y₁ y₂ = _e y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_ae]
     by_cases ha : a=u₁
     · subst ha;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_av y₁ y₂ u₂).symm
     · have hne1 : finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2 : finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_ae]
   | inr b =>
     simp only [Perm.mul_apply,_av]
     by_cases hb : b=u₂
     · subst hb;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_ae y₁ y₂ u₁).symm
     · have hne1 : finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2 : finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_av]
 calc (_e x₁ x₂ * swap j₁ j₂) * (_e y₁ y₂ * swap i₁ i₂) * _e z₁ z₂
     = _e x₁ x₂ * (swap j₁ j₂ * _e y₁ y₂) * swap i₁ i₂ * _e z₁ z₂ := by group
   _=_e x₁ x₂ * (_e y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _e z₁ z₂ := by rw [hcomm]
   _=_e x₁ x₂ * _e y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _e z₁ z₂ := by group
   _=_e x₁ x₂ * _e y₁ y₂ * _e z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_e (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_b5,_b5]
   _=1:=by rw [hxyz₁,hxyz₂,_bs]

private lemma _a9 {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_e x₁ x₂ * swap j₁ j₂) (_e y₁ y₂ * swap i₁ i₂) (_e z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aj hxyz₁ hxyz₂ u₁ u₂;rw [_W hxyz'];set y':=_e y₁ y₂ * swap i₁ i₂;set z':=_e z₁ z₂;set G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem : y' ∈ G:=subset_closure (by simp)
 have hz'_mem : z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_e y₁ y₂).SameCycle i₁ i₂ := _h y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b : Fin (d₁ + d₂),(_e y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc : y'.SameCycle a b:=by
     by_cases ha1 : (_e y₁ y₂).SameCycle i₁ a
     · have hb1 : (_e y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_i (_e y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_i (_e y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2 : (_e y₁ y₂).SameCycle i₂ a
       · have hb2 : (_e y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_i (_e y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_i (_e y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_y (_e y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,Subgroup.zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b : Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_W hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_l y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_ae z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_F] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b : Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_W hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aH y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_av z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_F] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _e y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_av]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
   cases sq with
   | inl b => exact hreach_inl a b
   | inr b =>
     rcases hreach_inl a u₁ with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inr (y₂ u₂) b with ⟨g2,hg2,heq2⟩
     exact ⟨g2 * gb * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
         heqb,heq2]⟩
 | inr a =>
   cases sq with
   | inr b => exact hreach_inr a b
   | inl b =>
     rcases hreach_inr a (y₂ u₂) with ⟨g1,hg1,heq1⟩;rcases hbridge with ⟨gb,hgb,heqb⟩;rcases hreach_inl u₁ b with ⟨g2,hg2,heq2⟩
     have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
       (Perm.inv_eq_iff_eq).mpr heqb.symm
     exact ⟨g2 * gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,by
       rw [Perm.mul_apply,Perm.mul_apply,heq1,hbinv,
         show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl,heq2]⟩

private lemma _bb {d : ℕ} {x y z : Perm (Fin d)} (h : x * y * z=1) :
   x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
 have h1 : y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h)
 have h2 : z⁻¹ * y⁻¹ = x:=by
   have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
 rw [mul_assoc,h2,inv_mul_cancel]

private lemma _bj {d : ℕ} {x y z : Perm (Fin d)} (htr : Transitive x y z) :
   Transitive x⁻¹ z⁻¹ y⁻¹ := by
 have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
     Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
   rw [closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with rfl | rfl | rfl
   · simpa using Subgroup.inv_mem _
       (subset_closure (by simp : s⁻¹ ∈ ({s⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d)))))
   · simpa using Subgroup.inv_mem _
       (subset_closure (by simp : s⁻¹ ∈ ({x⁻¹,z⁻¹,s⁻¹} : Set (Perm (Fin d)))))
   · simpa using Subgroup.inv_mem _
       (subset_closure (by simp : s⁻¹ ∈ ({x⁻¹,s⁻¹,y⁻¹} : Set (Perm (Fin d)))))
 intro i j;rcases htr i j with ⟨g,hg,hgj⟩;exact ⟨g,hsub hg,hgj⟩

private lemma _b0 {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 exact ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_O,hfx],by rw [_O,hfz],
   by rw [_O,hfy],_bb hxyz,_bj htr⟩

private lemma _aR :
   ∃ (x y z : Perm (Fin 2)),
     x * y * z=1∧Transitive x y z ∧
     x=1∧y=swap (0 : Fin 2) 1∧z=swap (0 : Fin 2) 1 ∧
     fullCycleType x={1,1}∧fullCycleType y={2}∧fullCycleType z={2} ∧
     oL y 0=2∧oL y 1=2∧oL z 0=2∧oL z 1=2:=by
 have hsw_fct : fullCycleType (swap (0 : Fin 2) 1)={2}:=by
   have hnot : ¬ (1 : Perm (Fin 2)).SameCycle 0 1:=fun h => by
     exact absurd (h.eq_of_left rfl) (by decide)
   have h:=_n (1 : Perm (Fin 2)) hnot;have ho0 : oL (1 : Perm (Fin 2)) 0=1:=(_C 1 0).mpr rfl;have ho1 : oL (1 : Perm (Fin 2)) 1=1:=(_C 1 1).mpr rfl;rw [one_mul,ho0,ho1] at h
   have hf1 : fullCycleType (1 : Perm (Fin 2))={1,1}:=by simp [fullCycleType]
   rw [hf1] at h;have hp : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hp] at h
   exact add_right_cancel (by simpa [add_comm] using h :
     fullCycleType (swap (0 : Fin 2) 1)+({1}+{1})={2}+({1}+{1}))
 have hoL_sw0 : oL (swap (0 : Fin 2) 1) 0=2:=by
   have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1:=⟨1,by decide⟩
   have hset : _a1 (swap (0 : Fin 2) 1) 0=Finset.univ:=by
     ext w;fin_cases w
     · exact ⟨fun _ => mem_univ _,fun _ => _v.mpr (SameCycle.refl _ _)⟩
     · exact ⟨fun _ => mem_univ _,fun _ => _v.mpr h01⟩
   simp [oL,hset]
 have hoL_sw1 : oL (swap (0 : Fin 2) 1) 1=2:=by
   have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1:=⟨1,by decide⟩
   rw [← _j h01,hoL_sw0]
 refine ⟨1,swap (0 : Fin 2) 1,swap (0 : Fin 2) 1,by simp,?_,rfl,rfl,rfl,?_,hsw_fct,hsw_fct,
   hoL_sw0,hoL_sw1,hoL_sw0,hoL_sw1⟩
 · intro i j
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 · simp [fullCycleType]

private lemma _b3 {d : ℕ} {x y z : Perm (Fin d)}
   (hxyz : x * y * z=1) (htr : Transitive x y z)
   (u : Fin d) (hnx : ¬ x.SameCycle u (y u)) :
   let u2 : Fin (d+2):=u.succ.succ;let yu2 : Fin (d+2):=(y u).succ.succ;let x0 : Perm (Fin (d+2)):=_A (_A x);let y0 : Perm (Fin (d+2)):=_A (_A y);let z0 : Perm (Fin (d+2)):=_A (_A z);let x' : Perm (Fin (d+2)):=swap u2 1 * x0 * swap yu2 0;let y' : Perm (Fin (d+2)):=y0 * swap 0 1;let z' : Perm (Fin (d+2)):=(swap u2 1 * z0 * swap u2 1) * swap u2 0
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x u,oL x (y u)}=fullCycleType x+{oL x u+1,oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{2} ∧
   fullCycleType z'=fullCycleType z+{2} ∧
   oL x' u2=oL x u+1∧oL x' yu2=oL x (y u)+1 ∧ ¬ x'.SameCycle u2 yu2 ∧
   y' u2=yu2∧oL y' u2=oL y u ∧ ¬ y'.SameCycle 0 u2 ∧
   y' 0=1∧y' 1=0∧oL y' 0=2 ∧
   x'.SameCycle u2 1∧x'.SameCycle yu2 0 ∧
   z' 0=u2∧z' u2=0∧oL z' 0=2:=by
 intro u2 yu2 x0 y0 z0 x' y' z';have hu2_ne0 : u2≠ (0 : Fin (d+2)):=Fin.succ_ne_zero _;have hu2_ne1 : u2≠ (1 : Fin (d+2)):=fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h);have hyu2_ne0 : yu2≠ (0 : Fin (d+2)):=Fin.succ_ne_zero _;have hyu2_ne1 : yu2≠ (1 : Fin (d+2)):=fun h => Fin.succ_ne_zero (y u) (Fin.succ_injective _ h)
 have h01 : (0 : Fin (d+2))≠ 1:=Fin.ne_of_val_ne (by simp)
 have hy0_0 : y0 0=0:=_N _
 have hy0_1 : y0 1=1:=by change _A (_A y) (0 : Fin (d+1)).succ=(0 : Fin (d+1)).succ;rw [_J,_N]
 have hz0_0 : z0 0=0:=_N _
 have hz0_1 : z0 1=1:=by change _A (_A z) (0 : Fin (d+1)).succ=(0 : Fin (d+1)).succ;rw [_J,_N]
 have hx0_0 : x0 0=0:=_N _
 have hx0_1 : x0 1=1:=by change _A (_A x) (0 : Fin (d+1)).succ=(0 : Fin (d+1)).succ;rw [_J,_N]
 have hy0_u2 : y0 u2=yu2:=by simp [y0,u2,yu2,_J]
 have hcomm_y : swap yu2 0 * y0=y0 * swap u2 0:=by
   apply Equiv.ext;intro v;simp only [Perm.mul_apply]
   by_cases hv0 : v=0
   · subst hv0;simp [hy0_0,hy0_u2]
   · by_cases hvu : v=u2
     · subst hvu;simp [hy0_0,hy0_u2]
     · have hyv0 : y0 v≠ 0:=fun h => hv0 (y0.injective (h.trans hy0_0.symm));have hyvu : y0 v≠ yu2:=fun h => hvu (y0.injective (h.trans hy0_u2.symm));rw [swap_apply_of_ne_of_ne hvu hv0,swap_apply_of_ne_of_ne hyvu hyv0]
 have hsw1 : swap u2 0 * swap 0 1 * swap u2 1=swap 0 1:=by
   apply Equiv.ext;intro v;simp only [Perm.mul_apply]
   by_cases hv0 : v=0
   · subst hv0
     rw [swap_apply_of_ne_of_ne hu2_ne0.symm h01,swap_apply_left,
       swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm]
   · by_cases hv1 : v=1
     · subst hv1;rw [swap_apply_right,swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1,swap_apply_left,swap_apply_right]
     · by_cases hvu : v=u2
       · subst hvu
         rw [swap_apply_left,swap_apply_right,swap_apply_right,
           swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1]
       · rw [swap_apply_of_ne_of_ne hvu hv1,swap_apply_of_ne_of_ne hv0 hv1,
           swap_apply_of_ne_of_ne hvu hv0]
 have hsw2 : swap 0 1 * swap u2 1 * swap u2 0=swap u2 1:=by
   apply Equiv.ext;intro v;simp only [Perm.mul_apply]
   by_cases hv0 : v=0
   · subst hv0
     rw [swap_apply_right,swap_apply_left,swap_apply_right,
       swap_apply_of_ne_of_ne hu2_ne0.symm h01]
   · by_cases hv1 : v=1
     · subst hv1
       rw [swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm,swap_apply_right,
         swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1]
     · by_cases hvu : v=u2
       · subst hvu
         rw [swap_apply_left,swap_apply_of_ne_of_ne hu2_ne0.symm h01,swap_apply_left,
           swap_apply_left]
       · rw [swap_apply_of_ne_of_ne hvu hv0,swap_apply_of_ne_of_ne hvu hv1,
           swap_apply_of_ne_of_ne hv0 hv1]
 have hcomm_z : swap 0 1 * z0=z0 * swap 0 1:=by
   apply Equiv.ext;intro v;simp only [Perm.mul_apply]
   by_cases hv0 : v=0
   · subst hv0;simp [hz0_0,hz0_1]
   · by_cases hv1 : v=1
     · subst hv1;simp [hz0_0,hz0_1]
     · have hzv0 : z0 v≠ 0:=fun h => hv0 (z0.injective (h.trans hz0_0.symm));have hzv1 : z0 v≠ 1:=fun h => hv1 (z0.injective (h.trans hz0_1.symm));rw [swap_apply_of_ne_of_ne hv0 hv1,swap_apply_of_ne_of_ne hzv0 hzv1]
 have hxyz0 : x0 * y0 * z0=1:=by
   simp only [x0,y0,z0,← _aW,hxyz,_bh]
 have hxyz' : x' * y' * z'=1:=by
   calc x' * y' * z'
       = swap u2 1 * x0 * (swap yu2 0 * y0) * swap 0 1 * (swap u2 1 * z0 * swap u2 1) * swap u2 0:=by
           simp only [x',y',z'];group
     _=swap u2 1 * x0 * (y0 * swap u2 0) * swap 0 1 * (swap u2 1 * z0 * swap u2 1) * swap u2 0:=by
           rw [hcomm_y]
     _=swap u2 1 * x0 * y0 * (swap u2 0 * swap 0 1 * swap u2 1) * z0 * swap u2 1 * swap u2 0:=by
           group
     _=swap u2 1 * x0 * y0 * (swap 0 1 * z0) * swap u2 1 * swap u2 0:=by
           rw [hsw1];group
     _=swap u2 1 * x0 * y0 * (z0 * swap 0 1) * swap u2 1 * swap u2 0:=by
           rw [hcomm_z]
     _=swap u2 1 * (x0 * y0 * z0) * (swap 0 1 * swap u2 1 * swap u2 0):=by group
     _=swap u2 1 * 1 * swap u2 1:=by rw [hxyz0,hsw2]
     _=1:=by simp

 have hy'_0 : y' 0=1:=by simp [y',hy0_1]
 have hy'_1 : y' 1=0:=by simp [y',hy0_0]
 have hy'_u2 : y' u2=yu2:=by
   simp only [y',Perm.mul_apply];rw [swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1,hy0_u2]
 have hz'_0 : z' 0=u2:=by
   simp only [z',Perm.mul_apply];rw [swap_apply_right,swap_apply_left,hz0_1,swap_apply_right]
 have hz'_u2 : z' u2=0:=by
   simp only [z',Perm.mul_apply]
   rw [swap_apply_left,swap_apply_of_ne_of_ne hu2_ne0.symm h01,hz0_0,
     swap_apply_of_ne_of_ne hu2_ne0.symm h01]
 have htr' : Transitive x' y' z':=by
   rw [_W hxyz'];have htr_yz:=(_W hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d+2))))
   have hy'G : y' ∈ G:=subset_closure (by simp)
   have hz'G : z' ∈ G:=subset_closure (by simp)
   have hstep_y : ∀ a : Fin d,y' a.succ.succ=(y a).succ.succ:=by
     intro a;have ha0 : a.succ.succ≠ (0 : Fin (d+2)):=Fin.succ_ne_zero _;have ha1 : a.succ.succ≠ (1 : Fin (d+2)):=fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h);simp only [y',Perm.mul_apply];rw [swap_apply_of_ne_of_ne ha0 ha1];simp [y0,_J]
   have hstep_z : ∀ a : Fin d,∃ g ∈ G,g a.succ.succ=(z a).succ.succ:=by
     intro a
     by_cases hau : a=u
     · rw [hau]
       by_cases hzu : z u=u
       · exact ⟨1,G.one_mem,by rw [hzu];rfl⟩
       · refine ⟨z' * y' * z',G.mul_mem (G.mul_mem hz'G hy'G) hz'G,?_⟩;simp only [Perm.mul_apply];rw [show u.succ.succ=u2 from rfl,hz'_u2,hy'_0]
         have hz'_1 : z' 1=(z u).succ.succ:=by
           simp only [z',Perm.mul_apply,swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm,swap_apply_right]
           have hzu2 : z0 u2=(z u).succ.succ:=by simp [z0,u2,_J]
           rw [hzu2]
           have hne_u : (z u).succ.succ≠ u2:=fun h =>
             hzu (Fin.succ_injective _ (Fin.succ_injective _ h))
           have hne_1 : (z u).succ.succ≠ (1 : Fin (d+2)):=fun h =>
             Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
           exact swap_apply_of_ne_of_ne hne_u hne_1
         exact hz'_1
     · have ha0 : a.succ.succ≠ (0 : Fin (d+2)):=Fin.succ_ne_zero _;have ha1 : a.succ.succ≠ (1 : Fin (d+2)):=fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h);have hau2 : a.succ.succ≠ u2:=fun h => hau (Fin.succ_injective _ (Fin.succ_injective _ h))
       have hza : z0 a.succ.succ=(z a).succ.succ:=by simp [z0,_J]
       by_cases hza_u : z a=u
       · refine ⟨z' * y' * z',G.mul_mem (G.mul_mem hz'G hy'G) hz'G,?_⟩;simp only [Perm.mul_apply]
         have hz_a : z' a.succ.succ=1:=by
           simp only [z',Perm.mul_apply,swap_apply_of_ne_of_ne hau2 ha0,
             swap_apply_of_ne_of_ne hau2 ha1,hza,hza_u]
           exact swap_apply_left u2 1
         rw [hz_a,hy'_1,hz'_0,hza_u]
       · refine ⟨z',hz'G,?_⟩
         simp only [z',Perm.mul_apply,swap_apply_of_ne_of_ne hau2 ha0,
           swap_apply_of_ne_of_ne hau2 ha1,hza]
         have hne_u : (z a).succ.succ≠ u2:=fun h =>
           hza_u (Fin.succ_injective _ (Fin.succ_injective _ h))
         have hne_1 : (z a).succ.succ≠ (1 : Fin (d+2)):=fun h =>
           Fin.succ_ne_zero (z a) (Fin.succ_injective _ h)
         exact swap_apply_of_ne_of_ne hne_u hne_1
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),
       ∀ a : Fin d,∃ g ∈ G,g a.succ.succ=(g0 a).succ.succ:=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl | rfl
       · exact ⟨y',hy'G,hstep_y a⟩
       · exact hstep_z a
     | one => intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,hg2,h2⟩;rcases ih1 (f2 a) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h' : g (f⁻¹ a).succ.succ=a.succ.succ:=by simpa using h
       rw [← h',_an g]
   have hreach0 : ∀ v : Fin (d+2),∃ g ∈ G,g 0=v:=by
     intro v
     refine Fin.cases ⟨1,G.one_mem,rfl⟩ (Fin.cases ⟨y',hy'G,hy'_0⟩ (fun a => ?_)) v
     rcases htr_yz u a with ⟨g0,hg0,hga⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgu⟩
     exact ⟨g * z',G.mul_mem hg hz'G,by rw [Perm.mul_apply,hz'_0,hgu,hga]⟩
   intro i j;rcases hreach0 i with ⟨gi,hgi,hi⟩;rcases hreach0 j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩

 have hny01 : ¬ y0.SameCycle 0 1:=fun h => h01 (h.eq_of_left hy0_0)
 have hfy' : fullCycleType y'=fullCycleType y+{2}:=by
   have h:=_n y0 hny01
   have hfy0 : fullCycleType y0=fullCycleType y+{1}+{1}:=by
     simp [y0,_Z]
   have ho0 : oL y0 0=1:=(_C y0 0).mpr hy0_0;have ho1 : oL y0 1=1:=(_C y0 1).mpr hy0_1;rw [hfy0,ho0,ho1] at h;have hp : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hp] at h
   have hcancel : fullCycleType y'+({1}+{1})=(fullCycleType y+{2})+({1}+{1}):=by
     dsimp only [y'];rw [h];abel
   exact add_right_cancel hcancel
 have hfz' : fullCycleType z'=fullCycleType z+{2}:=by
   let zc:=swap u2 1 * z0 * swap u2 1
   have hzc_u2 : zc u2=u2:=by simp [zc,hz0_1]
   have hzc_0 : zc 0=0:=by
     simp [zc,swap_apply_of_ne_of_ne hu2_ne0.symm h01,hz0_0]
   have hnz : ¬ zc.SameCycle u2 0:=fun h => hu2_ne0 (h.eq_of_left hzc_u2);have h:=_n zc hnz
   have hfzc : fullCycleType zc=fullCycleType z+{1}+{1}:=by
     have hconj : zc=swap u2 1 * z0 * (swap u2 1)⁻¹ := by simp [zc]
     rw [hconj,_aq];simp [z0,_Z]
   have ho_u2 : oL zc u2=1:=(_C zc u2).mpr hzc_u2;have ho_0 : oL zc 0=1:=(_C zc 0).mpr hzc_0;rw [hfzc,ho_u2,ho_0] at h;have hp : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hp] at h
   have hcancel : fullCycleType z'+({1}+{1})=(fullCycleType z+{2})+({1}+{1}):=by
     dsimp only [z'];rw [show swap u2 1 * z0 * swap u2 1=zc from rfl,h];abel
   exact add_right_cancel hcancel

 let x1:=x0 * swap yu2 0;have hnx0_yu : ¬ x0.SameCycle yu2 0:=fun h => hyu2_ne0 (h.symm.eq_of_left hx0_0).symm
 have hoL_x0_u2 : oL x0 u2=oL x u:=by simp [x0,u2,_Q]
 have hoL_x0_yu2 : oL x0 yu2=oL x (y u):=by simp [x0,yu2,_Q]
 have hoL_x0_0 : oL x0 0=1:=(_C x0 0).mpr hx0_0;have hoL_x0_1 : oL x0 1=1:=(_C x0 1).mpr hx0_1
 have hnx0_u_yu : ¬ x0.SameCycle yu2 u2:=by
   intro hsc;have h1 : (_A x).SameCycle (y u).succ u.succ:=(_B (_A x) (y u).succ u.succ).mp hsc;exact hnx ((_B x (y u) u).mp h1).symm
 have hnx0_0_u : ¬ x0.SameCycle 0 u2:=fun h => hu2_ne0 (h.eq_of_left hx0_0).symm;have hnx0_yu_1 : ¬ x0.SameCycle yu2 1:=fun h => hyu2_ne1 (h.symm.eq_of_left hx0_1).symm;have hnx0_0_1 : ¬ x0.SameCycle 0 1:=fun h => h01 (h.eq_of_left hx0_0);have hnx0_u_1 : ¬ x0.SameCycle u2 1:=fun h => hu2_ne1 (h.symm.eq_of_left hx0_1).symm
 have hnx1_u_1 : ¬ x1.SameCycle u2 1:=by
   rw [_y x0 hnx0_u_yu hnx0_0_u];exact hnx0_u_1
 have hoL_x1_u2 : oL x1 u2=oL x u:=by
   rw [_G x0 hnx0_u_yu hnx0_0_u,hoL_x0_u2]
 have hoL_x1_1 : oL x1 1=1:=by
   rw [_G x0 hnx0_yu_1 hnx0_0_1,hoL_x0_1]
 have hoL_x1_yu2 : oL x1 yu2=oL x (y u)+1:=by
   rw [_a3 x0 hnx0_yu,hoL_x0_yu2,hoL_x0_0]
 have hfx1 : fullCycleType x1+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}+{1}:=by
   have h:=_n x0 hnx0_yu
   have hfx0 : fullCycleType x0=fullCycleType x+{1}+{1}:=by simp [x0,_Z]
   rw [hfx0,hoL_x0_yu2,hoL_x0_0] at h;have hp : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hp] at h
   have hc : (fullCycleType x1+{oL x (y u)})+{1} =
       (fullCycleType x+{oL x (y u)+1}+{1})+{1}:=by
     calc (fullCycleType x1+{oL x (y u)})+{1}
         = fullCycleType x1+({oL x (y u)}+{1}):=by abel
       _=fullCycleType x+{1}+{1}+{oL x (y u)+1}:=h
       _=(fullCycleType x+{oL x (y u)+1}+{1})+{1}:=by abel
   exact add_right_cancel hc

 have hx'_conj : x'=swap u2 1 * (x1 * swap u2 1) * (swap u2 1)⁻¹ := by
   simp [x',x1,mul_assoc]
 have hfx' : fullCycleType x'+{oL x u,oL x (y u)} =
     fullCycleType x+{oL x u+1,oL x (y u)+1}:=by
   rw [hx'_conj,_aq];have h:=_n x1 hnx1_u_1;rw [hoL_x1_u2,hoL_x1_1] at h;have hp1 : ({oL x u,1} : Multiset ℕ)={oL x u}+{1}:=rfl;have hp2 : ({oL x u,oL x (y u)} : Multiset ℕ)={oL x u}+{oL x (y u)}:=rfl;have hp3 : ({oL x u+1,oL x (y u)+1} : Multiset ℕ)={oL x u+1}+{oL x (y u)+1}:=rfl;rw [hp1] at h;rw [hp2,hp3]
   have hc : (fullCycleType (x1 * swap u2 1)+{oL x u}+{oL x (y u)})+{1} =
       (fullCycleType x+{oL x u+1}+{oL x (y u)+1})+{1}:=by
     calc (fullCycleType (x1 * swap u2 1)+{oL x u}+{oL x (y u)})+{1}
         = (fullCycleType (x1 * swap u2 1)+({oL x u}+{1}))+{oL x (y u)}:=by abel
       _=(fullCycleType x1+{oL x u+1})+{oL x (y u)}:=by rw [h]
       _=(fullCycleType x1+{oL x (y u)})+{oL x u+1}:=by abel
       _=(fullCycleType x+{oL x (y u)+1}+{1})+{oL x u+1}:=by rw [hfx1]
       _=(fullCycleType x+{oL x u+1}+{oL x (y u)+1})+{1}:=by abel
   have hc' : fullCycleType (x1 * swap u2 1)+{oL x u}+{oL x (y u)} =
       fullCycleType x+{oL x u+1}+{oL x (y u)+1}:=add_right_cancel hc
   simpa [add_assoc] using hc'

 have hsc_x'_iff : ∀ a b : Fin (d+2),
     x'.SameCycle a b↔(x1 * swap u2 1).SameCycle (swap u2 1 a) (swap u2 1 b):=by
   intro a b;rw [hx'_conj];constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [conj_zpow,Perm.mul_apply,Perm.mul_apply] at hn;have h1:=congrArg (swap u2 1) hn;simpa using h1
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [conj_zpow,Perm.mul_apply,Perm.mul_apply];simpa using congrArg (swap u2 1) hn
 have hoL_x'_eq : ∀ a : Fin (d+2),oL x' a=oL (x1 * swap u2 1) (swap u2 1 a):=by
   intro a;simp only [oL];refine card_bij (fun b _ => swap u2 1 b) ?_ ?_ ?_
   · intro b hb;rw [_v] at hb ⊢;exact (hsc_x'_iff a b).mp hb
   · intro b1 _ b2 _ h;exact (swap u2 1).injective h
   · intro b hb;refine ⟨swap u2 1 b,?_,by simp⟩
     rw [_v] at hb ⊢;exact (hsc_x'_iff a (swap u2 1 b)).mpr (by simpa using hb)
 have hsc_x'_u2_1 : x'.SameCycle u2 1:=by
   rw [hsc_x'_iff,swap_apply_left,swap_apply_right];exact ((_i x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).symm
 have hoL_x'_u2 : oL x' u2=oL x u+1:=by
   rw [_j hsc_x'_u2_1,hoL_x'_eq,swap_apply_right,
     _a3 x1 hnx1_u_1,hoL_x1_u2,hoL_x1_1]
 have hnx1_u_yu : ¬ x1.SameCycle u2 yu2:=by
   rw [_y x0 hnx0_u_yu hnx0_0_u];exact fun h => hnx0_u_yu h.symm
 have hnx1_1_yu : ¬ x1.SameCycle 1 yu2:=by
   rw [_y x0 hnx0_yu_1 hnx0_0_1];exact fun h => hnx0_yu_1 h.symm
 have hsw_yu2 : swap u2 1 yu2=yu2:=by
   have hne : yu2≠ u2:=fun h => hnx0_u_yu (h ▸ SameCycle.refl _ _);exact swap_apply_of_ne_of_ne hne hyu2_ne1
 have hsw_0 : swap u2 1 0=0:=swap_apply_of_ne_of_ne hu2_ne0.symm h01
 have hoL_x'_yu2 : oL x' yu2=oL x (y u)+1:=by
   rw [hoL_x'_eq,hsw_yu2,_G x1 hnx1_u_yu hnx1_1_yu,hoL_x1_yu2]
 have hnx'_u2_yu2 : ¬ x'.SameCycle u2 yu2:=by
   rw [hsc_x'_iff,swap_apply_left,hsw_yu2];intro hsc;have h1:=((_i x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).trans hsc;rcases (_i x1 hnx1_u_1 yu2).mp h1 with h | h
   · exact hnx1_u_yu h
   · exact hnx1_1_yu h
 have hsc_x'_yu2_0 : x'.SameCycle yu2 0:=by
   rw [hsc_x'_iff,hsw_yu2,hsw_0,_y x1 hnx1_u_yu hnx1_1_yu];exact (_i x0 hnx0_yu 0).mpr (Or.inr (SameCycle.refl _ 0))

 have hny0_0_u2 : ¬ y0.SameCycle 0 u2:=fun h => hu2_ne0 (h.eq_of_left hy0_0).symm;have hny0_1_u2 : ¬ y0.SameCycle 1 u2:=fun h => hu2_ne1 (h.eq_of_left hy0_1).symm
 have hoL_y'_u2 : oL y' u2=oL y u:=by
   rw [_G y0 hny0_0_u2 hny0_1_u2];simp [y0,u2,_Q]
 have hny'_0_u2 : ¬ y'.SameCycle 0 u2:=by
   intro hsc;rcases (_i y0 hny01 u2).mp hsc with h | h
   · exact hny0_0_u2 h
   · exact hny0_1_u2 h
 have hoL_y'_0 : oL y' 0=2:=by
   rw [_a3 y0 hny01,(_C y0 0).mpr hy0_0,(_C y0 1).mpr hy0_1]
 have hoL_z'_0 : oL z' 0=2:=by
   let zc:=swap u2 1 * z0 * swap u2 1
   have hzc_u2 : zc u2=u2:=by simp [zc,hz0_1]
   have hzc_0 : zc 0=0:=by simp [zc,swap_apply_of_ne_of_ne hu2_ne0.symm h01,hz0_0]
   have hnz : ¬ zc.SameCycle u2 0:=fun h => hu2_ne0 (h.eq_of_left hzc_u2);have hsc0 : z'.SameCycle u2 0:=(_i zc hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
   rw [← _j hsc0,_a3 zc hnz,
     (_C zc u2).mpr hzc_u2,(_C zc 0).mpr hzc_0]
 exact ⟨hxyz',htr',hfx',hfy',hfz',hoL_x'_u2,hoL_x'_yu2,hnx'_u2_yu2,
   hy'_u2,hoL_y'_u2,hny'_0_u2,hy'_0,hy'_1,hoL_y'_0,
   hsc_x'_u2_1,hsc_x'_yu2_0,hz'_0,hz'_u2,hoL_z'_0⟩

private def _aG (d f₁ f₂ s w₀ : ℕ) (b_rem c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
   fullCycleType y=w₀ ::ₘ b_rem∧fullCycleType z=c ∧
   oL y u=w₀ ∧ oL x u=f₁ ∧ oL x (y u)=f₂ ∧ ¬ x.SameCycle u (y u)

private lemma _am {d₁ d₂ f₁ f₂ s w₀ w_T k_T : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk : (w_T::ₘb₂_rem).card+c₂.card - 1=k_T)
   (h1 : _aG d₁ f₁ f₂ s w₀ b₁_rem c₁)
   (h2 : _z d₂ (w_T::ₘb₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x=f₁ ::ₘ (f₂ + k_T)::ₘMultiset.replicate (s+(d₂ - k_T)) 1 ∧
     fullCycleType y=(w₀ + w_T)::ₘ(b₁_rem+b₂_rem) ∧
     fullCycleType z=c₁ + c₂ ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,_,hxyu₁,_⟩;rcases h2 with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩;rw [hk] at hgoL₂ hfx₂
 have hw_mem : w_T ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _o hw_mem with ⟨v₂0,hv₂0⟩;rcases hyf₂ v₂0 with ⟨v₂,hyv₂_sc,hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w_T:=by rw [← _j hyv₂_sc,hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂)=k_T:=by rw [← _j hxv₂_sc,hgoL₂]
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ v₂));let x':=_e x₁ x₂ * swap j₁ j₂;let y':=_e y₁ y₂ * swap i₁ i₂;let z':=_e z₁ z₂;have hxyz' : x' * y' * z'=1:=_aj hxyz₁ hxyz₂ u₁ v₂;have htr' : Transitive x' y' z':=_a9 hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂;have hnot_y : ¬ (_e y₁ y₂).SameCycle i₁ i₂ := _h y₁ y₂ u₁ v₂;have hnot_x : ¬ (_e x₁ x₂).SameCycle j₁ j₂ := _h x₁ x₂ (y₁ u₁) (y₂ v₂)
 have hfy' : fullCycleType y'=(w₀ + w_T)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_n (_e y₁ y₂) hnot_y;rw [_t,_u,_P,hfy₁,hfy₂,hyu₁,hyv₂] at h;have hp : ({w₀,w_T} : Multiset ℕ)={w₀}+{w_T}:=rfl;rw [hp] at h
   have hc : fullCycleType y'+({w₀}+{w_T})=((w₀ + w_T)::ₘ(b₁_rem+b₂_rem))+({w₀}+{w_T}):=by
     rw [h];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_e z₁ z₂ from rfl,_t,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=f₁ ::ₘ (f₂ + k_T)::ₘMultiset.replicate (s+(d₂ - k_T)) 1:=by
   have h:=_n (_e x₁ x₂) hnot_x;rw [_t,_u,_P,hfx₁,hfx₂,hxyu₁,hxv₂] at h;have hp : ({f₂,k_T} : Multiset ℕ)={f₂}+{k_T}:=rfl;rw [hp] at h
   have hc : fullCycleType x'+({f₂}+{k_T}) =
       (f₁ ::ₘ (f₂ + k_T)::ₘMultiset.replicate (s+(d₂ - k_T)) 1)+({f₂}+{k_T}):=by
     rw [h,replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel hc
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _bt {d₁ d₂ w₁ v₂ k₁ k₂ : ℕ}
   {b₁ b₂ c₁ c₂ : Multiset ℕ}
   (hk₁ : (w₁ ::ₘ b₁).card+c₁.card - 1=k₁)
   (hk₂ : (v₂ ::ₘ c₂).card+b₂.card - 1=k₂)
   (hT₁ : _z d₁ (w₁ ::ₘ b₁) c₁)
   (hT₂ : _z d₂ (v₂ ::ₘ c₂) b₂) :
   ∃ x y z : Perm (Fin (2+d₁ + d₂)),
     fullCycleType x=(k₁ + 1)::ₘ(k₂ + 1)::ₘMultiset.replicate ((d₁ - k₁)+(d₂ - k₂)) 1 ∧
     fullCycleType y=(w₁ + 2)::ₘ(b₁ + b₂) ∧
     fullCycleType z=(v₂ + 2)::ₘ(c₁ + c₂) ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _aR with ⟨x0,y0,z0,hxyz0,htr0,hx0,hy0,hz0,hfx0,hfy0,hfz0,hoL_y0_0,_,_,hoL_z0_1⟩;rcases hT₁ with ⟨x₁,y₁,z₁,g₁,hxyz₁,htr₁,hgoL₁,hfx₁,hfy₁,hfz₁,hyf₁,_⟩;rw [hk₁] at hgoL₁ hfx₁
 have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁];exact mem_cons_self _ _
 rcases _o hw₁_mem with ⟨v₁0,hv₁0⟩;rcases hyf₁ v₁0 with ⟨v₁,hyv₁_sc,hxv₁_sc⟩
 have hyv₁ : oL y₁ v₁ = w₁ := by rw [← _j hyv₁_sc,hv₁0]
 have hxv₁ : oL x₁ (y₁ v₁)=k₁ := by rw [← _j hxv₁_sc,hgoL₁]

 let i₁ : Fin (2+d₁):=finSumFinEquiv (Sum.inl (0 : Fin 2));let i₂ : Fin (2+d₁):=finSumFinEquiv (Sum.inr v₁);let j₁ : Fin (2+d₁):=finSumFinEquiv (Sum.inl (y0 0));let j₂ : Fin (2+d₁):=finSumFinEquiv (Sum.inr (y₁ v₁));let xm:=_e x0 x₁ * swap j₁ j₂;let ym:=_e y0 y₁ * swap i₁ i₂;let zm:=_e z0 z₁;have hxyzm : xm * ym * zm=1:=_aj hxyz0 hxyz₁ 0 v₁;have htrm : Transitive xm ym zm:=_a9 hxyz0 hxyz₁ htr0 htr₁ 0 v₁;have hnot_ym : ¬ (_e y0 y₁).SameCycle i₁ i₂ := _h y0 y₁ 0 v₁;have hnot_xm : ¬ (_e x0 x₁).SameCycle j₁ j₂ := _h x0 x₁ (y0 0) (y₁ v₁)
 have hoL_x0_0 : oL x0 0=1:=(_C x0 0).mpr (by simp [hx0])
 have hoL_x0_1 : oL x0 1=1:=(_C x0 1).mpr (by simp [hx0])
 have hy0_0 : y0 0=1:=by simp [hy0]
 have hfxm : fullCycleType xm=(k₁ + 1)::ₘ1::ₘMultiset.replicate (d₁ - k₁) 1:=by
   have h:=_n (_e x0 x₁) hnot_xm;rw [_t,_u,_P,hfx0,hfx₁,hy0_0,hoL_x0_1,hxv₁] at h;have hp1 : ({1,k₁} : Multiset ℕ)={1}+{k₁}:=rfl;have hp2 : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hp1,hp2] at h
   have hc : fullCycleType xm+({1}+{k₁}) =
       ((k₁ + 1)::ₘ1::ₘMultiset.replicate (d₁ - k₁) 1)+({1}+{k₁}):=by
     rw [h,show 1+k₁ = k₁ + 1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfym : fullCycleType ym=(w₁ + 2)::ₘb₁ := by
   have h:=_n (_e y0 y₁) hnot_ym;rw [_t,_u,_P,hfy0,hfy₁,hoL_y0_0,hyv₁] at h;have hp : ({2,w₁} : Multiset ℕ)={2}+{w₁}:=rfl;rw [hp] at h
   have hc : fullCycleType ym+({2}+{w₁})=((w₁ + 2)::ₘb₁)+({2}+{w₁}):=by
     rw [h,show 2+w₁ = w₁ + 2 by omega];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfzm : fullCycleType zm=2::ₘc₁ := by
   rw [show zm=_e z0 z₁ from rfl,_t,hfz0,hfz₁];simp only [← singleton_add]

 let u_m : Fin (2+d₁):=finSumFinEquiv (Sum.inl (1 : Fin 2))
 have hzm_inv_u : zm⁻¹ u_m=finSumFinEquiv (Sum.inl (0 : Fin 2)):=by
   have h1 : zm (finSumFinEquiv (Sum.inl (0 : Fin 2)))=u_m:=by
     change _e z0 z₁ (finSumFinEquiv (Sum.inl 0))=finSumFinEquiv (Sum.inl 1);rw [_ae];simp [hz0]
   exact (Perm.inv_eq_iff_eq).mpr h1.symm
 have hoL_zm_u : oL zm⁻¹ u_m=2:=by rw [_bF,_u,hoL_z0_1]
 have hnxm_0 : oL xm⁻¹ (zm⁻¹ u_m)=1:=by
   rw [hzm_inv_u,_bF]
   have h1 : ¬ (_e x0 x₁).SameCycle j₁ (finSumFinEquiv (Sum.inl 0)):=by
     rw [_l,hy0_0]
     intro hsc;exact absurd (hsc.eq_of_left (by simp [hx0] : x0 1=1)) (by decide)
   have h2 : ¬ (_e x0 x₁).SameCycle j₂ (finSumFinEquiv (Sum.inl 0)):=fun h =>
     _h x0 x₁ 0 (y₁ v₁) h.symm
   rw [_G (_e x0 x₁) h1 h2,_u,hoL_x0_0]
 have h_edge_m : _aG (2+d₁) (k₁ + 1) 1 (d₁ - k₁) 2 c₁ ((w₁ + 2)::ₘb₁):=by
   refine ⟨xm⁻¹,zm⁻¹,ym⁻¹,u_m,_bb hxyzm,_bj htrm,
     by rw [_O,hfxm],by rw [_O,hfzm],
     by rw [_O,hfym],hoL_zm_u,?_,hnxm_0,?_⟩
   · rw [_bF]
     have hu_j1 : u_m=j₁ := by simp [u_m,j₁,hy0_0]
     rw [hu_j1,_a3 (_e x0 x₁) hnot_xm,_u,_P,
       hy0_0,hoL_x0_1,hxv₁,add_comm]
   · rw [hzm_inv_u,_r]
     have hu_j1 : u_m=j₁ := by simp [u_m,j₁,hy0_0]
     rw [hu_j1];intro hsc;rcases (_i (_e x0 x₁) hnot_xm _).mp hsc with h | h
     · rw [_l,hy0_0] at h
       exact absurd (h.eq_of_left (by simp [hx0] : x0 1=1)) (by decide)
     · exact _h x0 x₁ 0 (y₁ v₁) h.symm
 have hres:=_am hk₂ h_edge_m hT₂;rcases _b0 hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show 1+k₂ = k₂ + 1 by omega]
 · rw [hfy];simp only [← singleton_add];abel
 · rw [hfz,show 2+v₂ = v₂ + 2 by omega]

private lemma _bc {d₁ d₂ w₁ w₂ k₁ k₂ : ℕ}
   {b₁ b₂ c₁ c₂ : Multiset ℕ}
   (hk₁ : (w₁ ::ₘ b₁).card+c₁.card - 1=k₁)
   (hk₂ : (w₂ ::ₘ b₂).card+c₂.card - 1=k₂)
   (hT₁ : _z d₁ (w₁ ::ₘ b₁) c₁)
   (hT₂ : _z d₂ (w₂ ::ₘ b₂) c₂) :
   ∃ x y z : Perm (Fin (4+d₁ + d₂)),
     fullCycleType x=(k₁ + 2)::ₘ(k₂ + 2)::ₘMultiset.replicate ((d₁ - k₁)+(d₂ - k₂)) 1 ∧
     fullCycleType y=(w₁ + 2)::ₘ(w₂ + 2)::ₘ(b₁ + b₂) ∧
     fullCycleType z=2::ₘ2::ₘ(c₁ + c₂) ∧
     x * y * z=1∧Transitive x y z:=by

 rcases _aR with ⟨x0,y0,z0,hxyz0,htr0,hx0,hy0,_,hfx0,hfy0,hfz0,hoL_y0_0,_,_,_⟩
 have hnx0 : ¬ x0.SameCycle 0 (y0 0):=by
   rw [show y0 0=1 by simp [hy0]]
   intro h;exact absurd (h.eq_of_left (by simp [hx0] : x0 0=0)) (by decide)
 let u2 : Fin 4:=(0 : Fin 2).succ.succ;let yu2 : Fin 4:=(y0 0).succ.succ;let x2 : Perm (Fin 4):=swap u2 1 * _A (_A x0) * swap yu2 0;let y2 : Perm (Fin 4):=_A (_A y0) * swap 0 1;let z2 : Perm (Fin 4):=(swap u2 1 * _A (_A z0) * swap u2 1) * swap u2 0
 rcases _b3 hxyz0 htr0 (0 : Fin 2) hnx0 with
   ⟨hxyz2,htr2,hfx2,hfy2,hfz2,hoL_x2_u2,hoL_x2_yu2,hnx2_u2_yu2,
    hy2_u2,hoL_y2_u2,hny2_0_u2,hy2_0,_,hoL_y2_0,hsc_x2_u2_1,_,_,_,_⟩
 have hoL_x0_0 : oL x0 0=1:=(_C x0 0).mpr (by simp [hx0])
 have hoL_x0_y0 : oL x0 (y0 0)=1:=(_C x0 (y0 0)).mpr (by simp [hx0])
 have hfx2_eq : fullCycleType x2=2::ₘ2::ₘMultiset.replicate 0 1:=by
   have h : fullCycleType x2+{oL x0 0,oL x0 (y0 0)} =
       fullCycleType x0+{oL x0 0+1,oL x0 (y0 0)+1}:=hfx2
   rw [hoL_x0_0,hoL_x0_y0,hfx0] at h;have hp1 : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;have hp2 : ({2,2} : Multiset ℕ)={2}+{2}:=rfl;rw [hp1,hp2] at h
   exact add_right_cancel (by simpa [add_comm] using h :
     fullCycleType x2+({1}+{1})=(2::ₘ2::ₘMultiset.replicate 0 1)+({1}+{1}))
 have hfy2_eq : fullCycleType y2=2::ₘ2::ₘ0:=by
   have h : fullCycleType y2=fullCycleType y0+{2}:=hfy2;rw [h,hfy0];rfl
 have hfz2_eq : fullCycleType z2=2::ₘ2::ₘ0:=by
   have h : fullCycleType z2=fullCycleType z0+{2}:=hfz2;rw [h,hfz0];rfl

 rcases hT₁ with ⟨x₁,y₁,z₁,g₁,hxyz₁,htr₁,hgoL₁,hfx₁,hfy₁,hfz₁,hyf₁,_⟩;rw [hk₁] at hgoL₁ hfx₁
 have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁];exact mem_cons_self _ _
 rcases _o hw₁_mem with ⟨v₁0,hv₁0⟩;rcases hyf₁ v₁0 with ⟨v₁,hyv₁_sc,hxv₁_sc⟩
 have hyv₁ : oL y₁ v₁ = w₁ := by rw [← _j hyv₁_sc,hv₁0]
 have hxv₁ : oL x₁ (y₁ v₁)=k₁ := by rw [← _j hxv₁_sc,hgoL₁]
 let i₁ : Fin (4+d₁):=finSumFinEquiv (Sum.inl (0 : Fin 4));let i₂ : Fin (4+d₁):=finSumFinEquiv (Sum.inr v₁);let j₁ : Fin (4+d₁):=finSumFinEquiv (Sum.inl (y2 0));let j₂ : Fin (4+d₁):=finSumFinEquiv (Sum.inr (y₁ v₁));let xm:=_e x2 x₁ * swap j₁ j₂;let ym:=_e y2 y₁ * swap i₁ i₂;let zm:=_e z2 z₁;have hxyzm : xm * ym * zm=1:=_aj hxyz2 hxyz₁ 0 v₁;have htrm : Transitive xm ym zm:=_a9 hxyz2 hxyz₁ htr2 htr₁ 0 v₁;have hnot_ym : ¬ (_e y2 y₁).SameCycle i₁ i₂ := _h y2 y₁ 0 v₁;have hnot_xm : ¬ (_e x2 x₁).SameCycle j₁ j₂ := _h x2 x₁ (y2 0) (y₁ v₁)
 have hoL_x2_1 : oL x2 (y2 0)=2:=by
   rw [hy2_0,← _j hsc_x2_u2_1,hoL_x2_u2,hoL_x0_0]
 have hfxm : fullCycleType xm=(k₁ + 2)::ₘ2::ₘMultiset.replicate (d₁ - k₁) 1:=by
   have h:=_n (_e x2 x₁) hnot_xm;rw [_t,_u,_P,hfx2_eq,hfx₁,hoL_x2_1,hxv₁] at h;have hp : ({2,k₁} : Multiset ℕ)={2}+{k₁}:=rfl;rw [hp] at h
   have hc : fullCycleType xm+({2}+{k₁}) =
       ((k₁ + 2)::ₘ2::ₘMultiset.replicate (d₁ - k₁) 1)+({2}+{k₁}):=by
     rw [h,show 2+k₁ = k₁ + 2 by omega];simp only [replicate_zero,← singleton_add];abel
   exact add_right_cancel hc
 have hfym : fullCycleType ym=2::ₘ(w₁ + 2)::ₘb₁ := by
   have h:=_n (_e y2 y₁) hnot_ym;rw [_t,_u,_P,hfy2_eq,hfy₁,hoL_y2_0,hyv₁] at h;have hp : ({2,w₁} : Multiset ℕ)={2}+{w₁}:=rfl;rw [hp] at h
   have hc : fullCycleType ym+({2}+{w₁})=(2::ₘ(w₁ + 2)::ₘb₁)+({2}+{w₁}):=by
     rw [h,show 2+w₁ = w₁ + 2 by omega];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfzm : fullCycleType zm=2::ₘ2::ₘc₁ := by
   rw [show zm=_e z2 z₁ from rfl,_t,hfz2_eq,hfz₁];simp only [← singleton_add];abel

 let u_m : Fin (4+d₁):=finSumFinEquiv (Sum.inl u2)
 have hny_u2 : ¬ (_e y2 y₁).SameCycle i₁ u_m:=by
   rw [_l];exact hny2_0_u2
 have hny_u2_2 : ¬ (_e y2 y₁).SameCycle i₂ u_m:=fun h =>
   _h y2 y₁ u2 v₁ h.symm
 have hym_u2 : ym u_m=finSumFinEquiv (Sum.inl yu2):=by
   have hne1 : u_m≠ i₁ := fun h => hny_u2 (h ▸ SameCycle.refl _ _);have hne2 : u_m≠ i₂ := fun h => hny_u2_2 (h ▸ SameCycle.refl _ _);change _e y2 y₁ (swap i₁ i₂ u_m)=finSumFinEquiv (Sum.inl yu2);rw [swap_apply_of_ne_of_ne hne1 hne2,_ae,hy2_u2]
 have hnx_yu2_1 : ¬ (_e x2 x₁).SameCycle j₁ (ym u_m):=by
   rw [hym_u2,_l,hy2_0];exact fun h => hnx2_u2_yu2 (hsc_x2_u2_1.trans h)
 have hnx_yu2_2 : ¬ (_e x2 x₁).SameCycle j₂ (ym u_m):=by
   rw [hym_u2];exact fun h => _h x2 x₁ yu2 (y₁ v₁) h.symm
 have h_edge_m : _aG (4+d₁) (k₁ + 2) 2 (d₁ - k₁) 2 ((w₁ + 2)::ₘb₁) (2::ₘ2::ₘc₁):=by
   refine ⟨xm,ym,zm,u_m,hxyzm,htrm,hfxm,hfym,hfzm,?_,?_,?_,?_⟩
   · rw [_G (_e y2 y₁) hny_u2 hny_u2_2,_u,hoL_y2_u2,hoL_y0_0]
   · have hsc : xm.SameCycle j₁ u_m :=
       (_i (_e x2 x₁) hnot_xm u_m).mpr
         (Or.inl ((_l x2 x₁ (y2 0) u2).mpr (by rw [hy2_0];exact hsc_x2_u2_1.symm)))
     rw [← _j hsc,_a3 (_e x2 x₁) hnot_xm,
       _u,_P,hoL_x2_1,hxv₁];omega
   · rw [_G (_e x2 x₁) hnx_yu2_1 hnx_yu2_2,hym_u2,
       _u,hoL_x2_yu2,hoL_x0_y0]
   · intro hsc
     have hsc1 : xm.SameCycle j₁ u_m :=
       (_i (_e x2 x₁) hnot_xm u_m).mpr
         (Or.inl ((_l x2 x₁ (y2 0) u2).mpr (by rw [hy2_0];exact hsc_x2_u2_1.symm)))
     rcases (_i (_e x2 x₁) hnot_xm (ym u_m)).mp (hsc1.trans hsc) with h | h
     · exact hnx_yu2_1 h
     · exact hnx_yu2_2 h
 rcases _am hk₂ h_edge_m hT₂ with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show 2+k₂ = k₂ + 2 by omega]
 · rw [hfy,show 2+w₂ = w₂ + 2 by omega];simp only [← singleton_add];abel
 · rw [hfz];simp only [← singleton_add];abel

private lemma _ay {m : Multiset ℕ} (hgcd : m.gcd=1) :
   ∃ w ∈ m,¬ 2 ∣ w:=by
 by_contra h
 push Not at h;have hdvd : 2 ∣ m.gcd:=dvd_gcd.mpr h;rw [hgcd] at hdvd;omega

private def _ak (d f₁ f₂ s : ℕ) (b_rem c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u₁ u₂ : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
   fullCycleType y=2::ₘ2::ₘb_rem ∧
   fullCycleType z=c ∧
   oL y u₁ = 2∧oL y u₂ = 2 ∧ ¬ y.SameCycle u₁ u₂ ∧
   oL x (y u₁)=f₁ ∧ oL x (y u₂)=f₂ ∧ ¬ x.SameCycle (y u₁) (y u₂) ∧
   x.SameCycle u₁ (y u₂)∧x.SameCycle u₂ (y u₁)

private lemma _aN {d d' f₁ f₂ s : ℕ} (hd : d=d') {b_rem c : Multiset ℕ}
   (h : _ak d f₁ f₂ s b_rem c) : _ak d' f₁ f₂ s b_rem c:=by
 subst hd;exact h

private lemma _bI : _z 4 (1::ₘ{3}) {2,2}:=by
 apply _a6 4 rfl (by simp) (by simp)
 · intro x hx;simp only [mem_cons,Multiset.mem_singleton] at hx;rcases hx with rfl | rfl <;> omega
 · intro y hy;simp at hy;omega
 · decide
 · decide
 · rw [_H (by simp)]
   decide

private lemma _bm :
   _ak 4 2 2 0 0 (Multiset.replicate 2 2):=by
 rcases _aR with ⟨x0,y0,z0,hxyz0,htr0,hx0,hy0,_,hfx0,hfy0,hfz0,hoL_y0_0,_,_,_⟩
 have hnx0 : ¬ x0.SameCycle 0 (y0 0):=by
   rw [show y0 0=1 by simp [hy0]]
   intro h;exact absurd (h.eq_of_left (by simp [hx0] : x0 0=0)) (by decide)
 let u2 : Fin 4:=(0 : Fin 2).succ.succ;let yu2 : Fin 4:=(y0 0).succ.succ;let x2 : Perm (Fin 4):=swap u2 1 * _A (_A x0) * swap yu2 0;let y2 : Perm (Fin 4):=_A (_A y0) * swap 0 1;let z2 : Perm (Fin 4):=(swap u2 1 * _A (_A z0) * swap u2 1) * swap u2 0
 rcases _b3 hxyz0 htr0 (0 : Fin 2) hnx0 with
   ⟨hxyz2,htr2,hfx2,hfy2,hfz2,hoL_x2_u2,hoL_x2_yu2,hnx2_u2_yu2,
    hy2_u2,hoL_y2_u2,hny2_0_u2,hy2_0,_,hoL_y2_0,hsc_x2_u2_1,hsc_x2_yu2_0,_,_,_⟩
 have hoL_x0_0 : oL x0 0=1:=(_C x0 0).mpr (by simp [hx0])
 have hoL_x0_y0 : oL x0 (y0 0)=1:=(_C x0 (y0 0)).mpr (by simp [hx0])
 have hfx2_eq : fullCycleType x2=2::ₘ2::ₘMultiset.replicate 0 1:=by
   have h : fullCycleType x2+{oL x0 0,oL x0 (y0 0)} =
       fullCycleType x0+{oL x0 0+1,oL x0 (y0 0)+1}:=hfx2
   rw [hoL_x0_0,hoL_x0_y0,hfx0] at h;have hp1 : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;have hp2 : ({2,2} : Multiset ℕ)={2}+{2}:=rfl;rw [hp1,hp2] at h
   exact add_right_cancel (by simpa [add_comm] using h :
     fullCycleType x2+({1}+{1})=(2::ₘ2::ₘMultiset.replicate 0 1)+({1}+{1}))
 have hfy2_eq : fullCycleType y2=2::ₘ2::ₘ0:=by
   have h : fullCycleType y2=fullCycleType y0+{2}:=hfy2;rw [h,hfy0];rfl
 have hfz2_eq : fullCycleType z2=Multiset.replicate 2 2:=by
   have h : fullCycleType z2=fullCycleType z0+{2}:=hfz2;rw [h,hfz0];decide
 refine ⟨x2,y2,z2,0,u2,hxyz2,htr2,hfx2_eq,hfy2_eq,hfz2_eq,
   hoL_y2_0,by rw [hoL_y2_u2,hoL_y0_0],hny2_0_u2,?_,?_,?_,?_,?_⟩
 · rw [hy2_0,← _j hsc_x2_u2_1,hoL_x2_u2,hoL_x0_0]
 · rw [hy2_u2,hoL_x2_yu2,hoL_x0_y0]
 · rw [hy2_0,hy2_u2];intro hsc;exact hnx2_u2_yu2 (hsc_x2_u2_1.trans hsc)
 · rw [hy2_u2];exact hsc_x2_yu2_0.symm
 · rw [hy2_0];exact hsc_x2_u2_1

private lemma _bl {d f₁ f₂ s : ℕ} {b_rem c : Multiset ℕ}
   (h : _ak d f₁ f₂ s b_rem c) :
   _ak (d+6) (f₁ + 1) (f₂ + 4) (s+1) (3::ₘ3::ₘb_rem) (2::ₘ2::ₘ2::ₘc):=by
 rcases h with ⟨x,y,z,u₁,u₂,hxyz,htr,hfx,hfy,hfz,
   hoL_y_u1,hoL_y_u2,hny12,hoL_x_yu1,hoL_x_yu2,hnx12,hsc_u1_yu2,hsc_u2_yu1⟩
 have hoL_x_u1 : oL x u₁ = f₂ := by rw [_j hsc_u1_yu2,hoL_x_yu2]
 have hnx_u1 : ¬ x.SameCycle u₁ (y u₁):=fun hsc => hnx12 (hsc.symm.trans hsc_u1_yu2);let u1s : Fin (d+2):=u₁.succ.succ;let yu1s : Fin (d+2):=(y u₁).succ.succ;let u2s : Fin (d+2):=u₂.succ.succ;let yu2s : Fin (d+2):=(y u₂).succ.succ;let x0 : Perm (Fin (d+2)):=_A (_A x);let y0 : Perm (Fin (d+2)):=_A (_A y);let z0 : Perm (Fin (d+2)):=_A (_A z);let x' : Perm (Fin (d+2)):=swap u1s 1 * x0 * swap yu1s 0;let y' : Perm (Fin (d+2)):=y0 * swap 0 1;let z' : Perm (Fin (d+2)):=(swap u1s 1 * z0 * swap u1s 1) * swap u1s 0
 rcases _b3 hxyz htr u₁ hnx_u1 with
   ⟨hxyz',htr',hfx',hfy',hfz',hoL_x'_u1s,hoL_x'_yu1s,hnx'_u1s_yu1s,
    hy'_u1s,hoL_y'_u1s,hny'_0_u1s,hy'_0,_,hoL_y'_0,hsc_x'_u1s_1,_,_,_,_⟩
 have hfx'_eq : fullCycleType x'=(f₁ + 1)::ₘ(f₂ + 1)::ₘMultiset.replicate s 1:=by
   have h1 : fullCycleType x'+{oL x u₁,oL x (y u₁)} =
       fullCycleType x+{oL x u₁ + 1,oL x (y u₁)+1}:=hfx'
   rw [hoL_x_u1,hoL_x_yu1,hfx] at h1;have hp1 : ({f₂,f₁} : Multiset ℕ)={f₂}+{f₁}:=rfl;have hp2 : ({f₂ + 1,f₁ + 1} : Multiset ℕ)={f₂ + 1}+{f₁ + 1}:=rfl;rw [hp1,hp2] at h1
   have hc : fullCycleType x'+({f₂}+{f₁}) =
       ((f₁ + 1)::ₘ(f₂ + 1)::ₘMultiset.replicate s 1)+({f₂}+{f₁}):=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfy'_eq : fullCycleType y'=2::ₘ2::ₘ2::ₘb_rem:=by
   have h1 : fullCycleType y'=fullCycleType y+{2}:=hfy';rw [h1,hfy];simp only [← singleton_add];abel
 have hfz'_eq : fullCycleType z'=2::ₘc:=by
   have h1 : fullCycleType z'=fullCycleType z+{2}:=hfz';rw [h1,hfz];simp only [← singleton_add];abel
 have hy0_0 : y0 0=0:=_N _
 have hy0_1 : y0 1=1:=by
   change _A (_A y) (0 : Fin (d+1)).succ=(0 : Fin (d+1)).succ;rw [_J,_N]
 have hx0_0 : x0 0=0:=_N _
 have hx0_1 : x0 1=1:=by
   change _A (_A x) (0 : Fin (d+1)).succ=(0 : Fin (d+1)).succ;rw [_J,_N]
 have hy'_u2s : y' u2s=yu2s:=by
   have hne0 : u2s≠ 0:=Fin.succ_ne_zero _;have hne1 : u2s≠ 1:=fun h => Fin.succ_ne_zero u₂ (Fin.succ_injective _ h);have hsw : swap (0 : Fin (d+2)) 1 u2s=u2s:=swap_apply_of_ne_of_ne hne0 hne1
   show y0 (swap 0 1 u2s)=yu2s
   rw [hsw];simp [y0,u2s,yu2s,_J]
 have hny0_01 : ¬ y0.SameCycle 0 1:=fun h =>
   absurd (h.eq_of_left hy0_0) Fin.zero_ne_one
 have hny0_0_u2s : ¬ y0.SameCycle 0 u2s:=fun h =>
   absurd (h.eq_of_left hy0_0) (Fin.succ_ne_zero _).symm
 have hny0_1_u2s : ¬ y0.SameCycle 1 u2s:=fun h =>
   absurd (h.eq_of_left hy0_1) (fun heq => Fin.succ_ne_zero u₂ (Fin.succ_injective _ heq.symm))
 have hoL_y'_u2s : oL y' u2s=2:=by
   rw [show y'=y0 * swap 0 1 from rfl,_G y0 hny0_0_u2s hny0_1_u2s];simp only [y0,u2s,_Q,hoL_y_u2]
 have hny'_0_u2s : ¬ y'.SameCycle 0 u2s:=by
   rw [show y'=y0 * swap 0 1 from rfl,_i y0 hny0_01]
   rintro (h | h)
   · exact hny0_0_u2s h
   · exact hny0_1_u2s h
 have hny'_u1s_u2s : ¬ y'.SameCycle u1s u2s:=by
   have h0 : ¬ y0.SameCycle 0 u1s:=fun h => absurd (h.eq_of_left hy0_0) (Fin.succ_ne_zero _).symm
   have h1 : ¬ y0.SameCycle 1 u1s:=fun h =>
     absurd (h.eq_of_left hy0_1) (fun heq => Fin.succ_ne_zero u₁ (Fin.succ_injective _ heq.symm))
   rw [show y'=y0 * swap 0 1 from rfl,_y y0 h0 h1];simp only [y0,u1s,u2s,_B];exact hny12
 let x1 : Perm (Fin (d+2)):=swap u1s 1 * x0
 have hnx0_u1s_1 : ¬ x0⁻¹.SameCycle u1s 1:=by
   rw [_r];intro hsc;exact Fin.succ_ne_zero u₁ (Fin.succ_injective _ (hsc.symm.eq_of_left hx0_1).symm)
 have hx1_sc_iff : ∀ a b : Fin (d+2),x1.SameCycle a b↔(x0⁻¹ * swap u1s 1).SameCycle a b:=by
   intro a b;rw [← _r]
   have hinv : x1⁻¹ = x0⁻¹ * swap u1s 1:=by simp [x1,mul_inv_rev]
   rw [hinv]
 have hx1_sc_u1s_yu2s : x1.SameCycle u1s yu2s:=by
   rw [hx1_sc_iff,_i x0⁻¹ hnx0_u1s_1];left;rw [_r];simp only [x0,u1s,yu2s,_B];exact hsc_u1_yu2
 have hnx1_yu1s_u1s : ¬ x1.SameCycle yu1s u1s:=by
   rw [hx1_sc_iff];intro hsc;rcases (_i x0⁻¹ hnx0_u1s_1 yu1s).mp hsc.symm with h1 | h2
   · rw [_r] at h1;simp only [x0,u1s,yu1s,_B] at h1;exact hnx_u1 h1
   · rw [_r] at h2;exact Fin.succ_ne_zero (y u₁) (Fin.succ_injective _ (h2.eq_of_left hx0_1).symm)
 have hnx1_0_u1s : ¬ x1.SameCycle 0 u1s:=by
   rw [hx1_sc_iff];intro hsc;rcases (_i x0⁻¹ hnx0_u1s_1 0).mp hsc.symm with h1 | h2
   · rw [_r] at h1;exact Fin.succ_ne_zero _ (h1.symm.eq_of_left hx0_0).symm
   · rw [_r] at h2;exact Fin.zero_ne_one (h2.symm.eq_of_left hx0_0)
 have hsc_x'_u1s_yu2s : x'.SameCycle u1s yu2s:=by
   rw [show x'=x1 * swap yu1s 0 from rfl,
     _y x1 hnx1_yu1s_u1s hnx1_0_u1s]
   exact hx1_sc_u1s_yu2s
 have hnx1_yu1s_0 : ¬ x1.SameCycle yu1s 0:=by
   rw [hx1_sc_iff]
   have h0a : ¬ x0⁻¹.SameCycle u1s 0:=by
     rw [_r];intro h;exact Fin.succ_ne_zero _ (h.symm.eq_of_left hx0_0).symm
   have h0b : ¬ x0⁻¹.SameCycle 1 0:=by
     rw [_r];intro h;exact Fin.zero_ne_one (h.symm.eq_of_left hx0_0)
   intro hsc;have:=(_y x0⁻¹ h0a h0b).mp hsc.symm;rw [_r] at this;exact Fin.succ_ne_zero _ (this.eq_of_left hx0_0).symm
 have hx1_sc_yu1s_u2s : x1.SameCycle yu1s u2s:=by
   rw [hx1_sc_iff]
   have ha : ¬ x0⁻¹.SameCycle u1s yu1s:=by
     rw [_r];simp only [x0,u1s,yu1s,_B];exact hnx_u1
   have hb : ¬ x0⁻¹.SameCycle 1 yu1s:=by
     rw [_r];intro h;exact Fin.succ_ne_zero (y u₁) (Fin.succ_injective _ (h.eq_of_left hx0_1).symm)
   rw [_y x0⁻¹ ha hb,_r];simp only [x0,yu1s,u2s,_B];exact hsc_u2_yu1.symm
 have hsc_x'_u2s_yu1s : x'.SameCycle u2s yu1s:=by
   rw [show x'=x1 * swap yu1s 0 from rfl];exact ((_i x1 hnx1_yu1s_0 u2s).mpr (Or.inl hx1_sc_yu1s_u2s)).symm
 rcases _bI with ⟨xT,yT,zT,gT,hxyzT,htrT,hgoLT,hfxT,hfyT,hfzT,hyfT,_⟩
 have hkT : ((1::ₘ({3} : Multiset ℕ)).card+({2,2} : Multiset ℕ).card - 1)=3:=by decide
 rw [hkT] at hgoLT hfxT
 have h1_mem : (1 : ℕ) ∈ fullCycleType yT:=by rw [hfyT];exact mem_cons_self _ _
 rcases _o h1_mem with ⟨vT0,hvT0⟩;rcases hyfT vT0 with ⟨vT,hyvT_sc,hxvT_sc⟩
 have hyvT : oL yT vT=1:=by rw [← _j hyvT_sc,hvT0]
 have hxvT : oL xT (yT vT)=3:=by rw [← _j hxvT_sc,hgoLT]
 let i₁ : Fin ((d+2)+4):=finSumFinEquiv (Sum.inl (0 : Fin (d+2)));let i₂ : Fin ((d+2)+4):=finSumFinEquiv (Sum.inr vT);let j₁ : Fin ((d+2)+4):=finSumFinEquiv (Sum.inl (y' 0));let j₂ : Fin ((d+2)+4):=finSumFinEquiv (Sum.inr (yT vT));let xm:=_e x' xT * swap j₁ j₂;let ym:=_e y' yT * swap i₁ i₂;let zm:=_e z' zT;have hxyzm : xm * ym * zm=1:=_aj hxyz' hxyzT 0 vT;have htrm : Transitive xm ym zm:=_a9 hxyz' hxyzT htr' htrT 0 vT;have hnot_ym : ¬ (_e y' yT).SameCycle i₁ i₂ := _h y' yT 0 vT;have hnot_xm : ¬ (_e x' xT).SameCycle j₁ j₂ := _h x' xT (y' 0) (yT vT)
 have hoL_x'_y'0 : oL x' (y' 0)=f₂ + 1:=by
   rw [hy'_0,← _j hsc_x'_u1s_1,hoL_x'_u1s,hoL_x_u1]
 have hfxm : fullCycleType xm=(f₁ + 1)::ₘ(f₂ + 4)::ₘMultiset.replicate (s+1) 1:=by
   have h1:=_n (_e x' xT) hnot_xm;rw [_t,_u,_P,hfx'_eq,hfxT,hoL_x'_y'0,hxvT] at h1;have hp : ({f₂ + 1,3} : Multiset ℕ)={f₂ + 1}+{3}:=rfl;rw [hp] at h1
   have hrep : Multiset.replicate (s+1) 1=Multiset.replicate s 1+Multiset.replicate (4 - 3) 1:=by
     rw [show (4 - 3 : ℕ)=1 from rfl,replicate_add]
   have hc : fullCycleType xm+({f₂ + 1}+{3}) =
       ((f₁ + 1)::ₘ(f₂ + 4)::ₘMultiset.replicate (s+1) 1)+({f₂ + 1}+{3}):=by
     rw [h1,hrep,show f₂ + 1+3=f₂ + 4 by omega]
     simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfym : fullCycleType ym=2::ₘ2::ₘ(3::ₘ3::ₘb_rem):=by
   have h1:=_n (_e y' yT) hnot_ym;rw [_t,_u,_P,hfy'_eq,hfyT,hoL_y'_0,hyvT] at h1;have hp : ({2,1} : Multiset ℕ)={2}+{1}:=rfl;rw [hp] at h1
   have hc : fullCycleType ym+({2}+{1})=(2::ₘ2::ₘ(3::ₘ3::ₘb_rem))+({2}+{1}):=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfzm : fullCycleType zm=2::ₘ2::ₘ2::ₘc:=by
   rw [show zm=_e z' zT from rfl,_t,hfz'_eq,hfzT];have hp : ({2,2} : Multiset ℕ)={2}+{2}:=rfl;rw [hp];simp only [← singleton_add];abel
 let w₁ : Fin ((d+2)+4):=finSumFinEquiv (Sum.inl u1s);let w₂ : Fin ((d+2)+4):=finSumFinEquiv (Sum.inl u2s)
 have hny_i1_w1 : ¬ (_e y' yT).SameCycle i₁ w₁ := by
   rw [_l];exact hny'_0_u1s
 have hny_i2_w1 : ¬ (_e y' yT).SameCycle i₂ w₁ := fun h =>
   _h y' yT u1s vT h.symm
 have hny_i1_w2 : ¬ (_e y' yT).SameCycle i₁ w₂ := by
   rw [_l];exact hny'_0_u2s
 have hny_i2_w2 : ¬ (_e y' yT).SameCycle i₂ w₂ := fun h =>
   _h y' yT u2s vT h.symm
 have hym_w1 : ym w₁ = finSumFinEquiv (Sum.inl yu1s):=by
   have hne1 : w₁ ≠ i₁ := fun h => hny_i1_w1 (h ▸ SameCycle.refl _ _);have hne2 : w₁ ≠ i₂ := fun h => hny_i2_w1 (h ▸ SameCycle.refl _ _)
   show _e y' yT (swap i₁ i₂ w₁)=finSumFinEquiv (Sum.inl yu1s)
   rw [swap_apply_of_ne_of_ne hne1 hne2,_ae,hy'_u1s]
 have hym_w2 : ym w₂ = finSumFinEquiv (Sum.inl yu2s):=by
   have hne1 : w₂ ≠ i₁ := fun h => hny_i1_w2 (h ▸ SameCycle.refl _ _);have hne2 : w₂ ≠ i₂ := fun h => hny_i2_w2 (h ▸ SameCycle.refl _ _)
   show _e y' yT (swap i₁ i₂ w₂)=finSumFinEquiv (Sum.inl yu2s)
   rw [swap_apply_of_ne_of_ne hne1 hne2,_ae,hy'_u2s]
 have hnx_j1_yw1 : ¬ (_e x' xT).SameCycle j₁ (ym w₁):=by
   rw [hym_w1,_l,hy'_0];exact fun h => hnx'_u1s_yu1s (hsc_x'_u1s_1.trans h)
 have hnx_j2_yw1 : ¬ (_e x' xT).SameCycle j₂ (ym w₁):=by
   rw [hym_w1];exact fun h => _h x' xT yu1s (yT vT) h.symm
 have hsc_j1_w1 : (_e x' xT).SameCycle j₁ w₁ := by
   rw [_l,hy'_0];exact hsc_x'_u1s_1.symm
 have hsc_j1_yw2 : (_e x' xT).SameCycle j₁ (ym w₂):=by
   rw [hym_w2,_l,hy'_0];exact hsc_x'_u1s_1.symm.trans hsc_x'_u1s_yu2s
 have hsc_xm_j1_w1 : xm.SameCycle j₁ w₁ :=
   (_i (_e x' xT) hnot_xm w₁).mpr (Or.inl hsc_j1_w1)
 have hsc_xm_j1_yw2 : xm.SameCycle j₁ (ym w₂) :=
   (_i (_e x' xT) hnot_xm (ym w₂)).mpr (Or.inl hsc_j1_yw2)
 refine _aN (by omega) ⟨xm,ym,zm,w₁,w₂,hxyzm,htrm,hfxm,hfym,hfzm,
   ?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [_G (_e y' yT) hny_i1_w1 hny_i2_w1,_u,hoL_y'_u1s,hoL_y_u1]
 · rw [_G (_e y' yT) hny_i1_w2 hny_i2_w2,_u,hoL_y'_u2s]
 · rw [_y (_e y' yT) hny_i1_w1 hny_i2_w1,_l];exact hny'_u1s_u2s
 · rw [_G (_e x' xT) hnx_j1_yw1 hnx_j2_yw1,hym_w1,_u,
     hoL_x'_yu1s,hoL_x_yu1]
 · rw [← _j hsc_xm_j1_yw2,_a3 (_e x' xT) hnot_xm,
     _u,_P,hoL_x'_y'0,hxvT]
 · intro hsc;have h1:=hsc_xm_j1_yw2.trans hsc.symm;rcases (_i (_e x' xT) hnot_xm (ym w₁)).mp h1 with h2 | h2
   · exact hnx_j1_yw1 h2
   · exact hnx_j2_yw1 h2
 · exact hsc_xm_j1_w1.symm.trans hsc_xm_j1_yw2
 · have hnx_j1_w2 : ¬ (_e x' xT).SameCycle j₁ w₂ := by
     rw [_l,hy'_0];exact fun h => hnx'_u1s_yu1s (hsc_x'_u1s_1.trans (h.trans hsc_x'_u2s_yu1s))
   have hnx_j2_w2 : ¬ (_e x' xT).SameCycle j₂ w₂ := fun h =>
     _h x' xT u2s (yT vT) h.symm
   rw [_y (_e x' xT) hnx_j1_w2 hnx_j2_w2,hym_w1,_l];exact hsc_x'_u2s_yu1s

private lemma _bk (r : ℕ) :
   _ak (4+6 * r) (2+r) (2+4 * r) r
     (Multiset.replicate (2 * r) 3) (Multiset.replicate (2+3 * r) 2):=by
 induction r with
 | zero => simpa using _bm
 | succ r ih =>
   have h:=_bl ih
   have hb : 3::ₘ3::ₘMultiset.replicate (2 * r) 3=Multiset.replicate (2 * (r+1)) 3:=by
     rw [show 2 * (r+1)=2 * r+1+1 by omega]
     simp only [replicate_succ]
   have hc : 2::ₘ2::ₘ2::ₘMultiset.replicate (2+3 * r) 2 =
       Multiset.replicate (2+3 * (r+1)) 2:=by
     rw [show 2+3 * (r+1)=(2+3 * r)+1+1+1 by omega]
     simp only [replicate_succ]
   rw [hb,hc,show 2+r+1=2+(r+1) by omega,
     show 2+4 * r+4=2+4 * (r+1) by omega] at h
   exact _aN (by omega) h

private lemma _bn {d d₁ d₂ f₁ f₂ s w₁ w₂ k₁ k₂ : ℕ}
   {b_rem c b₁ b₂ c₁ c₂ : Multiset ℕ}
   (hk₁ : (w₁ ::ₘ b₁).card+c₁.card - 1=k₁)
   (hk₂ : (w₂ ::ₘ b₂).card+c₂.card - 1=k₂)
   (hB : _ak d f₁ f₂ s b_rem c)
   (hT₁ : _z d₁ (w₁ ::ₘ b₁) c₁)
   (hT₂ : _z d₂ (w₂ ::ₘ b₂) c₂) :
   ∃ x y z : Perm (Fin (d+d₁ + d₂)),
     fullCycleType x=(f₁ + k₁)::ₘ(f₂ + k₂)::ₘMultiset.replicate (s+(d₁ - k₁)+(d₂ - k₂)) 1 ∧
     fullCycleType y=(w₁ + 2)::ₘ(w₂ + 2)::ₘ(b_rem+b₁ + b₂) ∧
     fullCycleType z=c+c₁ + c₂ ∧
     x * y * z=1∧Transitive x y z:=by
 rcases hB with ⟨x0,y0,z0,u₁,u₂,hxyz0,htr0,hfx0,hfy0,hfz0,
   hoL_y0_u1,hoL_y0_u2,hny0_12,hoL_x0_yu1,hoL_x0_yu2,hnx0_12,_,hsc_u2_yu1⟩
 rcases hT₁ with ⟨x₁,y₁,z₁,g₁,hxyz₁,htr₁,hgoL₁,hfx₁,hfy₁,hfz₁,hyf₁,_⟩;rw [hk₁] at hgoL₁ hfx₁
 have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁];exact mem_cons_self _ _
 rcases _o hw₁_mem with ⟨v₁0,hv₁0⟩;rcases hyf₁ v₁0 with ⟨v₁,hyv₁_sc,hxv₁_sc⟩
 have hyv₁ : oL y₁ v₁ = w₁ := by rw [← _j hyv₁_sc,hv₁0]
 have hxv₁ : oL x₁ (y₁ v₁)=k₁ := by rw [← _j hxv₁_sc,hgoL₁]
 let i₁ : Fin (d+d₁):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d+d₁):=finSumFinEquiv (Sum.inr v₁);let j₁ : Fin (d+d₁):=finSumFinEquiv (Sum.inl (y0 u₁));let j₂ : Fin (d+d₁):=finSumFinEquiv (Sum.inr (y₁ v₁));let xm:=_e x0 x₁ * swap j₁ j₂;let ym:=_e y0 y₁ * swap i₁ i₂;let zm:=_e z0 z₁;have hxyzm : xm * ym * zm=1:=_aj hxyz0 hxyz₁ u₁ v₁;have htrm : Transitive xm ym zm:=_a9 hxyz0 hxyz₁ htr0 htr₁ u₁ v₁;have hnot_ym : ¬ (_e y0 y₁).SameCycle i₁ i₂ := _h y0 y₁ u₁ v₁;have hnot_xm : ¬ (_e x0 x₁).SameCycle j₁ j₂ := _h x0 x₁ (y0 u₁) (y₁ v₁)
 have hfxm : fullCycleType xm=(f₁ + k₁)::ₘf₂ ::ₘ Multiset.replicate (s+(d₁ - k₁)) 1:=by
   have h1:=_n (_e x0 x₁) hnot_xm;rw [_t,_u,_P,hfx0,hfx₁,hoL_x0_yu1,hxv₁] at h1;have hp : ({f₁,k₁} : Multiset ℕ)={f₁}+{k₁}:=rfl;rw [hp] at h1
   have hc : fullCycleType xm+({f₁}+{k₁}) =
       ((f₁ + k₁)::ₘf₂ ::ₘ Multiset.replicate (s+(d₁ - k₁)) 1)+({f₁}+{k₁}):=by
     rw [h1,replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfym : fullCycleType ym=2::ₘ(w₁ + 2)::ₘ(b_rem+b₁):=by
   have h1:=_n (_e y0 y₁) hnot_ym;rw [_t,_u,_P,hfy0,hfy₁,hoL_y0_u1,hyv₁] at h1;have hp : ({2,w₁} : Multiset ℕ)={2}+{w₁}:=rfl;rw [hp] at h1
   have hc : fullCycleType ym+({2}+{w₁})=(2::ₘ(w₁ + 2)::ₘ(b_rem+b₁))+({2}+{w₁}):=by
     rw [h1,show 2+w₁ = w₁ + 2 by omega];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfzm : fullCycleType zm=c+c₁ := by
   rw [show zm=_e z0 z₁ from rfl,_t,hfz0,hfz₁]
 let u_m : Fin (d+d₁):=finSumFinEquiv (Sum.inl u₂)
 have hny_u2_1 : ¬ (_e y0 y₁).SameCycle i₁ u_m:=by
   rw [_l];exact hny0_12
 have hny_u2_2 : ¬ (_e y0 y₁).SameCycle i₂ u_m:=fun h =>
   _h y0 y₁ u₂ v₁ h.symm
 have hym_u2 : ym u_m=finSumFinEquiv (Sum.inl (y0 u₂)):=by
   have hne1 : u_m≠ i₁ := fun h => hny_u2_1 (h ▸ SameCycle.refl _ _);have hne2 : u_m≠ i₂ := fun h => hny_u2_2 (h ▸ SameCycle.refl _ _)
   show _e y0 y₁ (swap i₁ i₂ u_m)=finSumFinEquiv (Sum.inl (y0 u₂))
   rw [swap_apply_of_ne_of_ne hne1 hne2,_ae]
 have hnx_yu2_1 : ¬ (_e x0 x₁).SameCycle j₁ (ym u_m):=by
   rw [hym_u2,_l];exact hnx0_12
 have hnx_yu2_2 : ¬ (_e x0 x₁).SameCycle j₂ (ym u_m):=by
   rw [hym_u2];exact fun h => _h x0 x₁ (y0 u₂) (y₁ v₁) h.symm
 have hsc_xm_j1_um : xm.SameCycle j₁ u_m :=
   (_i (_e x0 x₁) hnot_xm u_m).mpr
     (Or.inl ((_l x0 x₁ (y0 u₁) u₂).mpr hsc_u2_yu1.symm))
 have h_edge : _aG (d+d₁) (f₁ + k₁) f₂ (s+(d₁ - k₁)) 2 ((w₁ + 2)::ₘ(b_rem+b₁)) (c+c₁):=by
   refine ⟨xm,ym,zm,u_m,hxyzm,htrm,hfxm,hfym,hfzm,?_,?_,?_,?_⟩
   · rw [_G (_e y0 y₁) hny_u2_1 hny_u2_2,_u,hoL_y0_u2]
   · rw [← _j hsc_xm_j1_um,_a3 (_e x0 x₁) hnot_xm,
       _u,_P,hoL_x0_yu1,hxv₁]
   · rw [_G (_e x0 x₁) hnx_yu2_1 hnx_yu2_2,hym_u2,_u,hoL_x0_yu2]
   · intro hsc;rcases (_i (_e x0 x₁) hnot_xm (ym u_m)).mp (hsc_xm_j1_um.trans hsc) with h1 | h1
     · exact hnx_yu2_1 h1
     · exact hnx_yu2_2 h1
 rcases _am hk₂ h_edge hT₂ with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine ⟨x,y,z,hfx,?_,?_,hxyz,htr⟩
 · rw [hfy,show 2+w₂ = w₂ + 2 by omega];simp only [← singleton_add];abel
 · exact hfz

private lemma _s {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) (hgcd : m.gcd=1) :
   2 * m.card+1≤ m.sum:=by
 rcases _ay hgcd with ⟨w,hwm,hw_odd⟩
 have hw3 : 3≤ w:=by have:=hm2 w hwm;omega
 have herase : w::ₘm.erase w=m:=cons_erase hwm
 have hge2 : 2 * (m.erase w).card≤ (m.erase w).sum :=
   _a (fun x hx => hm2 x (mem_of_mem_erase hx))
 have hc : (m.erase w).card+1=m.card:=by
   have:=congrArg Multiset.card herase;simp at this;omega
 have hs : w+(m.erase w).sum=m.sum:=by
   have:=congrArg Multiset.sum herase;simp at this;exact this
 clear * - hw3 hge2 hc hs;omega

private lemma _m {d p q s w v : ℕ} {b c b₁ c₁ : Multiset ℕ}
   (hp3 : 3≤ p) (hq3 : 3≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hw_odd : ¬ 2 ∣ w) (hw3 : 3≤ w)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hb_sub : w::ₘb₁ ≤ b) (hc_sub : v::ₘc₁ ≤ c)
   (hc1_ne : c₁ ≠ 0)
   (hp_eq : b₁.card+c₁.card+1=p)
   (hbal : (w - 2)+b₁.sum=c₁.sum)
   (hgcd1 : w=3∨2 ∈ b₁ ∨ 2 ∈ c₁)
   (hgcd2 : v=3∨2 ∈ (b - (w::ₘb₁))∨2 ∈ (c - (v::ₘc₁))) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b₂ := b - (w::ₘb₁);let c₂ := c - (v::ₘc₁);have hb_eq : b₂ + (w::ₘb₁)=b:=tsub_add_cancel_of_le hb_sub;have hc_eq : c₂ + (v::ₘc₁)=c:=tsub_add_cancel_of_le hc_sub
 have hb1_ge2 : ∀ x ∈ b₁,2≤ x:=fun x hx =>
   hb2 x (mem_of_le (le_trans (le_cons_self b₁ w) hb_sub) hx)
 have hc1_ge2 : ∀ y ∈ c₁,2≤ y:=fun y hy =>
   hc2 y (mem_of_le (le_trans (le_cons_self c₁ v) hc_sub) hy)
 have hb2_ge2 : ∀ x ∈ b₂,2≤ x:=fun x hx => hb2 x (mem_of_le (sub_le_self b _) hx);have hc2_ge2 : ∀ y ∈ c₂,2≤ y:=fun y hy => hc2 y (mem_of_le (sub_le_self c _) hy);have hb1_sum_ge : 2 * b₁.card≤ b₁.sum:=_a hb1_ge2;have hc1_sum_ge : 2 * c₁.card≤ c₁.sum:=_a hc1_ge2;have hb2_sum_ge : 2 * b₂.card≤ b₂.sum:=_a hb2_ge2;have hc2_sum_ge : 2 * c₂.card≤ c₂.sum:=_a hc2_ge2
 have hb2_card : b₂.card+1+b₁.card=b.card:=by
   have:=congrArg Multiset.card hb_eq;simp at this;clear * - this;omega
 have hc2_card : c₂.card+1+c₁.card=c.card:=by
   have:=congrArg Multiset.card hc_eq;simp at this;clear * - this;omega
 have hb2_sum : b₂.sum+w+b₁.sum=d:=by
   have:=congrArg Multiset.sum hb_eq;simp at this;clear * - this hbsum;omega
 have hc2_sum : c₂.sum+v+c₁.sum=d:=by
   have:=congrArg Multiset.sum hc_eq;simp at this;clear * - this hcsum;omega
 let d₁ := c₁.sum;let d₂ := b₂.sum
 have hd1_ge : p - 1≤ d₁ := by clear * - hb1_sum_ge hc1_sum_ge hp_eq hbal hw3 hp3;omega
 have hd2_eq : d₂ = (v - 2)+c₂.sum:=by clear * - hb2_sum hc2_sum hbal hw3 hv3;omega
 have hd2_ge : q - 1≤ d₂ := by
   clear * - hb2_sum_ge hc2_sum_ge hb2_card hc2_card hcard hp_eq hd2_eq hv3 hq3;omega
 have hb2_ne : b₂ ≠ 0:=by
   intro h0;dsimp only [d₂] at hd2_ge;rw [h0] at hd2_ge;simp at hd2_ge;clear * - hd2_ge hq3;omega
 have hT1 : _z d₁ ((w - 2)::ₘb₁) c₁ := by
   apply _a6 (((w - 2)::ₘb₁).card+c₁.card) rfl (by simp) hc1_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · clear * - hw3;omega
     · have:=hb1_ge2 x hx';omega
   · intro y hy;have:=hc1_ge2 y hy;omega
   · simp only [sum_cons];clear * - hbal;omega
   · rfl
   · have hgcd : (((w - 2)::ₘb₁)+c₁).gcd=1:=by
       rcases hgcd1 with rfl | h2b | h2c
       · exact _H (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       · exact _E
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw_odd hw3;omega)
           (mem_add.mpr (Or.inl (mem_cons_of_mem h2b)))
       · exact _E
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw_odd hw3;omega)
           (mem_add.mpr (Or.inr h2c))
     rw [hgcd];simp only [card_cons];clear * - hd1_ge hp_eq hp3;omega
 have hT2 : _z d₂ ((v - 2)::ₘc₂) b₂ := by
   apply _a6 (((v - 2)::ₘc₂).card+b₂.card) rfl (by simp) hb2_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · clear * - hv3;omega
     · have:=hc2_ge2 x hx';omega
   · intro y hy;have:=hb2_ge2 y hy;omega
   · simp only [sum_cons];clear * - hd2_eq;omega
   · rfl
   · have hgcd : (((v - 2)::ₘc₂)+b₂).gcd=1:=by
       rcases hgcd2 with rfl | h2b | h2c
       · exact _H (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       · exact _E
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hv_odd hv3;omega)
           (mem_add.mpr (Or.inr h2b))
       · exact _E
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hv_odd hv3;omega)
           (mem_add.mpr (Or.inl (mem_cons_of_mem h2c)))
     rw [hgcd];simp only [card_cons];clear * - hd2_ge hb2_card hc2_card hcard hp_eq hq3;omega
 have hk1 : ((w - 2)::ₘb₁).card+c₁.card - 1=p - 1:=by
   simp only [card_cons];clear * - hp_eq hp3;omega
 have hk2 : ((v - 2)::ₘc₂).card+b₂.card - 1=q - 1:=by
   simp only [card_cons];clear * - hb2_card hc2_card hcard hp_eq hq3;omega
 rcases _bt hk1 hk2 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 refine _aM (show 2+d₁ + d₂ = d by clear * - hb2_sum hbal hw3;omega)
   ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show p - 1+1=p by clear * - hp3;omega,
     show q - 1+1=q by clear * - hq3;omega,
     show (d₁ - (p - 1))+(d₂ - (q - 1))=s by clear * - hd1_ge hd2_ge hb2_sum hbal hw3 hd hp3 hq3;omega]
 · rw [hfy,← hb_eq,show w - 2+2=w by clear * - hw3;omega]
   simp only [← singleton_add];abel
 · rw [hfz,← hc_eq,show v - 2+2=v by clear * - hv3;omega]
   simp only [← singleton_add];abel

private lemma _w {d p q s w₁ w₂ : ℕ} {b c b₁ c₁ : Multiset ℕ}
   (hp4 : 4≤ p) (hq4 : 4≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hw1_odd : ¬ 2 ∣ w₁) (hw1_3 : 3≤ w₁)
   (hw2_odd : ¬ 2 ∣ w₂) (hw2_3 : 3≤ w₂)
   (hb_sub : w₁ ::ₘ w₂ ::ₘ b₁ ≤ b) (hc_sub : 2::ₘ2::ₘc₁ ≤ c)
   (hc1_ne : c₁ ≠ 0)
   (hp_eq : b₁.card+c₁.card+2=p)
   (hbal : (w₁ - 2)+b₁.sum=c₁.sum)
   (hgcd1 : w₁ = 3∨2 ∈ b₁ ∨ 2 ∈ c₁)
   (hgcd2 : w₂ = 3∨2 ∈ (b - (w₁ ::ₘ w₂ ::ₘ b₁))∨2 ∈ (c - (2::ₘ2::ₘc₁))) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b₂ := b - (w₁ ::ₘ w₂ ::ₘ b₁);let c₂ := c - (2::ₘ2::ₘc₁);have hb_eq : b₂ + (w₁ ::ₘ w₂ ::ₘ b₁)=b:=tsub_add_cancel_of_le hb_sub;have hc_eq : c₂ + (2::ₘ2::ₘc₁)=c:=tsub_add_cancel_of_le hc_sub
 have hb1_ge2 : ∀ x ∈ b₁,2≤ x:=fun x hx =>
   hb2 x (mem_of_le (le_trans (le_cons_self _ w₁)
     (le_trans (cons_le_cons w₁ (le_cons_self b₁ w₂)) hb_sub)) hx)
 have hc1_ge2 : ∀ y ∈ c₁,2≤ y:=fun y hy =>
   hc2 y (mem_of_le (le_trans (le_cons_self _ 2)
     (le_trans (cons_le_cons 2 (le_cons_self c₁ 2)) hc_sub)) hy)
 have hb2_ge2 : ∀ x ∈ b₂,2≤ x:=fun x hx => hb2 x (mem_of_le (sub_le_self b _) hx);have hc2_ge2 : ∀ y ∈ c₂,2≤ y:=fun y hy => hc2 y (mem_of_le (sub_le_self c _) hy);have hb1_sum_ge : 2 * b₁.card≤ b₁.sum:=_a hb1_ge2;have hc1_sum_ge : 2 * c₁.card≤ c₁.sum:=_a hc1_ge2;have hb2_sum_ge : 2 * b₂.card≤ b₂.sum:=_a hb2_ge2;have hc2_sum_ge : 2 * c₂.card≤ c₂.sum:=_a hc2_ge2
 have hb2_card : b₂.card+2+b₁.card=b.card:=by
   have:=congrArg Multiset.card hb_eq;simp at this;clear * - this;omega
 have hc2_card : c₂.card+2+c₁.card=c.card:=by
   have:=congrArg Multiset.card hc_eq;simp at this;clear * - this;omega
 have hb2_sum : b₂.sum+w₁ + w₂ + b₁.sum=d:=by
   have:=congrArg Multiset.sum hb_eq;simp at this;clear * - this hbsum;omega
 have hc2_sum : c₂.sum+4+c₁.sum=d:=by
   have:=congrArg Multiset.sum hc_eq;simp at this;clear * - this hcsum;omega
 let d₁ := c₁.sum;let d₂ := c₂.sum
 have hd1_ge : p - 2≤ d₁ := by clear * - hb1_sum_ge hc1_sum_ge hp_eq hbal hw1_3 hp4;omega
 have hd2_eq : d₂ = (w₂ - 2)+b₂.sum:=by clear * - hb2_sum hc2_sum hbal hw1_3 hw2_3;omega
 have hd2_ge : q - 2≤ d₂ := by
   clear * - hb2_sum_ge hc2_sum_ge hb2_card hc2_card hcard hp_eq hd2_eq hw2_3 hq4;omega
 have hc2_ne : c₂ ≠ 0:=by
   intro h0;dsimp only [d₂] at hd2_ge;rw [h0] at hd2_ge;simp at hd2_ge;clear * - hd2_ge hq4;omega
 have hT1 : _z d₁ ((w₁ - 2)::ₘb₁) c₁ := by
   apply _a6 (((w₁ - 2)::ₘb₁).card+c₁.card) rfl (by simp) hc1_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · clear * - hw1_3;omega
     · have:=hb1_ge2 x hx';omega
   · intro y hy;have:=hc1_ge2 y hy;omega
   · simp only [sum_cons];clear * - hbal;omega
   · rfl
   · have hgcd : (((w₁ - 2)::ₘb₁)+c₁).gcd=1:=by
       rcases hgcd1 with rfl | h2b | h2c
       · exact _H (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       · exact _E
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw1_odd hw1_3;omega)
           (mem_add.mpr (Or.inl (mem_cons_of_mem h2b)))
       · exact _E
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw1_odd hw1_3;omega)
           (mem_add.mpr (Or.inr h2c))
     rw [hgcd];simp only [card_cons];clear * - hd1_ge hp_eq hp4;omega
 have hT2 : _z d₂ ((w₂ - 2)::ₘb₂) c₂ := by
   apply _a6 (((w₂ - 2)::ₘb₂).card+c₂.card) rfl (by simp) hc2_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · clear * - hw2_3;omega
     · have:=hb2_ge2 x hx';omega
   · intro y hy;have:=hc2_ge2 y hy;omega
   · simp only [sum_cons];clear * - hd2_eq;omega
   · rfl
   · have hgcd : (((w₂ - 2)::ₘb₂)+c₂).gcd=1:=by
       rcases hgcd2 with rfl | h2b | h2c
       · exact _H (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       · exact _E
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw2_odd hw2_3;omega)
           (mem_add.mpr (Or.inl (mem_cons_of_mem h2b)))
       · exact _E
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw2_odd hw2_3;omega)
           (mem_add.mpr (Or.inr h2c))
     rw [hgcd];simp only [card_cons];clear * - hd2_ge hb2_card hc2_card hcard hp_eq hq4;omega
 have hk1 : ((w₁ - 2)::ₘb₁).card+c₁.card - 1=p - 2:=by
   simp only [card_cons];clear * - hp_eq hp4;omega
 have hk2 : ((w₂ - 2)::ₘb₂).card+c₂.card - 1=q - 2:=by
   simp only [card_cons];clear * - hb2_card hc2_card hcard hp_eq hq4;omega
 rcases _bc hk1 hk2 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 refine _aM (show 4+d₁ + d₂ = d by clear * - hc2_sum;omega)
   ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show p - 2+2=p by clear * - hp4;omega,
     show q - 2+2=q by clear * - hq4;omega,
     show (d₁ - (p - 2))+(d₂ - (q - 2))=s by clear * - hd1_ge hd2_ge hc2_sum hd hp4 hq4;omega]
 · rw [hfy,← hb_eq,show w₁ - 2+2=w₁ by clear * - hw1_3;omega,
     show w₂ - 2+2=w₂ by clear * - hw2_3;omega]
   simp only [← singleton_add];abel
 · rw [hfz,← hc_eq];simp only [← singleton_add];abel

private lemma _a4 (m : Multiset ℕ) :
   (m.map (fun x => ({x} : Multiset ℕ))).join=m:=by
 induction m using Multiset.induction_on with
 | empty => simp
 | cons a t ih => simp [ih]

private lemma _Y (m : Multiset ℕ) (M : ℕ) (hm3 : ∀ x ∈ m,3≤ x) :
   ∃ C : Multiset (Multiset ℕ),C.join≤ m ∧
     (m - C.join).card ≤
       1+(m.filter (fun x => ¬ ((x % 2=0∧x+2≤ M)∨(x % 2=1∧2 * x+4≤ M)))).card ∧
     (∀ t ∈ C,1≤ t.card∧t.card≤ 2∧2 ∣ t.sum∧t.sum+2 * t.card≤ M ∧ ∀ x ∈ t,3≤ x):=by
 let pKeep : ℕ → Prop:=fun x => (x % 2=0∧x+2≤ M)∨(x % 2=1∧2 * x+4≤ M);let : DecidablePred pKeep:=fun x => inferInstanceAs (Decidable ((x % 2=0∧x+2≤ M)∨(x % 2=1∧2 * x+4≤ M)));let mKeep:=m.filter pKeep;let mDrop:=m.filter (fun x => ¬ pKeep x);have hsplit : mKeep+mDrop=m:=filter_add_not pKeep m;have hkeep3 : ∀ x ∈ mKeep,3≤ x:=fun x hx => hm3 x (Multiset.mem_filter.mp hx).1;let mEv:=mKeep.filter (fun x => x % 2=0);let mOd:=mKeep.filter (fun x => ¬ x % 2=0);have hKeep_sp : mEv+mOd=mKeep:=filter_add_not (fun x => x % 2=0) mKeep;rcases _ba mOd with ⟨P,hP_le,hP_rem,hP_card⟩;let C : Multiset (Multiset ℕ):=mEv.map (fun x => ({x} : Multiset ℕ))+P
 have hC_join : C.join=mEv+P.join:=by
   dsimp only [C];rw [join_add,_a4]
 have hC_le_keep : C.join≤ mKeep:=by
   rw [hC_join,← hKeep_sp];exact add_le_add le_rfl hP_le
 have hC_rem : (mKeep - C.join).card≤ 1:=by
   have hsub : mKeep - C.join=mOd - P.join:=by
     have h1 : (mOd - P.join)+C.join=mKeep:=by
       rw [hC_join,← add_assoc,add_comm (mOd - P.join) mEv,add_assoc,tsub_add_cancel_of_le hP_le,hKeep_sp]
     have h2 : (mKeep - C.join)+C.join=mKeep:=tsub_add_cancel_of_le hC_le_keep;exact add_right_cancel (h2.trans h1.symm)
   rw [hsub];exact hP_rem
 refine ⟨C,le_trans hC_le_keep (filter_le _ m),?_,?_⟩
 · have hsub : m - C.join=(mKeep - C.join)+mDrop:=by
     have h1 : (mKeep - C.join)+mDrop+C.join=m:=by
       rw [add_right_comm,tsub_add_cancel_of_le hC_le_keep,hsplit]
     have h2 : (m - C.join)+C.join=m:=tsub_add_cancel_of_le (le_trans hC_le_keep (filter_le _ m));exact add_right_cancel (h2.trans h1.symm)
   rw [hsub,card_add];dsimp only [mDrop,pKeep];clear * - hC_rem;omega
 · intro t ht;rcases mem_add.mp ht with hEv | hP
   · rcases mem_map.mp hEv with ⟨x,hxm,rfl⟩;rcases Multiset.mem_filter.mp hxm with ⟨hxk,hxev⟩;have hxp : pKeep x:=(Multiset.mem_filter.mp hxk).2;have hx3 : 3≤ x:=hkeep3 x hxk
     refine ⟨by simp,by simp,by simp;omega,?_,fun y hy => by simp at hy;omega⟩
     rcases hxp with ⟨_,hle⟩ | ⟨hodd,_⟩
     · simp;omega
     · omega
   · have h2 : t.card=2:=hP_card t hP
     have ht_le : t≤ mOd:=le_trans (by
       have h:=cons_erase hP
       rw [← h,join_cons];exact le_add_right _ _) hP_le
     rcases card_eq_two.mp h2 with ⟨x₁,x₂,rfl⟩
     have h1od:=Multiset.mem_filter.mp (mem_of_le ht_le (show x₁ ∈ ({x₁,x₂} : Multiset ℕ) by simp))
     have h2od:=Multiset.mem_filter.mp (mem_of_le ht_le (show x₂ ∈ ({x₁,x₂} : Multiset ℕ) by simp))
     have h1p : pKeep x₁ := (Multiset.mem_filter.mp h1od.1).2;have h2p : pKeep x₂ := (Multiset.mem_filter.mp h2od.1).2;have h13 : 3≤ x₁ := hkeep3 x₁ h1od.1;have h23 : 3≤ x₂ := hkeep3 x₂ h2od.1;have h1ne : x₁ % 2≠ 0:=h1od.2;have h2ne : x₂ % 2≠ 0:=h2od.2
     refine ⟨by simp,by simp,?_,?_,fun y hy => by simp at hy;rcases hy with rfl | rfl <;> omega⟩
     · simp only [insert_eq_cons,sum_cons,sum_singleton];omega
     · simp only [insert_eq_cons,sum_cons,sum_singleton,card_cons,Multiset.card_singleton];rcases h1p with ⟨he1,_⟩ | ⟨_,hle1⟩ <;> rcases h2p with ⟨he2,_⟩ | ⟨_,hle2⟩ <;> omega

private lemma _ab {m : Multiset ℕ} (hne : m≠ 0) :
   ∃ u ∈ m,∀ x ∈ m,u≤ x:=by
 induction m using Multiset.induction_on with
 | empty => exact absurd rfl hne
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun x hx => by simp at hx;omega⟩
   · rcases ih ht with ⟨u,hut,hmin⟩
     by_cases hau : a≤ u
     · refine ⟨a,by simp,fun x hx => ?_⟩
       rcases mem_cons.mp hx with rfl | hxt
       · exact le_rfl
       · exact le_trans hau (hmin x hxt)
     · refine ⟨u,mem_cons_of_mem hut,fun x hx => ?_⟩;rcases mem_cons.mp hx with rfl | hxt
       · omega
       · exact hmin x hxt

private lemma _al {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) (hgcd : m.gcd=1) :
   ∃ u : ℕ,¬ 2 ∣ u∧3≤ u∧u ∈ m ∧ ∀ x ∈ m,x % 2=1→ u≤ x:=by
 let od:=m.filter (fun n => n % 2=1)
 have hne : od≠ 0:=by
   rcases _ay hgcd with ⟨w,hwm,hwo⟩
   exact _d (Multiset.mem_filter.mpr ⟨hwm,by omega⟩)
 rcases _ab hne with ⟨u,huo,hmin⟩;rcases Multiset.mem_filter.mp huo with ⟨hum,hu1⟩
 exact ⟨u,by omega,by have:=hm2 u hum;omega,hum,
   fun x hxm hx1 => hmin x (Multiset.mem_filter.mpr ⟨hxm,hx1⟩)⟩

private lemma _X {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x)
   (h2 : 2≤ (m.filter (fun n => n % 2=1)).card) :
   ∃ u₁ u₂ : ℕ,¬ 2 ∣ u₁ ∧ 3≤ u₁ ∧ ¬ 2 ∣ u₂ ∧ 3≤ u₂ ∧ u₁ ≤ u₂ ∧
     u₁ ::ₘ u₂ ::ₘ 0≤ m ∧
     (∀ x ∈ m,x % 2=1→ u₁ ≤ x) ∧
     (2≤ m.count 3→ u₂ = 3):=by
 let od:=m.filter (fun n => n % 2=1);have hod : 2≤ od.card:=h2
 have hne1 : od≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _ab hne1 with ⟨u₁,hu1,hmin1⟩
 have hne2 : od.erase u₁ ≠ 0:=by
   have h1 : (od.erase u₁).card=od.card - 1:=Multiset.card_erase_of_mem hu1;apply Multiset.card_pos.mp;omega
 rcases _ab hne2 with ⟨u₂,hu2,hmin2⟩;have hu2_od : u₂ ∈ od:=mem_of_mem_erase hu2
 have hle : u₁ ::ₘ u₂ ::ₘ 0≤ od:=by
   have h1 : ({u₂} : Multiset ℕ)≤ od.erase u₁ := singleton_le.mpr hu2;have h2':=cons_le_cons u₁ h1;rw [cons_erase hu1] at h2';exact h2'
 rcases Multiset.mem_filter.mp hu1 with ⟨hu1m,hu1o⟩;rcases Multiset.mem_filter.mp hu2_od with ⟨hu2m,hu2o⟩
 refine ⟨u₁,u₂,by omega,by have:=hm2 u₁ hu1m;omega,by omega,by have:=hm2 u₂ hu2m;omega,
   hmin1 u₂ hu2_od,le_trans hle (filter_le _ m),
   fun x hxm hx1 => hmin1 x (Multiset.mem_filter.mpr ⟨hxm,hx1⟩),?_⟩
 intro h3
 have h3od : 2≤ od.count 3:=by
   dsimp only [od];rw [count_filter_of_pos (by decide)];exact h3
 have h3er : 3 ∈ od.erase u₁ := by
   rw [← count_pos]
   by_cases h13 : u₁ = 3
   · subst h13;rw [Multiset.count_erase_self];omega
   · rw [Multiset.count_erase_of_ne (Ne.symm h13)];omega
 have:=hmin2 3 h3er;have:=hm2 u₂ hu2m;omega

private lemma _at {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x)
   (h3 : 3≤ (m.filter (fun n => n % 2=1)).card) :
   ∃ u₁ u₂ u₃ : ℕ,¬ 2 ∣ u₁ ∧ 3≤ u₁ ∧ ¬ 2 ∣ u₂ ∧ 3≤ u₂ ∧ ¬ 2 ∣ u₃ ∧ 3≤ u₃ ∧
     u₁ ≤ u₂ ∧ u₂ ≤ u₃ ∧ u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ m ∧
     (∀ x ∈ m,x % 2=1→ u₁ ≤ x) ∧
     (2≤ m.count 3→ u₂ = 3):=by
 let od:=m.filter (fun n => n % 2=1);have hod : 3≤ od.card:=h3
 have hne1 : od≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _ab hne1 with ⟨u₁,hu1,hmin1⟩;let od1:=od.erase u₁;have hod1_c : od1.card=od.card - 1:=Multiset.card_erase_of_mem hu1
 have hne2 : od1≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _ab hne2 with ⟨u₂,hu2,hmin2⟩;let od2:=od1.erase u₂;have hod2_c : od2.card=od1.card - 1:=Multiset.card_erase_of_mem hu2
 have hne3 : od2≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _ab hne3 with ⟨u₃,hu3,_⟩;have hu2_od : u₂ ∈ od:=mem_of_mem_erase hu2;have hu3_od1 : u₃ ∈ od1:=mem_of_mem_erase hu3;have hu3_od : u₃ ∈ od:=mem_of_mem_erase hu3_od1
 have hle : u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ od:=by
   have h1 : ({u₃} : Multiset ℕ)≤ od2:=singleton_le.mpr hu3;have h2':=cons_le_cons u₂ h1;rw [cons_erase hu2] at h2';have h3':=cons_le_cons u₁ h2';rw [cons_erase hu1] at h3';exact h3'
 rcases Multiset.mem_filter.mp hu1 with ⟨hu1m,hu1o⟩;rcases Multiset.mem_filter.mp hu2_od with ⟨hu2m,hu2o⟩;rcases Multiset.mem_filter.mp hu3_od with ⟨hu3m,hu3o⟩
 refine ⟨u₁,u₂,u₃,by omega,by have:=hm2 u₁ hu1m;omega,
   by omega,by have:=hm2 u₂ hu2m;omega,by omega,by have:=hm2 u₃ hu3m;omega,
   hmin1 u₂ hu2_od,hmin2 u₃ hu3_od1,le_trans hle (filter_le _ m),
   fun x hxm hx1 => hmin1 x (Multiset.mem_filter.mpr ⟨hxm,hx1⟩),?_⟩
 intro h3c
 have h3od : 2≤ od.count 3:=by
   dsimp only [od];rw [count_filter_of_pos (by decide)];exact h3c
 have h3er : 3 ∈ od1:=by
   dsimp only [od1];rw [← count_pos]
   by_cases h13 : u₁ = 3
   · subst h13;rw [Multiset.count_erase_self];omega
   · rw [Multiset.count_erase_of_ne (Ne.symm h13)];omega
 have:=hmin2 3 h3er;have:=hm2 u₂ hu2m;omega

private lemma _R {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) :
   m.count 2+m.count 3+m.count 4+(m.filter (5≤ ·)).card=m.card ∧
   2 * m.count 2+3 * m.count 3+4 * m.count 4+5 * (m.filter (5≤ ·)).card +
     ((m.filter (5≤ ·)).map (· - 5)).sum=m.sum:=by
 let m5:=m.filter (5≤ ·);let E5:=(m5.map (· - 5)).sum;have hsp2 : m.filter (· ≠ 2)+Multiset.replicate (m.count 2) 2=m:=_b 2;let m3:=m.filter (· ≠ 2);have hsp3 : m3.filter (· ≠ 3)+Multiset.replicate (m3.count 3) 3=m3:=_b 3;let m4:=m3.filter (· ≠ 3);have hsp4 : m4.filter (· ≠ 4)+Multiset.replicate (m4.count 4) 4=m4:=_b 4
 have hc3 : m3.count 3=m.count 3:=count_filter_of_pos (p:=(· ≠ 2)) (by decide)
 have hc4 : m4.count 4=m.count 4:=by
   rw [count_filter_of_pos (p:=(· ≠ 3)) (by decide),
     count_filter_of_pos (p:=(· ≠ 2)) (by decide)]
 have hm5_eq : m4.filter (· ≠ 4)=m5:=by
   ext x;simp only [m5,m4,m3,count_filter]
   split_ifs with h1 h2 h3 h4
   · rfl
   · by_cases hxm : x ∈ m
     · have:=hm2 x hxm;omega
     · rw [count_eq_zero.mpr hxm]
   · omega
   · rfl
   · omega
   · rfl
   · omega
   · rfl
 have hc_2 : m3.card+m.count 2=m.card:=by
   have:=congrArg Multiset.card hsp2;simp only [card_add,card_replicate] at this;exact this
 have hc_3 : m4.card+m.count 3=m3.card:=by
   have:=congrArg Multiset.card hsp3;simp only [card_add,card_replicate,hc3] at this;exact this
 have hc_4 : m5.card+m.count 4=m4.card:=by
   have:=congrArg Multiset.card hsp4;simp only [card_add,card_replicate,hc4,hm5_eq] at this;exact this
 have hs_2 : m3.sum+2 * m.count 2=m.sum:=by
   have:=congrArg Multiset.sum hsp2;simp only [sum_add,sum_replicate,smul_eq_mul] at this;dsimp only [m3];omega
 have hs_3 : m4.sum+3 * m.count 3=m3.sum:=by
   have:=congrArg Multiset.sum hsp3;simp only [sum_add,sum_replicate,smul_eq_mul,hc3] at this;dsimp only [m4];omega
 have hs_4 : m5.sum+4 * m.count 4=m4.sum:=by
   have:=congrArg Multiset.sum hsp4;simp only [sum_add,sum_replicate,smul_eq_mul,hc4,hm5_eq] at this;omega
 have hs_5 : E5+5 * m5.card=m5.sum :=
   _b4 (fun x hx => (Multiset.mem_filter.mp hx).2)
 exact ⟨by dsimp only [m5] at hc_4;clear * - hc_2 hc_3 hc_4;omega,
   by dsimp only [E5,m5] at hs_4 hs_5;clear * - hs_2 hs_3 hs_4 hs_5;omega⟩

private lemma _D {m : Multiset ℕ} {x : ℕ} (hx : x ∈ m) (hx5 : 5≤ x) :
   x≤ 5+((m.filter (5≤ ·)).map (· - 5)).sum:=by
 let m5:=m.filter (5≤ ·);have hxm5 : x ∈ m5:=Multiset.mem_filter.mpr ⟨hx,hx5⟩;have hle : ({x} : Multiset ℕ)≤ m5:=singleton_le.mpr hxm5;have hmap:=_U (map_le_map (f:=(· - 5)) hle);dsimp only [m5] at hmap;simp at hmap;omega

private lemma _L {m : Multiset ℕ} {u₁ u₂ : ℕ}
   (h12 : u₁ ::ₘ u₂ ::ₘ 0≤ m) (h1 : 5≤ u₁) (h2 : 5≤ u₂) :
   u₁ + u₂ ≤ 10+((m.filter (5≤ ·)).map (· - 5)).sum:=by
 let m5:=m.filter (5≤ ·)
 have hle : u₁ ::ₘ u₂ ::ₘ 0≤ m5:=by
   have hf:=filter_le_filter (5≤ ·) h12;rw [filter_cons_of_pos _ h1,filter_cons_of_pos _ h2,filter_zero] at hf;exact hf
 have hmap:=_U (map_le_map (f:=(· - 5)) hle);dsimp only [m5] at hmap;simp at hmap;omega

private lemma _aK {m : Multiset ℕ} {u₁ u₂ u₃ : ℕ}
   (h123 : u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ m) (h1 : 5≤ u₁) (h2 : 5≤ u₂) (h3 : 5≤ u₃) :
   u₁ + u₂ + u₃ ≤ 15+((m.filter (5≤ ·)).map (· - 5)).sum:=by
 let m5:=m.filter (5≤ ·)
 have hle : u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ m5:=by
   have hf:=filter_le_filter (5≤ ·) h123
   rw [filter_cons_of_pos _ h1,filter_cons_of_pos _ h2,
     filter_cons_of_pos _ h3,filter_zero] at hf
   exact hf
 have hmap:=_U (map_le_map (f:=(· - 5)) hle);dsimp only [m5] at hmap;simp at hmap;omega

private lemma _x {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) (T : ℕ) (hT : 2≤ T) :
   (T - 2) * (m.filter (T≤ ·)).card≤ m.sum - 2 * m.card:=by
 have hsplit : m.filter (T≤ ·)+m.filter (fun x => ¬ T≤ x)=m:=filter_add_not (T≤ ·) m
 have hc : (m.filter (T≤ ·)).card+(m.filter (fun x => ¬ T≤ x)).card=m.card:=by
   have:=congrArg Multiset.card hsplit;simp only [card_add] at this;exact this
 have hs : (m.filter (T≤ ·)).sum+(m.filter (fun x => ¬ T≤ x)).sum=m.sum:=by
   have:=congrArg Multiset.sum hsplit;simp only [sum_add] at this;exact this
 have hgeT : T * (m.filter (T≤ ·)).card≤ (m.filter (T≤ ·)).sum :=
   _a (fun x hx => (Multiset.mem_filter.mp hx).2)
 have hge2 : 2 * (m.filter (fun x => ¬ T≤ x)).card≤ (m.filter (fun x => ¬ T≤ x)).sum :=
   _a (fun x hx => hm2 x (Multiset.mem_filter.mp hx).1)
 have h2m : 2 * m.card≤ m.sum:=_a hm2
 have hmul : (T - 2) * (m.filter (T≤ ·)).card+2 * (m.filter (T≤ ·)).card=T * (m.filter (T≤ ·)).card:=by
   rw [← Nat.add_mul,Nat.sub_add_cancel hT]
 clear * - hc hs hgeT hge2 h2m hmul;omega

private lemma _aC {m : Multiset ℕ} (T : ℕ) (hT : 5≤ T) :
   (T - 5) * (m.filter (T≤ ·)).card≤ ((m.filter (5≤ ·)).map (· - 5)).sum:=by
 have hsub : m.filter (T≤ ·)≤ m.filter (5≤ ·):=by
   rw [le_iff_count];intro x;simp only [count_filter]
   split_ifs <;> omega
 have hle:=_U (map_le_map (f:=(· - 5)) hsub)
 have hge : (T - 5) * (m.filter (T≤ ·)).card≤ ((m.filter (T≤ ·)).map (· - 5)).sum:=by
   have h:=_a (m:=(m.filter (T≤ ·)).map (· - 5)) (k:=T - 5) (fun y hy => by
     rcases mem_map.mp hy with ⟨x,hx,rfl⟩
     have:=(Multiset.mem_filter.mp hx).2;omega)
   simpa [Multiset.card_map] using h
 exact le_trans hge hle

private lemma _au {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c)
   (hb2_ge4 : 4≤ b.count 2) (hc2_ge5 : 5≤ c.count 2)
   (hX₀ : 6+u₁ ≤ 2 * p - 4+v)
   (hY₀ : 4+v≤ 2 * p - 8+u₁)
   (hsupB : 2 * p+(d - 2 * c.card)+11 +
     4 * (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+8 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsplit_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsplit_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0≤ b_n2:=by
   have h1:=filter_le_filter (· ≠ 2) hu12_sub
   rw [filter_cons_of_pos _ (by clear * - hu1_3;omega),
     filter_cons_of_pos _ (by clear * - hu2_3;omega),filter_zero] at h1
   exact h1
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by clear * - hv3;omega⟩
 let b_rem:=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=c_n2.erase v;have hbrem_eq : b_rem+(u₁ ::ₘ u₂ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu12_bn2;have hcrem_eq : v::ₘc_rem=c_n2:=cons_erase hv_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self b_n2 _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 let MB:=4 * b.count 2 - 9;let MC:=4 * c.count 2 - 13;rcases _Y b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hmB_rem,hmB_prop⟩;rcases _Y c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hmC_rem,hmC_prop⟩
 have hkB_le : (b_rem.filter (fun x => ¬ ((x % 2=0∧x+2≤ MB)∨(x % 2=1∧2 * x+4≤ MB)))).card ≤
     (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card:=by
   apply card_le_card;have hsub : b_rem≤ b:=le_trans (sub_le_self _ _) (filter_le _ _);rw [le_iff_count];intro x;simp only [count_filter]
   by_cases h2 : 2 * b.count 2 - 5≤ x
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub x
   · have h1 : (x % 2=0∧x+2≤ MB)∨(x % 2=1∧2 * x+4≤ MB):=by
       dsimp only [MB];clear * - h2 hb2_ge4;omega
     simp [h1,h2]
 have hkC_le : (c_rem.filter (fun y => ¬ ((y % 2=0∧y+2≤ MC)∨(y % 2=1∧2 * y+4≤ MC)))).card ≤
     (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
   apply card_le_card;have hsub : c_rem≤ c:=le_trans (erase_le _ _) (filter_le _ _);rw [le_iff_count];intro y;simp only [count_filter]
   by_cases h2 : 2 * c.count 2 - 7≤ y
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub y
   · have h1 : (y % 2=0∧y+2≤ MC)∨(y % 2=1∧2 * y+4≤ MC):=by
       dsimp only [MC];clear * - h2 hc2_ge5;omega
     simp [h1,h2]
 let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 4+v - u₁;let Y₀ := 2 * p - 8+u₁ - v
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hbn2_card : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsplit_b;simp only [card_add,card_replicate] at this;exact this
 have hbn2_sum : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_b;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hcn2_card : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsplit_c;simp only [card_add,card_replicate] at this;exact this
 have hcn2_sum : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hmB_w_lb : 4 * b.card≤ 4 * b.count 2+(mB.map wF).sum+12 +
     4 * (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card:=by
   rw [_g];have hrem_eq : (b_rem - mB.join)+mB.join=b_rem:=tsub_add_cancel_of_le hmB_le
   have hrem_c : (b_rem - mB.join).card+mB.join.card+2=b_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (b_rem - mB.join).sum+mB.join.sum+u₁ + u₂ = b_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2_join : 2 * mB.join.card≤ mB.join.sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le hmB_le hx);omega)
   clear * - hrem_c hrem_s h2_join hmB_rem hkB_le hbn2_card hbn2_sum;omega
 have hmC_w_lb : 4 * c.card≤ 4 * c.count 2+(mC.map wF).sum+8 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
   rw [_g];have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrem_c : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2_join : 2 * mC.join.card≤ mC.join.sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le hmC_le hy);omega)
   clear * - hrem_c hrem_s h2_join hmC_rem hkC_le hcn2_card hcn2_sum;omega
 have hmB_d_ub : (mB.map dF).sum+u₁ + u₂ ≤ (d - 2 * b.card)+4:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hrem_eq : (b_rem - mB.join)+mB.join=b_rem:=tsub_add_cancel_of_le hmB_le
   have hrem_c : (b_rem - mB.join).card+mB.join.card+2=b_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (b_rem - mB.join).sum+mB.join.sum+u₁ + u₂ = b_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2_rem : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;clear * - hdB hrem_c hrem_s h2_rem hbn2_card hbn2_sum h2b_le;omega
 have hmC_d_ub : (mC.map dF).sum+v≤ (d - 2 * c.card)+2:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrem_c : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2_rem : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;clear * - hdC hrem_c hrem_s h2_rem hcn2_card hcn2_sum h2c_le;omega
 rcases _ag mB mC wF dF wF dF X₀ Y₀ 6 (4 * b.count 2 - 4) 4 (4 * c.count 2 - 10)
     (by clear * - hb2_ge4;omega) (by clear * - hc2_ge5;omega)
     (by dsimp only [X₀];clear * - hX₀ hp5;omega) (by dsimp only [Y₀];clear * - hY₀ hp5;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this hb2_ge4;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge5;omega)
     (by dsimp only [X₀];clear * - hmB_w_lb hmC_d_ub hsupB hu1_3 hv3 hp5 hb2_ge4;omega)
     (by dsimp only [Y₀];clear * - hmC_w_lb hmB_d_ub hsupC hu1_3 hu2_3 hv3 hp5 hc2_ge5;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_p S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_p Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 3):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hp5 hu1_3 hv3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hv_odd hu1_3 hv3 hp5;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_k hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_k hSc_le) hmC_le
 have hS_no2 : S.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hbrem_ge3 2 (mem_of_le hS_join_le h);omega)
 by_cases hX4 : X % 4=0
 · let kb:=X / 4;let kc:=Y / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2 - 1:=by dsimp only [kb,X];clear * - hLX hUX hX4 hb2_ge4;omega
   have hkc_b : 1≤ kc∧kc≤ c.count 2 - 2:=by dsimp only [kc,Y];clear * - hLY hUY hX4 hXY_eq hc2_ge5 hp5;omega
   have hb_sub : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate kb 2)≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₂ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kb≤ b.count 2 by clear * - hkb_b hb2_ge4;omega))
     rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : 2::ₘ2::ₘ(v::ₘ(Sc.join+Multiset.replicate kc 2))≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc+2≤ c.count 2 by clear * - hkc_b hc2_ge5;omega))
     rw [hsplit_c] at h3
     have heq : 2::ₘ2::ₘ(v::ₘ(Sc.join+Multiset.replicate kc 2))=(v::ₘSc.join)+Multiset.replicate (kc+2) 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have h2_b1 : 2 ∈ S.join+Multiset.replicate kb 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkb_b;omega,rfl⟩))
   have h2_b2 : 2 ∈ b - (u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate kb 2)):=by
     rw [← count_pos,count_sub,
       count_cons_of_ne (by clear * - hu1_3;omega),count_cons_of_ne (by clear * - hu2_3;omega),
       count_add,hS_no2,count_replicate_self];clear * - hkb_b hb2_ge4;omega
   exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hu2_odd hu2_3 hb_sub hc_sub (by simp)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX4 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX4 ⊢
         clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hv3 hp5;omega)
     (Or.inr (Or.inl h2_b1)) (Or.inr (Or.inl h2_b2))
 · have hX2 : X % 4=2:=by rcases hX_even with ⟨k,hk⟩;clear * - hk hX4;omega
   let kb:=(X - 2) / 4;let kc:=(Y+6) / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2 - 1:=by dsimp only [kb,X];clear * - hLX hUX hX2 hb2_ge4;omega
   have hkc_b : 2≤ kc∧kc≤ c.count 2 - 1:=by dsimp only [kc,Y];clear * - hLY hUY hX2 hXY_eq hc2_ge5 hp5;omega
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge5;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have hb_sub : u₂ ::ₘ (u₁ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₂ ::ₘ u₁ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₂ ::ₘ u₁ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kb≤ b.count 2 by clear * - hkb_b hb2_ge4;omega))
     rw [hsplit_b] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_b2 : 2 ∈ b - (u₂ ::ₘ (u₁ ::ₘ (S.join+Multiset.replicate kb 2))):=by
     rw [← count_pos,count_sub,
       count_cons_of_ne (by clear * - hu2_3;omega),count_cons_of_ne (by clear * - hu1_3;omega),
       count_add,hS_no2,count_replicate_self];clear * - hkb_b hb2_ge4;omega
   exact _b0 (_m (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
     hv_odd hv3 hu2_odd hu2_3 hc_sub hb_sub (by simp)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX2 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX2 ⊢
         clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hv3 hp5;omega)
     (Or.inr (Or.inl h2_c1)) (Or.inr (Or.inr h2_b2)))

private lemma _aw {d p q s u₁ u₂ u₃ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hu3_odd : ¬ 2 ∣ u₃) (hu3_3 : 3≤ u₃)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu123_sub : u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ b) (hv_mem : v ∈ c)
   (hb2_ge4 : 4≤ b.count 2) (hc2_ge4 : 4≤ c.count 2)
   (hX₀ : 4+u₁ + u₂ ≤ 2 * p - 4)
   (hsupB : 2 * p+(d - 2 * c.card)+18 +
     4 * (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+12 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsplit_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsplit_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hu123_bn2 : u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ b_n2:=by
   have h1:=filter_le_filter (· ≠ 2) hu123_sub
   rw [filter_cons_of_pos _ (by clear * - hu1_3;omega),
     filter_cons_of_pos _ (by clear * - hu2_3;omega),
     filter_cons_of_pos _ (by clear * - hu3_3;omega),filter_zero] at h1
   exact h1
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by clear * - hv3;omega⟩
 let b_rem:=b_n2 - (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0);let c_rem:=c_n2.erase v;have hbrem_eq : b_rem+(u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu123_bn2;have hcrem_eq : v::ₘc_rem=c_n2:=cons_erase hv_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self b_n2 _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 let MB:=4 * b.count 2 - 9;let MC:=4 * c.count 2 - 11;rcases _Y b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hmB_rem,hmB_prop⟩;rcases _Y c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hmC_rem,hmC_prop⟩
 have hkB_le : (b_rem.filter (fun x => ¬ ((x % 2=0∧x+2≤ MB)∨(x % 2=1∧2 * x+4≤ MB)))).card ≤
     (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card:=by
   apply card_le_card;have hsub : b_rem≤ b:=le_trans (sub_le_self _ _) (filter_le _ _);rw [le_iff_count];intro x;simp only [count_filter]
   by_cases h2 : 2 * b.count 2 - 5≤ x
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub x
   · have h1 : (x % 2=0∧x+2≤ MB)∨(x % 2=1∧2 * x+4≤ MB):=by
       dsimp only [MB];clear * - h2 hb2_ge4;omega
     simp [h1,h2]
 have hkC_le : (c_rem.filter (fun y => ¬ ((y % 2=0∧y+2≤ MC)∨(y % 2=1∧2 * y+4≤ MC)))).card ≤
     (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
   apply card_le_card;have hsub : c_rem≤ c:=le_trans (erase_le _ _) (filter_le _ _);rw [le_iff_count];intro y;simp only [count_filter]
   by_cases h2 : 2 * c.count 2 - 7≤ y
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub y
   · have h1 : (y % 2=0∧y+2≤ MC)∨(y % 2=1∧2 * y+4≤ MC):=by
       dsimp only [MC];clear * - h2 hc2_ge4;omega
     simp [h1,h2]
 let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 4 - u₁ - u₂;let Y₀ := 2 * p - 8+u₁ + u₂
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hbn2_card : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsplit_b;simp only [card_add,card_replicate] at this;exact this
 have hbn2_sum : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_b;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hcn2_card : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsplit_c;simp only [card_add,card_replicate] at this;exact this
 have hcn2_sum : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hmB_w_lb : 4 * b.card≤ 4 * b.count 2+(mB.map wF).sum+16 +
     4 * (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card:=by
   rw [_g];have hrem_eq : (b_rem - mB.join)+mB.join=b_rem:=tsub_add_cancel_of_le hmB_le
   have hrem_c : (b_rem - mB.join).card+mB.join.card+3=b_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (b_rem - mB.join).sum+mB.join.sum+u₁ + u₂ + u₃ = b_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2_join : 2 * mB.join.card≤ mB.join.sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le hmB_le hx);omega)
   clear * - hrem_c hrem_s h2_join hmB_rem hkB_le hbn2_card hbn2_sum;omega
 have hmC_w_lb : 4 * c.card≤ 4 * c.count 2+(mC.map wF).sum+8 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
   rw [_g];have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrem_c : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2_join : 2 * mC.join.card≤ mC.join.sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le hmC_le hy);omega)
   clear * - hrem_c hrem_s h2_join hmC_rem hkC_le hcn2_card hcn2_sum;omega
 have hmB_d_ub : (mB.map dF).sum+u₁ + u₂ + u₃ ≤ (d - 2 * b.card)+6:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hrem_eq : (b_rem - mB.join)+mB.join=b_rem:=tsub_add_cancel_of_le hmB_le
   have hrem_c : (b_rem - mB.join).card+mB.join.card+3=b_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (b_rem - mB.join).sum+mB.join.sum+u₁ + u₂ + u₃ = b_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2_rem : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;clear * - hdB hrem_c hrem_s h2_rem hbn2_card hbn2_sum h2b_le;omega
 have hmC_d_ub : (mC.map dF).sum≤ d - 2 * c.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrem_c : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2_rem : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;clear * - hdC hrem_c hrem_s h2_rem hcn2_card hcn2_sum h2c_le hv3;omega
 rcases _ag mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2 - 6) 4 (4 * c.count 2 - 8)
     (by clear * - hb2_ge4;omega) (by clear * - hc2_ge4;omega)
     (by dsimp only [X₀];clear * - hX₀ hp5;omega)
     (by dsimp only [Y₀];clear * - hp5 hu1_3 hu2_3;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this hb2_ge4;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge4;omega)
     (by dsimp only [X₀];clear * - hmB_w_lb hmC_d_ub hsupB hu1_3 hu2_3 hp5 hb2_ge4;omega)
     (by dsimp only [Y₀];clear * - hmC_w_lb hmB_d_ub hsupC hu1_3 hu2_3 hu3_3 hp5 hc2_ge4;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_p S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_p Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 3):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu1_3 hu2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp5;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_k hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_k hSc_le) hmC_le
 have hS_no2 : S.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hbrem_ge3 2 (mem_of_le hS_join_le h);omega)
 by_cases hX4 : X % 4=0
 · let kb:=X / 4;let kc:=Y / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2 - 1:=by dsimp only [kb,X];clear * - hLX hUX hX4 hb2_ge4;omega
   have hkc_b : 1≤ kc∧kc≤ c.count 2 - 2:=by dsimp only [kc,Y];clear * - hLY hUY hX4 hXY_eq hc2_ge4 hp5;omega
   have hb_sub : u₁ ::ₘ u₃ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₃ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₃ ::ₘ u₂ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0):=by
         simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kb≤ b.count 2 by clear * - hkb_b hb2_ge4;omega))
     rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : 2::ₘ2::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : Sc.join≤ c_n2:=le_trans hSc_join_le (erase_le v c_n2)
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc+2≤ c.count 2 by clear * - hkc_b hc2_ge4;omega))
     rw [hsplit_c] at h3
     have heq : 2::ₘ2::ₘ(Sc.join+Multiset.replicate kc 2)=Sc.join+Multiset.replicate (kc+2) 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_b2 : 2 ∈ b - (u₁ ::ₘ u₃ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))):=by
     rw [← count_pos,count_sub,
       count_cons_of_ne (by clear * - hu1_3;omega),
       count_cons_of_ne (by clear * - hu3_3;omega),
       count_cons_of_ne (by clear * - hu2_3;omega),
       count_add,hS_no2,count_replicate_self];clear * - hkb_b hb2_ge4;omega
   exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hu3_odd hu3_3 hb_sub hc_sub
     (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX4 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX4 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inl h2_b2))
 · have hX2 : X % 4=2:=by rcases hX_even with ⟨k,hk⟩;clear * - hk hX4;omega
   let kb:=(X+2) / 4;let kc:=(Y+2) / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2 - 1:=by dsimp only [kb,X];clear * - hLX hUX hX2 hb2_ge4;omega
   have hkc_b : 1≤ kc∧kc≤ c.count 2 - 1:=by dsimp only [kc,Y];clear * - hLY hUY hX2 hXY_eq hc2_ge4 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0));rw [hbrem_eq] at h
       have hle0 : u₁ ::ₘ u₂ ::ₘ S.join≤ S.join+(u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0):=by
         have heq : S.join+(u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0)=u₃ ::ₘ (u₁ ::ₘ u₂ ::ₘ S.join):=by
           simp only [← singleton_add];abel
         rw [heq];exact le_cons_self _ _
       exact le_trans hle0 h
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kb≤ b.count 2 by clear * - hkb_b hb2_ge4;omega))
     rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge4;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_b2 : 2 ∈ b - (u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))):=by
     rw [← count_pos,count_sub,
       count_cons_of_ne (by clear * - hu1_3;omega),
       count_cons_of_ne (by clear * - hu2_3;omega),
       count_add,hS_no2,count_replicate_self];clear * - hkb_b hb2_ge4;omega
   exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub
     (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX2 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX2 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inl h2_b2))

private lemma _aP {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c) (h4b : 4 ∈ b)
   (hb2_ge5 : 5≤ b.count 2) (hc2_ge5 : 5≤ c.count 2)
   (hX₀ : 10+u₁ + u₂ ≤ 2 * p - 2)
   (hsupB : 2 * p+(d - 2 * c.card)+18 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+14 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsplit_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsplit_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0≤ b_n2:=by
   have h1:=filter_le_filter (· ≠ 2) hu12_sub
   rw [filter_cons_of_pos _ (by clear * - hu1_3;omega),
     filter_cons_of_pos _ (by clear * - hu2_3;omega),filter_zero] at h1
   exact h1
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by clear * - hv3;omega⟩
 have hbn2_card : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsplit_b;simp only [card_add,card_replicate] at this;exact this
 have hbn2_sum : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_b;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hcn2_card : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsplit_c;simp only [card_add,card_replicate] at this;exact this
 have hcn2_sum : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 2 - u₁ - u₂;let Y₀ := 2 * p - 6+u₁ + u₂
 have h4_bn2 : 4 ∈ b_n2 - (u₁ ::ₘ u₂ ::ₘ 0):=by
   rw [← count_pos,count_sub,
     count_cons_of_ne (by clear * - hu1_odd;omega),
     count_cons_of_ne (by clear * - hu2_odd;omega),Multiset.count_zero,
     count_filter_of_pos (p:=(· ≠ 2)) (by decide)]
   exact count_pos.mpr h4b
 let b_rem:=(b_n2 - (u₁ ::ₘ u₂ ::ₘ 0)).erase 4;let c_rem:=c_n2.erase v
 have hbrem_eq : b_rem+(4::ₘu₁ ::ₘ u₂ ::ₘ 0)=b_n2:=by
   have h1 : 4::ₘb_rem=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0):=cons_erase h4_bn2;have h2:=tsub_add_cancel_of_le hu12_bn2;rw [← h1] at h2;rw [← h2];simp only [← singleton_add];abel
 have hcrem_eq : v::ₘc_rem=c_n2:=cons_erase hv_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   have h1 : x ∈ b_n2:=mem_of_le (le_trans (erase_le _ _) (sub_le_self _ _)) hx;rcases Multiset.mem_filter.mp h1 with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 let MB:=4 * b.count 2 - 13;let MC:=4 * c.count 2 - 9;rcases _Y b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hmB_rem,hmB_prop⟩;rcases _Y c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hmC_rem,hmC_prop⟩
 have hkB_le : (b_rem.filter (fun x => ¬ ((x % 2=0∧x+2≤ MB)∨(x % 2=1∧2 * x+4≤ MB)))).card ≤
     (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card:=by
   apply card_le_card;have hsub : b_rem≤ b:=le_trans (le_trans (erase_le _ _) (sub_le_self _ _)) (filter_le _ _);rw [le_iff_count];intro x;simp only [count_filter]
   by_cases h2 : 2 * b.count 2 - 7≤ x
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub x
   · have h1 : (x % 2=0∧x+2≤ MB)∨(x % 2=1∧2 * x+4≤ MB):=by
       dsimp only [MB];clear * - h2 hb2_ge5;omega
     simp [h1,h2]
 have hkC_le : (c_rem.filter (fun y => ¬ ((y % 2=0∧y+2≤ MC)∨(y % 2=1∧2 * y+4≤ MC)))).card ≤
     (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
   apply card_le_card;have hsub : c_rem≤ c:=le_trans (erase_le _ _) (filter_le _ _);rw [le_iff_count];intro y;simp only [count_filter]
   by_cases h2 : 2 * c.count 2 - 7≤ y
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub y
   · have h1 : (y % 2=0∧y+2≤ MC)∨(y % 2=1∧2 * y+4≤ MC):=by
       dsimp only [MC];clear * - h2 hc2_ge5;omega
     simp [h1,h2]
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hmB_w_lb : 4 * b.card≤ 4 * b.count 2+(mB.map wF).sum+16 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card:=by
   rw [_g];have hrem_eq : (b_rem - mB.join)+mB.join=b_rem:=tsub_add_cancel_of_le hmB_le
   have hrem_c : (b_rem - mB.join).card+mB.join.card+3=b_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (b_rem - mB.join).sum+mB.join.sum+4+u₁ + u₂ = b_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2_join : 2 * mB.join.card≤ mB.join.sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le hmB_le hx);omega)
   clear * - hrem_c hrem_s h2_join hmB_rem hkB_le hbn2_card hbn2_sum;omega
 have hmC_w_lb : 4 * c.card≤ 4 * c.count 2+(mC.map wF).sum+8 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
   rw [_g];have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrem_c : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2_join : 2 * mC.join.card≤ mC.join.sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le hmC_le hy);omega)
   clear * - hrem_c hrem_s h2_join hmC_rem hkC_le hcn2_card hcn2_sum;omega
 have hmB_d_ub : (mB.map dF).sum+4+u₁ + u₂ ≤ (d - 2 * b.card)+6:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hrem_eq : (b_rem - mB.join)+mB.join=b_rem:=tsub_add_cancel_of_le hmB_le
   have hrem_c : (b_rem - mB.join).card+mB.join.card+3=b_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (b_rem - mB.join).sum+mB.join.sum+4+u₁ + u₂ = b_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2_rem : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;clear * - hdB hrem_c hrem_s h2_rem hbn2_card hbn2_sum h2b_le;omega
 have hmC_d_ub : (mC.map dF).sum≤ d - 2 * c.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrem_c : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2_rem : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;clear * - hdC hrem_c hrem_s h2_rem hcn2_card hcn2_sum h2c_le hv3;omega
 rcases _ag mB mC wF dF wF dF X₀ Y₀ 10 (4 * b.count 2 - 4) 4 (4 * c.count 2 - 6)
     (by clear * - hb2_ge5;omega) (by clear * - hc2_ge5;omega)
     (by dsimp only [X₀];clear * - hX₀ hp5;omega) (by dsimp only [Y₀];clear * - hp5 hu1_3 hu2_3;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this hb2_ge5;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge5;omega)
     (by dsimp only [X₀];clear * - hmB_w_lb hmC_d_ub hsupB hu1_3 hu2_3 hp5 hb2_ge5;omega)
     (by dsimp only [Y₀];clear * - hmC_w_lb hmB_d_ub hsupC hu1_3 hu2_3 hp5 hc2_ge5;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_p S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_p Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu1_3 hu2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp5;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_k hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_k hSc_le) hmC_le
 have hS_no2 : S.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hbrem_ge3 2 (mem_of_le hS_join_le h);omega)
 by_cases hX4 : X % 4=0
 · let kb:=X / 4;let kc:=Y / 4
   have hkb_b : 2≤ kb∧kb≤ b.count 2 - 1:=by dsimp only [kb,X];clear * - hLX hUX hX4 hb2_ge5;omega
   have hkc_b : 1≤ kc∧kc≤ c.count 2 - 1:=by dsimp only [kc,Y];clear * - hLY hUY hX4 hXY_eq hc2_ge5 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (4::ₘu₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : S.join+(4::ₘu₁ ::ₘ u₂ ::ₘ 0)=4::ₘ(u₁ ::ₘ u₂ ::ₘ S.join):=by simp only [← singleton_add];abel
       rw [heq] at h;exact le_trans (le_cons_self _ _) h
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kb≤ b.count 2 by clear * - hkb_b hb2_ge5;omega))
     rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge5;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_b2 : 2 ∈ b - (u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))):=by
     rw [← count_pos,count_sub,
       count_cons_of_ne (by clear * - hu1_3;omega),count_cons_of_ne (by clear * - hu2_3;omega),
       count_add,hS_no2,count_replicate_self];clear * - hkb_b hb2_ge5;omega
   exact _m (by clear * - hp5;omega) (by clear * - hq5;omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX4 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX4 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inl h2_b2))
 · have hX2 : X % 4=2:=by rcases hX_even with ⟨k,hk⟩;clear * - hk hX4;omega
   let kb:=(X - 6) / 4;let kc:=(Y+2) / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2 - 1:=by dsimp only [kb,X];clear * - hLX hUX hX2 hb2_ge5;omega
   have hkc_b : 1≤ kc∧kc≤ c.count 2 - 1:=by dsimp only [kc,Y];clear * - hLY hUY hX2 hXY_eq hc2_ge5 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ 4::ₘ(S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ 4::ₘS.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (4::ₘu₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₂ ::ₘ 4::ₘS.join=S.join+(4::ₘu₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kb≤ b.count 2 by clear * - hkb_b hb2_ge5;omega))
     rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge5;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_b2 : 2 ∈ b - (u₁ ::ₘ (u₂ ::ₘ 4::ₘ(S.join+Multiset.replicate kb 2))):=by
     rw [← count_pos,count_sub,
       count_cons_of_ne (by clear * - hu1_3;omega),count_cons_of_ne (by clear * - hu2_3;omega),
       count_cons_of_ne (by decide),count_add,hS_no2,count_replicate_self]
     clear * - hkb_b hb2_ge5;omega
   have hX_lo : 10≤ X:=by dsimp only [X];clear * - hLX;omega
   exact _m (by clear * - hp5;omega) (by clear * - hq5;omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX2 hX_lo hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX2 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inl h2_b2))

private lemma _aQ {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c) (h4c : 4 ∈ c)
   (hb2_ge5 : 5≤ b.count 2) (hc2_ge5 : 5≤ c.count 2)
   (hX₀ : 10+u₁ + u₂ ≤ 2 * p - 2)
   (hsupB : 2 * p+(d - 2 * c.card)+18 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+14 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsplit_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsplit_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0≤ b_n2:=by
   have h1:=filter_le_filter (· ≠ 2) hu12_sub
   rw [filter_cons_of_pos _ (by clear * - hu1_3;omega),
     filter_cons_of_pos _ (by clear * - hu2_3;omega),filter_zero] at h1
   exact h1
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by clear * - hv3;omega⟩
 have hbn2_card : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsplit_b;simp only [card_add,card_replicate] at this;exact this
 have hbn2_sum : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_b;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hcn2_card : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsplit_c;simp only [card_add,card_replicate] at this;exact this
 have hcn2_sum : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 2 - u₁ - u₂;let Y₀ := 2 * p - 6+u₁ + u₂
 have h4_cn2 : 4 ∈ c_n2.erase v:=by
   rw [← count_pos,Multiset.count_erase_of_ne (by clear * - hv_odd;omega),
     count_filter_of_pos (p:=(· ≠ 2)) (by decide)]
   exact count_pos.mpr h4c
 let b_rem:=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=(c_n2.erase v).erase 4;have hbrem_eq : b_rem+(u₁ ::ₘ u₂ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu12_bn2
 have hcrem_eq : 4::ₘv::ₘc_rem=c_n2:=by
   have h1 : 4::ₘc_rem=c_n2.erase v:=cons_erase h4_cn2;have h2 : v::ₘc_n2.erase v=c_n2:=cons_erase hv_cn2;rw [← h1] at h2;rw [← h2];simp only [← singleton_add];abel
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   have h1 : y ∈ c_n2:=mem_of_le (le_trans (erase_le _ _) (erase_le _ _)) hy;rcases Multiset.mem_filter.mp h1 with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 let MB:=4 * b.count 2 - 9;let MC:=4 * c.count 2 - 13;rcases _Y b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hmB_rem,hmB_prop⟩;rcases _Y c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hmC_rem,hmC_prop⟩
 have hkB_le : (b_rem.filter (fun x => ¬ ((x % 2=0∧x+2≤ MB)∨(x % 2=1∧2 * x+4≤ MB)))).card ≤
     (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card:=by
   apply card_le_card;have hsub : b_rem≤ b:=le_trans (sub_le_self _ _) (filter_le _ _);rw [le_iff_count];intro x;simp only [count_filter]
   by_cases h2 : 2 * b.count 2 - 7≤ x
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub x
   · have h1 : (x % 2=0∧x+2≤ MB)∨(x % 2=1∧2 * x+4≤ MB):=by
       dsimp only [MB];clear * - h2 hb2_ge5;omega
     simp [h1,h2]
 have hkC_le : (c_rem.filter (fun y => ¬ ((y % 2=0∧y+2≤ MC)∨(y % 2=1∧2 * y+4≤ MC)))).card ≤
     (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
   apply card_le_card;have hsub : c_rem≤ c:=le_trans (le_trans (erase_le _ _) (erase_le _ _)) (filter_le _ _);rw [le_iff_count];intro y;simp only [count_filter]
   by_cases h2 : 2 * c.count 2 - 7≤ y
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub y
   · have h1 : (y % 2=0∧y+2≤ MC)∨(y % 2=1∧2 * y+4≤ MC):=by
       dsimp only [MC];clear * - h2 hc2_ge5;omega
     simp [h1,h2]
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hmB_w_lb : 4 * b.card≤ 4 * b.count 2+(mB.map wF).sum+12 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card:=by
   rw [_g];have hrem_eq : (b_rem - mB.join)+mB.join=b_rem:=tsub_add_cancel_of_le hmB_le
   have hrem_c : (b_rem - mB.join).card+mB.join.card+2=b_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (b_rem - mB.join).sum+mB.join.sum+u₁ + u₂ = b_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2_join : 2 * mB.join.card≤ mB.join.sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le hmB_le hx);omega)
   clear * - hrem_c hrem_s h2_join hmB_rem hkB_le hbn2_card hbn2_sum;omega
 have hmC_w_lb : 4 * c.card≤ 4 * c.count 2+(mC.map wF).sum+12 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
   rw [_g];have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrem_c : (c_rem - mC.join).card+mC.join.card+2=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (c_rem - mC.join).sum+mC.join.sum+4+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2_join : 2 * mC.join.card≤ mC.join.sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le hmC_le hy);omega)
   clear * - hrem_c hrem_s h2_join hmC_rem hkC_le hcn2_card hcn2_sum;omega
 have hmB_d_ub : (mB.map dF).sum+u₁ + u₂ ≤ (d - 2 * b.card)+4:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hrem_eq : (b_rem - mB.join)+mB.join=b_rem:=tsub_add_cancel_of_le hmB_le
   have hrem_c : (b_rem - mB.join).card+mB.join.card+2=b_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (b_rem - mB.join).sum+mB.join.sum+u₁ + u₂ = b_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2_rem : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;clear * - hdB hrem_c hrem_s h2_rem hbn2_card hbn2_sum h2b_le;omega
 have hmC_d_ub : (mC.map dF).sum≤ d - 2 * c.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrem_c : (c_rem - mC.join).card+mC.join.card+2=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrem_s : (c_rem - mC.join).sum+mC.join.sum+4+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2_rem : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;clear * - hdC hrem_c hrem_s h2_rem hcn2_card hcn2_sum h2c_le hv3;omega
 rcases _ag mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2 - 6) 10 (4 * c.count 2 - 4)
     (by clear * - hb2_ge5;omega) (by clear * - hc2_ge5;omega)
     (by dsimp only [X₀];clear * - hX₀ hp5;omega) (by dsimp only [Y₀];clear * - hp5 hu1_3 hu2_3;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this hb2_ge5;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge5;omega)
     (by dsimp only [X₀];clear * - hmB_w_lb hmC_d_ub hsupB hu1_3 hu2_3 hp5 hb2_ge5;omega)
     (by dsimp only [Y₀];clear * - hmC_w_lb hmB_d_ub hsupC hu1_3 hu2_3 hp5 hc2_ge5;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_p S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_p Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu1_3 hu2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp5;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_k hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_k hSc_le) hmC_le
 have hS_no2 : S.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hbrem_ge3 2 (mem_of_le hS_join_le h);omega)
 by_cases hX4 : X % 4=0
 · let kb:=X / 4;let kc:=Y / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2 - 1:=by dsimp only [kb,X];clear * - hLX hUX hX4 hb2_ge5;omega
   have hkc_b : 2≤ kc∧kc≤ c.count 2 - 1:=by dsimp only [kc,Y];clear * - hLY hUY hX4 hXY_eq hc2_ge5 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₂ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kb≤ b.count 2 by clear * - hkb_b hb2_ge5;omega))
     rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by
       rw [← hcrem_eq];exact le_trans (cons_le_cons v hSc_join_le) (le_cons_self _ _)
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge5;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_b2 : 2 ∈ b - (u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))):=by
     rw [← count_pos,count_sub,
       count_cons_of_ne (by clear * - hu1_3;omega),count_cons_of_ne (by clear * - hu2_3;omega),
       count_add,hS_no2,count_replicate_self];clear * - hkb_b hb2_ge5;omega
   exact _m (by clear * - hp5;omega) (by clear * - hq5;omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX4 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX4 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inl h2_b2))
 · have hX2 : X % 4=2:=by rcases hX_even with ⟨k,hk⟩;clear * - hk hX4;omega
   let kb:=(X+2) / 4;let kc:=(Y - 6) / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2 - 1:=by dsimp only [kb,X];clear * - hLX hUX hX2 hb2_ge5;omega
   have hkc_b : 1≤ kc∧kc≤ c.count 2 - 1:=by dsimp only [kc,Y];clear * - hLY hUY hX2 hXY_eq hc2_ge5 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₂ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kb≤ b.count 2 by clear * - hkb_b hb2_ge5;omega))
     rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(4::ₘ(Sc.join+Multiset.replicate kc 2))≤ c:=by
     have h1 : v::ₘ4::ₘSc.join≤ c_n2:=by
       rw [← hcrem_eq]
       have heq : v::ₘ4::ₘSc.join=4::ₘv::ₘSc.join:=by simp only [← singleton_add];abel
       rw [heq];exact cons_le_cons 4 (cons_le_cons v hSc_join_le)
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge5;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ 4::ₘ(Sc.join+Multiset.replicate kc 2) :=
     mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩)))
   have h2_b2 : 2 ∈ b - (u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))):=by
     rw [← count_pos,count_sub,
       count_cons_of_ne (by clear * - hu1_3;omega),count_cons_of_ne (by clear * - hu2_3;omega),
       count_add,hS_no2,count_replicate_self];clear * - hkb_b hb2_ge5;omega
   have hY_lo : 10≤ Y:=by dsimp only [Y];clear * - hLY;omega
   exact _m (by clear * - hp5;omega) (by clear * - hq5;omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (by simp)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX2 hY_lo hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX2 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inl h2_b2))

private lemma _az {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c)
   (h4 : 4 ∈ b∨4 ∈ c)
   (hb2_ge5 : 5≤ b.count 2) (hc2_ge5 : 5≤ c.count 2)
   (hX₀ : 10+u₁ + u₂ ≤ 2 * p - 2)
   (hsupB : 2 * p+(d - 2 * c.card)+18 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+14 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z :=
 h4.elim
   (fun h4b => _aP hp5 hq5 hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hu2_odd hu2_3 hv_odd hv3 hu12_sub hv_mem h4b hb2_ge5 hc2_ge5 hX₀ hsupB hsupC)
   (fun h4c => _aQ hp5 hq5 hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hu2_odd hu2_3 hv_odd hv3 hu12_sub hv_mem h4c hb2_ge5 hc2_ge5 hX₀ hsupB hsupC)

private lemma _a2 (n a : ℕ) :
   (Multiset.replicate n ({a} : Multiset ℕ)).join=Multiset.replicate n a:=by
 induction n with
 | zero => simp
 | succ k ih => simp [replicate_succ,ih]

private lemma _a8 (C : Multiset (Multiset ℕ)) :
   (C.map (fun t => t.sum+3 * t.card)).sum=C.join.sum+3 * C.join.card:=by
 induction C using Multiset.induction_on with
 | empty => simp
 | cons t s ih =>
   simp only [map_cons,sum_cons,join_cons,sum_add,card_add];omega

private lemma _a7 (C : Multiset (Multiset ℕ)) (hge : ∀ t ∈ C,3 * t.card≤ t.sum) :
   (C.map (fun t => t.sum - 3 * t.card)).sum+3 * C.join.card=C.join.sum:=by
 induction C using Multiset.induction_on with
 | empty => simp
 | cons t s ih =>
   have ht:=hge t (mem_cons_self _ _);have hs:=ih (fun u hu => hge u (mem_cons_of_mem hu));simp only [map_cons,sum_cons,join_cons,sum_add,card_add];omega

private lemma _bf {d p q s : ℕ} {b c b₁ c₁ : Multiset ℕ}
   (hp4 : 4≤ p) (hq7 : 7≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb_sub : Multiset.replicate 4 3+b₁ ≤ b)
   (hc_sub : Multiset.replicate 5 2+c₁ ≤ c)
   (hc1_ne : c₁ ≠ 0)
   (hp_eq : b₁.card+c₁.card+3=p)
   (hbal : 1+b₁.sum=c₁.sum) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b₂ := b - (Multiset.replicate 4 3+b₁);let c₂ := c - (Multiset.replicate 5 2+c₁);have hb_eq : b₂ + (Multiset.replicate 4 3+b₁)=b:=tsub_add_cancel_of_le hb_sub;have hc_eq : c₂ + (Multiset.replicate 5 2+c₁)=c:=tsub_add_cancel_of_le hc_sub
 have hb1_ge2 : ∀ x ∈ b₁,2≤ x:=fun x hx =>
   hb2 x (mem_of_le (le_trans (Multiset.le_add_left b₁ _) hb_sub) hx)
 have hc1_ge2 : ∀ y ∈ c₁,2≤ y:=fun y hy =>
   hc2 y (mem_of_le (le_trans (Multiset.le_add_left c₁ _) hc_sub) hy)
 have hb2_ge2 : ∀ x ∈ b₂,2≤ x:=fun x hx => hb2 x (mem_of_le (sub_le_self b _) hx);have hc2_ge2 : ∀ y ∈ c₂,2≤ y:=fun y hy => hc2 y (mem_of_le (sub_le_self c _) hy);have hb1_s:=_a hb1_ge2;have hc1_s:=_a hc1_ge2;have hb2_s:=_a hb2_ge2;have hc2_s:=_a hc2_ge2
 have hb2_c : b₂.card+4+b₁.card=b.card:=by
   have:=congrArg Multiset.card hb_eq;simp only [card_add,card_replicate] at this;omega
 have hc2_c : c₂.card+5+c₁.card=c.card:=by
   have:=congrArg Multiset.card hc_eq;simp only [card_add,card_replicate] at this;omega
 have hb2_sum : b₂.sum+12+b₁.sum=d:=by
   have:=congrArg Multiset.sum hb_eq;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hc2_sum : c₂.sum+10+c₁.sum=d:=by
   have:=congrArg Multiset.sum hc_eq;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 let d₁ := c₁.sum;let d₂ := c₂.sum
 have hd1_ge : p - 3≤ d₁ := by clear * - hb1_s hc1_s hp_eq hbal hp4;omega
 have hd2_eq : d₂ = 1+b₂.sum:=by clear * - hb2_sum hc2_sum hbal;omega
 have hd2_ge : q - 6≤ d₂ := by clear * - hb2_s hc2_s hb2_c hc2_c hcard hp_eq hd2_eq hq7;omega
 have hc2_ne : c₂ ≠ 0:=by
   intro h0;dsimp only [d₂] at hd2_ge;rw [h0] at hd2_ge;simp at hd2_ge;clear * - hd2_ge hq7;omega
 have hT1 : _z d₁ (1::ₘb₁) c₁ := by
   apply _a6 ((1::ₘb₁).card+c₁.card) rfl (by simp) hc1_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · omega
     · have:=hb1_ge2 x hx';omega
   · intro y hy;have:=hc1_ge2 y hy;omega
   · simp only [sum_cons];clear * - hbal;omega
   · rfl
   · rw [_H (by simp)]
     simp only [card_cons];clear * - hd1_ge hp_eq hp4;omega
 have hT2 : _z d₂ (1::ₘb₂) c₂ := by
   apply _a6 ((1::ₘb₂).card+c₂.card) rfl (by simp) hc2_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · omega
     · have:=hb2_ge2 x hx';omega
   · intro y hy;have:=hc2_ge2 y hy;omega
   · simp only [sum_cons];clear * - hd2_eq;omega
   · rfl
   · rw [_H (by simp)]
     simp only [card_cons];clear * - hd2_ge hb2_c hc2_c hcard hp_eq hq7;omega
 have hk1 : (1::ₘb₁).card+c₁.card - 1=p - 3:=by
   simp only [card_cons];clear * - hp_eq hp4;omega
 have hk2 : (1::ₘb₂).card+c₂.card - 1=q - 6:=by
   simp only [card_cons];clear * - hb2_c hc2_c hcard hp_eq hq7;omega
 rcases _bn hk1 hk2 (_bk 1) hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 refine _aM (show (4+6 * 1)+d₁ + d₂ = d by clear * - hc2_sum;omega)
   ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show 2+1+(p - 3)=p by clear * - hp4;omega,
     show 2+4 * 1+(q - 6)=q by clear * - hq7;omega,
     show 1+(d₁ - (p - 3))+(d₂ - (q - 6))=s by clear * - hd1_ge hd2_ge hc2_sum hd hp4 hq7;omega]
 · rw [hfy,← hb_eq]
   have hrep4 : Multiset.replicate 4 3=3::ₘ3::ₘMultiset.replicate (2 * 1) 3:=by decide
   rw [hrep4];simp only [← singleton_add];abel
 · rw [hfz,← hc_eq];have hrep5 : Multiset.replicate (2+3 * 1) 2=Multiset.replicate 5 2:=rfl;rw [hrep5];abel

private lemma _aT {d p q s : ℕ} {b c : Multiset ℕ}
   (hp6 : 6≤ p) (hq7 : 7≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb2_pos : 1≤ b.count 2) (hb3_ge6 : 6≤ b.count 3) (hc2_ge10 : 10≤ c.count 2)
   (hsupB : 4 * b.count 2+9 +
     (b.filter (fun x => 5 * b.count 3 - 20≤ x)).sum +
     2 * (b.filter (fun x => 5 * b.count 3 - 20≤ x)).card≤ 2 * q)
   (hsupC : 3 * p+(d - 2 * b.card)+21 +
     5 * (c.filter (fun y => 5 * c.count 2 - 31≤ y)).card≤ 5 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _al hc2 hcgcd with ⟨v,hv_odd,hv3,hvc,_⟩;let b_n2:=b.filter (· ≠ 2);let b_ge4:=b_n2.filter (· ≠ 3);let c_n2:=c.filter (· ≠ 2);let c_rem:=c_n2.erase v;have hsplit_b2 : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsplit_b3 : b_ge4+Multiset.replicate (b_n2.count 3) 3=b_n2:=_b 3
 have hb_c3 : b_n2.count 3=b.count 3:=count_filter_of_pos (p:=(· ≠ 2)) (by decide)
 have hsplit_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hvc,by clear * - hv3;omega⟩
 have hcrem_eq : v::ₘc_rem=c_n2:=cons_erase hv_cn2;let MB:=5 * b.count 3 - 19;let b_keep:=b_ge4.filter (fun x => x+2≤ MB);let b_drop:=b_ge4.filter (fun x => ¬ x+2≤ MB);have hbk_split : b_keep+b_drop=b_ge4:=filter_add_not _ b_ge4
 have hbdrop_sub : b_drop≤ b.filter (fun x => 5 * b.count 3 - 20≤ x):=by
   have hsub : b_ge4≤ b:=le_trans (filter_le _ _) (filter_le _ _);rw [le_iff_count];intro x;dsimp only [b_drop];simp only [count_filter]
   by_cases h2 : 5 * b.count 3 - 20≤ x
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub x
   · have h1 : x+2≤ MB:=by dsimp only [MB];clear * - h2 hb3_ge6;omega
     simp [h1,h2]
 have hbdrop_s_le : b_drop.sum≤ (b.filter (fun x => 5 * b.count 3 - 20≤ x)).sum :=
   _U hbdrop_sub
 have hbdrop_c_le : b_drop.card≤ (b.filter (fun x => 5 * b.count 3 - 20≤ x)).card :=
   card_le_card hbdrop_sub
 let MC:=5 * c.count 2 - 29;let c_keep:=c_rem.filter (fun y => y+3≤ MC);let c_drop:=c_rem.filter (fun y => ¬ y+3≤ MC);have hck_split : c_keep+c_drop=c_rem:=filter_add_not _ c_rem
 have hdrop_le : c_drop.card≤ (c.filter (fun y => 5 * c.count 2 - 31≤ y)).card:=by
   apply card_le_card;have hsub : c_rem≤ c:=le_trans (erase_le _ _) (filter_le _ _);rw [le_iff_count];intro y;dsimp only [c_drop];simp only [count_filter]
   by_cases h2 : 5 * c.count 2 - 31≤ y
   · simp only [if_pos h2]
     split_ifs
     · exact Nat.zero_le _
     · exact le_iff_count.mp hsub y
   · have h1 : y+3≤ MC:=by dsimp only [MC];clear * - h2 hc2_ge10;omega
     simp [h1,h2]
 let mB : Multiset (Multiset ℕ):=b_keep.map (fun x => {x});let mC : Multiset (Multiset ℕ):=c_keep.map (fun y => {y});let wB : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dB : Multiset ℕ → ℕ := fun t => t.sum - 3 * t.card;let wC : Multiset ℕ → ℕ := fun t => t.sum+3 * t.card;let eC : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card
 have hb4_ge4 : ∀ x ∈ b_ge4,4≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp hx with ⟨h1,hne3⟩;rcases Multiset.mem_filter.mp h1 with ⟨hxb,hne2⟩;have:=hb2 x hxb;omega
 have hbk_ge4 : ∀ x ∈ b_keep,4≤ x:=fun x hx => hb4_ge4 x (Multiset.mem_filter.mp hx).1
 have hck_ge3 : ∀ y ∈ c_keep,3≤ y:=fun y hy => by
   have h1:=mem_of_mem_erase (Multiset.mem_filter.mp hy).1;rcases Multiset.mem_filter.mp h1 with ⟨hyc,hne2⟩;have:=hc2 y hyc;omega
 have hB_join : mB.join=b_keep:=_a4 b_keep;have hC_join : mC.join=c_keep:=_a4 c_keep
 have hB_w : (mB.map wB).sum=b_keep.sum+2 * b_keep.card:=by
   rw [_g,hB_join]
 have hB_d : (mB.map dB).sum+3 * b_keep.card=b_keep.sum:=by
   rw [← hB_join];exact _a7 mB (fun t ht => by
     rcases mem_map.mp ht with ⟨x,hx,rfl⟩;have:=hbk_ge4 x hx;simp;omega)
 have hC_w : (mC.map wC).sum=c_keep.sum+3 * c_keep.card:=by
   rw [_a8,hC_join]
 have hC_e : (mC.map eC).sum+2 * c_keep.card=c_keep.sum:=by
   rw [← hC_join];exact _f mC (fun t ht => by
     rcases mem_map.mp ht with ⟨y,hy,rfl⟩;have:=hck_ge3 y hy;simp;omega)
 have hbn2_c : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsplit_b2;simp only [card_add,card_replicate] at this;exact this
 have hbn2_s : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_b2;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hb4_c : b_ge4.card+b.count 3=b_n2.card:=by
   have:=congrArg Multiset.card hsplit_b3;simp only [card_add,card_replicate,hb_c3] at this;exact this
 have hb4_s : b_ge4.sum+3 * b.count 3=b_n2.sum:=by
   have:=congrArg Multiset.sum hsplit_b3;simp only [sum_add,sum_replicate,smul_eq_mul,hb_c3] at this;omega
 have hbk_c : b_keep.card+b_drop.card=b_ge4.card:=by
   have:=congrArg Multiset.card hbk_split;simp only [card_add] at this;exact this
 have hbk_s : b_keep.sum+b_drop.sum=b_ge4.sum:=by
   have:=congrArg Multiset.sum hbk_split;simp only [sum_add] at this;exact this
 have h3_bdrop : 3 * b_drop.card≤ b_drop.sum :=
   _a (fun x hx => by have:=hb4_ge4 x (Multiset.mem_filter.mp hx).1;omega)
 have hcn2_c : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsplit_c;simp only [card_add,card_replicate] at this;exact this
 have hcn2_s : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsplit_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hcrem_c : c_keep.card+c_drop.card+1=c_n2.card:=by
   have h1:=congrArg Multiset.card hck_split;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
 have hcrem_s : c_keep.sum+c_drop.sum+v=c_n2.sum:=by
   have h1:=congrArg Multiset.sum hck_split;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
 have h2_drop : 2 * c_drop.card≤ c_drop.sum :=
   _a (fun y hy => hc2 y (Multiset.mem_filter.mp (mem_of_mem_erase (Multiset.mem_filter.mp hy).1)).1)
 have h2_keep : 2 * c_keep.card≤ c_keep.sum:=_a (fun y hy => by have:=hck_ge3 y hy;omega)
 have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2
 have hCe_ub : (mC.map eC).sum≤ d - 2 * c.card:=by
   clear * - hC_e hcrem_c hcrem_s h2_drop hcn2_c hcn2_s h2c_le hv3;omega
 have hBd_ub : (mB.map dB).sum≤ d - 2 * b.card:=by
   clear * - hB_d hbk_c hbk_s h3_bdrop hb4_c hb4_s hbn2_c hbn2_s h2b_le;omega
 have hsupB' : (2 * p - 3)+(mC.map eC).sum≤ (5 * b.count 3 - 12)+(mB.map wB).sum:=by
   have htot : 5 * b.count 3+(mB.map wB).sum+b_drop.sum+2 * b_drop.card+4 * b.count 2=d+2 * b.card:=by
     clear * - hB_w hbk_c hbk_s hb4_c hb4_s hbn2_c hbn2_s;omega
   clear * - htot hbdrop_s_le hbdrop_c_le hCe_ub hsupB hcard h2c_le hp6 hb3_ge6;omega
 have hsupC' : (3 * p - 2)+(mB.map dB).sum≤ (5 * c.count 2 - 18)+(mC.map wC).sum:=by
   have h2 : 5 * c.card≤ 5 * c.count 2+(mC.map wC).sum+5+5 * c_drop.card:=by
     clear * - hC_w hcrem_c hcrem_s h2_keep hcn2_c hcn2_s;omega
   clear * - h2 hdrop_le hBd_ub hsupC hc2_ge10 hp6;omega
 rcases _ag mB mC wB dB wC eC (2 * p - 3) (3 * p - 2) 8 (5 * b.count 3 - 12) 12 (5 * c.count 2 - 18)
     (by clear * - hb3_ge6;omega) (by clear * - hc2_ge10;omega)
     (by clear * - hp6;omega) (by clear * - hp6;omega)
     (fun t ht => by
       rcases mem_map.mp ht with ⟨x,hx,rfl⟩;have hxle:=(Multiset.mem_filter.mp hx).2
       dsimp only [wB,MB] at hxle ⊢;simp;clear * - hxle hb3_ge6;omega)
     (fun t ht => by
       rcases mem_map.mp ht with ⟨y,hy,rfl⟩;have hyle:=(Multiset.mem_filter.mp hy).2
       dsimp only [wC,MC] at hyle ⊢;simp;clear * - hyle hc2_ge10;omega)
     hsupB' hsupC' with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_join_le : S.join≤ b_ge4 :=
   le_trans (show S.join≤ b_keep by rw [← hB_join];exact _k hS_le) (filter_le _ _)
 have hSc_join_le : Sc.join≤ c_keep:=by rw [← hC_join];exact _k hSc_le
 have hSw : (S.map wB).sum=S.join.sum+2 * S.join.card:=_g S
 have hSd : (S.map dB).sum+3 * S.join.card=S.join.sum :=
   _a7 S (fun t ht => by
     rcases mem_map.mp (mem_of_le hS_le ht) with ⟨x,hx,rfl⟩
     have:=hbk_ge4 x hx;simp;omega)
 have hScw : (Sc.map wC).sum=Sc.join.sum+3 * Sc.join.card:=_a8 Sc
 have hSce : (Sc.map eC).sum+2 * Sc.join.card=Sc.join.sum :=
   _f Sc (fun t ht => by
     rcases mem_map.mp (mem_of_le hSc_le ht) with ⟨y,hy,rfl⟩
     have:=hck_ge3 y hy;simp;omega)
 let X:=(2 * p - 3)+(Sc.map eC).sum - (S.map wB).sum;let Y:=(3 * p - 2)+(S.map dB).sum - (Sc.map wC).sum
 have hX_lo : 8≤ X:=by dsimp only [X];clear * - hLX;omega
 have hY_lo : 12≤ Y:=by dsimp only [Y];clear * - hLY;omega
 have hXY_eq : X+Y+5 * (S.join.card+Sc.join.card)=5 * (p - 1):=by
   dsimp only [X,Y];clear * - hLX hLY hSw hSd hScw hSce hp6;omega
 have hS_no23 : S.join.count 2=0∧S.join.count 3=0:=⟨
   count_eq_zero.mpr (fun h => by have:=hb4_ge4 2 (mem_of_le hS_join_le h);omega),
   count_eq_zero.mpr (fun h => by have:=hb4_ge4 3 (mem_of_le hS_join_le h);omega)⟩
 have hmk_b : ∀ k3 kb : ℕ,k3≤ b.count 3→ kb≤ b.count 2 →
     S.join+Multiset.replicate k3 3+Multiset.replicate kb 2≤ b:=fun k3 kb hk3 hkb => by
   have h1:=add_le_add hS_join_le ((replicate_le_replicate 3).mpr (show k3≤ b_n2.count 3 by rw [hb_c3];exact hk3))
   rw [hsplit_b3] at h1;have h2:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb)
   rwa [hsplit_b2] at h2
 have hmk_c_wb : ∀ kc : ℕ,kc≤ c.count 2→ v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=fun kc hkc => by
   have h1 : v::ₘSc.join≤ c_n2:=by
     rw [← hcrem_eq];exact cons_le_cons v (le_trans hSc_join_le (filter_le _ _))
   have h2:=add_le_add h1 ((replicate_le_replicate 2).mpr hkc);rw [hsplit_c] at h2;simpa [cons_add] using h2
 have hmk_c_ww : ∀ kc r2 : ℕ,kc+r2≤ c.count 2 →
     Multiset.replicate r2 2+(Sc.join+Multiset.replicate kc 2)≤ c:=fun kc r2 hkc => by
   have h1 : Sc.join≤ c_n2:=le_trans hSc_join_le (le_trans (filter_le _ _) (erase_le _ _));have h2:=add_le_add h1 ((replicate_le_replicate 2).mpr hkc);rw [hsplit_c] at h2
   have heq : Multiset.replicate r2 2+(Sc.join+Multiset.replicate kc 2) =
       Sc.join+Multiset.replicate (kc+r2) 2:=by rw [replicate_add];abel
   rwa [heq]
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hck_ge3 2 (mem_of_le hSc_join_le h);omega)
 have hmod5 : X % 5=0∨X % 5=4∨X % 5=2∨X % 5=1∨X % 5=3:=by omega
 rcases hmod5 with hr0 | hr4 | hr2 | hr1 | hr3
 · let k3:=X / 5;let kc:=Y / 5
   have hk3 : k3+1≤ b.count 3:=by dsimp only [k3,X];clear * - hUX hr0 hb3_ge6;omega
   have hkc : 2≤ kc∧kc+1≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hr0 hXY_eq hc2_ge10 hp6;omega
   have hb_sub : 3::ₘ(S.join+Multiset.replicate k3 3)≤ b:=by
     have h:=hmk_b (k3+1) 0 hk3 (Nat.zero_le _);simpa [replicate_succ,add_cons] using h
   have hc_sub:=hmk_c_wb kc (by omega)
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))
   have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
     rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
       count_add,hSc_no2,count_replicate_self];omega
   exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_replicate];dsimp only [k3,kc];clear * - hXY_eq hr0 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3,kc,X,Y] at hLX hLY hXY_eq hr0 ⊢
         clear * - hLX hLY hSw hSd hScw hSce hXY_eq hr0 hp6;omega)
     (Or.inl rfl) (Or.inr (Or.inr h2_c2))
 · let k3:=(X - 4) / 5;let kc:=(Y - 1) / 5
   have hk3 : k3+1≤ b.count 3:=by dsimp only [k3,X];clear * - hUX hr4 hb3_ge6;omega
   have hkc : 2≤ kc∧kc+1≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hr4 hXY_eq hc2_ge10 hp6;omega
   have hb_sub : 3::ₘ(S.join+Multiset.replicate k3 3+Multiset.replicate 1 2)≤ b:=by
     have h:=hmk_b (k3+1) 1 hk3 hb2_pos
     have heq : 3::ₘ(S.join+Multiset.replicate k3 3+Multiset.replicate 1 2) =
         S.join+Multiset.replicate (k3+1) 3+Multiset.replicate 1 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have hc_sub:=hmk_c_wb kc (by omega)
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))
   have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
     rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
       count_add,hSc_no2,count_replicate_self];omega
   exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_replicate];dsimp only [k3,kc];clear * - hXY_eq hr4 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3,kc,X,Y] at hLX hLY hXY_eq hr4 ⊢
         clear * - hLX hLY hSw hSd hScw hSce hXY_eq hr4 hp6;omega)
     (Or.inl rfl) (Or.inr (Or.inr h2_c2))
 · let k3:=(X - 2) / 5;let kc:=(Y - 3) / 5
   have hk3 : k3+2≤ b.count 3:=by dsimp only [k3,X];clear * - hUX hr2 hb3_ge6;omega
   have hkc : 1≤ kc∧kc+2≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hr2 hXY_eq hc2_ge10 hp6;omega
   have hb_sub : 3::ₘ3::ₘ(S.join+Multiset.replicate k3 3)≤ b:=by
     have h:=hmk_b (k3+2) 0 hk3 (Nat.zero_le _)
     have heq : 3::ₘ3::ₘ(S.join+Multiset.replicate k3 3) =
         S.join+Multiset.replicate (k3+2) 3+Multiset.replicate 0 2:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   have hc_sub : 2::ₘ2::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h:=hmk_c_ww kc 2 (by omega)
     simpa [replicate_succ,cons_add] using h
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))
   exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_replicate];dsimp only [k3,kc];clear * - hXY_eq hr2 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3,kc,X,Y] at hLX hLY hXY_eq hr2 ⊢
         clear * - hLX hLY hSw hSd hScw hSce hXY_eq hr2 hp6;omega)
     (Or.inl rfl) (Or.inl rfl)
 · let k3:=(X - 6) / 5;let kc:=(Y - 4) / 5
   have hk3 : k3+2≤ b.count 3:=by dsimp only [k3,X];clear * - hUX hr1 hb3_ge6;omega
   have hkc : 1≤ kc∧kc+2≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hr1 hXY_eq hc2_ge10 hp6;omega
   have hb_sub : 3::ₘ3::ₘ(S.join+Multiset.replicate k3 3+Multiset.replicate 1 2)≤ b:=by
     have h:=hmk_b (k3+2) 1 hk3 hb2_pos
     have heq : 3::ₘ3::ₘ(S.join+Multiset.replicate k3 3+Multiset.replicate 1 2) =
         S.join+Multiset.replicate (k3+2) 3+Multiset.replicate 1 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have hc_sub : 2::ₘ2::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h:=hmk_c_ww kc 2 (by omega)
     simpa [replicate_succ,cons_add] using h
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))
   exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_replicate];dsimp only [k3,kc];clear * - hXY_eq hr1 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3,kc,X,Y] at hLX hLY hXY_eq hr1 ⊢
         clear * - hLX hLY hSw hSd hScw hSce hXY_eq hr1 hp6;omega)
     (Or.inl rfl) (Or.inl rfl)
 · by_cases hb2_2 : 2≤ b.count 2
   · let k3:=(X - 8) / 5;let kc:=(Y - 2) / 5
     have hk3 : k3+1≤ b.count 3:=by dsimp only [k3,X];clear * - hUX hr3 hb3_ge6;omega
     have hkc : 2≤ kc∧kc+1≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hr3 hXY_eq hc2_ge10 hp6;omega
     have hb_sub : 3::ₘ(S.join+Multiset.replicate k3 3+Multiset.replicate 2 2)≤ b:=by
       have h:=hmk_b (k3+1) 2 hk3 hb2_2
       have heq : 3::ₘ(S.join+Multiset.replicate k3 3+Multiset.replicate 2 2) =
           S.join+Multiset.replicate (k3+1) 3+Multiset.replicate 2 2:=by
         simp only [replicate_succ,← singleton_add];abel
       rwa [heq]
     have hc_sub:=hmk_c_wb kc (by omega)
     have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
       mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))
     have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
       rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
         count_add,hSc_no2,count_replicate_self];omega
     exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
       (by decide) (by omega) hv_odd hv3 hb_sub hc_sub (_d h2_c1)
       (by simp only [card_add,card_replicate];dsimp only [k3,kc];clear * - hXY_eq hr3 hX_lo hY_lo hp6;omega)
       (by simp only [sum_add,sum_replicate,smul_eq_mul]
           dsimp only [k3,kc,X,Y] at hLX hLY hXY_eq hr3 ⊢
           clear * - hLX hLY hSw hSd hScw hSce hXY_eq hr3 hp6;omega)
       (Or.inl rfl) (Or.inr (Or.inr h2_c2))
   · let k3:=(X - 8) / 5;let kc:=(Y - 7) / 5
     have hk3 : k3+4≤ b.count 3:=by dsimp only [k3,X];clear * - hUX hr3 hb3_ge6;omega
     have hkc : 1≤ kc∧kc+5≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hr3 hXY_eq hc2_ge10 hp6;omega
     have hb_sub : Multiset.replicate 4 3+(S.join+Multiset.replicate k3 3+Multiset.replicate 1 2)≤ b:=by
       have h:=hmk_b (k3+4) 1 hk3 hb2_pos
       have heq : Multiset.replicate 4 3+(S.join+Multiset.replicate k3 3+Multiset.replicate 1 2) =
           S.join+Multiset.replicate (k3+4) 3+Multiset.replicate 1 2:=by
         rw [replicate_add];abel
       rwa [heq]
     have hc_sub:=hmk_c_ww kc 5 (by omega)
     have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
       mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))
     exact _bf (by omega) hq7 hd hcard hbsum hcsum hb2 hc2 hb_sub hc_sub
       (_d h2_c1)
       (by simp only [card_add,card_replicate];dsimp only [k3,kc];clear * - hXY_eq hr3 hX_lo hY_lo hp6;omega)
       (by simp only [sum_add,sum_replicate,smul_eq_mul]
           dsimp only [k3,kc,X,Y] at hLX hLY hXY_eq hr3 ⊢
           clear * - hLX hLY hSw hSd hScw hSce hXY_eq hr3 hp6;omega)

private lemma _bg {d p q s : ℕ} {b c : Multiset ℕ}
   (hp6 : 6≤ p) (hq6 : 6≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb2_pos : 1≤ b.count 2) (hc2_ge3 : 3≤ c.count 2)
   (hb3_ge9 : 9≤ b.count 3) (hc3_ge6 : 6≤ c.count 3)
   (hstepB : ∀ x ∈ b,4≤ x→ x+3≤ 6 * b.count 3 - 16)
   (hstepC : ∀ y ∈ c,4≤ y→ y+3≤ 6 * c.count 3 - 13)
   (hsupB : 5 * b.count 2+c.count 2+5≤ 3 * q)
   (hsupC : 5 * c.count 2+b.count 2+10≤ 3 * q) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let b_ge4:=b_n2.filter (· ≠ 3);let c_n2:=c.filter (· ≠ 2);let c_ge4:=c_n2.filter (· ≠ 3);have hsp_b2 : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_b3 : b_ge4+Multiset.replicate (b_n2.count 3) 3=b_n2:=_b 3
 have hb_c3 : b_n2.count 3=b.count 3:=count_filter_of_pos (p:=(· ≠ 2)) (by decide)
 have hsp_c2 : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2;have hsp_c3 : c_ge4+Multiset.replicate (c_n2.count 3) 3=c_n2:=_b 3
 have hc_c3 : c_n2.count 3=c.count 3:=count_filter_of_pos (p:=(· ≠ 2)) (by decide)
 have hb4_ge4 : ∀ x ∈ b_ge4,4≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp hx with ⟨h1,hne3⟩;rcases Multiset.mem_filter.mp h1 with ⟨hxb,hne2⟩;have:=hb2 x hxb;omega
 have hc4_ge4 : ∀ y ∈ c_ge4,4≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp hy with ⟨h1,hne3⟩;rcases Multiset.mem_filter.mp h1 with ⟨hyc,hne2⟩;have:=hc2 y hyc;omega
 let mB : Multiset (Multiset ℕ):=b_ge4.map (fun x => {x});let mC : Multiset (Multiset ℕ):=c_ge4.map (fun y => {y});let w6 : Multiset ℕ → ℕ := fun t => t.sum+3 * t.card;let d6 : Multiset ℕ → ℕ := fun t => t.sum - 3 * t.card;have hB_join : mB.join=b_ge4:=_a4 b_ge4;have hC_join : mC.join=c_ge4:=_a4 c_ge4
 have hB_w : (mB.map w6).sum=b_ge4.sum+3 * b_ge4.card:=by
   rw [_a8,hB_join]
 have hC_w : (mC.map w6).sum=c_ge4.sum+3 * c_ge4.card:=by
   rw [_a8,hC_join]
 have hB_d : (mB.map d6).sum+3 * b_ge4.card=b_ge4.sum:=by
   rw [← hB_join];exact _a7 mB (fun t ht => by
     rcases mem_map.mp ht with ⟨x,hx,rfl⟩;have:=hb4_ge4 x hx;simp;omega)
 have hC_d : (mC.map d6).sum+3 * c_ge4.card=c_ge4.sum:=by
   rw [← hC_join];exact _a7 mC (fun t ht => by
     rcases mem_map.mp ht with ⟨y,hy,rfl⟩;have:=hc4_ge4 y hy;simp;omega)
 have hbn2_c : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsp_b2;simp only [card_add,card_replicate] at this;exact this
 have hbn2_s : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsp_b2;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hb4_c : b_ge4.card+b.count 3=b_n2.card:=by
   have:=congrArg Multiset.card hsp_b3;simp only [card_add,card_replicate,hb_c3] at this;exact this
 have hb4_s : b_ge4.sum+3 * b.count 3=b_n2.sum:=by
   have:=congrArg Multiset.sum hsp_b3;simp only [sum_add,sum_replicate,smul_eq_mul,hb_c3] at this;omega
 have hcn2_c : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsp_c2;simp only [card_add,card_replicate] at this;exact this
 have hcn2_s : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsp_c2;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hc4_c : c_ge4.card+c.count 3=c_n2.card:=by
   have:=congrArg Multiset.card hsp_c3;simp only [card_add,card_replicate,hc_c3] at this;exact this
 have hc4_s : c_ge4.sum+3 * c.count 3=c_n2.sum:=by
   have:=congrArg Multiset.sum hsp_c3;simp only [sum_add,sum_replicate,smul_eq_mul,hc_c3] at this;omega
 have hsupB' : (3 * p - 4)+(mC.map d6).sum≤ (6 * b.count 3 - 9)+(mB.map w6).sum:=by
   clear * - hB_w hC_d hb4_c hb4_s hbn2_c hbn2_s hc4_c hc4_s hcn2_c hcn2_s hcard hsupB hb3_ge9 hp6;omega
 have hsupC' : (3 * p - 2)+(mB.map d6).sum≤ (6 * c.count 3 - 6)+(mC.map w6).sum:=by
   clear * - hC_w hB_d hb4_c hb4_s hbn2_c hbn2_s hc4_c hc4_s hcn2_c hcn2_s hcard hsupC hc3_ge6 hp6;omega
 rcases _ag mB mC w6 d6 w6 d6 (3 * p - 4) (3 * p - 2) 8 (6 * b.count 3 - 9) 8 (6 * c.count 3 - 6)
     (by clear * - hb3_ge9;omega) (by clear * - hc3_ge6;omega)
     (by clear * - hp6;omega) (by clear * - hp6;omega)
     (fun t ht => by
       rcases mem_map.mp ht with ⟨x,hx,rfl⟩;have hx4:=hb4_ge4 x hx;have:=hstepB x (Multiset.mem_filter.mp (Multiset.mem_filter.mp hx).1).1 hx4
       dsimp only [w6];simp;clear * - this hb3_ge9;omega)
     (fun t ht => by
       rcases mem_map.mp ht with ⟨y,hy,rfl⟩;have hy4:=hc4_ge4 y hy;have:=hstepC y (Multiset.mem_filter.mp (Multiset.mem_filter.mp hy).1).1 hy4
       dsimp only [w6];simp;clear * - this hc3_ge6;omega)
     hsupB' hsupC' with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_join_le : S.join≤ b_ge4:=by rw [← hB_join];exact _k hS_le
 have hSc_join_le : Sc.join≤ c_ge4:=by rw [← hC_join];exact _k hSc_le
 have hSw : (S.map w6).sum=S.join.sum+3 * S.join.card:=_a8 S;have hScw : (Sc.map w6).sum=Sc.join.sum+3 * Sc.join.card:=_a8 Sc
 have hSd : (S.map d6).sum+3 * S.join.card=S.join.sum :=
   _a7 S (fun t ht => by
     rcases mem_map.mp (mem_of_le hS_le ht) with ⟨x,hx,rfl⟩;have:=hb4_ge4 x hx;simp;omega)
 have hScd : (Sc.map d6).sum+3 * Sc.join.card=Sc.join.sum :=
   _a7 Sc (fun t ht => by
     rcases mem_map.mp (mem_of_le hSc_le ht) with ⟨y,hy,rfl⟩;have:=hc4_ge4 y hy;simp;omega)
 let X:=(3 * p - 4)+(Sc.map d6).sum - (S.map w6).sum;let Y:=(3 * p - 2)+(S.map d6).sum - (Sc.map w6).sum
 have hX_lo : 8≤ X:=by dsimp only [X];clear * - hLX;omega
 have hY_lo : 8≤ Y:=by dsimp only [Y];clear * - hLY;omega
 have hXY_eq : X+Y+6 * (S.join.card+Sc.join.card)=6 * (p - 1):=by
   dsimp only [X,Y];clear * - hLX hLY hSw hSd hScw hScd hp6;omega
 have hmk_b : ∀ k3 kb : ℕ,k3≤ b.count 3→ kb≤ b.count 2 →
     S.join+Multiset.replicate k3 3+Multiset.replicate kb 2≤ b:=fun k3 kb hk3 hkb => by
   have h1:=add_le_add hS_join_le ((replicate_le_replicate 3).mpr (show k3≤ b_n2.count 3 by rw [hb_c3];exact hk3))
   rw [hsp_b3] at h1;have h2:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb)
   rwa [hsp_b2] at h2
 have hmk_c : ∀ k3 kc : ℕ,k3≤ c.count 3→ kc≤ c.count 2 →
     Sc.join+Multiset.replicate k3 3+Multiset.replicate kc 2≤ c:=fun k3 kc hk3 hkc => by
   have h1:=add_le_add hSc_join_le ((replicate_le_replicate 3).mpr (show k3≤ c_n2.count 3 by rw [hc_c3];exact hk3))
   rw [hsp_c3] at h1;have h2:=add_le_add h1 ((replicate_le_replicate 2).mpr hkc)
   rwa [hsp_c2] at h2
 have hmod6 : X % 6=0∨X % 6=1∨X % 6=5∨X % 6=3∨X % 6=4∨X % 6=2:=by omega
 rcases hmod6 with hr0 | hr1 | hr5 | hr3 | hr4 | hr2
 · let k3b:=X / 6;let k3c:=Y / 6
   have hb_sub : 3::ₘ(S.join+Multiset.replicate k3b 3)≤ b:=by
     have h:=hmk_b (k3b+1) 0 (by dsimp only [k3b,X];clear * - hUX hr0 hb3_ge9;omega) (Nat.zero_le _)
     simpa [replicate_succ,add_cons] using h
   have hc_sub : 3::ₘ(Sc.join+Multiset.replicate k3c 3)≤ c:=by
     have h:=hmk_c (k3c+1) 0 (by dsimp only [k3c,Y];clear * - hUY hr0 hc3_ge6;omega) (Nat.zero_le _)
     simpa [replicate_succ,add_cons] using h
   have h3_c1 : 3 ∈ Sc.join+Multiset.replicate k3c 3 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by dsimp only [k3c,Y];clear * - hLY hr0 hXY_eq hp6;omega,rfl⟩))
   exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (_d h3_c1)
     (by simp only [card_add,card_replicate];dsimp only [k3b,k3c];clear * - hXY_eq hr0 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3b,k3c,X,Y] at hLX hLY hXY_eq hr0 ⊢
         clear * - hLX hLY hSw hSd hScw hScd hXY_eq hr0 hp6;omega)
     (Or.inl rfl) (Or.inl rfl)
 · let k3b:=(X - 1) / 6;let k3c:=(Y - 5) / 6
   have hb_sub : 3::ₘ(S.join+Multiset.replicate k3b 3)≤ b:=by
     have h:=hmk_b (k3b+1) 0 (by dsimp only [k3b,X];clear * - hUX hr1 hb3_ge9;omega) (Nat.zero_le _)
     simpa [replicate_succ,add_cons] using h
   have hc_sub : 3::ₘ(Sc.join+Multiset.replicate k3c 3+Multiset.replicate 1 2)≤ c:=by
     have h:=hmk_c (k3c+1) 1 (by dsimp only [k3c,Y];clear * - hUY hr1 hc3_ge6;omega) (by omega)
     have heq : 3::ₘ(Sc.join+Multiset.replicate k3c 3+Multiset.replicate 1 2) =
         Sc.join+Multiset.replicate (k3c+1) 3+Multiset.replicate 1 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub
     (_d (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))))
     (by simp only [card_add,card_replicate];dsimp only [k3b,k3c];clear * - hXY_eq hr1 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3b,k3c,X,Y] at hLX hLY hXY_eq hr1 ⊢
         clear * - hLX hLY hSw hSd hScw hScd hXY_eq hr1 hp6;omega)
     (Or.inl rfl) (Or.inl rfl)
 · let k3b:=(X - 5) / 6;let k3c:=(Y - 1) / 6
   have hb_sub : 3::ₘ(S.join+Multiset.replicate k3b 3+Multiset.replicate 1 2)≤ b:=by
     have h:=hmk_b (k3b+1) 1 (by dsimp only [k3b,X];clear * - hUX hr5 hb3_ge9;omega) hb2_pos
     have heq : 3::ₘ(S.join+Multiset.replicate k3b 3+Multiset.replicate 1 2) =
         S.join+Multiset.replicate (k3b+1) 3+Multiset.replicate 1 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have hc_sub : 3::ₘ(Sc.join+Multiset.replicate k3c 3)≤ c:=by
     have h:=hmk_c (k3c+1) 0 (by dsimp only [k3c,Y];clear * - hUY hr5 hc3_ge6;omega) (Nat.zero_le _)
     simpa [replicate_succ,add_cons] using h
   have h3_c1 : 3 ∈ Sc.join+Multiset.replicate k3c 3 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by dsimp only [k3c,Y];clear * - hLY hr5 hXY_eq hp6;omega,rfl⟩))
   exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (_d h3_c1)
     (by simp only [card_add,card_replicate];dsimp only [k3b,k3c];clear * - hXY_eq hr5 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3b,k3c,X,Y] at hLX hLY hXY_eq hr5 ⊢
         clear * - hLX hLY hSw hSd hScw hScd hXY_eq hr5 hp6;omega)
     (Or.inl rfl) (Or.inl rfl)
 · let k3b:=(X - 3) / 6;let k3c:=(Y - 3) / 6
   have hb_sub : 3::ₘ3::ₘ(S.join+Multiset.replicate k3b 3)≤ b:=by
     have h:=hmk_b (k3b+2) 0 (by dsimp only [k3b,X];clear * - hUX hr3 hb3_ge9;omega) (Nat.zero_le _)
     have heq : 3::ₘ3::ₘ(S.join+Multiset.replicate k3b 3) =
         S.join+Multiset.replicate (k3b+2) 3+Multiset.replicate 0 2:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   have hc_sub : 2::ₘ2::ₘ(Sc.join+Multiset.replicate k3c 3)≤ c:=by
     have h:=hmk_c k3c 2 (by dsimp only [k3c,Y];clear * - hUY hr3 hc3_ge6;omega) (by omega)
     have heq : 2::ₘ2::ₘ(Sc.join+Multiset.replicate k3c 3) =
         Sc.join+Multiset.replicate k3c 3+Multiset.replicate 2 2:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   have h3_c1 : 3 ∈ Sc.join+Multiset.replicate k3c 3 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by dsimp only [k3c,Y];clear * - hLY hr3 hXY_eq hp6;omega,rfl⟩))
   exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (_d h3_c1)
     (by simp only [card_add,card_replicate];dsimp only [k3b,k3c];clear * - hXY_eq hr3 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3b,k3c,X,Y] at hLX hLY hXY_eq hr3 ⊢
         clear * - hLX hLY hSw hSd hScw hScd hXY_eq hr3 hp6;omega)
     (Or.inl rfl) (Or.inl rfl)
 · let k3b:=(X - 4) / 6;let k3c:=(Y - 8) / 6
   have hb_sub : 3::ₘ3::ₘ(S.join+Multiset.replicate k3b 3)≤ b:=by
     have h:=hmk_b (k3b+2) 0 (by dsimp only [k3b,X];clear * - hUX hr4 hb3_ge9;omega) (Nat.zero_le _)
     have heq : 3::ₘ3::ₘ(S.join+Multiset.replicate k3b 3) =
         S.join+Multiset.replicate (k3b+2) 3+Multiset.replicate 0 2:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   have hc_sub : 2::ₘ2::ₘ(Sc.join+Multiset.replicate k3c 3+Multiset.replicate 1 2)≤ c:=by
     have h:=hmk_c k3c 3 (by dsimp only [k3c,Y];clear * - hUY hr4 hc3_ge6;omega) hc2_ge3
     have heq : 2::ₘ2::ₘ(Sc.join+Multiset.replicate k3c 3+Multiset.replicate 1 2) =
         Sc.join+Multiset.replicate k3c 3+Multiset.replicate 3 2:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub
     (_d (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))))
     (by simp only [card_add,card_replicate];dsimp only [k3b,k3c];clear * - hXY_eq hr4 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3b,k3c,X,Y] at hLX hLY hXY_eq hr4 ⊢
         clear * - hLX hLY hSw hSd hScw hScd hXY_eq hr4 hp6;omega)
     (Or.inl rfl) (Or.inl rfl)
 · let k3b:=(X - 8) / 6;let k3c:=(Y - 4) / 6
   have hb_sub : 3::ₘ3::ₘ(S.join+Multiset.replicate k3b 3+Multiset.replicate 1 2)≤ b:=by
     have h:=hmk_b (k3b+2) 1 (by dsimp only [k3b,X];clear * - hUX hr2 hb3_ge9;omega) hb2_pos
     have heq : 3::ₘ3::ₘ(S.join+Multiset.replicate k3b 3+Multiset.replicate 1 2) =
         S.join+Multiset.replicate (k3b+2) 3+Multiset.replicate 1 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have hc_sub : 2::ₘ2::ₘ(Sc.join+Multiset.replicate k3c 3)≤ c:=by
     have h:=hmk_c k3c 2 (by dsimp only [k3c,Y];clear * - hUY hr2 hc3_ge6;omega) (by omega)
     have heq : 2::ₘ2::ₘ(Sc.join+Multiset.replicate k3c 3) =
         Sc.join+Multiset.replicate k3c 3+Multiset.replicate 2 2:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   have h3_c1 : 3 ∈ Sc.join+Multiset.replicate k3c 3 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by dsimp only [k3c,Y];clear * - hLY hr2 hXY_eq hp6;omega,rfl⟩))
   exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (_d h3_c1)
     (by simp only [card_add,card_replicate];dsimp only [k3b,k3c];clear * - hXY_eq hr2 hX_lo hY_lo hp6;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul]
         dsimp only [k3b,k3c,X,Y] at hLX hLY hXY_eq hr2 ⊢
         clear * - hLX hLY hSw hSd hScw hScd hXY_eq hr2 hp6;omega)
     (Or.inl rfl) (Or.inl rfl)

private lemma _aV {b2 X : ℕ} (hb2 : 2≤ b2) (hXev : 2 ∣ X) (hlo : 4≤ X) (hhi : X≤ 4 * b2+20) :
   ∃ kb k4 : ℕ,kb≤ b2∧k4≤ 4∧4 * kb+6 * k4=X:=by
 rcases hXev with ⟨m,rfl⟩
 by_cases hle : 2 * m≤ 4 * b2
 · by_cases h4 : (2 * m) % 4=0
   · exact ⟨m / 2,0,by omega,by omega,by omega⟩
   · exact ⟨(2 * m - 6) / 4,1,by omega,by omega,by omega⟩
 · have hcases : 2 * m=4 * b2+2∨2 * m=4 * b2+4∨2 * m=4 * b2+6 ∨
       2 * m=4 * b2+8∨2 * m=4 * b2+10∨2 * m=4 * b2+12 ∨
       2 * m=4 * b2+14∨2 * m=4 * b2+16∨2 * m=4 * b2+18∨2 * m=4 * b2+20:=by omega
   rcases hcases with h | h | h | h | h | h | h | h | h | h
   · exact ⟨b2 - 1,1,by omega,by omega,by omega⟩
   · exact ⟨b2 - 2,2,by omega,by omega,by omega⟩
   · exact ⟨b2,1,by omega,by omega,by omega⟩
   · exact ⟨b2 - 1,2,by omega,by omega,by omega⟩
   · exact ⟨b2 - 2,3,by omega,by omega,by omega⟩
   · exact ⟨b2,2,by omega,by omega,by omega⟩
   · exact ⟨b2 - 1,3,by omega,by omega,by omega⟩
   · exact ⟨b2 - 2,4,by omega,by omega,by omega⟩
   · exact ⟨b2,3,by omega,by omega,by omega⟩
   · exact ⟨b2 - 1,4,by omega,by omega,by omega⟩

private lemma _bz {X : ℕ} (hXev : 2 ∣ X) (hlo : 14≤ X) (hhi : X≤ 36) :
   ∃ kb k3 k4 : ℕ,kb≤ 1∧(k3=0∨k3=2)∧k4≤ 6∧4 * kb+5 * k3+6 * k4=X:=by
 rcases hXev with ⟨m,rfl⟩
 have hmod : (2 * m) % 6=0∨(2 * m) % 6=4∨(2 * m) % 6=2:=by omega
 rcases hmod with h0 | h4 | h2
 · exact ⟨0,0,(2 * m) / 6,by omega,Or.inl rfl,by omega,by omega⟩
 · exact ⟨1,0,(2 * m - 4) / 6,by omega,Or.inl rfl,by omega,by omega⟩
 · exact ⟨1,2,(2 * m - 14) / 6,by omega,Or.inr rfl,by omega,by omega⟩

private lemma _b8 {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c)
   (hb2_ge2 : 2≤ b.count 2) (hb3_le8 : b.count 3≤ 8) (hb4_ge4 : 4≤ b.count 4)
   (hc2_ge18 : 18≤ c.count 2)
   (hEc2_le : d - 2 * c.card≤ 22)
   (hEb5_le : (b.filter (5≤ ·)).card+((b.filter (5≤ ·)).map (· - 5)).sum≤ 2 * b.count 2+b.count 3 - 4)
   (hX₀ : 4+u₁ + u₂ ≤ 2 * p - 2)
   (hsupB : 2 * p+(d - 2 * c.card)+8≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+26≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b2 : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c2 : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0≤ b_n2:=by
   have h1:=filter_le_filter (· ≠ 2) hu12_sub
   rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h1
   exact h1
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by omega⟩
 let b_m12:=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0);have hb_m12_eq : b_m12+(u₁ ::ₘ u₂ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu12_bn2
 have hb_m12_c4 : b_m12.count 4=b.count 4:=by
   rw [count_sub,count_cons_of_ne (by omega),count_cons_of_ne (by omega),
     Multiset.count_zero,Nat.sub_zero,count_filter_of_pos (p:=(· ≠ 2)) (by decide)]
 let b_rem:=b_m12.filter (· ≠ 4)
 have hsp_b4 : b_rem+Multiset.replicate (b.count 4) 4=b_m12:=by
   have h:=_b (m:=b_m12) 4
   rwa [hb_m12_c4] at h
 let c_rem:=c_n2.erase v;have hcrem_eq : v::ₘc_rem=c_n2:=cons_erase hv_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   have h1:=mem_of_le (le_trans (filter_le _ _) (sub_le_self _ _)) hx;rcases Multiset.mem_filter.mp h1 with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 rcases _S b_rem hbrem_ge3 with ⟨mB0,hmB0_le,hmB0_rem,hmB0_prop⟩;rcases _S c_rem hcrem_ge3 with ⟨mC,hmC_le,hmC_rem,hmC_prop⟩;let mB:=Multiset.replicate (b.count 4 - 4) ({4} : Multiset ℕ)+mB0;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 2 - u₁ - u₂;let Y₀ := 2 * p - 6+u₁ + u₂
 have hmB_join : mB.join=Multiset.replicate (b.count 4 - 4) 4+mB0.join:=by
   dsimp only [mB];rw [join_add,_a2]
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht => by
   rcases mem_add.mp ht with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;simp
   · exact _a (fun x hx => by have:=(hmB0_prop t h0).2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2 y hy;omega)
 have hstepB : ∀ t ∈ mB,wF t≤ 4 * b.count 2+17:=fun t ht => by
   rcases mem_add.mp ht with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;dsimp only [wF];simp
   · rcases hmB0_prop t h0 with ⟨hc1,hc2t,hev,hge3⟩
     have ht_le : t≤ b_rem:=le_trans (by
       have h:=cons_erase h0;rw [← h,join_cons];exact le_add_right _ _) hmB0_le
     have ht_le_b : t≤ b:=le_trans ht_le (le_trans (filter_le _ _)
       (le_trans (sub_le_self _ _) (filter_le _ _)))
     have ht_ne4 : ∀ x ∈ t,x≠ 4:=fun x hx => (Multiset.mem_filter.mp (mem_of_le ht_le hx)).2
     by_cases h1 : t.card=1
     · rcases card_eq_one.mp h1 with ⟨x,rfl⟩
       have hx3:=hge3 x (by simp);have hx4:=ht_ne4 x (by simp)
       have hxev : 2 ∣ x:=by simpa using hev
       have hxb : x ∈ b:=mem_of_le ht_le_b (by simp)
       have hle5:=_D hxb (by omega)
       have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
         (_d (Multiset.mem_filter.mpr ⟨hxb,by omega⟩))
       dsimp only [wF];simp;clear * - hle5 hb5_pos hEb5_le hb2_ge2 hb3_le8;omega
     · have h2t : t.card=2:=by omega
       rcases card_eq_two.mp h2t with ⟨x₁,x₂,rfl⟩
       have h13:=hge3 x₁ (by simp);have h23:=hge3 x₂ (by simp)
       have h14:=ht_ne4 x₁ (by simp);have h24:=ht_ne4 x₂ (by simp)
       have hx1b : x₁ ∈ b:=mem_of_le ht_le_b (by simp)
       have hx2b : x₂ ∈ b:=mem_of_le ht_le_b (by simp)
       dsimp only [wF];simp only [insert_eq_cons,sum_cons,sum_singleton,card_cons,Multiset.card_singleton]
       by_cases h15 : 5≤ x₁
       · by_cases h25 : 5≤ x₂
         · have ht_le_b' : x₁ ::ₘ x₂ ::ₘ 0≤ b:=by simpa [insert_eq_cons] using ht_le_b
           have hle2:=_L ht_le_b' h15 h25
           have hb5_ge2 : 2≤ (b.filter (5≤ ·)).card:=by
             have hf:=filter_le_filter (5≤ ·) ht_le_b';rw [filter_cons_of_pos _ h15,filter_cons_of_pos _ h25,filter_zero] at hf;have:=card_le_card hf;simp at this;exact this
           clear * - hle2 hb5_ge2 hEb5_le hb2_ge2 hb3_le8;omega
         · have hle1:=_D hx1b h15
           have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
             (_d (Multiset.mem_filter.mpr ⟨hx1b,h15⟩))
           clear * - hle1 hb5_pos hEb5_le hb2_ge2 hb3_le8 h23 h24 h25;omega
       · by_cases h25 : 5≤ x₂
         · have hle2:=_D hx2b h25
           have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
             (_d (Multiset.mem_filter.mpr ⟨hx2b,h25⟩))
           clear * - hle2 hb5_pos hEb5_le hb2_ge2 hb3_le8 h13 h14 h15;omega
         · clear * - h13 h14 h15 h23 h24 h25 hb2_ge2;omega
 have hstepC : ∀ t ∈ mC,wF t≤ 4 * c.count 2 - 23:=fun t ht => by
   rcases hmC_prop t ht with ⟨_,hc2t,_,_⟩
   have ht_le : t≤ c:=le_trans (by
     have h:=cons_erase ht;rw [← h,join_cons];exact le_add_right _ _)
     (le_trans hmC_le (le_trans (erase_le _ _) (filter_le _ _)))
   have hrem : 2 * (c - t).card≤ (c - t).sum :=
     _a (fun y hy => hc2 y (mem_of_le (sub_le_self _ _) hy))
   have hadd : (c - t)+t=c:=tsub_add_cancel_of_le ht_le
   have hc_a : (c - t).card+t.card=c.card:=by
     have:=congrArg Multiset.card hadd;simp only [card_add] at this;exact this
   have hs_a : (c - t).sum+t.sum=d:=by
     have:=congrArg Multiset.sum hadd;simp only [sum_add,hcsum] at this;exact this
   have h2c : 2 * c.card≤ d:=hcsum ▸ _a hc2;dsimp only [wF];clear * - hc2t hrem hc_a hs_a h2c hEc2_le hc2_ge18;omega
 have hbn2_c : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsp_b2;simp only [card_add,card_replicate] at this;exact this
 have hbn2_s : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsp_b2;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hbm12_c : b_m12.card+2=b_n2.card:=by
   have:=congrArg Multiset.card hb_m12_eq;simp only [card_add,card_cons,card_zero] at this;exact this
 have hbm12_s : b_m12.sum+u₁ + u₂ = b_n2.sum:=by
   have:=congrArg Multiset.sum hb_m12_eq;simp only [sum_add,sum_cons,sum_zero] at this;omega
 have hbrem_c : b_rem.card+b.count 4=b_m12.card:=by
   have:=congrArg Multiset.card hsp_b4;simp only [card_add,card_replicate] at this;exact this
 have hbrem_s : b_rem.sum+4 * b.count 4=b_m12.sum:=by
   have:=congrArg Multiset.sum hsp_b4;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
 have hcn2_c : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsp_c2;simp only [card_add,card_replicate] at this;exact this
 have hcn2_s : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsp_c2;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hmB_w_lb : 4 * b.card≤ 4 * b.count 2+28+(mB.map wF).sum:=by
   rw [_g,hmB_join];simp only [sum_add,card_add,sum_replicate,card_replicate,smul_eq_mul];have hrem_eq : (b_rem - mB0.join)+mB0.join=b_rem:=tsub_add_cancel_of_le hmB0_le
   have hrc : (b_rem - mB0.join).card+mB0.join.card=b_rem.card:=by
     have:=congrArg Multiset.card hrem_eq;simp only [card_add] at this;exact this
   have h2j : 2 * mB0.join.card≤ mB0.join.sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le hmB0_le hx);omega)
   clear * - hrc h2j hmB0_rem hbn2_c hbm12_c hbrem_c hb4_ge4;omega
 have hmC_w_lb : 4 * c.card≤ 4 * c.count 2+(mC.map wF).sum+8:=by
   rw [_g];have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrc : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have h2j : 2 * mC.join.card≤ mC.join.sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le hmC_le hy);omega)
   clear * - hrc h2j hmC_rem hcn2_c;omega
 have hmB_d_ub : (mB.map dF).sum+u₁ + u₂ ≤ (d - 2 * b.card)+4:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;rw [hmB_join] at hdB;simp only [sum_add,card_add,sum_replicate,card_replicate,smul_eq_mul] at hdB;have hrem_eq : (b_rem - mB0.join)+mB0.join=b_rem:=tsub_add_cancel_of_le hmB0_le
   have hrc : (b_rem - mB0.join).card+mB0.join.card=b_rem.card:=by
     have:=congrArg Multiset.card hrem_eq;simp only [card_add] at this;exact this
   have hrs : (b_rem - mB0.join).sum+mB0.join.sum=b_rem.sum:=by
     have:=congrArg Multiset.sum hrem_eq;simp only [sum_add] at this;exact this
   have h2r : 2 * (b_rem - mB0.join).card≤ (b_rem - mB0.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   have h2b : 2 * b.card≤ d:=hbsum ▸ _a hb2;clear * - hdB hrc hrs h2r hbn2_c hbn2_s hbm12_c hbm12_s hbrem_c hbrem_s hb4_ge4 h2b;omega
 have hmC_d_ub : (mC.map dF).sum≤ d - 2 * c.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrc : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrs : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   have h2c : 2 * c.card≤ d:=hcsum ▸ _a hc2;clear * - hdC hrc hrs h2r hcn2_c hcn2_s h2c hv3;omega
 rcases _ag mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2+20) 4 (4 * c.count 2 - 20)
     (by clear * - hb2_ge2;omega) (by clear * - hc2_ge18;omega)
     (by dsimp only [X₀];clear * - hX₀ hp5;omega) (by dsimp only [Y₀];clear * - hp5 hu1_3 hu2_3;omega)
     hstepB (fun t ht => by have:=hstepC t ht;clear * - this hc2_ge18;omega)
     (by dsimp only [X₀];clear * - hmB_w_lb hmC_d_ub hsupB hu1_3 hu2_3 hp5;omega)
     (by dsimp only [Y₀];clear * - hmC_w_lb hmB_d_ub hsupC hu1_3 hu2_3 hp5 hc2_ge18;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t
 have hS_ev : 2 ∣ S.join.sum:=_p S (fun t ht => by
   rcases mem_add.mp (mem_of_le hS_le ht) with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;decide
   · exact (hmB0_prop t h0).2.2.1)
 have hSc_ev : 2 ∣ Sc.join.sum:=_p Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu1_3 hu2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp5;omega
 rcases _aV hb2_ge2 hX_even (by dsimp only [X];clear * - hLX;omega) (by dsimp only [X];clear * - hUX;omega) with ⟨kb,k4,hkb_le,hk4_le,h46⟩
 let kc:=(Y+2 * k4) / 4
 have hkc_div : 4 * kc=Y+2 * k4:=by
   dsimp only [kc];clear * - hXY_eq h46 hp5;omega
 have hkc_b : 1≤ kc∧kc≤ c.count 2 - 3:=by
   dsimp only [Y] at hkc_div;clear * - hkc_div hLY hUY hk4_le hc2_ge18;omega
 have hS_join_le : S.join≤ Multiset.replicate (b.count 4 - 4) 4+b_rem:=by
   exact le_trans (_k hS_le) (by rw [hmB_join];exact add_le_add le_rfl hmB0_le)
 have hSc_join_le : Sc.join≤ c_rem:=le_trans (_k hSc_le) hmC_le
 have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate k4 4+Multiset.replicate kb 2))≤ b:=by
   have h1 : S.join+Multiset.replicate k4 4≤ b_m12:=by
     have ha:=add_le_add hS_join_le ((replicate_le_replicate 4).mpr hk4_le)
     have heq : Multiset.replicate (b.count 4 - 4) 4+b_rem+Multiset.replicate 4 4=b_m12:=by
       rw [← hsp_b4];rw [add_right_comm,← replicate_add,Nat.sub_add_cancel hb4_ge4,add_comm]
     rwa [heq] at ha
   have h2 : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate k4 4)≤ b_n2:=by
     have ha:=add_le_add h1 (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hb_m12_eq] at ha
     have heq : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate k4 4) =
         S.join+Multiset.replicate k4 4+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
     rwa [heq]
   have h3:=add_le_add h2 ((replicate_le_replicate 2).mpr hkb_le);rw [hsp_b2] at h3;simpa [cons_add] using h3
 have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
   have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
   have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge18;omega))
   rw [hsp_c2] at h3;simpa [cons_add] using h3
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
   mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
 have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
   rw [← count_pos,count_sub,count_cons_of_ne (by omega),
     count_add,hSc_no2,count_replicate_self];clear * - hkc_b hc2_ge18;omega
 exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
   (by simp only [card_add,card_cons,card_replicate]
       clear * - hXY_eq h46 hkc_div hp5;omega)
   (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
       dsimp only [X,Y,X₀,Y₀] at hLX hLY h46 hkc_div hXY_eq
       clear * - hLX hLY hX₀ hSw hSd hScw hScd h46 hkc_div hXY_eq hu1_3 hu2_3 hp5;omega)
   (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

private lemma _b9 {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c)
   (hb2_ge2 : 2≤ b.count 2) (hb3_le8 : b.count 3≤ 8) (hb4_ge4 : 4≤ b.count 4)
   (hc2_ge18 : 18≤ c.count 2)
   (hEc2_le : d - 2 * c.card≤ 22)
   (hEb5_le : (b.filter (5≤ ·)).card+((b.filter (5≤ ·)).map (· - 5)).sum≤ 2 * b.count 2+b.count 3 - 4)
   (hX₀ : 4+u₁ ≤ 2 * p - 4+v)
   (hY₀ : 4+v≤ 2 * p - 8+u₁)
   (hsupB : 2 * p+(d - 2 * c.card)+8≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+26≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b2 : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c2 : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0≤ b_n2:=by
   have h1:=filter_le_filter (· ≠ 2) hu12_sub
   rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h1
   exact h1
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by omega⟩
 let b_m12:=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0);have hb_m12_eq : b_m12+(u₁ ::ₘ u₂ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu12_bn2
 have hb_m12_c4 : b_m12.count 4=b.count 4:=by
   rw [count_sub,count_cons_of_ne (by omega),count_cons_of_ne (by omega),
     Multiset.count_zero,Nat.sub_zero,count_filter_of_pos (p:=(· ≠ 2)) (by decide)]
 let b_rem:=b_m12.filter (· ≠ 4)
 have hsp_b4 : b_rem+Multiset.replicate (b.count 4) 4=b_m12:=by
   have h:=_b (m:=b_m12) 4
   rwa [hb_m12_c4] at h
 let c_rem:=c_n2.erase v;have hcrem_eq : v::ₘc_rem=c_n2:=cons_erase hv_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   have h1:=mem_of_le (le_trans (filter_le _ _) (sub_le_self _ _)) hx;rcases Multiset.mem_filter.mp h1 with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 rcases _S b_rem hbrem_ge3 with ⟨mB0,hmB0_le,hmB0_rem,hmB0_prop⟩;rcases _S c_rem hcrem_ge3 with ⟨mC,hmC_le,hmC_rem,hmC_prop⟩;let mB:=Multiset.replicate (b.count 4 - 4) ({4} : Multiset ℕ)+mB0;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 4+v - u₁;let Y₀ := 2 * p - 8+u₁ - v
 have hmB_join : mB.join=Multiset.replicate (b.count 4 - 4) 4+mB0.join:=by
   dsimp only [mB];rw [join_add,_a2]
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht => by
   rcases mem_add.mp ht with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;simp
   · exact _a (fun x hx => by have:=(hmB0_prop t h0).2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2 y hy;omega)
 have hstepB : ∀ t ∈ mB,wF t≤ 4 * b.count 2+17:=fun t ht => by
   rcases mem_add.mp ht with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;dsimp only [wF];simp
   · rcases hmB0_prop t h0 with ⟨hc1,hc2t,hev,hge3⟩
     have ht_le : t≤ b_rem:=le_trans (by
       have h:=cons_erase h0;rw [← h,join_cons];exact le_add_right _ _) hmB0_le
     have ht_le_b : t≤ b:=le_trans ht_le (le_trans (filter_le _ _)
       (le_trans (sub_le_self _ _) (filter_le _ _)))
     have ht_ne4 : ∀ x ∈ t,x≠ 4:=fun x hx => (Multiset.mem_filter.mp (mem_of_le ht_le hx)).2
     by_cases h1 : t.card=1
     · rcases card_eq_one.mp h1 with ⟨x,rfl⟩
       have hx3:=hge3 x (by simp);have hx4:=ht_ne4 x (by simp)
       have hxev : 2 ∣ x:=by simpa using hev
       have hxb : x ∈ b:=mem_of_le ht_le_b (by simp)
       have hle5:=_D hxb (by omega)
       have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
         (_d (Multiset.mem_filter.mpr ⟨hxb,by omega⟩))
       dsimp only [wF];simp;clear * - hle5 hb5_pos hEb5_le hb2_ge2 hb3_le8;omega
     · have h2t : t.card=2:=by omega
       rcases card_eq_two.mp h2t with ⟨x₁,x₂,rfl⟩
       have h13:=hge3 x₁ (by simp);have h23:=hge3 x₂ (by simp)
       have h14:=ht_ne4 x₁ (by simp);have h24:=ht_ne4 x₂ (by simp)
       have hx1b : x₁ ∈ b:=mem_of_le ht_le_b (by simp)
       have hx2b : x₂ ∈ b:=mem_of_le ht_le_b (by simp)
       dsimp only [wF];simp only [insert_eq_cons,sum_cons,sum_singleton,card_cons,Multiset.card_singleton]
       by_cases h15 : 5≤ x₁
       · by_cases h25 : 5≤ x₂
         · have ht_le_b' : x₁ ::ₘ x₂ ::ₘ 0≤ b:=by simpa [insert_eq_cons] using ht_le_b
           have hle2:=_L ht_le_b' h15 h25
           have hb5_ge2 : 2≤ (b.filter (5≤ ·)).card:=by
             have hf:=filter_le_filter (5≤ ·) ht_le_b';rw [filter_cons_of_pos _ h15,filter_cons_of_pos _ h25,filter_zero] at hf;have:=card_le_card hf;simp at this;exact this
           clear * - hle2 hb5_ge2 hEb5_le hb2_ge2 hb3_le8;omega
         · have hle1:=_D hx1b h15
           have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
             (_d (Multiset.mem_filter.mpr ⟨hx1b,h15⟩))
           clear * - hle1 hb5_pos hEb5_le hb2_ge2 hb3_le8 h23 h24 h25;omega
       · by_cases h25 : 5≤ x₂
         · have hle2:=_D hx2b h25
           have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
             (_d (Multiset.mem_filter.mpr ⟨hx2b,h25⟩))
           clear * - hle2 hb5_pos hEb5_le hb2_ge2 hb3_le8 h13 h14 h15;omega
         · clear * - h13 h14 h15 h23 h24 h25 hb2_ge2;omega
 have hstepC : ∀ t ∈ mC,wF t≤ 4 * c.count 2 - 23:=fun t ht => by
   rcases hmC_prop t ht with ⟨_,hc2t,_,_⟩
   have ht_le : t≤ c:=le_trans (by
     have h:=cons_erase ht;rw [← h,join_cons];exact le_add_right _ _)
     (le_trans hmC_le (le_trans (erase_le _ _) (filter_le _ _)))
   have hrem : 2 * (c - t).card≤ (c - t).sum :=
     _a (fun y hy => hc2 y (mem_of_le (sub_le_self _ _) hy))
   have hadd : (c - t)+t=c:=tsub_add_cancel_of_le ht_le
   have hc_a : (c - t).card+t.card=c.card:=by
     have:=congrArg Multiset.card hadd;simp only [card_add] at this;exact this
   have hs_a : (c - t).sum+t.sum=d:=by
     have:=congrArg Multiset.sum hadd;simp only [sum_add,hcsum] at this;exact this
   have h2c : 2 * c.card≤ d:=hcsum ▸ _a hc2;dsimp only [wF];clear * - hc2t hrem hc_a hs_a h2c hEc2_le hc2_ge18;omega
 have hbn2_c : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsp_b2;simp only [card_add,card_replicate] at this;exact this
 have hbn2_s : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsp_b2;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hbm12_c : b_m12.card+2=b_n2.card:=by
   have:=congrArg Multiset.card hb_m12_eq;simp only [card_add,card_cons,card_zero] at this;exact this
 have hbm12_s : b_m12.sum+u₁ + u₂ = b_n2.sum:=by
   have:=congrArg Multiset.sum hb_m12_eq;simp only [sum_add,sum_cons,sum_zero] at this;omega
 have hbrem_c : b_rem.card+b.count 4=b_m12.card:=by
   have:=congrArg Multiset.card hsp_b4;simp only [card_add,card_replicate] at this;exact this
 have hbrem_s : b_rem.sum+4 * b.count 4=b_m12.sum:=by
   have:=congrArg Multiset.sum hsp_b4;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
 have hcn2_c : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsp_c2;simp only [card_add,card_replicate] at this;exact this
 have hcn2_s : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsp_c2;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hmB_w_lb : 4 * b.card≤ 4 * b.count 2+28+(mB.map wF).sum:=by
   rw [_g,hmB_join];simp only [sum_add,card_add,sum_replicate,card_replicate,smul_eq_mul];have hrem_eq : (b_rem - mB0.join)+mB0.join=b_rem:=tsub_add_cancel_of_le hmB0_le
   have hrc : (b_rem - mB0.join).card+mB0.join.card=b_rem.card:=by
     have:=congrArg Multiset.card hrem_eq;simp only [card_add] at this;exact this
   have h2j : 2 * mB0.join.card≤ mB0.join.sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le hmB0_le hx);omega)
   clear * - hrc h2j hmB0_rem hbn2_c hbm12_c hbrem_c hb4_ge4;omega
 have hmC_w_lb : 4 * c.card≤ 4 * c.count 2+(mC.map wF).sum+8:=by
   rw [_g];have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrc : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have h2j : 2 * mC.join.card≤ mC.join.sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le hmC_le hy);omega)
   clear * - hrc h2j hmC_rem hcn2_c;omega
 have hmB_d_ub : (mB.map dF).sum+u₁ + u₂ ≤ (d - 2 * b.card)+4:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;rw [hmB_join] at hdB;simp only [sum_add,card_add,sum_replicate,card_replicate,smul_eq_mul] at hdB;have hrem_eq : (b_rem - mB0.join)+mB0.join=b_rem:=tsub_add_cancel_of_le hmB0_le
   have hrc : (b_rem - mB0.join).card+mB0.join.card=b_rem.card:=by
     have:=congrArg Multiset.card hrem_eq;simp only [card_add] at this;exact this
   have hrs : (b_rem - mB0.join).sum+mB0.join.sum=b_rem.sum:=by
     have:=congrArg Multiset.sum hrem_eq;simp only [sum_add] at this;exact this
   have h2r : 2 * (b_rem - mB0.join).card≤ (b_rem - mB0.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   have h2b : 2 * b.card≤ d:=hbsum ▸ _a hb2;clear * - hdB hrc hrs h2r hbn2_c hbn2_s hbm12_c hbm12_s hbrem_c hbrem_s hb4_ge4 h2b;omega
 have hmC_d_ub : (mC.map dF).sum+v≤ (d - 2 * c.card)+2:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrc : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrs : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   have h2c : 2 * c.card≤ d:=hcsum ▸ _a hc2;clear * - hdC hrc hrs h2r hcn2_c hcn2_s h2c hv3;omega
 rcases _ag mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2+20) 4 (4 * c.count 2 - 20)
     (by clear * - hb2_ge2;omega) (by clear * - hc2_ge18;omega)
     (by dsimp only [X₀];clear * - hX₀ hp5;omega) (by dsimp only [Y₀];clear * - hY₀ hp5;omega)
     hstepB (fun t ht => by have:=hstepC t ht;clear * - this hc2_ge18;omega)
     (by dsimp only [X₀];clear * - hmB_w_lb hmC_d_ub hsupB hu1_3 hv3 hp5;omega)
     (by dsimp only [Y₀];clear * - hmC_w_lb hmB_d_ub hsupC hu1_3 hu2_3 hv3 hp5 hc2_ge18;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t
 have hS_ev : 2 ∣ S.join.sum:=_p S (fun t ht => by
   rcases mem_add.mp (mem_of_le hS_le ht) with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;decide
   · exact (hmB0_prop t h0).2.2.1)
 have hSc_ev : 2 ∣ Sc.join.sum:=_p Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 3):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hp5 hu1_3 hv3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hv_odd hu1_3 hv3 hp5;omega
 rcases _aV hb2_ge2 hX_even (by dsimp only [X];clear * - hLX;omega) (by dsimp only [X];clear * - hUX;omega) with ⟨kb,k4,hkb_le,hk4_le,h46⟩
 let kc:=(Y+2 * k4) / 4
 have hkc_div : 4 * kc=Y+2 * k4:=by
   dsimp only [kc];clear * - hXY_eq h46 hp5;omega
 have hkc_b : 1≤ kc∧kc+2≤ c.count 2 - 1:=by
   dsimp only [Y] at hkc_div;clear * - hkc_div hLY hUY hk4_le hc2_ge18;omega
 have hS_join_le : S.join≤ Multiset.replicate (b.count 4 - 4) 4+b_rem:=by
   exact le_trans (_k hS_le) (by rw [hmB_join];exact add_le_add le_rfl hmB0_le)
 have hSc_join_le : Sc.join≤ c_rem:=le_trans (_k hSc_le) hmC_le
 have hb_sub : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate k4 4+Multiset.replicate kb 2)≤ b:=by
   have h1 : S.join+Multiset.replicate k4 4≤ b_m12:=by
     have ha:=add_le_add hS_join_le ((replicate_le_replicate 4).mpr hk4_le)
     have heq : Multiset.replicate (b.count 4 - 4) 4+b_rem+Multiset.replicate 4 4=b_m12:=by
       rw [← hsp_b4];rw [add_right_comm,← replicate_add,Nat.sub_add_cancel hb4_ge4,add_comm]
     rwa [heq] at ha
   have h2 : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate k4 4)≤ b_n2:=by
     have ha:=add_le_add h1 (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hb_m12_eq] at ha
     have heq : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate k4 4) =
         S.join+Multiset.replicate k4 4+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
     rwa [heq]
   have h3:=add_le_add h2 ((replicate_le_replicate 2).mpr hkb_le);rw [hsp_b2] at h3;simpa [cons_add] using h3
 have hc_sub : 2::ₘ2::ₘ(v::ₘ(Sc.join+Multiset.replicate kc 2))≤ c:=by
   have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
   have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc+2≤ c.count 2 by clear * - hkc_b hc2_ge18;omega))
   rw [hsp_c2] at h3
   have heq : 2::ₘ2::ₘ(v::ₘ(Sc.join+Multiset.replicate kc 2)) =
       (v::ₘSc.join)+Multiset.replicate (kc+2) 2:=by
     simp only [replicate_succ,← singleton_add];abel
   rwa [heq]
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 have h2_c1 : 2 ∈ v::ₘ(Sc.join+Multiset.replicate kc 2) :=
   mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩)))
 have h2_c2 : 2 ∈ c - (2::ₘ2::ₘ(v::ₘ(Sc.join+Multiset.replicate kc 2))):=by
   rw [← count_pos,count_sub,Multiset.count_cons_self,Multiset.count_cons_self,
     count_cons_of_ne (by omega),count_add,hSc_no2,count_replicate_self]
   clear * - hkc_b hc2_ge18;omega
 exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   hu1_odd hu1_3 hu2_odd hu2_3 hb_sub hc_sub (by simp)
   (by simp only [card_add,card_cons,card_replicate]
       clear * - hXY_eq h46 hkc_div hp5;omega)
   (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
       dsimp only [X,Y,X₀,Y₀] at hLX hLY h46 hkc_div hXY_eq
       clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd h46 hkc_div hXY_eq hu1_3 hv3 hp5;omega)
   (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

private lemma _b7 {d p q s v : ℕ} {b c : Multiset ℕ}
   (hp11 : 11≤ p) (hq11 : 11≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v) (hv_mem : v ∈ c)
   (hb2_eq1 : b.count 2=1) (hb3_ge4 : 4≤ b.count 3) (hb4_ge18 : 18≤ b.count 4)
   (hc2_ge50 : 50≤ c.count 2)
   (hEc2_le : d - 2 * c.card≤ 6)
   (hEb5_le : (b.filter (5≤ ·)).card+((b.filter (5≤ ·)).map (· - 5)).sum≤ 6)
   (hsupB : 2 * p+(d - 2 * c.card)+20≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+36≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2)
 have hsp_b2 : b_n2+Multiset.replicate 1 2=b:=by
   have h:=_b (m:=b) 2;rwa [hb2_eq1] at h
 have hsp_c2 : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hbn2_c3 : b_n2.count 3=b.count 3:=count_filter_of_pos (p:=(· ≠ 2)) (by decide)
 have hrep4_3 : Multiset.replicate 4 3≤ b_n2 :=
   (le_count_iff_replicate_le).mp (by rw [hbn2_c3];exact hb3_ge4)
 let b_m3:=b_n2 - Multiset.replicate 4 3;have hbm3_eq : b_m3+Multiset.replicate 4 3=b_n2:=tsub_add_cancel_of_le hrep4_3
 have hbm3_c4 : b_m3.count 4=b.count 4:=by
   dsimp only [b_m3,b_n2]
   rw [count_sub,count_replicate,if_neg (by decide : (3 : ℕ)≠ 4),Nat.sub_zero,
     count_filter_of_pos (p:=(· ≠ 2)) (by decide)]
 let b_rem:=b_m3.filter (· ≠ 4)
 have hsp_b4 : b_rem+Multiset.replicate (b.count 4) 4=b_m3:=by
   have h:=_b (m:=b_m3) 4;rwa [hbm3_c4] at h
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by omega⟩
 let c_rem:=c_n2.erase v;have hcrem_eq : v::ₘc_rem=c_n2:=cons_erase hv_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   have h1:=mem_of_le (le_trans (filter_le _ _) (sub_le_self _ _)) hx;rcases Multiset.mem_filter.mp h1 with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 rcases _S b_rem hbrem_ge3 with ⟨mB0,hmB0_le,hmB0_rem,hmB0_prop⟩;rcases _S c_rem hcrem_ge3 with ⟨mC,hmC_le,hmC_rem,hmC_prop⟩;let mB:=Multiset.replicate (b.count 4 - 6) ({4} : Multiset ℕ)+mB0;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card
 have hmB_join : mB.join=Multiset.replicate (b.count 4 - 6) 4+mB0.join:=by
   dsimp only [mB];rw [join_add,_a2]
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht => by
   rcases mem_add.mp ht with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;simp
   · exact _a (fun x hx => by have:=(hmB0_prop t h0).2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2 y hy;omega)
 have hstepB : ∀ t ∈ mB,wF t≤ 23:=fun t ht => by
   rcases mem_add.mp ht with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;dsimp only [wF];simp
   · rcases hmB0_prop t h0 with ⟨hc1,hc2t,hev,hge3⟩
     have ht_le : t≤ b_rem:=le_trans (by
       have h:=cons_erase h0;rw [← h,join_cons];exact le_add_right _ _) hmB0_le
     have ht_le_b : t≤ b:=le_trans ht_le (le_trans (filter_le _ _)
       (le_trans (sub_le_self _ _) (filter_le _ _)))
     have ht_ne4 : ∀ x ∈ t,x≠ 4:=fun x hx => (Multiset.mem_filter.mp (mem_of_le ht_le hx)).2
     by_cases h1 : t.card=1
     · rcases card_eq_one.mp h1 with ⟨x,rfl⟩
       have hx3:=hge3 x (by simp);have hx4:=ht_ne4 x (by simp)
       have hxev : 2 ∣ x:=by simpa using hev
       have hxb : x ∈ b:=mem_of_le ht_le_b (show x ∈ ({x} : Multiset ℕ) by simp)
       have hle5:=_D hxb (by omega)
       dsimp only [wF];simp;clear * - hle5 hEb5_le;omega
     · have h2t : t.card=2:=by omega
       rcases card_eq_two.mp h2t with ⟨x₁,x₂,rfl⟩
       have h13:=hge3 x₁ (by simp);have h23:=hge3 x₂ (by simp)
       have h14:=ht_ne4 x₁ (by simp);have h24:=ht_ne4 x₂ (by simp)
       have hx1b : x₁ ∈ b:=mem_of_le ht_le_b (by simp)
       have hx2b : x₂ ∈ b:=mem_of_le ht_le_b (by simp)
       dsimp only [wF];simp only [insert_eq_cons,sum_cons,sum_singleton,card_cons,Multiset.card_singleton]
       by_cases h15 : 5≤ x₁
       · by_cases h25 : 5≤ x₂
         · have ht_le_b' : x₁ ::ₘ x₂ ::ₘ 0≤ b:=by simpa [insert_eq_cons] using ht_le_b
           have hle2:=_L ht_le_b' h15 h25;clear * - hle2 hEb5_le;omega
         · have hle1:=_D hx1b h15;clear * - hle1 hEb5_le h23 h24 h25;omega
       · by_cases h25 : 5≤ x₂
         · have hle2:=_D hx2b h25;clear * - hle2 hEb5_le h13 h14 h15;omega
         · clear * - h13 h14 h15 h23 h24 h25;omega
 have hstepC : ∀ t ∈ mC,wF t≤ 4 * c.count 2 - 31:=fun t ht => by
   rcases hmC_prop t ht with ⟨_,hc2t,_,_⟩
   have ht_le : t≤ c:=le_trans (by
     have h:=cons_erase ht;rw [← h,join_cons];exact le_add_right _ _)
     (le_trans hmC_le (le_trans (erase_le _ _) (filter_le _ _)))
   have hrem : 2 * (c - t).card≤ (c - t).sum :=
     _a (fun y hy => hc2 y (mem_of_le (sub_le_self _ _) hy))
   have hadd : (c - t)+t=c:=tsub_add_cancel_of_le ht_le
   have hc_a : (c - t).card+t.card=c.card:=by
     have:=congrArg Multiset.card hadd;simp only [card_add] at this;exact this
   have hs_a : (c - t).sum+t.sum=d:=by
     have:=congrArg Multiset.sum hadd;simp only [sum_add,hcsum] at this;exact this
   have h2c : 2 * c.card≤ d:=hcsum ▸ _a hc2;dsimp only [wF];clear * - hc2t hrem hc_a hs_a h2c hEc2_le hc2_ge50;omega
 have hbn2_c : b_n2.card+1=b.card:=by
   have:=congrArg Multiset.card hsp_b2;simp only [card_add,card_replicate] at this;exact this
 have hbn2_s : b_n2.sum+2=d:=by
   have:=congrArg Multiset.sum hsp_b2;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hbm3_c : b_m3.card+4=b_n2.card:=by
   have:=congrArg Multiset.card hbm3_eq;simp only [card_add,card_replicate] at this;exact this
 have hbm3_s : b_m3.sum+12=b_n2.sum:=by
   have:=congrArg Multiset.sum hbm3_eq;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
 have hbrem_c : b_rem.card+b.count 4=b_m3.card:=by
   have:=congrArg Multiset.card hsp_b4;simp only [card_add,card_replicate] at this;exact this
 have hbrem_s : b_rem.sum+4 * b.count 4=b_m3.sum:=by
   have:=congrArg Multiset.sum hsp_b4;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
 have hcn2_c : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsp_c2;simp only [card_add,card_replicate] at this;exact this
 have hcn2_s : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsp_c2;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hmB_w_lb : 4 * b.card≤ 36+(mB.map wF).sum+12:=by
   rw [_g,hmB_join];simp only [sum_add,card_add,sum_replicate,card_replicate,smul_eq_mul];have hrem_eq : (b_rem - mB0.join)+mB0.join=b_rem:=tsub_add_cancel_of_le hmB0_le
   have hrc : (b_rem - mB0.join).card+mB0.join.card=b_rem.card:=by
     have:=congrArg Multiset.card hrem_eq;simp only [card_add] at this;exact this
   have h2j : 2 * mB0.join.card≤ mB0.join.sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le hmB0_le hx);omega)
   clear * - hrc h2j hmB0_rem hbn2_c hbm3_c hbrem_c hb4_ge18;omega
 have hmC_w_lb : 4 * c.card≤ 4 * c.count 2+(mC.map wF).sum+8:=by
   rw [_g];have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrc : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have h2j : 2 * mC.join.card≤ mC.join.sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le hmC_le hy);omega)
   clear * - hrc h2j hmC_rem hcn2_c;omega
 have hmB_d_ub : (mB.map dF).sum≤ d - 2 * b.card:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;rw [hmB_join] at hdB;simp only [sum_add,card_add,sum_replicate,card_replicate,smul_eq_mul] at hdB;have hrem_eq : (b_rem - mB0.join)+mB0.join=b_rem:=tsub_add_cancel_of_le hmB0_le
   have hrc : (b_rem - mB0.join).card+mB0.join.card=b_rem.card:=by
     have:=congrArg Multiset.card hrem_eq;simp only [card_add] at this;exact this
   have hrs : (b_rem - mB0.join).sum+mB0.join.sum=b_rem.sum:=by
     have:=congrArg Multiset.sum hrem_eq;simp only [sum_add] at this;exact this
   have h2r : 2 * (b_rem - mB0.join).card≤ (b_rem - mB0.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   have h2b : 2 * b.card≤ d:=hbsum ▸ _a hb2;clear * - hdB hrc hrs h2r hbn2_c hbn2_s hbm3_c hbm3_s hbrem_c hbrem_s hb4_ge18 h2b;omega
 have hmC_d_ub : (mC.map dF).sum≤ d - 2 * c.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrc : (c_rem - mC.join).card+mC.join.card+1=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
   have hrs : (c_rem - mC.join).sum+mC.join.sum+v=c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons] at h1 h2;clear * - h1 h2;omega
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   have h2c : 2 * c.card≤ d:=hcsum ▸ _a hc2;clear * - hdC hrc hrs h2r hcn2_c hcn2_s h2c hv3;omega
 rcases _ag mB mC wF dF wF dF (2 * p - 8) (2 * p) 14 36 4 (4 * c.count 2 - 28)
     (by omega) (by clear * - hc2_ge50;omega)
     (by clear * - hp11;omega) (by clear * - hp11;omega)
     hstepB (fun t ht => by have:=hstepC t ht;clear * - this hc2_ge50;omega)
     (by clear * - hmB_w_lb hmC_d_ub hsupB hp11;omega)
     (by clear * - hmC_w_lb hmB_d_ub hsupC hp11 hc2_ge50;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t
 have hS_ev : 2 ∣ S.join.sum:=_p S (fun t ht => by
   rcases mem_add.mp (mem_of_le hS_le ht) with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;decide
   · exact (hmB0_prop t h0).2.2.1)
 have hSc_ev : 2 ∣ Sc.join.sum:=_p Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=(2 * p - 8)+(Sc.map dF).sum - (S.map wF).sum;let Y:=2 * p+(S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y];clear * - hLX hLY hSw hSd hScw hScd hp11;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X];clear * - hLX hSw hScd hks hksc hp11;omega
 rcases _bz hX_even (by dsimp only [X];clear * - hLX;omega) (by dsimp only [X];clear * - hUX;omega) with ⟨kb,k3,k4,hkb_le,hk3_02,hk4_le,h456⟩
 let kc:=(Y+k3+2 * k4) / 4
 have hkc_div : 4 * kc=Y+k3+2 * k4:=by
   dsimp only [kc];clear * - hXY_eq h456 hk3_02 hp11;omega
 have hkc_b : 1≤ kc∧kc≤ c.count 2 - 3:=by
   dsimp only [Y] at hkc_div;clear * - hkc_div hLY hUY hk3_02 hk4_le hc2_ge50;omega
 have hS_join_le : S.join≤ Multiset.replicate (b.count 4 - 6) 4+b_rem:=by
   exact le_trans (_k hS_le) (by rw [hmB_join];exact add_le_add le_rfl hmB0_le)
 have hSc_join_le : Sc.join≤ c_rem:=le_trans (_k hSc_le) hmC_le
 have hb_sub : 3::ₘ(S.join+Multiset.replicate (k3+1) 3+Multiset.replicate k4 4+Multiset.replicate kb 2)≤ b:=by
   have h1 : S.join+Multiset.replicate k4 4≤ b_m3:=by
     have ha:=add_le_add hS_join_le ((replicate_le_replicate 4).mpr hk4_le)
     have heq : Multiset.replicate (b.count 4 - 6) 4+b_rem+Multiset.replicate 6 4=b_m3:=by
       rw [← hsp_b4];rw [add_right_comm,← replicate_add,Nat.sub_add_cancel (by omega),add_comm]
     rwa [heq] at ha
   have h2 : 3::ₘ(S.join+Multiset.replicate (k3+1) 3+Multiset.replicate k4 4)≤ b_n2:=by
     have ha:=add_le_add h1 ((replicate_le_replicate 3).mpr (show k3+2≤ 4 by rcases hk3_02 with rfl | rfl <;> omega))
     rw [hbm3_eq] at ha
     have heq : 3::ₘ(S.join+Multiset.replicate (k3+1) 3+Multiset.replicate k4 4) =
         S.join+Multiset.replicate k4 4+Multiset.replicate (k3+2) 3:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have h3:=add_le_add h2 ((replicate_le_replicate 2).mpr hkb_le);rw [hsp_b2] at h3;simpa [cons_add] using h3
 have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
   have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
   have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge50;omega))
   rw [hsp_c2] at h3;simpa [cons_add] using h3
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
   mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
 have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
   rw [← count_pos,count_sub,count_cons_of_ne (by omega),
     count_add,hSc_no2,count_replicate_self];clear * - hkc_b hc2_ge50;omega
 exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   (by decide) (by omega) hv_odd hv3 hb_sub hc_sub (_d h2_c1)
   (by simp only [card_add,card_replicate]
       clear * - hXY_eq h456 hkc_div hk3_02 hp11;omega)
   (by simp only [sum_add,sum_replicate,smul_eq_mul]
       dsimp only [X,Y] at hLX hLY h456 hkc_div hXY_eq
       clear * - hLX hLY hSw hSd hScw hScd h456 hkc_div hXY_eq hk3_02 hp11;omega)
   (Or.inl rfl) (Or.inr (Or.inr h2_c2))

private lemma _b6 {d p q s u v₁ v₂ : ℕ} {b c : Multiset ℕ}
   (hp6 : 6≤ p) (hq6 : 6≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu_odd : ¬ 2 ∣ u) (hu3 : 3≤ u) (hu_mem : u ∈ b)
   (hv1_odd : ¬ 2 ∣ v₁) (hv1_3 : 3≤ v₁)
   (hv2_odd : ¬ 2 ∣ v₂) (hv2_3 : 3≤ v₂)
   (hv12_sub : v₁ ::ₘ v₂ ::ₘ 0≤ c)
   (hb2_ge2 : 2≤ b.count 2) (hb3_le8 : b.count 3≤ 8) (hb4_ge4 : 4≤ b.count 4)
   (hc2_ge18 : 18≤ c.count 2)
   (hEc2_le : d - 2 * c.card≤ 22)
   (hEb5_le : (b.filter (5≤ ·)).card+((b.filter (5≤ ·)).map (· - 5)).sum≤ 2 * b.count 2+b.count 3 - 4)
   (hY₀ : 4+v₁ + v₂ ≤ 2 * p - 2)
   (hsupB : 2 * p+(d - 2 * c.card)+8≤ 4 * b.card)
   (hsupC : 2 * p+(d - 2 * b.card)+32≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b2 : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c2 : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hu_bn2 : u ∈ b_n2:=Multiset.mem_filter.mpr ⟨hu_mem,by omega⟩
 let b_mu:=b_n2.erase u;have hb_mu_eq : u::ₘb_mu=b_n2:=cons_erase hu_bn2
 have hb_mu_c4 : b_mu.count 4=b.count 4:=by
   rw [Multiset.count_erase_of_ne (by omega),count_filter_of_pos (p:=(· ≠ 2)) (by decide)]
 let b_rem:=b_mu.filter (· ≠ 4)
 have hsp_b4 : b_rem+Multiset.replicate (b.count 4) 4=b_mu:=by
   have h:=_b (m:=b_mu) 4;rwa [hb_mu_c4] at h
 have hv12_cn2 : v₁ ::ₘ v₂ ::ₘ 0≤ c_n2:=by
   have h1:=filter_le_filter (· ≠ 2) hv12_sub
   rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h1
   exact h1
 let c_rem:=c_n2 - (v₁ ::ₘ v₂ ::ₘ 0);have hcrem_eq : c_rem+(v₁ ::ₘ v₂ ::ₘ 0)=c_n2:=tsub_add_cancel_of_le hv12_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   have h1:=mem_of_le (le_trans (filter_le _ _) (erase_le _ _)) hx;rcases Multiset.mem_filter.mp h1 with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 rcases _S b_rem hbrem_ge3 with ⟨mB0,hmB0_le,hmB0_rem,hmB0_prop⟩;rcases _S c_rem hcrem_ge3 with ⟨mC,hmC_le,hmC_rem,hmC_prop⟩;let mB:=Multiset.replicate (b.count 4 - 4) ({4} : Multiset ℕ)+mB0;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 6+v₁ + v₂;let Y₀ := 2 * p - 2 - v₁ - v₂
 have hmB_join : mB.join=Multiset.replicate (b.count 4 - 4) 4+mB0.join:=by
   dsimp only [mB];rw [join_add,_a2]
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht => by
   rcases mem_add.mp ht with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;simp
   · exact _a (fun x hx => by have:=(hmB0_prop t h0).2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2 y hy;omega)
 have hstepB : ∀ t ∈ mB,wF t≤ 4 * b.count 2+17:=fun t ht => by
   rcases mem_add.mp ht with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;dsimp only [wF];simp
   · rcases hmB0_prop t h0 with ⟨hc1,hc2t,hev,hge3⟩
     have ht_le : t≤ b_rem:=le_trans (by
       have h:=cons_erase h0;rw [← h,join_cons];exact le_add_right _ _) hmB0_le
     have ht_le_b : t≤ b:=le_trans ht_le (le_trans (filter_le _ _)
       (le_trans (erase_le _ _) (filter_le _ _)))
     have ht_ne4 : ∀ x ∈ t,x≠ 4:=fun x hx => (Multiset.mem_filter.mp (mem_of_le ht_le hx)).2
     by_cases h1 : t.card=1
     · rcases card_eq_one.mp h1 with ⟨x,rfl⟩
       have hx3:=hge3 x (by simp);have hx4:=ht_ne4 x (by simp)
       have hxev : 2 ∣ x:=by simpa using hev
       have hxb : x ∈ b:=mem_of_le ht_le_b (by simp)
       have hle5:=_D hxb (by omega)
       have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
         (_d (Multiset.mem_filter.mpr ⟨hxb,by omega⟩))
       dsimp only [wF];simp;clear * - hle5 hb5_pos hEb5_le hb2_ge2 hb3_le8;omega
     · have h2t : t.card=2:=by omega
       rcases card_eq_two.mp h2t with ⟨x₁,x₂,rfl⟩
       have h13:=hge3 x₁ (by simp);have h23:=hge3 x₂ (by simp)
       have h14:=ht_ne4 x₁ (by simp);have h24:=ht_ne4 x₂ (by simp)
       have hx1b : x₁ ∈ b:=mem_of_le ht_le_b (by simp)
       have hx2b : x₂ ∈ b:=mem_of_le ht_le_b (by simp)
       dsimp only [wF];simp only [insert_eq_cons,sum_cons,sum_singleton,card_cons,Multiset.card_singleton]
       by_cases h15 : 5≤ x₁
       · by_cases h25 : 5≤ x₂
         · have ht_le_b' : x₁ ::ₘ x₂ ::ₘ 0≤ b:=by simpa [insert_eq_cons] using ht_le_b
           have hle2:=_L ht_le_b' h15 h25
           have hb5_ge2 : 2≤ (b.filter (5≤ ·)).card:=by
             have hf:=filter_le_filter (5≤ ·) ht_le_b';rw [filter_cons_of_pos _ h15,filter_cons_of_pos _ h25,filter_zero] at hf;have:=card_le_card hf;simp at this;exact this
           clear * - hle2 hb5_ge2 hEb5_le hb2_ge2 hb3_le8;omega
         · have hle1:=_D hx1b h15
           have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
             (_d (Multiset.mem_filter.mpr ⟨hx1b,h15⟩))
           clear * - hle1 hb5_pos hEb5_le hb2_ge2 hb3_le8 h23 h24 h25;omega
       · by_cases h25 : 5≤ x₂
         · have hle2:=_D hx2b h25
           have hb5_pos : 1≤ (b.filter (5≤ ·)).card:=Multiset.card_pos.mpr
             (_d (Multiset.mem_filter.mpr ⟨hx2b,h25⟩))
           clear * - hle2 hb5_pos hEb5_le hb2_ge2 hb3_le8 h13 h14 h15;omega
         · clear * - h13 h14 h15 h23 h24 h25 hb2_ge2;omega
 have hstepC : ∀ t ∈ mC,wF t≤ 4 * c.count 2 - 23:=fun t ht => by
   rcases hmC_prop t ht with ⟨_,hc2t,_,_⟩
   have ht_le : t≤ c:=le_trans (by
     have h:=cons_erase ht;rw [← h,join_cons];exact le_add_right _ _)
     (le_trans hmC_le (le_trans (sub_le_self _ _) (filter_le _ _)))
   have hrem : 2 * (c - t).card≤ (c - t).sum :=
     _a (fun y hy => hc2 y (mem_of_le (sub_le_self _ _) hy))
   have hadd : (c - t)+t=c:=tsub_add_cancel_of_le ht_le
   have hc_a : (c - t).card+t.card=c.card:=by
     have:=congrArg Multiset.card hadd;simp only [card_add] at this;exact this
   have hs_a : (c - t).sum+t.sum=d:=by
     have:=congrArg Multiset.sum hadd;simp only [sum_add,hcsum] at this;exact this
   have h2c : 2 * c.card≤ d:=hcsum ▸ _a hc2;dsimp only [wF];clear * - hc2t hrem hc_a hs_a h2c hEc2_le hc2_ge18;omega
 have hbn2_c : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsp_b2;simp only [card_add,card_replicate] at this;exact this
 have hbn2_s : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsp_b2;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hbmu_c : b_mu.card+1=b_n2.card:=by
   have:=congrArg Multiset.card hb_mu_eq;simp only [card_cons] at this;omega
 have hbmu_s : b_mu.sum+u=b_n2.sum:=by
   have:=congrArg Multiset.sum hb_mu_eq;simp only [sum_cons] at this;omega
 have hbrem_c : b_rem.card+b.count 4=b_mu.card:=by
   have:=congrArg Multiset.card hsp_b4;simp only [card_add,card_replicate] at this;exact this
 have hbrem_s : b_rem.sum+4 * b.count 4=b_mu.sum:=by
   have:=congrArg Multiset.sum hsp_b4;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
 have hcn2_c : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsp_c2;simp only [card_add,card_replicate] at this;exact this
 have hcn2_s : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsp_c2;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hmB_w_lb : 4 * b.card≤ 4 * b.count 2+24+(mB.map wF).sum:=by
   rw [_g,hmB_join];simp only [sum_add,card_add,sum_replicate,card_replicate,smul_eq_mul];have hrem_eq : (b_rem - mB0.join)+mB0.join=b_rem:=tsub_add_cancel_of_le hmB0_le
   have hrc : (b_rem - mB0.join).card+mB0.join.card=b_rem.card:=by
     have:=congrArg Multiset.card hrem_eq;simp only [card_add] at this;exact this
   have h2j : 2 * mB0.join.card≤ mB0.join.sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le hmB0_le hx);omega)
   clear * - hrc h2j hmB0_rem hbn2_c hbmu_c hbrem_c hb4_ge4;omega
 have hmC_w_lb : 4 * c.card≤ 4 * c.count 2+(mC.map wF).sum+12:=by
   rw [_g];have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrc : (c_rem - mC.join).card+mC.join.card+2=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have h2j : 2 * mC.join.card≤ mC.join.sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le hmC_le hy);omega)
   clear * - hrc h2j hmC_rem hcn2_c;omega
 have hmB_d_ub : (mB.map dF).sum≤ d - 2 * b.card:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;rw [hmB_join] at hdB;simp only [sum_add,card_add,sum_replicate,card_replicate,smul_eq_mul] at hdB;have hrem_eq : (b_rem - mB0.join)+mB0.join=b_rem:=tsub_add_cancel_of_le hmB0_le
   have hrc : (b_rem - mB0.join).card+mB0.join.card=b_rem.card:=by
     have:=congrArg Multiset.card hrem_eq;simp only [card_add] at this;exact this
   have hrs : (b_rem - mB0.join).sum+mB0.join.sum=b_rem.sum:=by
     have:=congrArg Multiset.sum hrem_eq;simp only [sum_add] at this;exact this
   have h2r : 2 * (b_rem - mB0.join).card≤ (b_rem - mB0.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   have h2b : 2 * b.card≤ d:=hbsum ▸ _a hb2;clear * - hdB hrc hrs h2r hbn2_c hbn2_s hbmu_c hbmu_s hbrem_c hbrem_s hb4_ge4 h2b hu3;omega
 have hmC_d_ub : (mC.map dF).sum+v₁ + v₂ ≤ (d - 2 * c.card)+4:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hrem_eq : (c_rem - mC.join)+mC.join=c_rem:=tsub_add_cancel_of_le hmC_le
   have hrc : (c_rem - mC.join).card+mC.join.card+2=c_n2.card:=by
     have h1:=congrArg Multiset.card hrem_eq;have h2:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons,card_zero] at h1 h2;clear * - h1 h2;omega
   have hrs : (c_rem - mC.join).sum+mC.join.sum+v₁ + v₂ = c_n2.sum:=by
     have h1:=congrArg Multiset.sum hrem_eq;have h2:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons,sum_zero] at h1 h2;clear * - h1 h2;omega
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   have h2c : 2 * c.card≤ d:=hcsum ▸ _a hc2;clear * - hdC hrc hrs h2r hcn2_c hcn2_s h2c;omega
 rcases _ag mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2+20) 4 (4 * c.count 2 - 20)
     (by clear * - hb2_ge2;omega) (by clear * - hc2_ge18;omega)
     (by dsimp only [X₀];clear * - hp6 hv1_3 hv2_3;omega) (by dsimp only [Y₀];clear * - hY₀ hp6;omega)
     hstepB (fun t ht => by have:=hstepC t ht;clear * - this hc2_ge18;omega)
     (by dsimp only [X₀];clear * - hmB_w_lb hmC_d_ub hsupB hv1_3 hv2_3 hp6;omega)
     (by dsimp only [Y₀];clear * - hmC_w_lb hmB_d_ub hsupC hv1_3 hv2_3 hp6 hc2_ge18;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t
 have hS_ev : 2 ∣ S.join.sum:=_p S (fun t ht => by
   rcases mem_add.mp (mem_of_le hS_le ht) with h4 | h0
   · rcases mem_replicate.mp h4 with ⟨_,rfl⟩;decide
   · exact (hmB0_prop t h0).2.2.1)
 have hSc_ev : 2 ∣ Sc.join.sum:=_p Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hY₀ hSw hSd hScw hScd hp6 hv1_3 hv2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hSw hScd hks hksc hv1_odd hv2_odd hv1_3 hv2_3 hp6;omega
 rcases _aV hb2_ge2 hX_even (by dsimp only [X];clear * - hLX;omega) (by dsimp only [X];clear * - hUX;omega) with ⟨kb,k4,hkb_le,hk4_le,h46⟩
 let kc:=(Y+2 * k4) / 4
 have hkc_div : 4 * kc=Y+2 * k4:=by
   dsimp only [kc];clear * - hXY_eq h46 hp6;omega
 have hkc_b : 1≤ kc∧kc≤ c.count 2 - 3:=by
   dsimp only [Y] at hkc_div;clear * - hkc_div hLY hUY hk4_le hc2_ge18;omega
 have hS_join_le : S.join≤ Multiset.replicate (b.count 4 - 4) 4+b_rem:=by
   exact le_trans (_k hS_le) (by rw [hmB_join];exact add_le_add le_rfl hmB0_le)
 have hSc_join_le : Sc.join≤ c_rem:=le_trans (_k hSc_le) hmC_le
 have hb_sub : u::ₘ(S.join+Multiset.replicate k4 4+Multiset.replicate kb 2)≤ b:=by
   have h1 : S.join+Multiset.replicate k4 4≤ b_mu:=by
     have ha:=add_le_add hS_join_le ((replicate_le_replicate 4).mpr hk4_le)
     have heq : Multiset.replicate (b.count 4 - 4) 4+b_rem+Multiset.replicate 4 4=b_mu:=by
       rw [← hsp_b4];rw [add_right_comm,← replicate_add,Nat.sub_add_cancel hb4_ge4,add_comm]
     rwa [heq] at ha
   have h2 : u::ₘ(S.join+Multiset.replicate k4 4)≤ b_n2:=by
     rw [← hb_mu_eq];exact cons_le_cons u h1
   have h3:=add_le_add h2 ((replicate_le_replicate 2).mpr hkb_le);rw [hsp_b2] at h3;simpa [cons_add] using h3
 have hc_sub : v₁ ::ₘ (v₂ ::ₘ (Sc.join+Multiset.replicate kc 2))≤ c:=by
   have h1 : v₁ ::ₘ v₂ ::ₘ Sc.join≤ c_n2:=by
     have ha:=add_le_add hSc_join_le (le_refl (v₁ ::ₘ v₂ ::ₘ 0));rw [hcrem_eq] at ha
     have heq : v₁ ::ₘ v₂ ::ₘ Sc.join=Sc.join+(v₁ ::ₘ v₂ ::ₘ 0):=by simp only [← singleton_add];abel
     rwa [heq]
   have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b hc2_ge18;omega))
   rw [hsp_c2] at h3;simpa [cons_add] using h3
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 have h2_c1 : 2 ∈ v₂ ::ₘ (Sc.join+Multiset.replicate kc 2) :=
   mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩)))
 have h2_c2 : 2 ∈ c - (v₁ ::ₘ (v₂ ::ₘ (Sc.join+Multiset.replicate kc 2))):=by
   rw [← count_pos,count_sub,count_cons_of_ne (by omega),
     count_cons_of_ne (by omega),count_add,hSc_no2,count_replicate_self]
   clear * - hkc_b hc2_ge18;omega
 have hne_b1 : S.join+Multiset.replicate k4 4+Multiset.replicate kb 2≠ 0:=by
   by_contra h0
   have hcard0:=congrArg Multiset.card h0;simp only [card_add,card_replicate,card_zero] at hcard0
   have hkb0 : kb=0:=by omega
   have hk40 : k4=0:=by omega
   dsimp only [X] at h46;clear * - h46 hLX hkb0 hk40;omega
 exact _a5 (_m (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
   hv1_odd hv1_3 hu_odd hu3 hc_sub hb_sub hne_b1
   (by simp only [card_add,card_cons,card_replicate]
       clear * - hXY_eq h46 hkc_div hp6;omega)
   (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
       dsimp only [X,Y,X₀,Y₀] at hLX hLY h46 hkc_div hXY_eq
       clear * - hLX hLY hY₀ hSw hSd hScw hScd h46 hkc_div hXY_eq hv1_3 hv2_3 hp6;omega)
   (Or.inr (Or.inl h2_c1)) (Or.inr (Or.inl h2_c2)))

private lemma _ah (m : Multiset ℕ) :
   (m.filter (fun n => n % 2=1)).card % 2=m.sum % 2:=by
 induction m using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases ha : a % 2=1
   · rw [filter_cons_of_pos (p:=fun n => n % 2=1) t ha,card_cons,sum_cons];omega
   · rw [Multiset.filter_cons_of_neg (p:=fun n => n % 2=1) t ha,sum_cons];omega

private lemma _bq {d p q s u₁ v₁ : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (hreg : (10≤ b.count 2∧10≤ c.count 2)∨(b.count 2≤ 9∧b.count 3≤ 8∧b.count 4≤ 3))
   (hb2_ge6 : 6≤ b.count 2) (hc2_ge10 : 10≤ c.count 2)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁) (hu1_b : u₁ ∈ b) (hu1_min : ∀ x ∈ b,x % 2=1→ u₁ ≤ x)
   (hv1_odd : ¬ 2 ∣ v₁) (hv1_3 : 3≤ v₁) (hv1_c : v₁ ∈ c) (hv1_min : ∀ y ∈ c,y % 2=1→ v₁ ≤ y)
   (h41 : u₁ ≤ 2 * p - 10∧v₁ ≤ 2 * p - 10) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set b5:=b.filter (5≤ ·);set Eb5:=(b5.map (· - 5)).sum;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEc2_pos : 2 * c.card+1≤ d:=hcsum ▸ _s hc2 hcgcd
 have hob_pos : 1≤ (b.filter (fun n => n % 2=1)).card :=
   Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hu1_b,by omega⟩))
 have hoc_pos : 1≤ (c.filter (fun n => n % 2=1)).card :=
   Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv1_c,by omega⟩))
 have hsupB_41 : 2 * p+(d - 2 * c.card)+11 +
     4 * (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card≤ 4 * b.card:=by
   rcases hreg with ⟨hb10,hc10⟩ | ⟨hb9,hb38,hb43⟩
   · have hkB:=_x hb2 (2 * b.count 2 - 5) (by omega)
     rw [hbsum] at hkB
     have hkB13 : 13 * (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card≤ d - 2 * b.card:=by
       have : 13≤ 2 * b.count 2 - 5 - 2:=by omega
       exact le_trans (Nat.mul_le_mul_right _ this) hkB
     clear * - hkB13 hcard hd hB_lo hBC hpq h2b_le h2c_le hs30;omega
   · have hkB : (2 * b.count 2 - 5 - 5) * (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card≤ Eb5:=_aC (m:=b) (2 * b.count 2 - 5) (by omega)
     have hEb5_sl : Eb5≤ 9:=by
       clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb9 hb38 hb43;omega
     have hkB_le : (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card≤ 4:=by
       have h1 : 2≤ 2 * b.count 2 - 5 - 5:=by omega
       have h2:=le_trans (Nat.mul_le_mul_right _ h1) hkB;clear * - h2 hEb5_sl;omega
     clear * - hkB_le hcard hd hB_lo hBC hpq h2b_le h2c_le hs30;omega
 have hsupC_41 : 2 * p+(d - 2 * b.card)+8 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card:=by
   have hkC:=_x hc2 (2 * c.count 2 - 7) (by omega)
   rw [hcsum] at hkC
   have hkC11 : 11 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ d - 2 * c.card:=by
     have : 11≤ 2 * c.count 2 - 7 - 2:=by omega
     exact le_trans (Nat.mul_le_mul_right _ this) hkC
   clear * - hkC11 hcard hd hB_lo hBC hpq h2b_le h2c_le hs30;omega
 by_cases hob2 : 2≤ (b.filter (fun n => n % 2=1)).card
 · rcases _X hb2 hob2 with ⟨w₁,w₂,hw1o,hw13,hw2o,hw23,hw12,hw12_sub,hw1_min,_⟩
   have hw1_eq : w₁ = u₁ := le_antisymm (hw1_min u₁ hu1_b (by omega))
     (hu1_min w₁ (mem_of_le hw12_sub (by simp)) (by omega))
   subst hw1_eq
   exact _au hp5 (by omega) hd hcard hbsum hcsum hb2 hc2
     hw1o hw13 hw2o hw23 hv1_odd hv1_3 hw12_sub hv1_c (by omega) (by omega)
     (by clear * - h41 hv1_3 hp5;omega) (by clear * - h41 hw13 hp5;omega) hsupB_41 hsupC_41
 · have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
     have : (b.filter (fun n => n % 2=1)).card=1:=by omega
     have : (c.filter (fun n => n % 2=1)).card≠ 1:=fun h => hnot_o11 ⟨by omega,h⟩
     omega
   rcases _X hc2 hoc2 with ⟨y₁,y₂,hy1o,hy13,hy2o,hy23,hy12,hy12_sub,hy1_min,_⟩
   have hy1_eq : y₁ = v₁ := le_antisymm (hy1_min v₁ hv1_c (by omega))
     (hv1_min y₁ (mem_of_le hy12_sub (by simp)) (by omega))
   subst hy1_eq
   have hsupB_sw : 2 * p+(d - 2 * b.card)+11 +
       4 * (c.filter (fun y => 2 * c.count 2 - 5≤ y)).card≤ 4 * c.card:=by
     have hkC:=_x hc2 (2 * c.count 2 - 5) (by omega)
     rw [hcsum] at hkC
     have hkC13 : 13 * (c.filter (fun y => 2 * c.count 2 - 5≤ y)).card≤ d - 2 * c.card:=by
       have : 13≤ 2 * c.count 2 - 5 - 2:=by omega
       exact le_trans (Nat.mul_le_mul_right _ this) hkC
     clear * - hkC13 hcard hd hB_lo hBC hpq h2b_le h2c_le hs30;omega
   have hsupC_sw : 2 * p+(d - 2 * c.card)+8 +
       4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ 4 * b.card:=by
     rcases hreg with ⟨hb10,hc10⟩ | ⟨hb9,hb38,hb43⟩
     · have hkB:=_x hb2 (2 * b.count 2 - 7) (by omega)
       rw [hbsum] at hkB
       have hkB11 : 11 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ d - 2 * b.card:=by
         have : 11≤ 2 * b.count 2 - 7 - 2:=by omega
         exact le_trans (Nat.mul_le_mul_right _ this) hkB
       clear * - hkB11 hcard hd hB_lo hBC hpq h2b_le h2c_le hs30;omega
     · exfalso
       have hb3_ge4 : 4≤ b.count 3:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb9 hb43;omega
       have hsub : Multiset.replicate (b.count 3) 3≤ b.filter (fun n => n % 2=1):=by
         rw [← le_count_iff_replicate_le,count_filter_of_pos (by decide)]
       have:=card_le_card hsub;simp only [card_replicate] at this;omega
   exact _a5 (_au hp5 (by omega) hd (by omega) hcsum hbsum hc2 hb2
     hy1o hy13 hy2o hy23 hu1_odd hu1_3 hy12_sub hu1_b (by omega) (by omega)
     (by clear * - h41 hu1_3 hp5;omega) (by clear * - h41 hy13 hp5;omega) hsupB_sw hsupC_sw)

private lemma _bo {d p q s u₁ : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (h1t_alt : p=q∨b.count 2≤ p - 2∨c.count 2≤ p - 2∨(b.count 2≤ p - 1∧c.count 2≤ p - 1))
   (hbig : 10≤ b.count 2∧10≤ c.count 2)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁) (hu1_b : u₁ ∈ b) (hu1_min : ∀ x ∈ b,x % 2=1→ u₁ ≤ x)
   (h42 : 2 * p - 10 < u₁) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set b5:=b.filter (5≤ ·);set Eb5:=(b5.map (· - 5)).sum;set c5:=c.filter (5≤ ·);set Ec5:=(c5.map (· - 5)).sum;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEb2_pos : 2 * b.card+1≤ d:=hbsum ▸ _s hb2 hbgcd;have hEc2_pos : 2 * c.card+1≤ d:=hcsum ▸ _s hc2 hcgcd
 have hob_pos : 1≤ (b.filter (fun n => n % 2=1)).card :=
   Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hu1_b,by omega⟩))
 have hoc_pos : 1≤ (c.filter (fun n => n % 2=1)).card:=by
   rcases _al hc2 hcgcd with ⟨v₀,hv0o,_,hv0c,_⟩
   exact Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv0c,by omega⟩))
 have hkB11 : 11 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ d - 2 * b.card:=by
   have hkB:=_x hb2 (2 * b.count 2 - 7) (by omega)
   rw [hbsum] at hkB
   exact le_trans (Nat.mul_le_mul_right _ (by omega : 11≤ 2 * b.count 2 - 7 - 2)) hkB
 have hkC11 : 11 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ d - 2 * c.card:=by
   have hkC:=_x hc2 (2 * c.count 2 - 7) (by omega)
   rw [hcsum] at hkC
   exact le_trans (Nat.mul_le_mul_right _ (by omega : 11≤ 2 * c.count 2 - 7 - 2)) hkC
 have hp11 : 11≤ p:=by
   clear * - h1t_alt hbig hcard hB_lo hBC hs30;omega
 have hu1_5 : 5≤ u₁ := by
   by_contra hlt
   have hu1_eq3 : u₁ = 3:=by omega
   clear * - h42 hu1_eq3 hp11;omega
 have hb3_0 : b.count 3=0:=by
   by_contra hne
   have h3b : 3 ∈ b:=count_pos.mp (by omega)
   have:=hu1_min 3 h3b (by decide);omega
 have hEb5_lb : 2 * p - 14≤ Eb5:=by
   have hle : u₁ ≤ 5+Eb5:=_D hu1_b hu1_5;clear * - hle h42 hu1_odd hp5;omega
 have hb5_pos : 1≤ b5.card:=Multiset.card_pos.mpr
   (_d (Multiset.mem_filter.mpr ⟨hu1_b,hu1_5⟩))
 have hsupB_42 : 2 * p+(d - 2 * b.card)+18 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card:=by
   clear * - hkC11 hb_dec hc_dec hd hcard hB_lo hBC hpq h2b_le h2c_le hs30 hbig hb3_0 hEb5_lb hb5_pos h1t_alt;omega
 have hsupC_42 : 2 * p+(d - 2 * c.card)+14 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ 4 * b.card:=by
   clear * - hkB11 hb_dec hc_dec hd hcard hB_lo hBC hpq h2b_le h2c_le hs30 hbig hb3_0 hEb5_lb hb5_pos h1t_alt;omega
 have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
   by_contra hlt
   have hoc1 : (c.filter (fun n => n % 2=1)).card=1:=by omega
   have hob2 : 2≤ (b.filter (fun n => n % 2=1)).card:=by
     have : (b.filter (fun n => n % 2=1)).card≠ 1:=fun h => hnot_o11 ⟨h,hoc1⟩;omega
   rcases _X hb2 hob2 with ⟨w₁,w₂,hw1o,hw13,hw2o,hw23,hw12,hw12_sub,hw1_min,_⟩
   have hw1_eq : w₁ = u₁ := le_antisymm (hw1_min u₁ hu1_b (by omega))
     (hu1_min w₁ (mem_of_le hw12_sub (by simp)) (by omega))
   rw [hw1_eq] at hw12_sub hw12
   have hle2 : u₁ + w₂ ≤ 10+Eb5:=_L hw12_sub hu1_5 (by omega)
   have hb5_2 : 2≤ b5.card:=by
     have hf:=filter_le_filter (5≤ ·) hw12_sub
     rw [filter_cons_of_pos _ hu1_5,filter_cons_of_pos _ (by omega),filter_zero] at hf
     have:=card_le_card hf;simp at this;exact this
   have hc3_1 : c.count 3≤ 1:=by
     have hsub : Multiset.replicate (c.count 3) 3≤ c.filter (fun n => n % 2=1):=by
       rw [← le_count_iff_replicate_le,count_filter_of_pos (by decide)]
     have:=card_le_card hsub;simp only [card_replicate] at this;omega
   clear * - hle2 hw12 h42 hu1_odd hb_dec hc_dec hd hcard hB_lo hBC hpq hEc2_pos hs30 hbig hb3_0 hb5_2 hc3_1 hp11 h1t_alt;omega
 have hp12 : 12≤ p:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hEb2_pos hEc2_pos hs30 hbig hb3_0 hEb5_lb hb5_pos h1t_alt;omega
 by_cases hoc3 : 3≤ (c.filter (fun n => n % 2=1)).card
 · rcases _at hc2 hoc3 with ⟨z₁,z₂,z₃,hz1o,hz13,hz2o,hz23,hz3o,hz33,hz12,hz23le,hz123_sub,hz1_min,hz2_3⟩
   have hz12_ub : z₁ + z₂ + 12≤ 2 * p:=by
     by_cases h25 : 5≤ z₂
     · by_cases h15 : 5≤ z₁
       · have hc3_0 : c.count 3=0:=by
           by_contra hne
           have:=hz1_min 3 (count_pos.mp (by omega)) (by decide);omega
         have hle3 : z₁ + z₂ + z₃ ≤ 15+Ec5:=_aK hz123_sub h15 h25 (by omega)
         have hc5_3 : 3≤ c5.card:=by
           have hf:=filter_le_filter (5≤ ·) hz123_sub
           rw [filter_cons_of_pos _ h15,filter_cons_of_pos _ h25,
             filter_cons_of_pos _ (by omega),filter_zero] at hf
           have:=card_le_card hf;simp at this;exact this
         have h6p : 66+2 * Ec5≤ 6 * p:=by
           clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hEb2_pos hEc2_pos hs30 hbig hb3_0 hEb5_lb hb5_pos hc3_0 hc5_3 h1t_alt;omega
         clear * - hle3 hz12 hz23le h6p;omega
       · have hz1_3 : z₁ = 3:=by omega
         have hc3_1 : c.count 3≤ 1:=by
           by_contra hgt;have:=hz2_3 (by omega);omega
         have hz23_sub : z₂ ::ₘ z₃ ::ₘ 0≤ c:=by
           have hle : z₂ ::ₘ z₃ ::ₘ 0≤ z₁ ::ₘ z₂ ::ₘ z₃ ::ₘ 0:=le_cons_self _ _;exact le_trans hle hz123_sub
         have hle2 : z₂ + z₃ ≤ 10+Ec5:=_L hz23_sub h25 (by omega)
         have hc5_2 : 2≤ c5.card:=by
           have hf:=filter_le_filter (5≤ ·) hz23_sub
           rw [filter_cons_of_pos _ h25,filter_cons_of_pos _ (by omega),filter_zero] at hf
           have:=card_le_card hf;simp at this;exact this
         have h4p : 40+Ec5≤ 4 * p:=by
           clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hEb2_pos hEc2_pos hs30 hbig hb3_0 hEb5_lb hb5_pos hc3_1 hc5_2 h1t_alt;omega
         clear * - hle2 hz1_3 hz23le h4p;omega
     · clear * - hz13 hz23 hz1o hz2o hz12 h25 hp12;omega
   have hkC_le : (c.filter (fun y => 2 * c.count 2 - 5≤ y)).card≤ (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card:=by
     apply card_le_card;rw [le_iff_count];intro y;simp only [count_filter]
     split_ifs <;> omega
   exact _a5 (_aw hp5 (by omega) hd (by omega) hcsum hbsum hc2 hb2
     hz1o hz13 hz2o hz23 hz3o hz33 hu1_odd hu1_3 hz123_sub hu1_b (by omega) (by omega)
     (by clear * - hz12_ub hp5;omega)
     (by clear * - hsupB_42 hkC_le;omega) (by clear * - hsupC_42;omega))
 · have hoc_eq2 : (c.filter (fun n => n % 2=1)).card=2:=by omega
   have hob2 : 2≤ (b.filter (fun n => n % 2=1)).card:=by
     have hpb:=_ah b;have hpc:=_ah c;rw [hbsum] at hpb;rw [hcsum,hoc_eq2] at hpc;omega
   rcases _X hb2 hob2 with ⟨w₁,w₂,hw1o,hw13,hw2o,hw23,hw12,hw12_sub,hw1_min,_⟩
   have hw1_eq : w₁ = u₁ := le_antisymm (hw1_min u₁ hu1_b (by omega))
     (hu1_min w₁ (mem_of_le hw12_sub (by simp)) (by omega))
   rw [hw1_eq] at hw12_sub hw12
   have hEb5_2 : 4 * p - 28≤ Eb5:=by
     have hle2 : u₁ + w₂ ≤ 10+Eb5:=_L hw12_sub hu1_5 (by omega)
     clear * - hle2 hw12 h42 hu1_odd hp12;omega
   have hb5_2 : 2≤ b5.card:=by
     have hf:=filter_le_filter (5≤ ·) hw12_sub
     rw [filter_cons_of_pos _ hu1_5,filter_cons_of_pos _ (by omega),filter_zero] at hf
     have:=card_le_card hf;simp at this;exact this
   have hc3_ge2 : 2≤ c.count 3:=by
     by_contra hlt
     have hc3_le1 : c.count 3≤ 1:=by omega
     clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hs30 hbig hb3_0 hb5_2 hEb5_2 hc3_le1 h1t_alt;omega
   have h33_sub : 3::ₘ3::ₘ0≤ c:=by
     have h1 : Multiset.replicate 2 3≤ c:=(le_count_iff_replicate_le).mp hc3_ge2;simpa [replicate_succ] using h1
   have h4 : 4 ∈ c∨4 ∈ b:=by
     by_contra hno4
     push Not at hno4;have hc4_0 : c.count 4=0:=count_eq_zero.mpr hno4.1;have hb4_0 : b.count 4=0:=count_eq_zero.mpr hno4.2
     have hc3_le2 : c.count 3≤ 2:=by
       have hsub : Multiset.replicate (c.count 3) 3≤ c.filter (fun n => n % 2=1):=by
         rw [← le_count_iff_replicate_le,count_filter_of_pos (by decide)]
       have:=card_le_card hsub;simp only [card_replicate] at this;omega
     clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hs30 hbig hb3_0 hb4_0 hc4_0 hc3_le2 hEb5_2 hb5_2 h1t_alt;omega
   exact _a5 (_az hp5 (by omega) hd (by omega) hcsum hbsum hc2 hb2
     (by decide) (by omega) (by decide) (by omega) hu1_odd hu1_3 h33_sub hu1_b h4 (by omega) (by omega)
     (by clear * - hp12;omega) hsupB_42 hsupC_42)

private lemma _b2 {d p q s v₁ : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hp12 : 12≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (h1t_alt : p=q∨b.count 2≤ p - 2∨c.count 2≤ p - 2∨(b.count 2≤ p - 1∧c.count 2≤ p - 1))
   (hbig : 10≤ b.count 2∧10≤ c.count 2)
   (hv1_odd : ¬ 2 ∣ v₁) (hv1_3 : 3≤ v₁) (hv1_c : v₁ ∈ c)
   (hc3_0 : c.count 3=0)
   (hEc5_lb : 2 * p - 14≤ ((c.filter (5≤ ·)).map (· - 5)).sum)
   (hc5_pos : 1≤ (c.filter (5≤ ·)).card)
   (hsupB_43 : 2 * p+(d - 2 * c.card)+18 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ 4 * b.card)
   (hsupC_43 : 2 * p+(d - 2 * b.card)+14 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card)
   (hob3 : 3≤ (b.filter (fun n => n % 2=1)).card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set b5:=b.filter (5≤ ·);set Eb5:=(b5.map (· - 5)).sum;set c5:=c.filter (5≤ ·);set Ec5:=(c5.map (· - 5)).sum;have hEb2_pos : 2 * b.card+1≤ d:=hbsum ▸ _s hb2 hbgcd;have hEc2_pos : 2 * c.card+1≤ d:=hcsum ▸ _s hc2 hcgcd;rcases _at hb2 hob3 with ⟨z₁,z₂,z₃,hz1o,hz13,hz2o,hz23,hz3o,hz33,hz12,hz23le,hz123_sub,hz1_min,hz2_3⟩
 have hz12_ub : z₁ + z₂ + 12≤ 2 * p:=by
   by_cases h25 : 5≤ z₂
   · by_cases h15 : 5≤ z₁
     · have hb3_0 : b.count 3=0:=by
         by_contra hne
         have h3b : 3 ∈ b:=count_pos.mp (by clear * - hne;omega)
         have hle:=hz1_min 3 h3b (by decide);clear * - hle h15;omega
       have hle3 : z₁ + z₂ + z₃ ≤ 15+Eb5:=_aK hz123_sub h15 h25 (le_trans h25 hz23le)
       have hb5_3 : 3≤ b5.card:=by
         have hf:=filter_le_filter (5≤ ·) hz123_sub
         rw [filter_cons_of_pos _ h15,filter_cons_of_pos _ h25,
           filter_cons_of_pos _ (le_trans h25 hz23le),filter_zero] at hf
         have:=card_le_card hf;simp at this;exact this
       have h6p : 66+2 * Eb5≤ 6 * p:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hEb2_pos hEc2_pos hs30 hbig hc3_0 hEc5_lb hc5_pos hb3_0 hb5_3 h1t_alt;omega
       clear * - hle3 hz12 hz23le h6p;omega
     · have hz1_3 : z₁ = 3:=by clear * - hz13 hz1o h15;omega
       have hb3_1 : b.count 3≤ 1:=by
         by_contra hgt
         have h:=hz2_3 (by clear * - hgt;omega);clear * - h h25;omega
       have hz23_sub : z₂ ::ₘ z₃ ::ₘ 0≤ b:=le_trans (le_cons_self _ _) hz123_sub;have hle2 : z₂ + z₃ ≤ 10+Eb5:=_L hz23_sub h25 (le_trans h25 hz23le)
       have hb5_2 : 2≤ b5.card:=by
         have hf:=filter_le_filter (5≤ ·) hz23_sub;rw [filter_cons_of_pos _ h25,filter_cons_of_pos _ (le_trans h25 hz23le),filter_zero] at hf;have:=card_le_card hf;simp at this;exact this
       have h4p : 40+Eb5≤ 4 * p:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hEb2_pos hEc2_pos hs30 hbig hc3_0 hEc5_lb hc5_pos hb3_1 hb5_2 h1t_alt;omega
       clear * - hle2 hz1_3 hz23le h4p;omega
   · clear * - hz13 hz23 hz1o hz2o hz12 h25 hp12;omega
 have hkB_le : (b.filter (fun x => 2 * b.count 2 - 5≤ x)).card≤ (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card:=by
   apply card_le_card;rw [le_iff_count];intro x;simp only [count_filter]
   by_cases h1 : 2 * b.count 2 - 5≤ x
   · have h2 : 2 * b.count 2 - 7≤ x:=by clear * - h1;omega
     simp only [if_pos h1,if_pos h2];exact le_rfl
   · simp only [if_neg h1];exact Nat.zero_le _
 exact _aw hp5 (by clear * - hp5 hpq;omega) hd hcard hbsum hcsum hb2 hc2
   hz1o hz13 hz2o hz23 hz3o hz33 hv1_odd hv1_3 hz123_sub hv1_c (by clear * - hbig;omega) (by clear * - hbig;omega)
   (by clear * - hz12_ub hp5;omega)
   (by clear * - hsupB_43 hkB_le;omega) (by clear * - hsupC_43;omega)

private lemma _b1 {d p q s v₁ : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hp12 : 12≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (h1t_alt : p=q∨b.count 2≤ p - 2∨c.count 2≤ p - 2∨(b.count 2≤ p - 1∧c.count 2≤ p - 1))
   (hbig : 10≤ b.count 2∧10≤ c.count 2)
   (hv1_odd : ¬ 2 ∣ v₁) (hv1_3 : 3≤ v₁) (hv1_5 : 5≤ v₁) (hv1_c : v₁ ∈ c)
   (hv1_min : ∀ y ∈ c,y % 2=1→ v₁ ≤ y) (hv1_gt : 2 * p - 10 < v₁)
   (hc3_0 : c.count 3=0)
   (hoc_pos : 1≤ (c.filter (fun n => n % 2=1)).card)
   (hob_eq2 : (b.filter (fun n => n % 2=1)).card=2)
   (hsupB_43 : 2 * p+(d - 2 * c.card)+18 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ 4 * b.card)
   (hsupC_43 : 2 * p+(d - 2 * b.card)+14 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set c5:=c.filter (5≤ ·);set Ec5:=(c5.map (· - 5)).sum
 have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
   have hpb:=_ah b;have hpc:=_ah c;rw [hbsum,hob_eq2] at hpb;rw [hcsum] at hpc;clear * - hpb hpc hoc_pos;omega
 rcases _X hc2 hoc2 with ⟨y₁,y₂,hy1o,hy13,hy2o,hy23,hy12,hy12_sub,hy1_min,_⟩
 have hy1_eq : y₁ = v₁ := le_antisymm (hy1_min v₁ hv1_c (by clear * - hv1_odd;omega))
   (hv1_min y₁ (mem_of_le hy12_sub (by simp)) (by clear * - hy1o;omega))
 rw [hy1_eq] at hy12_sub hy12
 have hEc5_2 : 4 * p - 28≤ Ec5:=by
   have hle2 : v₁ + y₂ ≤ 10+Ec5:=_L hy12_sub hv1_5 (le_trans hv1_5 hy12);clear * - hle2 hy12 hv1_gt hv1_odd hp12;omega
 have hc5_2 : 2≤ c5.card:=by
   have hf:=filter_le_filter (5≤ ·) hy12_sub;rw [filter_cons_of_pos _ hv1_5,filter_cons_of_pos _ (le_trans hv1_5 hy12),filter_zero] at hf;have:=card_le_card hf;simp at this;exact this
 have hb3_ge2 : 2≤ b.count 3:=by
   by_contra hlt
   have hb3_le1 : b.count 3≤ 1:=by clear * - hlt;omega
   rcases h1t_alt with rfl | h1 | h2 | ⟨h1,h2⟩
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hs30 hbig hc3_0 hc5_2 hEc5_2 hb3_le1;omega
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hs30 hbig hc3_0 hc5_2 hEc5_2 hb3_le1 h1;omega
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hs30 hbig hc3_0 hc5_2 hEc5_2 hb3_le1 h2;omega
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hs30 hbig hc3_0 hc5_2 hEc5_2 hb3_le1 h1 h2;omega
 have h33_sub : 3::ₘ3::ₘ0≤ b:=by
   have h1 : Multiset.replicate 2 3≤ b:=(le_count_iff_replicate_le).mp hb3_ge2;simpa [replicate_succ] using h1
 have h4 : 4 ∈ b∨4 ∈ c:=by
   by_contra hno4
   push Not at hno4;have hb4_0 : b.count 4=0:=count_eq_zero.mpr hno4.1;have hc4_0 : c.count 4=0:=count_eq_zero.mpr hno4.2
   have hb3_le2 : b.count 3≤ 2:=by
     have hsub : Multiset.replicate (b.count 3) 3≤ b.filter (fun n => n % 2=1):=by
       rw [← le_count_iff_replicate_le,count_filter_of_pos (by decide)]
     have h:=card_le_card hsub;simp only [card_replicate] at h;clear * - h hob_eq2;omega
   rcases h1t_alt with rfl | h1 | h2 | ⟨h1,h2⟩
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hs30 hbig hc3_0 hb4_0 hc4_0 hb3_le2 hEc5_2 hc5_2;omega
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hs30 hbig hc3_0 hb4_0 hc4_0 hb3_le2 hEc5_2 hc5_2 h1;omega
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hs30 hbig hc3_0 hb4_0 hc4_0 hb3_le2 hEc5_2 hc5_2 h2;omega
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hs30 hbig hc3_0 hb4_0 hc4_0 hb3_le2 hEc5_2 hc5_2 h1 h2;omega
 exact _az hp5 (by clear * - hp5 hpq;omega) hd hcard hbsum hcsum hb2 hc2
   (by decide) (by decide) (by decide) (by decide) hv1_odd hv1_3 h33_sub hv1_c h4
   (by clear * - hbig;omega) (by clear * - hbig;omega)
   (by clear * - hp12;omega) hsupB_43 hsupC_43

private lemma _bp {d p q s v₁ : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (h1t_alt : p=q∨b.count 2≤ p - 2∨c.count 2≤ p - 2∨(b.count 2≤ p - 1∧c.count 2≤ p - 1))
   (hbig : 10≤ b.count 2∧10≤ c.count 2)
   (hv1_odd : ¬ 2 ∣ v₁) (hv1_3 : 3≤ v₁) (hv1_c : v₁ ∈ c) (hv1_min : ∀ y ∈ c,y % 2=1→ v₁ ≤ y)
   (hv1_gt : 2 * p - 10 < v₁) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set b5:=b.filter (5≤ ·);set Eb5:=(b5.map (· - 5)).sum;set c5:=c.filter (5≤ ·);set Ec5:=(c5.map (· - 5)).sum;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEb2_pos : 2 * b.card+1≤ d:=hbsum ▸ _s hb2 hbgcd;have hEc2_pos : 2 * c.card+1≤ d:=hcsum ▸ _s hc2 hcgcd
 have hob_pos : 1≤ (b.filter (fun n => n % 2=1)).card:=by
   rcases _al hb2 hbgcd with ⟨u₀,hu0o,_,hu0b,_⟩
   exact Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hu0b,by clear * - hu0o;omega⟩))
 have hoc_pos : 1≤ (c.filter (fun n => n % 2=1)).card :=
   Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv1_c,by clear * - hv1_odd;omega⟩))
 have hkB11 : 11 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ d - 2 * b.card:=by
   have hkB:=_x hb2 (2 * b.count 2 - 7) (by clear * - hbig;omega)
   rw [hbsum] at hkB
   exact le_trans (Nat.mul_le_mul_right _ (by clear * - hbig;omega : 11≤ 2 * b.count 2 - 7 - 2)) hkB
 have hkC11 : 11 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ d - 2 * c.card:=by
   have hkC:=_x hc2 (2 * c.count 2 - 7) (by clear * - hbig;omega)
   rw [hcsum] at hkC
   exact le_trans (Nat.mul_le_mul_right _ (by clear * - hbig;omega : 11≤ 2 * c.count 2 - 7 - 2)) hkC
 have hp11 : 11≤ p:=by
   clear * - h1t_alt hbig hcard hB_lo hBC hs30;omega
 have hv1_5 : 5≤ v₁ := by
   by_contra hlt
   have hv1_eq3 : v₁ = 3:=by clear * - hv1_3 hv1_odd hlt;omega
   clear * - hv1_gt hv1_eq3 hp11;omega
 have hc3_0 : c.count 3=0:=by
   by_contra hne
   have h3c : 3 ∈ c:=count_pos.mp (by clear * - hne;omega)
   have hle:=hv1_min 3 h3c (by decide);clear * - hle hv1_5;omega
 have hEc5_lb : 2 * p - 14≤ Ec5:=by
   have hle : v₁ ≤ 5+Ec5:=_D hv1_c hv1_5;clear * - hle hv1_gt hv1_odd hp5;omega
 have hc5_pos : 1≤ c5.card:=Multiset.card_pos.mpr
   (_d (Multiset.mem_filter.mpr ⟨hv1_c,hv1_5⟩))
 have hsupB_43 : 2 * p+(d - 2 * c.card)+18 +
     4 * (b.filter (fun x => 2 * b.count 2 - 7≤ x)).card≤ 4 * b.card:=by
   clear * - hkB11 hb_dec hc_dec hd hcard hB_lo hBC hpq h2b_le h2c_le hs30 hbig hc3_0 hEc5_lb hc5_pos h1t_alt;omega
 have hsupC_43 : 2 * p+(d - 2 * b.card)+14 +
     4 * (c.filter (fun y => 2 * c.count 2 - 7≤ y)).card≤ 4 * c.card:=by
   clear * - hkC11 hb_dec hc_dec hd hcard hB_lo hBC hpq h2b_le h2c_le hs30 hbig hc3_0 hEc5_lb hc5_pos h1t_alt;omega
 have hob2 : 2≤ (b.filter (fun n => n % 2=1)).card:=by
   by_contra hlt
   have hob1 : (b.filter (fun n => n % 2=1)).card=1:=by clear * - hob_pos hlt;omega
   have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
     have hne1 : (c.filter (fun n => n % 2=1)).card≠ 1:=fun h => hnot_o11 ⟨hob1,h⟩;clear * - hoc_pos hne1;omega
   rcases _X hc2 hoc2 with ⟨y₁,y₂,hy1o,hy13,hy2o,hy23,hy12,hy12_sub,hy1_min,_⟩
   have hy1_eq : y₁ = v₁ := le_antisymm (hy1_min v₁ hv1_c (by clear * - hv1_odd;omega))
     (hv1_min y₁ (mem_of_le hy12_sub (by simp)) (by clear * - hy1o;omega))
   rw [hy1_eq] at hy12_sub hy12;have hle2 : v₁ + y₂ ≤ 10+Ec5:=_L hy12_sub hv1_5 (le_trans hv1_5 hy12)
   have hc5_2 : 2≤ c5.card:=by
     have hf:=filter_le_filter (5≤ ·) hy12_sub;rw [filter_cons_of_pos _ hv1_5,filter_cons_of_pos _ (le_trans hv1_5 hy12),filter_zero] at hf;have:=card_le_card hf;simp at this;exact this
   have hb3_1 : b.count 3≤ 1:=by
     have hsub : Multiset.replicate (b.count 3) 3≤ b.filter (fun n => n % 2=1):=by
       rw [← le_count_iff_replicate_le,count_filter_of_pos (by decide)]
     have h:=card_le_card hsub;simp only [card_replicate] at h;clear * - h hob1;omega
   clear * - hle2 hy12 hv1_gt hv1_odd hb_dec hc_dec hd hcard hB_lo hBC hpq hEb2_pos hs30 hbig hc3_0 hc5_2 hb3_1 hp11 h1t_alt;omega
 have hp12 : 12≤ p:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hEb2_pos hEc2_pos hs30 hbig hc3_0 hEc5_lb hc5_pos h1t_alt;omega
 by_cases hob3 : 3≤ (b.filter (fun n => n % 2=1)).card
 · exact _b2 hs30 hp5 hp12 hpq hd hB_lo hBC hcard hbsum hcsum hbgcd hcgcd
     hb2 hc2 h1t_alt hbig hv1_odd hv1_3 hv1_c hc3_0 hEc5_lb hc5_pos hsupB_43 hsupC_43 hob3
 · exact _b1 hs30 hp5 hp12 hpq hd hB_lo hBC hcard hbsum hcsum hb2 hc2
     h1t_alt hbig hv1_odd hv1_3 hv1_5 hv1_c hv1_min hv1_gt hc3_0 hoc_pos
     (by clear * - hob2 hob3;omega) hsupB_43 hsupC_43

private lemma _bx {d p q s : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (hnot_1t : p < q→ ¬ ((p - 1≤ b.count 2∧p≤ c.count 2)∨(p - 1≤ c.count 2∧p≤ b.count 2)))
   (hreg : (10≤ b.count 2∧10≤ c.count 2)∨(b.count 2≤ 9∧b.count 3≤ 8∧b.count 4≤ 3)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set b5:=b.filter (5≤ ·);set Eb5:=(b5.map (· - 5)).sum;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEc2_pos : 2 * c.card+1≤ d:=hcsum ▸ _s hc2 hcgcd
 have hb2_ge6 : 6≤ b.count 2:=by
   rcases hreg with ⟨hb10,_⟩ | ⟨hb9,hb38,hb43⟩
   · omega
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb9 hb38 hb43;omega
 have hc2_ge10 : 10≤ c.count 2:=by
   rcases hreg with ⟨_,hc10⟩ | ⟨hb9,hb38,hb43⟩
   · exact hc10
   · clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb9 hb38 hb43;omega
 rcases _al hb2 hbgcd with ⟨u₁,hu1_odd,hu1_3,hu1_b,hu1_min⟩;rcases _al hc2 hcgcd with ⟨v₁,hv1_odd,hv1_3,hv1_c,hv1_min⟩
 have h1t_alt : p=q∨b.count 2≤ p - 2∨c.count 2≤ p - 2∨(b.count 2≤ p - 1∧c.count 2≤ p - 1):=by
   by_cases heq : p=q
   · exact Or.inl heq
   · have h:=hnot_1t (by omega);omega
 by_cases h41 : u₁ ≤ 2 * p - 10∧v₁ ≤ 2 * p - 10
 · exact _bq hs30 hp5 hpq hd hB_lo hBC hcard hbsum hcsum hcgcd hb2 hc2
     hnot_o11 hreg hb2_ge6 hc2_ge10 hu1_odd hu1_3 hu1_b hu1_min hv1_odd hv1_3 hv1_c hv1_min h41
 · have hbig : 10≤ b.count 2∧10≤ c.count 2:=by
     rcases hreg with h | ⟨hb9,hb38,hb43⟩
     · exact h
     · exfalso
       have hb3_pos : 1≤ b.count 3:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb9 hb43;omega
       have hu1_eq3 : u₁ = 3:=by
         have h3b : 3 ∈ b:=count_pos.mp hb3_pos
         have:=hu1_min 3 h3b (by decide);omega
       have hEc2_sl : d - 2 * c.card≤ 3 * b.count 2 - 17:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb9 hb38 hb43;omega
       have hc2_42 : 42≤ c.count 2:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb9 hb38 hb43;omega
       have hv1_ub : v₁ ≤ 3 * b.count 2 - 15:=by
         have hrem : 2 * (c.erase v₁).card≤ (c.erase v₁).sum :=
           _a (fun y hy => hc2 y (mem_of_mem_erase hy))
         have hce:=cons_erase hv1_c;have hc1:=congrArg Multiset.card hce;simp only [card_cons] at hc1;have hs1:=congrArg Multiset.sum hce;simp only [sum_cons,hcsum] at hs1;clear * - hrem hc1 hs1 hEc2_sl h2c_le hb2_ge6;omega
       have hp_lo : b.count 2+2≤ p:=by
         rcases h1t_alt with rfl | h1 | h2 | ⟨h1,h2⟩
         · clear * - hcard hB_lo hBC hs30 hb9;omega
         · clear * - h1 hb2_ge6;omega
         · clear * - h2 hc2_42 hb9;omega
         · clear * - h2 hc2_42 hb9;omega
       clear * - h41 hu1_eq3 hv1_ub hv1_odd hp_lo hb2_ge6 hb9;omega
   by_cases h42 : 2 * p - 10 < u₁
   · exact _bo hs30 hp5 hpq hd hB_lo hBC hcard hbsum hcsum hbgcd hcgcd hb2 hc2
       hnot_o11 h1t_alt hbig hu1_odd hu1_3 hu1_b hu1_min h42
   · exact _bp hs30 hp5 hpq hd hB_lo hBC hcard hbsum hcsum hbgcd hcgcd hb2 hc2
       hnot_o11 h1t_alt hbig hv1_odd hv1_3 hv1_c hv1_min (by omega)

private lemma _bB {d p q s : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb2_10 : 10≤ b.count 2) (hc2_3 : 3≤ c.count 2) (hc2_9 : c.count 2≤ 9) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set c5:=c.filter (5≤ ·);set Ec5:=(c5.map (· - 5)).sum;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEb2_pos : 2 * b.card+1≤ d:=hbsum ▸ _s hb2 hbgcd
 have hc3_16 : 16≤ c.count 3:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hEb2_pos hs30 hc2_9;omega
 have hq32 : 32≤ q:=by clear * - hcard hB_lo hBC hpq hs30;omega
 by_cases hp_eq5 : p=5
 · subst hp_eq5
   have hc_sub : 3::ₘ3::ₘ({3} : Multiset ℕ)≤ c:=by
     have h:=(le_count_iff_replicate_le).mp (show 3≤ c.count 3 by omega)
     simpa [replicate_succ] using h
   have hb_sub : 2::ₘ2::ₘ({2,2} : Multiset ℕ)≤ b:=by
     have h:=(le_count_iff_replicate_le).mp (show 4≤ b.count 2 by omega)
     simpa [replicate_succ] using h
   exact _a5 (_w (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
     (by decide) (by omega) (by decide) (by omega) hc_sub hb_sub (by simp) (by simp) (by simp)
     (Or.inl rfl) (Or.inl rfl))
 · have hcf0 : c.filter (fun y => 5 * c.count 3 - 20≤ y)=0:=by
     rw [Multiset.eq_zero_iff_forall_notMem];intro y hy;rcases Multiset.mem_filter.mp hy with ⟨hyc,hyge⟩
     have hy5 : 5≤ y:=by omega
     have hle : y≤ 5+Ec5:=_D hyc hy5
     have hc5_1 : 1≤ c5.card:=Multiset.card_pos.mpr
       (_d (Multiset.mem_filter.mpr ⟨hyc,hy5⟩))
     clear * - hyge hle hc5_1 hb_dec hc_dec hd hcard hB_lo hBC hEb2_pos hs30 hc2_9 hc3_16;omega
   have hsupB : 4 * c.count 2+9 +
       (c.filter (fun y => 5 * c.count 3 - 20≤ y)).sum +
       2 * (c.filter (fun y => 5 * c.count 3 - 20≤ y)).card≤ 2 * q:=by
     rw [hcf0];simp;omega
   have hkB:=_x hb2 (5 * b.count 2 - 31) (by omega)
   rw [hbsum] at hkB
   have hkB17 : 17 * (b.filter (fun x => 5 * b.count 2 - 31≤ x)).card≤ d - 2 * b.card :=
     le_trans (Nat.mul_le_mul_right _ (by omega : 17≤ 5 * b.count 2 - 31 - 2)) hkB
   have hsupC : 3 * p+(d - 2 * c.card)+21 +
       5 * (b.filter (fun x => 5 * b.count 2 - 31≤ x)).card≤ 5 * b.card:=by
     clear * - hkB17 hb_dec hc_dec hd hcard hB_lo hBC hpq h2b_le h2c_le hs30 hb2_10 hc2_9;omega
   exact _a5 (_aT (by omega) (by omega) hd (by omega) hcsum hbsum hbgcd hc2 hb2
     (by omega) (by omega) hb2_10 hsupB hsupC)

private lemma _bC {d p q s : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb2_pos : 1≤ b.count 2) (hb2_9 : b.count 2≤ 9) (hb3_9 : 9≤ b.count 3) (hc2_10 : 10≤ c.count 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set b5:=b.filter (5≤ ·);set Eb5:=(b5.map (· - 5)).sum;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEc2_pos : 2 * c.card+1≤ d:=hcsum ▸ _s hc2 hcgcd
 have hq32 : 32≤ q:=by clear * - hcard hB_lo hBC hpq hs30;omega
 by_cases hp_eq5 : p=5
 · subst hp_eq5
   have hb_sub : 3::ₘ3::ₘ({3} : Multiset ℕ)≤ b:=by
     have h:=(le_count_iff_replicate_le).mp (show 3≤ b.count 3 by omega)
     simpa [replicate_succ] using h
   have hc_sub : 2::ₘ2::ₘ({2,2} : Multiset ℕ)≤ c:=by
     have h:=(le_count_iff_replicate_le).mp (show 4≤ c.count 2 by omega)
     simpa [replicate_succ] using h
   exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
     (Or.inl rfl) (Or.inl rfl)
 · have hsupB : 4 * b.count 2+9 +
       (b.filter (fun x => 5 * b.count 3 - 20≤ x)).sum +
       2 * (b.filter (fun x => 5 * b.count 3 - 20≤ x)).card≤ 2 * q:=by
     by_cases hb3_10 : 10≤ b.count 3
     · have hbf0 : b.filter (fun x => 5 * b.count 3 - 20≤ x)=0:=by
         rw [Multiset.eq_zero_iff_forall_notMem];intro x hx;rcases Multiset.mem_filter.mp hx with ⟨hxb,hxge⟩
         have hx5 : 5≤ x:=by omega
         have hle : x≤ 5+Eb5:=_D hxb hx5
         have hb5_1 : 1≤ b5.card:=Multiset.card_pos.mpr
           (_d (Multiset.mem_filter.mpr ⟨hxb,hx5⟩))
         clear * - hxge hle hb5_1 hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_9 hb3_10;omega
       rw [hbf0];simp;omega
     · have hb3_eq9 : b.count 3=9:=by omega
       let bf:=b.filter (fun x => 5 * b.count 3 - 20≤ x)
       have hbf_c : bf.card≤ 1:=by
         have hk : (5 * b.count 3 - 20 - 5) * bf.card≤ Eb5 :=
           _aC (m:=b) (5 * b.count 3 - 20) (by omega)
         rw [hb3_eq9] at hk;clear * - hk hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_9 hb3_eq9;omega
       by_cases hbf0 : bf=0
       · change 4 * b.count 2+9+bf.sum+2 * bf.card≤ 2 * q;rw [hbf0];simp;omega
       · have hbf1 : bf.card=1:=by have:=Multiset.card_pos.mpr hbf0;omega
         rcases card_eq_one.mp hbf1 with ⟨x₀,hx0eq⟩
         have hx0m : x₀ ∈ bf:=by rw [hx0eq];simp
         rcases Multiset.mem_filter.mp hx0m with ⟨hx0b,hx0ge⟩
         have hx05 : 5≤ x₀ := by omega
         have hle : x₀ ≤ 5+Eb5:=_D hx0b hx05
         have hb5_1 : 1≤ b5.card:=Multiset.card_pos.mpr
           (_d (Multiset.mem_filter.mpr ⟨hx0b,hx05⟩))
         change 4 * b.count 2+9+bf.sum+2 * bf.card≤ 2 * q;rw [hx0eq];simp only [sum_singleton,Multiset.card_singleton];clear * - hx0ge hle hb5_1 hb_dec hc_dec hd hcard hB_lo hBC hpq hEc2_pos hs30 hb2_9 hb3_eq9;omega
   have hkC:=_x hc2 (5 * c.count 2 - 31) (by omega)
   rw [hcsum] at hkC
   have hkC17 : 17 * (c.filter (fun y => 5 * c.count 2 - 31≤ y)).card≤ d - 2 * c.card :=
     le_trans (Nat.mul_le_mul_right _ (by omega : 17≤ 5 * c.count 2 - 31 - 2)) hkC
   have hsupC : 3 * p+(d - 2 * b.card)+21 +
       5 * (c.filter (fun y => 5 * c.count 2 - 31≤ y)).card≤ 5 * c.card:=by
     clear * - hkC17 hb_dec hc_dec hd hcard hB_lo hBC hpq h2b_le h2c_le hs30 hb2_9 hb3_9 hc2_10;omega
   exact _aT (by omega) (by omega) hd hcard hbsum hcsum hcgcd hb2 hc2
     hb2_pos (by omega) hc2_10 hsupB hsupC

private lemma _bD {d p q s : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb2_pos : 1≤ b.count 2) (hb2_9 : b.count 2≤ 9) (hb3_9 : 9≤ b.count 3)
   (hc2_3 : 3≤ c.count 2) (hc2_9 : c.count 2≤ 9) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set b5:=b.filter (5≤ ·);set Eb5:=(b5.map (· - 5)).sum;set c5:=c.filter (5≤ ·);set Ec5:=(c5.map (· - 5)).sum;have hEb2_pos : 2 * b.card+1≤ d:=hbsum ▸ _s hb2 hbgcd;have hEc2_pos : 2 * c.card+1≤ d:=hcsum ▸ _s hc2 hcgcd
 have hc3_16 : 16≤ c.count 3:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hEb2_pos hs30 hc2_9;omega
 have hq32 : 32≤ q:=by clear * - hcard hB_lo hBC hpq hs30;omega
 by_cases hp_eq5 : p=5
 · subst hp_eq5
   by_cases hc2_4 : 4≤ c.count 2
   · have hb_sub : 3::ₘ3::ₘ({3} : Multiset ℕ)≤ b:=by
       have h:=(le_count_iff_replicate_le).mp (show 3≤ b.count 3 by omega)
       simpa [replicate_succ] using h
     have hc_sub : 2::ₘ2::ₘ({2,2} : Multiset ℕ)≤ c:=by
       have h:=(le_count_iff_replicate_le).mp hc2_4;simpa [replicate_succ] using h
     exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
       (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
       (Or.inl rfl) (Or.inl rfl)
   · have hb2_2 : 2≤ b.count 2:=by
       clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hc2_4;omega
     have hb_sub : 3::ₘ({2,2} : Multiset ℕ)≤ b:=by
       have h2 : ({3} : Multiset ℕ)≤ b.filter (· ≠ 2):=singleton_le.mpr
         (Multiset.mem_filter.mpr ⟨count_pos.mp (by omega),by decide⟩)
       have hsp:=_b (m:=b) 2;have h3':=add_le_add h2 ((replicate_le_replicate 2).mpr hb2_2);rw [hsp] at h3'
       have heq : 3::ₘ({2,2} : Multiset ℕ)={3}+Multiset.replicate 2 2:=by decide
       rwa [heq]
     have hc_sub : 3::ₘ({2,3} : Multiset ℕ)≤ c:=by
       have hsp:=_b (m:=c) 2
       have h3c : Multiset.replicate 2 3≤ c.filter (· ≠ 2):=by
         rw [← le_count_iff_replicate_le,count_filter_of_pos (p:=(· ≠ 2)) (by decide)];omega
       have h3':=add_le_add h3c ((replicate_le_replicate 2).mpr (show 1≤ c.count 2 by omega))
       rw [hsp] at h3'
       have heq : 3::ₘ({2,3} : Multiset ℕ)=Multiset.replicate 2 3+Multiset.replicate 1 2:=by decide
       rwa [heq]
     exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
       (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
       (Or.inl rfl) (Or.inl rfl)
 · have hstepB : ∀ x ∈ b,4≤ x→ x+3≤ 6 * b.count 3 - 16:=fun x hxb hx4 => by
     by_cases hx5 : 5≤ x
     · have hle : x≤ 5+Eb5:=_D hxb hx5;clear * - hle hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_9 hb3_9;omega
     · omega
   have hstepC : ∀ y ∈ c,4≤ y→ y+3≤ 6 * c.count 3 - 13:=fun y hyc hy4 => by
     by_cases hy5 : 5≤ y
     · have hle : y≤ 5+Ec5:=_D hyc hy5;clear * - hle hb_dec hc_dec hd hcard hB_lo hBC hEb2_pos hs30 hc2_9 hc3_16;omega
     · omega
   exact _bg (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hb2_pos hc2_3 hb3_9 (by omega) hstepB hstepC (by omega) (by omega)

private lemma _bE {d p q s : ℕ} {b c : Multiset ℕ}
   (hs30 : 30≤ s) (hp5 : 5≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (hnot_1t : p < q→ ¬ ((p - 1≤ b.count 2∧p≤ c.count 2)∨(p - 1≤ c.count 2∧p≤ b.count 2)))
   (hb2_pos : 1≤ b.count 2) (hb2_9 : b.count 2≤ 9) (hb3_8 : b.count 3≤ 8) (hb4_4 : 4≤ b.count 4) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;set b5:=b.filter (5≤ ·);set Eb5:=(b5.map (· - 5)).sum;set c5:=c.filter (5≤ ·);set Ec5:=(c5.map (· - 5)).sum;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEb2_pos : 2 * b.card+1≤ d:=hbsum ▸ _s hb2 hbgcd;have hEc2_pos : 2 * c.card+1≤ d:=hcsum ▸ _s hc2 hcgcd
 have hc2_18 : 18≤ c.count 2:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_9 hb3_8;omega
 have hEc2_le22 : d - 2 * c.card≤ 22:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_9 hb3_8;omega
 have hEb5_budget : b5.card+Eb5+(d - 2 * c.card)≤ 2 * b.count 2+b.count 3 - 4:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_9 hb3_8;omega
 have hEb5_le : b5.card+Eb5≤ 2 * b.count 2+b.count 3 - 4:=by omega
 have hsupB_b5 : 2 * p+(d - 2 * c.card)+20≤ 4 * b.card:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq h2b_le h2c_le hs30 hb2_9 hb3_8;omega
 have hsupC_b5 : 2 * p+(d - 2 * b.card)+36≤ 4 * c.card:=by
   clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq h2b_le h2c_le hs30 hb2_9 hb3_8;omega
 have hq32 : 32≤ q:=by clear * - hcard hB_lo hBC hpq hs30;omega
 rcases _al hb2 hbgcd with ⟨u₁,hu1_odd,hu1_3,hu1_b,hu1_min⟩;rcases _al hc2 hcgcd with ⟨v₁,hv1_odd,hv1_3,hv1_c,hv1_min⟩

 have hsub234 : ∀ (m : Multiset ℕ) (n2 n3 n4 : ℕ),n2≤ m.count 2→ n3≤ m.count 3→ n4≤ m.count 4 →
     Multiset.replicate n2 2+Multiset.replicate n3 3+Multiset.replicate n4 4≤ m:=by
   intro m n2 n3 n4 h2 h3 h4;rw [le_iff_count];intro x;simp only [count_add,count_replicate]
   by_cases hx2 : x=2
   · subst hx2;simp;omega
   · by_cases hx3 : x=3
     · subst hx3;simp;omega
     · by_cases hx4 : x=4
       · subst hx4;simp;omega
       · simp [Ne.symm hx2,Ne.symm hx3,Ne.symm hx4]
 by_cases hp_eq5 : p=5
 · subst hp_eq5
   by_cases hb3_3 : 3≤ b.count 3
   · have hb_sub : 3::ₘ3::ₘ({3} : Multiset ℕ)≤ b:=by
       have h:=(le_count_iff_replicate_le).mp hb3_3;simpa [replicate_succ] using h
     have hc_sub : 2::ₘ2::ₘ({2,2} : Multiset ℕ)≤ c:=by
       have h:=(le_count_iff_replicate_le).mp (show 4≤ c.count 2 by omega);simpa [replicate_succ] using h
     exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
       (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
       (Or.inl rfl) (Or.inl rfl)
   · have hb2_le3 : b.count 2≤ 3:=by
       have h:=hnot_1t (by omega);omega
     by_cases hc3_2 : 2≤ c.count 3
     · have hc_sub : 3::ₘ({3,2} : Multiset ℕ)≤ c:=by
         have h:=hsub234 c 1 2 0 (by omega) hc3_2 (Nat.zero_le _)
         have heq : 3::ₘ({3,2} : Multiset ℕ)=Multiset.replicate 1 2+Multiset.replicate 2 3+Multiset.replicate 0 4:=by decide
         rwa [heq]
       have hb_sub : u₁ ::ₘ ({2,4} : Multiset ℕ)≤ b:=by
         rw [le_iff_count];intro x
         have h24 : ({2,4} : Multiset ℕ)=Multiset.replicate 1 2+Multiset.replicate 0 3+Multiset.replicate 1 4:=by decide
         by_cases hxu : x=u₁
         · subst x
           have hne2 : u₁ ≠ 2:=by omega
           have hne4 : u₁ ≠ 4:=by omega
           rw [Multiset.count_cons_self]
           have h0 : Multiset.count u₁ ({2,4} : Multiset ℕ)=0 :=
             count_eq_zero.mpr (by simp [hne2,hne4])
           rw [h0];exact count_pos.mpr hu1_b
         · rw [count_cons_of_ne hxu,h24]
           exact le_iff_count.mp (hsub234 b 1 0 1 hb2_pos (Nat.zero_le _) (by omega)) x
       have h2_c2 : 2 ∈ c - (3::ₘ({3,2} : Multiset ℕ)):=by
         rw [← count_pos,count_sub]
         have hc2_cnt : Multiset.count 2 (3::ₘ({3,2} : Multiset ℕ))=1:=by decide
         rw [hc2_cnt];omega
       exact _a5 (_m (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
         (by decide) (by omega) hu1_odd hu1_3 hc_sub hb_sub (by simp) (by simp) (by simp)
         (Or.inl rfl) (Or.inr (Or.inl h2_c2)))
     · by_cases hb3_2 : 2≤ b.count 3
       · by_cases hc3_1 : 1≤ c.count 3
         · have hb_sub : 3::ₘ3::ₘ({4} : Multiset ℕ)≤ b:=by
             have h:=hsub234 b 0 2 1 (Nat.zero_le _) hb3_2 (by omega)
             have heq : 3::ₘ3::ₘ({4} : Multiset ℕ)=Multiset.replicate 0 2+Multiset.replicate 2 3+Multiset.replicate 1 4:=by decide
             rwa [heq]
           have hc_sub : 2::ₘ2::ₘ({2,3} : Multiset ℕ)≤ c:=by
             have h:=hsub234 c 3 1 0 (by omega) hc3_1 (Nat.zero_le _)
             have heq : 2::ₘ2::ₘ({2,3} : Multiset ℕ)=Multiset.replicate 3 2+Multiset.replicate 1 3+Multiset.replicate 0 4:=by decide
             rwa [heq]
           exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
             (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
             (Or.inl rfl) (Or.inl rfl)
         · have hv1_5 : v₁ = 5:=by
             have hne3 : v₁ ≠ 3:=fun h => by subst h;have:=count_pos.mpr hv1_c;omega
             have hrem : 2 * (c.erase v₁).card≤ (c.erase v₁).sum :=
               _a (fun y hy => hc2 y (mem_of_mem_erase hy))
             have hce:=cons_erase hv1_c;have hc1:=congrArg Multiset.card hce;simp only [card_cons] at hc1;have hs1:=congrArg Multiset.sum hce;simp only [sum_cons,hcsum] at hs1;clear * - hv1_odd hv1_3 hne3 hrem hc1 hs1 h2c_le hEb5_budget hb2_le3 hb3_3;omega
           have hb2_2 : 2≤ b.count 2:=by
             clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb3_3;omega
           have hb_sub : 3::ₘ3::ₘ({2,2} : Multiset ℕ)≤ b:=by
             have h:=hsub234 b 2 2 0 hb2_2 hb3_2 (Nat.zero_le _)
             have heq : 3::ₘ3::ₘ({2,2} : Multiset ℕ)=Multiset.replicate 2 2+Multiset.replicate 2 3+Multiset.replicate 0 4:=by decide
             rwa [heq]
           have hc_sub : 2::ₘ2::ₘ({5} : Multiset ℕ)≤ c:=by
             rw [le_iff_count];intro y
             by_cases hy5 : y=5
             · subst hy5;simp only [count_cons_of_ne (by decide : (5 : ℕ)≠ 2),Multiset.count_singleton_self]
               exact count_pos.mpr (hv1_5 ▸ hv1_c)
             · by_cases hy2 : y=2
               · subst hy2
                 have hcnt : Multiset.count 2 (2::ₘ2::ₘ({5} : Multiset ℕ))=2:=by decide
                 rw [hcnt];omega
               · simp [hy2,hy5]
           exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
             (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
             (Or.inl rfl) (Or.inl rfl)
       · have hoc_eq1 : (c.filter (fun n => n % 2=1)).card=1:=by
           by_contra hne
           have hoc_pos : 1≤ (c.filter (fun n => n % 2=1)).card :=
             Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv1_c,by omega⟩))
           rcases _X hc2 (by omega) with ⟨y₁,y₂,hy1o,hy13,hy2o,hy23,hy12,hy12_sub,_,_⟩
           have hy2_5 : 5≤ y₂ := by
             by_contra hlt
             have hy1_eq3 : y₁ = 3:=by omega
             have hy2_eq3 : y₂ = 3:=by omega
             subst hy1_eq3;subst hy2_eq3;have hle:=le_iff_count.mp hy12_sub 3;simp at hle;omega
           have hrem : 2 * (c - (y₁ ::ₘ y₂ ::ₘ 0)).card≤ (c - (y₁ ::ₘ y₂ ::ₘ 0)).sum :=
             _a (fun y hy => hc2 y (mem_of_le (sub_le_self _ _) hy))
           have hadd:=tsub_add_cancel_of_le hy12_sub;have hc1:=congrArg Multiset.card hadd;simp only [card_add,card_cons,card_zero] at hc1;have hs1:=congrArg Multiset.sum hadd;simp only [sum_add,sum_cons,sum_zero,hcsum] at hs1;clear * - hrem hc1 hs1 h2c_le hy13 hy2_5 hEb5_budget hb2_le3 hb3_2;omega
         have hob2 : 2≤ (b.filter (fun n => n % 2=1)).card:=by
           have hob_pos : 1≤ (b.filter (fun n => n % 2=1)).card :=
             Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hu1_b,by omega⟩))
           have : (b.filter (fun n => n % 2=1)).card≠ 1:=fun h => hnot_o11 ⟨h,hoc_eq1⟩;omega
         rcases _X hb2 hob2 with ⟨w₁,w₂,hw1o,hw13,hw2o,hw23,hw12,hw12_sub,hw1_min,_⟩
         have hw2_5 : 5≤ w₂ := by
           by_contra hlt
           have h1 : w₁ = 3:=by omega
           have h2 : w₂ = 3:=by omega
           subst h1;subst h2;have hle:=le_iff_count.mp hw12_sub 3;simp at hle;omega
         have hw1_3 : w₁ = 3:=by
           by_contra hne
           have hw1_5 : 5≤ w₁ := by omega
           have hb5_2 : 2≤ b5.card:=by
             have hf:=filter_le_filter (5≤ ·) hw12_sub;rw [filter_cons_of_pos _ hw1_5,filter_cons_of_pos _ hw2_5,filter_zero] at hf;have:=card_le_card hf;simp at this;exact this
           have hb3_0 : b.count 3=0:=by
             by_contra h3
             have h3b : 3 ∈ b:=count_pos.mp (by omega)
             have hle:=hw1_min 3 h3b (by decide);omega
           clear * - hb5_2 hb3_0 hEb5_budget hEc2_pos hb2_le3 h2c_le;omega
         have hw2_eq5 : w₂ = 5:=by
           have hle : w₂ ≤ 5+Eb5:=_D (mem_of_le hw12_sub (by simp)) hw2_5
           have hb5_1 : 1≤ b5.card:=Multiset.card_pos.mpr
             (_d (Multiset.mem_filter.mpr ⟨mem_of_le hw12_sub (by simp),hw2_5⟩))
           clear * - hle hb5_1 hEb5_budget hEc2_pos hb2_le3 hb3_2 h2c_le hw2_5 hw2o;omega
         have hb_sub : 3::ₘ({5} : Multiset ℕ)≤ b:=by
           rw [← hw1_3,← hw2_eq5];exact hw12_sub
         have hc_sub : v₁ ::ₘ ({2,2,2} : Multiset ℕ)≤ c:=by
           have hsp:=_b (m:=c) 2
           have hv_cn2 : ({v₁} : Multiset ℕ)≤ c.filter (· ≠ 2) :=
             singleton_le.mpr (Multiset.mem_filter.mpr ⟨hv1_c,by omega⟩)
           have h3:=add_le_add hv_cn2 ((replicate_le_replicate 2).mpr (show 3≤ c.count 2 by omega))
           rw [hsp] at h3
           have heq : v₁ ::ₘ ({2,2,2} : Multiset ℕ)={v₁}+Multiset.replicate 3 2:=by
             simp only [replicate_succ,replicate_zero,add_zero,insert_eq_cons,← singleton_add]
           rwa [heq]
         have h2_c2 : 2 ∈ c - (v₁ ::ₘ ({2,2,2} : Multiset ℕ)):=by
           rw [← count_pos,count_sub,count_cons_of_ne (by omega)]
           have hcnt : Multiset.count 2 ({2,2,2} : Multiset ℕ)=3:=by decide
           rw [hcnt];omega
         exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
           (by decide) (by omega) hv1_odd hv1_3 hb_sub hc_sub (by simp) (by simp) (by simp)
           (Or.inl rfl) (Or.inr (Or.inr h2_c2))
 · have hp6 : 6≤ p:=by omega
   by_cases hb2_1 : b.count 2=1
   · have hb3_3 : 3≤ b.count 3:=by
       clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_1;omega
     by_cases hb3_eq3 : b.count 3=3
     · have hEc2_1 : d - 2 * c.card=1:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_1 hb3_eq3;omega
       have hb5_0 : b5.card=0∧Eb5=0:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_1 hb3_eq3;omega
       have hc5_0 : c5.card=0:=by clear * - hc_dec hEc2_1 h2c_le;omega
       have hEc5_0 : Ec5=0:=by
         have h0 : c5=0:=Multiset.card_eq_zero.mp hc5_0;dsimp only [Ec5];rw [h0];simp
       have hc3_1 : c.count 3=1:=by
         clear * - hc_dec hEc2_1 h2c_le hc5_0 hEc5_0;omega
       have hb4_eq : b.count 4=s - 2:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_1 hb5_0 hb2_1 hb3_eq3;omega
       have hc2_eq : c.count 2=4+2 * b.count 4:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_1 hb5_0 hb2_1 hb3_eq3 hc3_1;omega
       have h2p_ub : 2 * p≤ 9+3 * b.count 4:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hpq hEc2_1 hb5_0 hb2_1 hb3_eq3 hc3_1;omega
       have hTmod : (2 * p - 4) % 6=0∨(2 * p - 4) % 6=4∨(2 * p - 4) % 6=2:=by omega
       rcases hTmod with h0 | h4 | h2
       · let k4:=(2 * p - 4) / 6;let kc:=p - 3 - k4
         have hb_sub : 3::ₘ3::ₘMultiset.replicate k4 4≤ b:=by
           have h:=hsub234 b 0 2 k4 (Nat.zero_le _) (by omega) (by dsimp only [k4];clear * - h2p_ub hb4_eq hs30 hp6;omega)
           have heq : 3::ₘ3::ₘMultiset.replicate k4 4=Multiset.replicate 0 2+Multiset.replicate 2 3+Multiset.replicate k4 4:=by
             simp only [replicate_succ,replicate_zero,zero_add,← singleton_add];abel
           rwa [heq]
         have hc_sub : 2::ₘ2::ₘ(3::ₘMultiset.replicate kc 2)≤ c:=by
           have h:=hsub234 c (kc+2) 1 0 (by dsimp only [kc,k4];clear * - h2p_ub hc2_eq hb4_eq hs30 hp6;omega) (by omega) (Nat.zero_le _)
           have heq : 2::ₘ2::ₘ(3::ₘMultiset.replicate kc 2)=Multiset.replicate (kc+2) 2+Multiset.replicate 1 3+Multiset.replicate 0 4:=by
             simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
           rwa [heq]
         exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
           (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp)
           (by simp only [card_cons,card_replicate];dsimp only [kc,k4];clear * - hp6 h0;omega)
           (by simp only [sum_cons,sum_replicate,smul_eq_mul];dsimp only [kc,k4];clear * - hp6 h0;omega)
           (Or.inl rfl) (Or.inl rfl)
       · let k4:=(2 * p - 8) / 6;let kc:=p - 4 - k4
         have hb_sub : 3::ₘ3::ₘ(2::ₘMultiset.replicate k4 4)≤ b:=by
           have h:=hsub234 b 1 2 k4 (by omega) (by omega) (by dsimp only [k4];clear * - h2p_ub hb4_eq hs30 hp6;omega)
           have heq : 3::ₘ3::ₘ(2::ₘMultiset.replicate k4 4)=Multiset.replicate 1 2+Multiset.replicate 2 3+Multiset.replicate k4 4:=by
             simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
           rwa [heq]
         have hc_sub : 2::ₘ2::ₘ(3::ₘMultiset.replicate kc 2)≤ c:=by
           have h:=hsub234 c (kc+2) 1 0 (by dsimp only [kc,k4];clear * - h2p_ub hc2_eq hb4_eq hs30 hp6;omega) (by omega) (Nat.zero_le _)
           have heq : 2::ₘ2::ₘ(3::ₘMultiset.replicate kc 2)=Multiset.replicate (kc+2) 2+Multiset.replicate 1 3+Multiset.replicate 0 4:=by
             simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
           rwa [heq]
         exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
           (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp)
           (by simp only [card_cons,card_replicate];dsimp only [kc,k4];clear * - hp6 h4;omega)
           (by simp only [sum_cons,sum_replicate,smul_eq_mul];dsimp only [kc,k4];clear * - hp6 h4;omega)
           (Or.inl rfl) (Or.inl rfl)
       · let k4:=(2 * p - 12) / 6;let kc:=p - 3 - k4
         have hb_sub : 3::ₘ(2::ₘ3::ₘMultiset.replicate k4 4)≤ b:=by
           have h:=hsub234 b 1 2 k4 (by omega) (by omega) (by dsimp only [k4];clear * - h2p_ub hb4_eq hs30 hp6;omega)
           have heq : 3::ₘ(2::ₘ3::ₘMultiset.replicate k4 4)=Multiset.replicate 1 2+Multiset.replicate 2 3+Multiset.replicate k4 4:=by
             simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
           rwa [heq]
         have hc_sub : 3::ₘMultiset.replicate kc 2≤ c:=by
           have h:=hsub234 c kc 1 0 (by dsimp only [kc,k4];clear * - h2p_ub hc2_eq hb4_eq hs30 hp6;omega) (by omega) (Nat.zero_le _)
           have heq : 3::ₘMultiset.replicate kc 2=Multiset.replicate kc 2+Multiset.replicate 1 3+Multiset.replicate 0 4:=by
             simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
           rwa [heq]
         exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
           (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub
           (_d (mem_replicate.mpr ⟨by dsimp only [kc,k4];clear * - hp6 h2;omega,rfl⟩))
           (by simp only [card_cons,card_replicate];dsimp only [kc,k4];clear * - hp6 h2;omega)
           (by simp only [sum_cons,sum_replicate,smul_eq_mul];dsimp only [kc,k4];clear * - hp6 h2;omega)
           (Or.inl rfl) (Or.inl rfl)
     · have hb3_4 : 4≤ b.count 3:=by omega
       have hb4_18 : 18≤ b.count 4:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_1 hb3_8 hb3_4;omega
       have hc2_50 : 50≤ c.count 2:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_1 hb3_8 hb3_4;omega
       have hEc2_6 : d - 2 * c.card≤ 6:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_1 hb3_8;omega
       have hEb5_6 : b5.card+Eb5≤ 6:=by omega
       by_cases hp11 : 11≤ p
       · exact _b7 hp11 (by omega) hd hcard hbsum hcsum hb2 hc2
           hv1_odd hv1_3 hv1_c hb2_1 hb3_4 hb4_18 hc2_50 hEc2_6 hEb5_6 hsupB_b5 hsupC_b5
       · have hpc : p=6∨p=7∨p=8∨p=9∨p=10:=by omega
         have hcv : ∀ kc : ℕ,kc≤ 6→ v₁ ::ₘ Multiset.replicate kc 2≤ c:=fun kc hkc => by
           have hsp:=_b (m:=c) 2
           have hv_cn2 : ({v₁} : Multiset ℕ)≤ c.filter (· ≠ 2) :=
             singleton_le.mpr (Multiset.mem_filter.mpr ⟨hv1_c,by omega⟩)
           have h3:=add_le_add hv_cn2 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by omega))
           rw [hsp] at h3;simpa [singleton_add] using h3
         have h2cv : ∀ kc : ℕ,kc≤ 6→ 2 ∈ c - (v₁ ::ₘ Multiset.replicate kc 2):=fun kc hkc => by
           rw [← count_pos,count_sub,count_cons_of_ne (by omega),
             count_replicate_self];omega
         rcases hpc with rfl | rfl | rfl | rfl | rfl
         · have hb_sub : 3::ₘ({2,3} : Multiset ℕ)≤ b:=by
             have h:=hsub234 b 1 2 0 (by omega) (by omega) (Nat.zero_le _)
             have heq : 3::ₘ({2,3} : Multiset ℕ)=Multiset.replicate 1 2+Multiset.replicate 2 3+Multiset.replicate 0 4:=by decide
             rwa [heq]
           exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
             (by decide) (by omega) hv1_odd hv1_3 hb_sub (hcv 3 (by omega)) (by decide) (by decide) (by decide)
             (Or.inl rfl) (Or.inr (Or.inr (h2cv 3 (by omega))))
         · have hb_sub : 3::ₘ({3,4} : Multiset ℕ)≤ b:=by
             have h:=hsub234 b 0 2 1 (Nat.zero_le _) (by omega) (by omega)
             have heq : 3::ₘ({3,4} : Multiset ℕ)=Multiset.replicate 0 2+Multiset.replicate 2 3+Multiset.replicate 1 4:=by decide
             rwa [heq]
           exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
             (by decide) (by omega) hv1_odd hv1_3 hb_sub (hcv 4 (by omega)) (by decide) (by decide) (by decide)
             (Or.inl rfl) (Or.inr (Or.inr (h2cv 4 (by omega))))
         · have hb_sub : 3::ₘ3::ₘ({3,4} : Multiset ℕ)≤ b:=by
             have h:=hsub234 b 0 3 1 (Nat.zero_le _) (by omega) (by omega)
             have heq : 3::ₘ3::ₘ({3,4} : Multiset ℕ)=Multiset.replicate 0 2+Multiset.replicate 3 3+Multiset.replicate 1 4:=by decide
             rwa [heq]
           have hc_sub : 2::ₘ2::ₘMultiset.replicate 4 2≤ c:=by
             have h:=(le_count_iff_replicate_le).mp (show 6≤ c.count 2 by omega)
             have heq : 2::ₘ2::ₘMultiset.replicate 4 2=Multiset.replicate 6 2:=by decide
             rwa [heq]
           exact _w (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
             (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by decide) (by decide) (by decide)
             (Or.inl rfl) (Or.inl rfl)
         · have hb_sub : 3::ₘ({2,3,4} : Multiset ℕ)≤ b:=by
             have h:=hsub234 b 1 2 1 (by omega) (by omega) (by omega)
             have heq : 3::ₘ({2,3,4} : Multiset ℕ)=Multiset.replicate 1 2+Multiset.replicate 2 3+Multiset.replicate 1 4:=by decide
             rwa [heq]
           exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
             (by decide) (by omega) hv1_odd hv1_3 hb_sub (hcv 5 (by omega)) (by decide) (by decide) (by decide)
             (Or.inl rfl) (Or.inr (Or.inr (h2cv 5 (by omega))))
         · have hb_sub : 3::ₘ({3,4,4} : Multiset ℕ)≤ b:=by
             have h:=hsub234 b 0 2 2 (Nat.zero_le _) (by omega) (by omega)
             have heq : 3::ₘ({3,4,4} : Multiset ℕ)=Multiset.replicate 0 2+Multiset.replicate 2 3+Multiset.replicate 2 4:=by decide
             rwa [heq]
           exact _m (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
             (by decide) (by omega) hv1_odd hv1_3 hb_sub (hcv 6 (by omega)) (by decide) (by decide) (by decide)
             (Or.inl rfl) (Or.inr (Or.inr (h2cv 6 (by omega))))
   · have hb2_ge2 : 2≤ b.count 2:=by omega
     by_cases hob2 : 2≤ (b.filter (fun n => n % 2=1)).card
     · rcases _X hb2 hob2 with ⟨w₁,w₂,hw1o,hw13,hw2o,hw23,hw12,hw12_sub,hw1_min,hw2_3⟩
       by_cases hwb : 4+w₁ + w₂ ≤ 2 * p - 2
       · exact _b8 hp5 (by omega) hd hcard hbsum hcsum hb2 hc2
           hw1o hw13 hw2o hw23 hv1_odd hv1_3 hw12_sub hv1_c hb2_ge2 hb3_8 hb4_4 hc2_18
           hEc2_le22 hEb5_le hwb (by omega) (by omega)
       · by_cases hww : 4+w₁ ≤ 2 * p - 4+v₁ ∧ 4+v₁ ≤ 2 * p - 8+w₁
         · exact _b9 hp5 (by omega) hd hcard hbsum hcsum hb2 hc2
             hw1o hw13 hw2o hw23 hv1_odd hv1_3 hw12_sub hv1_c hb2_ge2 hb3_8 hb4_4 hc2_18
             hEc2_le22 hEb5_le hww.1 hww.2 (by omega) (by omega)
         · have hv1_cost : v₁ - 2≤ d - 2 * c.card:=by
             have hrem : 2 * (c.erase v₁).card≤ (c.erase v₁).sum :=
               _a (fun y hy => hc2 y (mem_of_mem_erase hy))
             have hce:=cons_erase hv1_c;have hc1:=congrArg Multiset.card hce;simp only [card_cons] at hc1;have hs1:=congrArg Multiset.sum hce;simp only [sum_cons,hcsum] at hs1;clear * - hrem hc1 hs1 h2c_le;omega
           have hp_le18 : p≤ 18:=by
             by_contra hgt
             have hsum_ub : w₁ + w₂ ≤ 30:=by
               by_cases h15 : 5≤ w₁
               · have hle : w₁ + w₂ ≤ 10+Eb5:=_L hw12_sub h15 (by omega)
                 have hb5_2 : 2≤ b5.card:=by
                   have hf:=filter_le_filter (5≤ ·) hw12_sub
                   rw [filter_cons_of_pos _ h15,filter_cons_of_pos _ (by omega),filter_zero] at hf
                   have:=card_le_card hf;simp at this;exact this
                 clear * - hle hb5_2 hEb5_le hb2_9 hb3_8;omega
               · by_cases h25 : 5≤ w₂
                 · have hle : w₂ ≤ 5+Eb5:=_D (mem_of_le hw12_sub (by simp)) h25
                   clear * - hle hEb5_le hb2_9 hb3_8 h15 hw1o;omega
                 · omega
             clear * - hgt hsum_ub hwb;omega
           have hb2_le_p2 : b.count 2≤ p - 2:=by
             have h:=hnot_1t (by omega);omega
           have hw1_3 : w₁ = 3:=by
             by_contra hne
             have hw1_5 : 5≤ w₁ := by omega
             have hb3_0 : b.count 3=0:=by
               by_contra h3
               have:=hw1_min 3 (count_pos.mp (by omega)) (by decide);omega
             have hle2 : w₁ + w₂ ≤ 10+Eb5:=_L hw12_sub hw1_5 (by omega)
             have hb5_2 : 2≤ b5.card:=by
               have hf:=filter_le_filter (5≤ ·) hw12_sub
               rw [filter_cons_of_pos _ hw1_5,filter_cons_of_pos _ (by omega),filter_zero] at hf
               have:=card_le_card hf;simp at this;exact this
             clear * - hle2 hb5_2 hb3_0 hEb5_budget hv1_cost hb2_le_p2 hw12 hw1_5 hv1_3 hv1_odd hp6 hwb hww;omega
           have hw2_5 : 5≤ w₂ := by
             by_contra hlt
             have : w₂ = 3:=by omega
             clear * - this hw1_3 hp6 hwb;omega
           have hb3_1 : b.count 3≤ 1:=by
             by_contra hgt;have:=hw2_3 (by omega);omega
           have hle2 : w₂ ≤ 5+Eb5:=_D (mem_of_le hw12_sub (by simp)) hw2_5
           have hb5_1 : 1≤ b5.card:=Multiset.card_pos.mpr
             (_d (Multiset.mem_filter.mpr ⟨mem_of_le hw12_sub (by simp),hw2_5⟩))
           have hspec : p=6∧w₂ = 5∧v₁ = 5:=by
             clear * - hle2 hb5_1 hb3_1 hEb5_budget hv1_cost hb2_le_p2 hw1_3 hw2_5 hw2o hv1_3 hv1_odd hp6 hwb hww;omega
           rcases hspec with ⟨rfl,hw2_eq5,hv1_eq5⟩
           have hc_sub : 5::ₘ({2,2,2} : Multiset ℕ)≤ c:=by
             have hsp:=_b (m:=c) 2
             have h5c : ({5} : Multiset ℕ)≤ c.filter (· ≠ 2) :=
               singleton_le.mpr (Multiset.mem_filter.mpr ⟨hv1_eq5 ▸ hv1_c,by decide⟩)
             have h3:=add_le_add h5c ((replicate_le_replicate 2).mpr (show 3≤ c.count 2 by omega))
             rw [hsp] at h3
             have heq : 5::ₘ({2,2,2} : Multiset ℕ)={5}+Multiset.replicate 3 2:=by decide
             rwa [heq]
           have hb_sub : 3::ₘ({4,5} : Multiset ℕ)≤ b:=by
             have h35 : 3::ₘ5::ₘ0≤ b:=by rw [← hw1_3,← hw2_eq5];exact hw12_sub
             rw [le_iff_count];intro x
             by_cases hx4 : x=4
             · subst hx4
               have hcnt : Multiset.count 4 (3::ₘ({4,5} : Multiset ℕ))=1:=by decide
               rw [hcnt];omega
             · have h:=le_iff_count.mp h35 x
               by_cases hx3 : x=3
               · subst hx3
                 have hcnt1 : Multiset.count 3 (3::ₘ({4,5} : Multiset ℕ))=1:=by decide
                 have hcnt2 : Multiset.count 3 (3::ₘ5::ₘ0)=1:=by decide
                 rw [hcnt1];rw [hcnt2] at h;exact h
               · by_cases hx5 : x=5
                 · subst hx5
                   have hcnt1 : Multiset.count 5 (3::ₘ({4,5} : Multiset ℕ))=1:=by decide
                   have hcnt2 : Multiset.count 5 (3::ₘ5::ₘ0)=1:=by decide
                   rw [hcnt1];rw [hcnt2] at h;exact h
                 · simp [insert_eq_cons,hx3,hx4,hx5]
           exact _a5 (_m (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
             (by decide) (by omega) (by decide) (by omega) hc_sub hb_sub (by simp) (by simp) (by simp)
             (Or.inr (Or.inl (by simp))) (Or.inl rfl))
     · have hob_eq1 : (b.filter (fun n => n % 2=1)).card=1:=by
         have hob_pos : 1≤ (b.filter (fun n => n % 2=1)).card :=
           Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hu1_b,by omega⟩))
         omega
       have hoc3 : 3≤ (c.filter (fun n => n % 2=1)).card:=by
         have hpb:=_ah b;have hpc:=_ah c;rw [hbsum,hob_eq1] at hpb;rw [hcsum] at hpc;have : (c.filter (fun n => n % 2=1)).card≠ 1:=fun h => hnot_o11 ⟨hob_eq1,h⟩;omega
       have hb3_1 : b.count 3≤ 1:=by
         have hsub : Multiset.replicate (b.count 3) 3≤ b.filter (fun n => n % 2=1):=by
           rw [← le_count_iff_replicate_le,count_filter_of_pos (by decide)]
         have:=card_le_card hsub;simp only [card_replicate] at this;omega
       have hc2_32 : 32≤ c.count 2:=by
         clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs30 hb2_9 hb3_1;omega
       have hEc2_le_2p7 : d - 2 * c.card≤ 2 * p - 7:=by
         by_cases hp32 : p≤ 32
         · have hb2_le_p2 : b.count 2≤ p - 2:=by
             have h:=hnot_1t (by omega);omega
           clear * - hEb5_budget hb2_le_p2 hb3_1;omega
         · clear * - hEc2_le22 hp32;omega
       rcases _at hc2 hoc3 with ⟨y₁,y₂,y₃,hy1o,hy13,hy2o,hy23,hy3o,hy33,hy12,hy23le,hy123_sub,_,_⟩
       have hy123_ub : y₁ + y₂ + y₃ ≤ 6+(d - 2 * c.card):=by
         have hrem : 2 * (c - (y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0)).card≤ (c - (y₁ ::ₘ y₂ ::ₘ y₃ ::ₘ 0)).sum :=
           _a (fun y hy => hc2 y (mem_of_le (sub_le_self _ _) hy))
         have hadd:=tsub_add_cancel_of_le hy123_sub;have hc1:=congrArg Multiset.card hadd;simp only [card_add,card_cons,card_zero] at hc1;have hs1:=congrArg Multiset.sum hadd;simp only [sum_add,sum_cons,sum_zero,hcsum] at hs1;clear * - hrem hc1 hs1 h2c_le;omega
       have hy12_sub : y₁ ::ₘ y₂ ::ₘ 0≤ c :=
         le_trans (cons_le_cons y₁ (cons_le_cons y₂ (Multiset.zero_le _))) hy123_sub
       have hY₀ : 4+y₁ + y₂ ≤ 2 * p - 2:=by
         clear * - hy123_ub hy12 hy23le hy1o hy2o hEc2_le_2p7 hp6;omega
       exact _b6 hp6 (by omega) hd hcard hbsum hcsum hb2 hc2
         hu1_odd hu1_3 hu1_b hy1o hy13 hy2o hy23 hy12_sub hb2_ge2 hb3_8 hb4_4 hc2_18
         hEc2_le22 hEb5_le hY₀ (by omega) (by omega)

private lemma h2_r1_h1_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1:=by
 intro d hd10 a b c ha hb hc ha32 hab hbc hsum hc6 ha_f2 h2a h1bc h2b hc2_ge3 hge4 hnot_o11 hp_ge5 hnot_1t _ _ _ _;have ha_pos : ∀ x ∈ a,1≤ x:=fun x hx => ha.1 x hx
 have ha_ge2_eq : a.filter (2≤ ·)+Multiset.replicate (a.count 1) 1=a:=by
   have h:=_b (m:=a) 1
   have hfilt : a.filter (· ≠ 1)=a.filter (2≤ ·):=by
     ext x;simp only [count_filter]
     by_cases hx1 : x=1
     · subst hx1;simp
     · by_cases hxa : x ∈ a
       · have:=ha_pos x hxa
         have h2 : 2≤ x:=by omega
         simp [hx1,h2]
       · simp [count_eq_zero.mpr hxa]
   rwa [hfilt] at h
 have hs_eq : a.count 1=a.card - 2:=by
   have h:=congrArg Multiset.card ha_ge2_eq;simp only [card_add,card_replicate,ha_f2] at h;omega
 rcases card_eq_two.mp ha_f2 with ⟨p₀,q₀,hpq0⟩;let p:=min p₀ q₀;let q:=max p₀ q₀;let s:=a.card - 2
 have ha_eq : a=p::ₘq::ₘMultiset.replicate s 1:=by
   have hpair : ({p₀,q₀} : Multiset ℕ)=p::ₘq::ₘ0:=by
     dsimp only [p,q]
     by_cases hle : p₀ ≤ q₀
     · rw [min_eq_left hle,max_eq_right hle];rfl
     · rw [min_eq_right (le_of_not_ge hle),max_eq_left (le_of_not_ge hle)];simp only [insert_eq_cons,← singleton_add];abel
   rw [← ha_ge2_eq,hpq0,hpair,hs_eq];simp [cons_add];rfl
 have hpq : p≤ q:=min_le_max;have hp5 : 5≤ p:=hp_ge5 p q ha_eq hpq
 have hs30 : 30≤ s:=by dsimp only [s];omega
 have hd : p+q+s=d:=by
   have h:=congrArg Multiset.sum ha_eq;rw [ha.2.1] at h;simp only [sum_cons,sum_replicate,smul_eq_mul,mul_one] at h;omega
 have hcard : b.card+c.card=p+q:=by dsimp only [s] at hd ⊢;omega
 have hB_lo : s+2≤ b.card:=by dsimp only [s];omega
 have hb2 : ∀ x ∈ b,2≤ x:=fun x hx => by
   have h1:=hb.1 x hx;have hne : x≠ 1:=fun h => h1bc.1 (h ▸ hx);omega
 have hc2 : ∀ y ∈ c,2≤ y:=fun y hy => by
   have h1:=hc.1 y hy;have hne : y≠ 1:=fun h => h1bc.2 (h ▸ hy);omega
 have hb2_pos : 1≤ b.count 2:=count_pos.mpr h2b
 have hnot_1t' : p < q→ ¬ ((p - 1≤ b.count 2∧p≤ c.count 2)∨(p - 1≤ c.count 2∧p≤ b.count 2)) :=
   hnot_1t p q ha_eq
 suffices hgoal : ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z by
   rcases hgoal with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;exact ⟨x,y,z,ha_eq ▸ hfx,hfy,hfz,hxyz,htr⟩
 by_cases hb2_10 : 10≤ b.count 2
 · by_cases hc2_10 : 10≤ c.count 2
   · exact _bx hs30 hp5 hpq hd hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2
       hb2 hc2 hnot_o11 hnot_1t' (Or.inl ⟨hb2_10,hc2_10⟩)
   · exact _bB hs30 hp5 hpq hd hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2
       hb2 hc2 hb2_10 hc2_ge3 (by omega)
 · by_cases hb3_9 : 9≤ b.count 3
   · by_cases hc2_10 : 10≤ c.count 2
     · exact _bC hs30 hp5 hpq hd hB_lo hbc hcard hb.2.1 hc.2.1 hc.2.2.2
         hb2 hc2 hb2_pos (by omega) hb3_9 hc2_10
     · exact _bD hs30 hp5 hpq hd hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2
         hb2 hc2 hb2_pos (by omega) hb3_9 hc2_ge3 (by omega)
   · by_cases hb4_4 : 4≤ b.count 4
     · exact _bE hs30 hp5 hpq hd hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2
         hb2 hc2 hnot_o11 hnot_1t' hb2_pos (by omega) (by omega) hb4_4
     · exact _bx hs30 hp5 hpq hd hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2
         hb2 hc2 hnot_o11 hnot_1t' (Or.inr ⟨by omega,by omega,by omega⟩)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 :=
 OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1.h2_r1_h1_main

import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (card_add card_cons card_eq_one card_le_card card_replicate card_zero cons_add cons_erase cons_le_cons count_add count_cons count_cons_of_ne count_cons_self count_eq_zero count_filter count_filter_of_pos count_pos count_replicate count_replicate_self count_sub dvd_gcd erase_le exists_mem_of_ne_zero filter_add filter_add_not filter_cons_of_pos filter_eq_nil filter_le filter_le_filter filter_zero gcd_dvd join_cons le_cons_self le_count_iff_replicate_le le_iff_count le_sum_of_mem map_cons mem_add mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_map mem_of_le mem_of_mem_erase mem_replicate pair_comm replicate_add replicate_le_replicate replicate_succ replicate_zero singleton_add singleton_le sub_le_self sum_add sum_cons sum_replicate sum_zero)
open Finset (card_bij card_product card_univ mem_image mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure)

private lemma _aD {α β : Type*} [DecidableEq β]
   (s : Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h : f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _aZ {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha : g ∣ a:=hdvd a (mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _J {s : Multiset ℕ} (hs : s≠ 0) :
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

private lemma _a5 {s : Multiset ℕ} (hs : s≠ 0) :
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

private lemma _j {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx => h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega

private lemma _ad {s : Multiset ℕ} (hs : s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0 : s.gcd=0:=by omega
 have hx0 : x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _ak {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
   (hb2 : 2≤ b.card) (hc2 : 2≤ c.card)
   (hbsum : b.sum=d) (hcsum : c.sum=d) (hle : b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1 : b.card * x≤ d:=hbsum ▸ _j hxb;have h2 : c.card * x≤ d:=hcsum ▸ _j hxc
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

private lemma _Z {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _d {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s≠ 0:=by
 rintro rfl;simp at h

private lemma _bu {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab : a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _aH {m : Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k) : m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private lemma _t {m : Multiset ℕ} {v : ℕ}
   (hv : v ∈ m) (hodd : ¬ 2 ∣ v) (h2 : 2 ∈ m) : m.gcd=1:=by
 have hd2 : m.gcd ∣ 2:=gcd_dvd h2;have hdv : m.gcd ∣ v:=gcd_dvd hv;rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2eq
 · exact h1
 · rw [h2eq] at hdv;exact absurd hdv hodd

private lemma _a {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m,k≤ x) :
   k * m.card≤ m.sum:=by
 simpa [mul_comm] using _j h

private lemma _S {s t : Multiset ℕ} (h : s≤ t) : s.sum≤ t.sum:=by
 rw [← tsub_add_cancel_of_le h,sum_add];omega

private lemma _b {m : Multiset ℕ} (k : ℕ) :
   m.filter (· ≠ k)+Multiset.replicate (m.count k) k=m:=by
 induction m using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h : a=k
   · subst h
     rw [Multiset.filter_cons_of_neg t (by simp),count_cons_self,
       replicate_succ,Multiset.add_cons,ih]
   · rw [filter_cons_of_pos t h,count_cons_of_ne (Ne.symm h),
       cons_add,ih]

private lemma _au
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
           _S (Multiset.map_le_map hSB)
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
         _S (Multiset.map_le_map hSC)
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

private lemma _bz (m : Multiset ℕ) :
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

private lemma _s (C : Multiset (Multiset ℕ))
   (hev : ∀ t ∈ C,2 ∣ t.sum) : 2 ∣ C.join.sum:=by
 induction C using Multiset.induction_on with
 | empty => simp
 | cons t s ih =>
   rw [join_cons,sum_add];exact dvd_add (hev t (mem_cons_self _ _)) (ih (fun u hu => hev u (mem_cons_of_mem hu)))

private lemma _q {s t : Multiset (Multiset ℕ)} (h : s≤ t) : s.join≤ t.join:=by
 have heq:=tsub_add_cancel_of_le h;rw [← heq,Multiset.join_add];exact Multiset.le_add_left _ _

private noncomputable def _V {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
 (_V p a).card

private lemma _m {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
   x ∈ _V p a↔p.SameCycle a x:=by
 classical
 simp [_V]

private lemma _bs {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   a ∈ _V p a :=
 _m.mpr (SameCycle.refl p a)

private lemma _b3 {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : _V p a=_V p b:=by
 ext x
 simp only [_m];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _aM {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (_V p a) (_V p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_m.mp ha).trans (_m.mp hb).symm)

private lemma _aP {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a=a) : _V p a={a}:=by
 ext x
 simp only [_m,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ah {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : _V p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_m,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _bx {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_bs p a⟩

private lemma _v {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc : (p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2 : 2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ah hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_aP h]

private lemma _aC {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ah h]

private lemma _p {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a=oL p b:=by
 simp [oL,_b3 h]

private lemma _bH {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p⁻¹ a=oL p a:=by
 have horb : _V p⁻¹ a=_V p a:=by
   ext x
   simp only [_m]
   exact ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
     fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,horb]

private lemma _ax {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _y {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _af {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _L {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
   (hk : (p ^ k) a=b) : p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _a4 {α : Type*} (p : Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _z {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_af p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb : p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_af p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1 : (p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) a=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1 : (p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       exact _L h1
   exact _L (by rw [hstep a n hr,hn])
 have hqab : q.SameCycle a b:=by
   have hp : p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1 : q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2 : q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_y p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1 : (p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       exact (_L h1).symm
     · intro h
       have h1 : (p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_y p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) b=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _L (by rw [hstep b n hr,hn])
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

private lemma _aB {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_L rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _L hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _L (by rw [hpow n,hn])

private lemma _o {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_y p]
 rw [h1]
 have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
   (_z p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_z p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _W {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_y p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_aB p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _aJ {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb : _V (swap a b * p) a=_V p a ∪ _V p b:=by
   ext x
   simp only [_m,mem_union];exact _z p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aM hab)]

private lemma _a1 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb : _V (p * swap a b) a=_V p a ∪ _V p b:=by
   ext x
   simp only [_m,mem_union];exact _o p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_aM hab)]

private lemma _aV {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb : _V (swap a b * p) x=_V p x:=by
   ext y
   simp only [_m];exact _aB p ha hb
 simp [oL,horb]

private lemma _a0 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb : _V (p * swap a b) x=_V p x:=by
   ext y
   simp only [_m];exact _W p ha hb
 simp [oL,horb]

private def _u {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _P {m : ℕ} (p : Perm (Fin m)) : _u p 0=0:=rfl

private lemma _C {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   _u p i.succ=(p i).succ:=rfl

private lemma _bh {m : ℕ} : _u (1 : Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _aY {m : ℕ} (p q : Perm (Fin m)) : _u (p * q)=_u p * _u q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bF {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
   _u (p ^ k)=(_u p) ^ k:=by
 induction k with
 | zero => exact _bh
 | succ k ih => rw [pow_succ,pow_succ,_aY,ih]

private lemma _I {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
   (_u p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _bF,_C] at hk;exact _L (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _L (by rw [← _bF,_C,hk])

private lemma _A {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   ¬ (_u p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_P p);exact Fin.succ_ne_zero i this.symm

private lemma _aS {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
   (_u p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv : (_u p)⁻¹ = _u p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_P]
   · rw [Perm.inv_eq_iff_eq];simp [_C]
 have hpow : ∀ n : ℤ,(_u p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _C,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_C,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _a6 {m : ℕ} (p : Perm (Fin m)) : oL (_u p) 0=1 :=
 (_v (_u p) 0).mpr (_P p)

private lemma _K {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   oL (_u p) i.succ=oL p i:=by
 have hbij : _V (_u p) i.succ=(_V p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_m,_A]
   · simp only [_m,mem_image,_I,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma _bv {m : ℕ} (p : Perm (Fin m)) :
   (_u p).cycleType=p.cycleType:=by
 let f : Fin m ≃ {x : Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h : _u p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_P]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0 : Fin (m+1))) (by simp)
   · rw [_C]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _B {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (_u p * swap u.succ (0 : Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t : Perm (Fin (m+1)):=swap u.succ 0;let q : Perm (Fin (m+1)):=_u p * t
 have hq0 : q 0=(p u).succ:=by simp [q,t,_C]
 have hqu : q u.succ=0:=by simp [q,t,_P]
 have hqne : ∀ i : Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_C]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_y] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _ac {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (swap u.succ (0 : Fin (m+1)) * _u p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq : (swap u.succ (0 : Fin (m+1)) * _u p)⁻¹ = _u p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _a4,hinv_eq,_B,_a4]

private def _e {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _an {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
   _e p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_e]

private lemma _at {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
   _e p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_e]

private lemma _bp {d₁ d₂ : ℕ} :
   _e (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_e]

private lemma _ba {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _e (p₁ * q₁) (p₂ * q₂)=_e p₁ p₂ * _e q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_e]

private lemma _bo {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_e p₁ p₂)⁻¹ = _e p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _ba,mul_inv_cancel,mul_inv_cancel,_bp])).symm

private lemma _aK {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i : Fin d₁) :
   (_e p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_an,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _bo,_an,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _b2 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j : Fin d₂) :
   (_e p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_at,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _bo,_at,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _O {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₁) :
   (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_aK] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_aK p₁ p₂ k a⟩

private lemma _aI {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₂) :
   (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_b2] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_b2 p₁ p₂ k a⟩

private lemma _l {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a : Fin d₁) (b : Fin d₂) :
   ¬ (_e p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_aK] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _Q {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
   oL (_e p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h : _V (_e p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_V p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_m,mem_image,_O];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_m,mem_image];constructor
     · intro hsc;exact absurd hsc (_l p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _a3 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
   oL (_e p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h : _V (_e p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_V p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_m,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_l p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_m,mem_image,_aI];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,Finset.card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _ao {d : ℕ} (p q : Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _E {d : ℕ} (p : Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _b7 {d d' : ℕ} (h : d=d') {a b c : Multiset ℕ}
   (hr : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _M {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z=1) :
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

private lemma _N {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_E,hx],by rw [_E,hz],
   by rw [_E,hy],?_,?_⟩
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

private lemma _ap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne : a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_y p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_y p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab : ca.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_y p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_y p]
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
 have horb_q : _V q a=_V p a ∪ _V p b:=by
   ext x
   simp only [_m,mem_union];exact _z p hab x
 have hqa_ne : q a≠ a:=by
   intro h;have hqab : q.SameCycle a b:=(_z p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc : qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card : qa.support.card=oL p a+oL p b:=by
   rw [← _ah hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_aM hab)]
   rfl
 have hdisj_qar : qa.Disjoint r:=by
   intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_z p hab x).mp h))
 have hq_eq : q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · have hrx : r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx : q.SameCycle a x:=(_z p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx : r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_z p hab (p x)).mp h with h1 | h2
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
   · have h1 : p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2 : oL p u=1:=(_v p u).mpr hu;simp [hu,h1,h2]
   · have h1 : (p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2 : oL p u=(p.cycleOf u).support.card:=_aC hu;simp [hu,h1.cycleType,h2]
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

private lemma _r {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_ao];exact _ap p hab

private lemma _T {m : ℕ} (p : Perm (Fin m)) :
   fullCycleType (_u p)=fullCycleType p+{1}:=by
 have hle:=_ax p;simp only [fullCycleType,_bv]
 have hsub : m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,replicate_add,Multiset.replicate_one,add_assoc]

private lemma _H {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_bx p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u : Fin d => oL p u=1)).card
   have hct : (fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,count_replicate_self]
     have h0 : p.cycleType.count 1=0:=count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt : Finset.univ.filter (fun u : Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_v,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct : (fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1 : 1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aD];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi : Finset.univ.filter (fun u : Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne : p u≠ u:=fun hfix => by rw [(_v p u).mpr hfix] at ho;omega
       have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _aC hu_ne];exact ho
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
       rw [_aC hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _n {d m : ℕ} {p : Perm (Fin d)}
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
   rw [← _H];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(Finset.mem_filter.mp hu).2⟩

private lemma _bJ {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_u x * ty;let y':=_u y;let z':=t * _u z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL y' e.succ=oL y e∧(∀ f : Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : ty * _u y=_u y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_P,_C]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_P,_C]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_C,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_u x * (ty * _u y) * (t * _u z):=by simp [x',y',z',mul_assoc]
     _=_u x * (_u y * t) * (t * _u z):=by rw [hty_conj]
     _=_u x * _u y * (t * t) * _u z:=by group
     _=_u x * _u y * _u z:=by simp [t]
     _=_u (x * y * z):=by rw [← _aY,← _aY]
     _=1:=by rw [hxyz,_bh]
 have htr' : Transitive x' y' z':=by
   rw [_M hmul];have htr_yz:=(_M hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : z' 0=u.succ:=by simp [z',t,_P]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz : z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_C,_P,haz]⟩
     · have hne : (z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_C,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
       rw [← h',_af g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_u x).SameCycle (y u).succ 0:=_A x (y u);have hnz : ¬ (_u z).SameCycle u.succ 0:=_A z u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_r (_u x) hnx;rw [_T,_K,_a6] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'=fullCycleType y+{1}:=_T y
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_ap (_u z) hnz;rw [_T,_K,_a6] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0 : z'.SameCycle u.succ 0 :=
   (_z (_u z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=1:=_a6 y
 have hoL_z0 : oL z' 0=oL z u+1:=by
   rw [← _p hz_sc0,_aJ (_u z) hnz,_K,_a6]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_u z).SameCycle u.succ e.succ:=fun h =>
     hne ((_I z u e).mp h)
   have h2 : ¬ (_u z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _A z e h.symm
   refine ⟨by rw [_aV (_u z) h1 h2,_K],fun hsc => ?_⟩
   rcases (_z (_u z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_u z).SameCycle u.succ e.succ:=(_I z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_z (_u z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _p hsc,_aJ (_u z) hnz,_K,_a6,
     _p hse]
 · intro e;exact ⟨_K y e,fun f => _I y e f⟩

private lemma _bI {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let x':=t * _u x * t;let y':=t * _u y;let z':=_u z * t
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
   calc x' * y' * z'=t * _u x * (t * t) * _u y * _u z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_u x * _u y * _u z) * t:=by simp [t,mul_assoc]
     _=t * _u (x * y * z) * t:=by rw [← _aY,← _aY]
     _=1:=by rw [hxyz,_bh,mul_one];simp [t]
 have htr' : Transitive x' y' z':=by
   rw [_M hmul];have htr_yz:=(_M hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : y' 0=u.succ:=by simp [y',t,_P]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay : y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_C,_P,hay]⟩
       · have hne : (y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_C,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau : a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_P,_C]⟩
       · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_C]⟩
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
       rw [← h',_af g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_u y).SameCycle u.succ 0:=_A y u;have hnz : ¬ (_u z).SameCycle u.succ 0:=_A z u
 have hfx : fullCycleType x'=fullCycleType x+{1}:=by
   have htinv : t=t⁻¹ := by simp [t]
   rw [show x'=t * _u x * t⁻¹ by rw [← htinv],_ao,_T]
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_ap (_u y) hny;rw [_T,_K,_a6] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_r (_u z) hnz;rw [_T,_K,_a6] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_u y).SameCycle u.succ e.succ:=fun h =>
     hne ((_I y u e).mp h)
   have h2 : ¬ (_u y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _A y e h.symm
   refine ⟨by rw [_aV (_u y) h1 h2,_K],fun hsc => ?_⟩
   rcases (_z (_u y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_u y).SameCycle u.succ e.succ:=(_I y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_z (_u y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _p hsc,_aJ (_u y) hny,_K,_a6,
     _p hse]
 · intro e hne
   have h1 : ¬ (_u z).SameCycle u.succ e.succ:=fun h =>
     hne ((_I z u e).mp h)
   have h2 : ¬ (_u z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _A z e h.symm
   refine ⟨by rw [_a0 (_u z) h1 h2,_K],fun hsc => ?_⟩
   rcases (_o (_u z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_u z).SameCycle u.succ e.succ:=(_I z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_o (_u z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _p hsc,_a1 (_u z) hnz,_K,_a6,
     _p hse]

private def _x (d : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g : Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u : Fin d,∃ w : Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u : Fin d,∃ w : Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a2 {d d' : ℕ} (h : d=d') {b c : Multiset ℕ}
   (ht : _x d b c) : _x d' b c:=by
 subst h;exact ht

private lemma _a8 {d : ℕ} {b c : Multiset ℕ}
   (ht : _x d b c) : _x d c b:=by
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
   intro w;rw [_a4,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv : oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_m];exact _a4 x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_E,hfx,add_comm]
 · rw [_E,hfz]
 · rw [_E,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_a4 z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_a4 y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bf : _x 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_aP (rfl : (1 : Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bg (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bI hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x':=t * _u x * t;let y':=t * _u y;let z':=_u z * t;let g':=t g.succ
   have hsc_x' : ∀ a b : Fin (d+r+1),x'.SameCycle a b↔(_u x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x'=t * _u x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _u x * t⁻¹) ^ n=t * (_u x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _u x * t⁻¹) ^ n=t * (_u x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL' : oL x' g'=k:=by
     have hcard : (_V x' g').card=(_V (_u x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_m] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_m] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_m,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_K,hgoL]
   have hfx'' : fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _u x * t)=_;rw [hfx',hfx]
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
     have h2 : t (y' e.succ)=(y e).succ:=by simp [y',t,_C]
     rw [h1,h2,_aS];exact he
   have h0_y : y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_P]⟩
   have h0_z : z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_P]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_ac y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_ac y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_B z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_B z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _U {d m y0 : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmy : m < y0) (hk_le : b.card+c.card≤ d)
   (ht : _x d b ((y0 - m)::ₘc)) :
   _x (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem : y0 - m ∈ fullCycleType z:=by rw [hfz];exact mem_cons_self _ _
 rcases _n hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - m:=by rw [← _p hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _p hu_face,hgoL]
 rcases _bJ hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_u x * swap (y u).succ (0 : Fin (d+1));let y1:=_u y;let z1:=swap u.succ (0 : Fin (d+1)) * _u z;let g1 : Fin (d+1):=g.succ
 have hk_eq : b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1 : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_B x (y u) g (y u)).mpr hu_face;rw [_p hsc_gu];have hns : ¬ (_u x).SameCycle (y u).succ 0:=_A x (y u);have ho:=_a1 (_u x) hns;rw [_K,_a6,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_B x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_P]⟩
 have hyf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_P] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_aS y e w).mpr hw1,
       by simpa [y1,_C] using (_B x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_P] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_ac z u e w).mpr hw1,
       by simpa [y1,_C] using (_B x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d+1))) (g1 u1 : Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bg (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have h1m : 1+(m - 1)=m:=by omega
 have hy0m : y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq : (m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a2 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _bm {d g : ℕ} {b c : Multiset ℕ} (_hd : 1≤ d) (hg : 1≤ g)
   (ht : _x d b c) :
   _x (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_af,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_y,hkz] }
 let Zp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_af,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_y,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_y]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_y]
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
   rw [_M hXYZ'];have htr_yz:=(_M hxyz).mp htr;let G:=Subgroup.closure ({Y,Z} : Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_m] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_m,hsc_congr];exact _m.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb : _V Yp (e,k)=_V y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_m,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb : _V Zp (e,k)=_V z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_m,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e : Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_m,hXp_sc0] at h;exact _m.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_m,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_m.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_m.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_v Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m=0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases _n h with ⟨u,hu⟩;exact (_bx _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h => by
       rcases mem_map.mp h with ⟨q,hq,h0⟩;rcases _n hq with ⟨u,hu⟩;have hq_pos : 0 < q:=hu ▸ _bx p u
       exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_H]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _H]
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
         rcases _n h with ⟨u,hu⟩;exact (_bx _ u).ne' hu)
       have h2 : (fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h => by
           rcases _n h with ⟨u,hu⟩;exact (_bx _ u).ne' hu)
       rw [h1,h2]
     have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_H,count_add,mul_add,_H]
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

private lemma _aq {d xb yc : ℕ} {b c : Multiset ℕ}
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
     _ak (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2 : 2≤ g1:=by
     have hg1_pos : 0 < g1:=_ad (by simp [c1]) (fun z hz => by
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
       have hg2_pos : 0 < g2:=_ad (by simp [c2]) (fun z hz => by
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
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1 : p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2 : p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc : p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_bu hyc_in hy2_er))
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
       apply _j;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card : c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [Multiset.card_erase_of_mem hy2_er,Multiset.card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge : c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _j;intro z hz;have hz1 : z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc : z ∈ c:=mem_of_mem_erase hz1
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

private lemma _al (n : ℕ) :
   ∀ {d : ℕ} {b c : Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _x d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _x d b c:=by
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
         subst hd1;exact _bf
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
             _j (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [Multiset.card_singleton];rw [hcr_sum] at h1
           have : 1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_a8 hsub
         have hcr_le : c_rest.card+(0 : Multiset ℕ).card≤ d - c0:=by
           have:=_j (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_U (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_a8 (_a2 (d':=d) (by omega) hatt)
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
             _j (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [Multiset.card_singleton];rw [hbr_sum] at h1
           have : b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le : b_rest.card+(0 : Multiset ℕ).card≤ d - b0:=by
           have:=_j (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_U (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a2 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2 : 2≤ b.card:=by omega
         have hc2 : 2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c' : Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _x d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2} : Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12 : u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'' : 2+c'.card=n:=by simpa using hn'
           have hle'' : 2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne : c'≠ 0:=Multiset.card_pos.mp (by omega)
           rcases _a5 hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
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
                 _j (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [Multiset.card_singleton];rw [hc2_sum] at h1
               have : 1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att : ({b2} : Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_j (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [Multiset.card_singleton];omega
             have hatt:=_U (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a2 (d':=d) (by omega) hatt
             have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _J hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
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
               _ak (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _x d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_a8 hsub;have hpair_sw : ({b1,b2 - x} : Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_U (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_a8 (_a2 (d':=d) (by omega) hatt)
               have hbe : (b2::ₘ({b1} : Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x} : Multiset ℕ)+c_er).gcd;have hgd1_gt : d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos : 0 < g1:=_ad (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge : c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _j (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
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
                 have hrest:=_j (s:=c_er.erase z) (m:=g1)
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
                   rw [← hcer_sum];exact _j (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum : g2 ∣ d - x:=by
                   have h1 : g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2' : g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have : d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos : 0 < g2:=_ad (by simp) (fun z hz => by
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
               have hsub_s:=_a8 hsub;have hpair_sw : ({b2,b1 - x} : Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_U (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_a8 (_a2 (d':=d) (by omega) hatt)
               have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2' : b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2' : c.card=2
           · exact _a8 (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3 : 3≤ b.card:=by omega
             have hc3 : 3≤ c.card:=by omega
             rcases _J hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _J hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _a5 hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _a5 hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
             · rcases _aq hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum : b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum : ((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,sum_cons] at this;simp only [sum_cons,c_er];omega
               have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
                 _ak hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega : b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_U (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d : xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a2 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2 : xc≤ xb∧xc < yb:=by
                 have h1 : xb≤ yb:=hxb_le yb hyb_in;have h2 : xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle' : xb≤ xc
                 · have : yc≤ xb:=by omega
                   omega
                 · omega
               rcases _aq hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum : c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,sum_cons] at this;dsimp only [c_er];omega
               have hber_sum : ((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,sum_cons] at this;simp only [sum_cons,b_er];omega
               have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hxc_in;have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxc_gap : xc≤ d+2 - (c.card+b.card) :=
                 _ak hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega : c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_U (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d : xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_a8 (_a2 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne : b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos : 0 < (b+c).gcd:=_ad hbc_ne hbc_pos
   have hd_pos : 1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1 : x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_aZ hg_pos hgb;have hdc:=_aZ hg_pos hgc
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
     have hpos' : 0 < (b'+c').gcd:=_ad (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_bm hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a2 (Nat.div_mul_cancel hdg) hinf

private lemma _G {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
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
 · have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_H,_H,_H]
   have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (_e p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_Q]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_a3]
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

private lemma _az {d₁ d₂ : ℕ}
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
     simp only [Perm.mul_apply,_an]
     by_cases ha : a=u₁
     · subst ha;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_at y₁ y₂ u₂).symm
     · have hne1 : finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2 : finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_an]
   | inr b =>
     simp only [Perm.mul_apply,_at]
     by_cases hb : b=u₂
     · subst hb;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_an y₁ y₂ u₁).symm
     · have hne1 : finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2 : finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_at]
 calc (_e x₁ x₂ * swap j₁ j₂) * (_e y₁ y₂ * swap i₁ i₂) * _e z₁ z₂
     = _e x₁ x₂ * (swap j₁ j₂ * _e y₁ y₂) * swap i₁ i₂ * _e z₁ z₂ := by group
   _=_e x₁ x₂ * (_e y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _e z₁ z₂ := by rw [hcomm]
   _=_e x₁ x₂ * _e y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _e z₁ z₂ := by group
   _=_e x₁ x₂ * _e y₁ y₂ * _e z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_e (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_ba,_ba]
   _=1:=by rw [hxyz₁,hxyz₂,_bp]

private lemma _am {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_e x₁ x₂ * swap j₁ j₂) (_e y₁ y₂ * swap i₁ i₂) (_e z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_az hxyz₁ hxyz₂ u₁ u₂;rw [_M hxyz'];set y':=_e y₁ y₂ * swap i₁ i₂;set z':=_e z₁ z₂;set G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem : y' ∈ G:=subset_closure (by simp)
 have hz'_mem : z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_e y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b : Fin (d₁ + d₂),(_e y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc : y'.SameCycle a b:=by
     by_cases ha1 : (_e y₁ y₂).SameCycle i₁ a
     · have hb1 : (_e y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_o (_e y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_o (_e y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2 : (_e y₁ y₂).SameCycle i₂ a
       · have hb2 : (_e y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_o (_e y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_o (_e y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_W (_e y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,Subgroup.zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b : Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_M hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_O y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_an z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_y] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b : Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_M hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_aI y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_at z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_y] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _e y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_at]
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

private lemma _bc {d : ℕ} {x y z : Perm (Fin d)} (h : x * y * z=1) :
   x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
 have h1 : y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h)
 have h2 : z⁻¹ * y⁻¹ = x:=by
   have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
 rw [mul_assoc,h2,inv_mul_cancel]

private lemma _bn {d : ℕ} {x y z : Perm (Fin d)} (htr : Transitive x y z) :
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

private lemma _br {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 exact ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_E,hfx],by rw [_E,hfz],
   by rw [_E,hfy],_bc hxyz,_bn htr⟩

private lemma _b9 :
   ∃ (x y z : Perm (Fin 2)),
     x * y * z=1∧Transitive x y z ∧
     x=1∧y=swap (0 : Fin 2) 1∧z=swap (0 : Fin 2) 1 ∧
     fullCycleType x={1,1}∧fullCycleType y={2}∧fullCycleType z={2} ∧
     oL y 0=2∧oL y 1=2∧oL z 0=2∧oL z 1=2:=by
 have hsw_fct : fullCycleType (swap (0 : Fin 2) 1)={2}:=by
   have hnot : ¬ (1 : Perm (Fin 2)).SameCycle 0 1:=fun h => by
     exact absurd (h.eq_of_left rfl) (by decide)
   have h:=_r (1 : Perm (Fin 2)) hnot;have ho0 : oL (1 : Perm (Fin 2)) 0=1:=(_v 1 0).mpr rfl;have ho1 : oL (1 : Perm (Fin 2)) 1=1:=(_v 1 1).mpr rfl;rw [one_mul,ho0,ho1] at h
   have hf1 : fullCycleType (1 : Perm (Fin 2))={1,1}:=by simp [fullCycleType]
   rw [hf1] at h;have hp : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hp] at h
   exact add_right_cancel (by simpa [add_comm] using h :
     fullCycleType (swap (0 : Fin 2) 1)+({1}+{1})={2}+({1}+{1}))
 have hoL_sw0 : oL (swap (0 : Fin 2) 1) 0=2:=by
   have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1:=⟨1,by decide⟩
   have hset : _V (swap (0 : Fin 2) 1) 0=Finset.univ:=by
     ext w;fin_cases w
     · exact ⟨fun _ => mem_univ _,fun _ => _m.mpr (SameCycle.refl _ _)⟩
     · exact ⟨fun _ => mem_univ _,fun _ => _m.mpr h01⟩
   simp [oL,hset]
 have hoL_sw1 : oL (swap (0 : Fin 2) 1) 1=2:=by
   have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1:=⟨1,by decide⟩
   rw [← _p h01,hoL_sw0]
 refine ⟨1,swap (0 : Fin 2) 1,swap (0 : Fin 2) 1,by simp,?_,rfl,rfl,rfl,?_,hsw_fct,hsw_fct,
   hoL_sw0,hoL_sw1,hoL_sw0,hoL_sw1⟩
 · intro i j
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 · simp [fullCycleType]

private lemma _bG {d : ℕ} {x y z : Perm (Fin d)}
   (hxyz : x * y * z=1) (htr : Transitive x y z)
   (u : Fin d) (hnx : ¬ x.SameCycle u (y u)) :
   let u2 : Fin (d+2):=u.succ.succ;let yu2 : Fin (d+2):=(y u).succ.succ;let x0 : Perm (Fin (d+2)):=_u (_u x);let y0 : Perm (Fin (d+2)):=_u (_u y);let z0 : Perm (Fin (d+2)):=_u (_u z);let x' : Perm (Fin (d+2)):=swap u2 1 * x0 * swap yu2 0;let y' : Perm (Fin (d+2)):=y0 * swap 0 1;let z' : Perm (Fin (d+2)):=(swap u2 1 * z0 * swap u2 1) * swap u2 0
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
 have hy0_0 : y0 0=0:=_P _
 have hy0_1 : y0 1=1:=by change _u (_u y) (0 : Fin (d+1)).succ=(0 : Fin (d+1)).succ;rw [_C,_P]
 have hz0_0 : z0 0=0:=_P _
 have hz0_1 : z0 1=1:=by change _u (_u z) (0 : Fin (d+1)).succ=(0 : Fin (d+1)).succ;rw [_C,_P]
 have hx0_0 : x0 0=0:=_P _
 have hx0_1 : x0 1=1:=by change _u (_u x) (0 : Fin (d+1)).succ=(0 : Fin (d+1)).succ;rw [_C,_P]
 have hy0_u2 : y0 u2=yu2:=by simp [y0,u2,yu2,_C]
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
   simp only [x0,y0,z0,← _aY,hxyz,_bh]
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
   rw [_M hxyz'];have htr_yz:=(_M hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d+2))))
   have hy'G : y' ∈ G:=subset_closure (by simp)
   have hz'G : z' ∈ G:=subset_closure (by simp)
   have hstep_y : ∀ a : Fin d,y' a.succ.succ=(y a).succ.succ:=by
     intro a;have ha0 : a.succ.succ≠ (0 : Fin (d+2)):=Fin.succ_ne_zero _;have ha1 : a.succ.succ≠ (1 : Fin (d+2)):=fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h);simp only [y',Perm.mul_apply];rw [swap_apply_of_ne_of_ne ha0 ha1];simp [y0,_C]
   have hstep_z : ∀ a : Fin d,∃ g ∈ G,g a.succ.succ=(z a).succ.succ:=by
     intro a
     by_cases hau : a=u
     · rw [hau]
       by_cases hzu : z u=u
       · exact ⟨1,G.one_mem,by rw [hzu];rfl⟩
       · refine ⟨z' * y' * z',G.mul_mem (G.mul_mem hz'G hy'G) hz'G,?_⟩;simp only [Perm.mul_apply];rw [show u.succ.succ=u2 from rfl,hz'_u2,hy'_0]
         have hz'_1 : z' 1=(z u).succ.succ:=by
           simp only [z',Perm.mul_apply,swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm,swap_apply_right]
           have hzu2 : z0 u2=(z u).succ.succ:=by simp [z0,u2,_C]
           rw [hzu2]
           have hne_u : (z u).succ.succ≠ u2:=fun h =>
             hzu (Fin.succ_injective _ (Fin.succ_injective _ h))
           have hne_1 : (z u).succ.succ≠ (1 : Fin (d+2)):=fun h =>
             Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
           exact swap_apply_of_ne_of_ne hne_u hne_1
         exact hz'_1
     · have ha0 : a.succ.succ≠ (0 : Fin (d+2)):=Fin.succ_ne_zero _;have ha1 : a.succ.succ≠ (1 : Fin (d+2)):=fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h);have hau2 : a.succ.succ≠ u2:=fun h => hau (Fin.succ_injective _ (Fin.succ_injective _ h))
       have hza : z0 a.succ.succ=(z a).succ.succ:=by simp [z0,_C]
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
       rw [← h',_af g]
   have hreach0 : ∀ v : Fin (d+2),∃ g ∈ G,g 0=v:=by
     intro v
     refine Fin.cases ⟨1,G.one_mem,rfl⟩ (Fin.cases ⟨y',hy'G,hy'_0⟩ (fun a => ?_)) v
     rcases htr_yz u a with ⟨g0,hg0,hga⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgu⟩
     exact ⟨g * z',G.mul_mem hg hz'G,by rw [Perm.mul_apply,hz'_0,hgu,hga]⟩
   intro i j;rcases hreach0 i with ⟨gi,hgi,hi⟩;rcases hreach0 j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩

 have hny01 : ¬ y0.SameCycle 0 1:=fun h => h01 (h.eq_of_left hy0_0)
 have hfy' : fullCycleType y'=fullCycleType y+{2}:=by
   have h:=_r y0 hny01
   have hfy0 : fullCycleType y0=fullCycleType y+{1}+{1}:=by
     simp [y0,_T]
   have ho0 : oL y0 0=1:=(_v y0 0).mpr hy0_0;have ho1 : oL y0 1=1:=(_v y0 1).mpr hy0_1;rw [hfy0,ho0,ho1] at h;have hp : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hp] at h
   have hcancel : fullCycleType y'+({1}+{1})=(fullCycleType y+{2})+({1}+{1}):=by
     dsimp only [y'];rw [h];abel
   exact add_right_cancel hcancel
 have hfz' : fullCycleType z'=fullCycleType z+{2}:=by
   let zc:=swap u2 1 * z0 * swap u2 1
   have hzc_u2 : zc u2=u2:=by simp [zc,hz0_1]
   have hzc_0 : zc 0=0:=by
     simp [zc,swap_apply_of_ne_of_ne hu2_ne0.symm h01,hz0_0]
   have hnz : ¬ zc.SameCycle u2 0:=fun h => hu2_ne0 (h.eq_of_left hzc_u2);have h:=_r zc hnz
   have hfzc : fullCycleType zc=fullCycleType z+{1}+{1}:=by
     have hconj : zc=swap u2 1 * z0 * (swap u2 1)⁻¹ := by simp [zc]
     rw [hconj,_ao];simp [z0,_T]
   have ho_u2 : oL zc u2=1:=(_v zc u2).mpr hzc_u2;have ho_0 : oL zc 0=1:=(_v zc 0).mpr hzc_0;rw [hfzc,ho_u2,ho_0] at h;have hp : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hp] at h
   have hcancel : fullCycleType z'+({1}+{1})=(fullCycleType z+{2})+({1}+{1}):=by
     dsimp only [z'];rw [show swap u2 1 * z0 * swap u2 1=zc from rfl,h];abel
   exact add_right_cancel hcancel

 let x1:=x0 * swap yu2 0;have hnx0_yu : ¬ x0.SameCycle yu2 0:=fun h => hyu2_ne0 (h.symm.eq_of_left hx0_0).symm
 have hoL_x0_u2 : oL x0 u2=oL x u:=by simp [x0,u2,_K]
 have hoL_x0_yu2 : oL x0 yu2=oL x (y u):=by simp [x0,yu2,_K]
 have hoL_x0_0 : oL x0 0=1:=(_v x0 0).mpr hx0_0;have hoL_x0_1 : oL x0 1=1:=(_v x0 1).mpr hx0_1
 have hnx0_u_yu : ¬ x0.SameCycle yu2 u2:=by
   intro hsc;have h1 : (_u x).SameCycle (y u).succ u.succ:=(_I (_u x) (y u).succ u.succ).mp hsc;exact hnx ((_I x (y u) u).mp h1).symm
 have hnx0_0_u : ¬ x0.SameCycle 0 u2:=fun h => hu2_ne0 (h.eq_of_left hx0_0).symm;have hnx0_yu_1 : ¬ x0.SameCycle yu2 1:=fun h => hyu2_ne1 (h.symm.eq_of_left hx0_1).symm;have hnx0_0_1 : ¬ x0.SameCycle 0 1:=fun h => h01 (h.eq_of_left hx0_0);have hnx0_u_1 : ¬ x0.SameCycle u2 1:=fun h => hu2_ne1 (h.symm.eq_of_left hx0_1).symm
 have hnx1_u_1 : ¬ x1.SameCycle u2 1:=by
   rw [_W x0 hnx0_u_yu hnx0_0_u];exact hnx0_u_1
 have hoL_x1_u2 : oL x1 u2=oL x u:=by
   rw [_a0 x0 hnx0_u_yu hnx0_0_u,hoL_x0_u2]
 have hoL_x1_1 : oL x1 1=1:=by
   rw [_a0 x0 hnx0_yu_1 hnx0_0_1,hoL_x0_1]
 have hoL_x1_yu2 : oL x1 yu2=oL x (y u)+1:=by
   rw [_a1 x0 hnx0_yu,hoL_x0_yu2,hoL_x0_0]
 have hfx1 : fullCycleType x1+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}+{1}:=by
   have h:=_r x0 hnx0_yu
   have hfx0 : fullCycleType x0=fullCycleType x+{1}+{1}:=by simp [x0,_T]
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
   rw [hx'_conj,_ao];have h:=_r x1 hnx1_u_1;rw [hoL_x1_u2,hoL_x1_1] at h;have hp1 : ({oL x u,1} : Multiset ℕ)={oL x u}+{1}:=rfl;have hp2 : ({oL x u,oL x (y u)} : Multiset ℕ)={oL x u}+{oL x (y u)}:=rfl;have hp3 : ({oL x u+1,oL x (y u)+1} : Multiset ℕ)={oL x u+1}+{oL x (y u)+1}:=rfl;rw [hp1] at h;rw [hp2,hp3]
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
   · intro b hb;rw [_m] at hb ⊢;exact (hsc_x'_iff a b).mp hb
   · intro b1 _ b2 _ h;exact (swap u2 1).injective h
   · intro b hb;refine ⟨swap u2 1 b,?_,by simp⟩
     rw [_m] at hb ⊢;exact (hsc_x'_iff a (swap u2 1 b)).mpr (by simpa using hb)
 have hsc_x'_u2_1 : x'.SameCycle u2 1:=by
   rw [hsc_x'_iff,swap_apply_left,swap_apply_right];exact ((_o x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).symm
 have hoL_x'_u2 : oL x' u2=oL x u+1:=by
   rw [_p hsc_x'_u2_1,hoL_x'_eq,swap_apply_right,
     _a1 x1 hnx1_u_1,hoL_x1_u2,hoL_x1_1]
 have hnx1_u_yu : ¬ x1.SameCycle u2 yu2:=by
   rw [_W x0 hnx0_u_yu hnx0_0_u];exact fun h => hnx0_u_yu h.symm
 have hnx1_1_yu : ¬ x1.SameCycle 1 yu2:=by
   rw [_W x0 hnx0_yu_1 hnx0_0_1];exact fun h => hnx0_yu_1 h.symm
 have hsw_yu2 : swap u2 1 yu2=yu2:=by
   have hne : yu2≠ u2:=fun h => hnx0_u_yu (h ▸ SameCycle.refl _ _);exact swap_apply_of_ne_of_ne hne hyu2_ne1
 have hsw_0 : swap u2 1 0=0:=swap_apply_of_ne_of_ne hu2_ne0.symm h01
 have hoL_x'_yu2 : oL x' yu2=oL x (y u)+1:=by
   rw [hoL_x'_eq,hsw_yu2,_a0 x1 hnx1_u_yu hnx1_1_yu,hoL_x1_yu2]
 have hnx'_u2_yu2 : ¬ x'.SameCycle u2 yu2:=by
   rw [hsc_x'_iff,swap_apply_left,hsw_yu2];intro hsc;have h1:=((_o x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).trans hsc;rcases (_o x1 hnx1_u_1 yu2).mp h1 with h | h
   · exact hnx1_u_yu h
   · exact hnx1_1_yu h
 have hsc_x'_yu2_0 : x'.SameCycle yu2 0:=by
   rw [hsc_x'_iff,hsw_yu2,hsw_0,_W x1 hnx1_u_yu hnx1_1_yu];exact (_o x0 hnx0_yu 0).mpr (Or.inr (SameCycle.refl _ 0))

 have hny0_0_u2 : ¬ y0.SameCycle 0 u2:=fun h => hu2_ne0 (h.eq_of_left hy0_0).symm;have hny0_1_u2 : ¬ y0.SameCycle 1 u2:=fun h => hu2_ne1 (h.eq_of_left hy0_1).symm
 have hoL_y'_u2 : oL y' u2=oL y u:=by
   rw [_a0 y0 hny0_0_u2 hny0_1_u2];simp [y0,u2,_K]
 have hny'_0_u2 : ¬ y'.SameCycle 0 u2:=by
   intro hsc;rcases (_o y0 hny01 u2).mp hsc with h | h
   · exact hny0_0_u2 h
   · exact hny0_1_u2 h
 have hoL_y'_0 : oL y' 0=2:=by
   rw [_a1 y0 hny01,(_v y0 0).mpr hy0_0,(_v y0 1).mpr hy0_1]
 have hoL_z'_0 : oL z' 0=2:=by
   let zc:=swap u2 1 * z0 * swap u2 1
   have hzc_u2 : zc u2=u2:=by simp [zc,hz0_1]
   have hzc_0 : zc 0=0:=by simp [zc,swap_apply_of_ne_of_ne hu2_ne0.symm h01,hz0_0]
   have hnz : ¬ zc.SameCycle u2 0:=fun h => hu2_ne0 (h.eq_of_left hzc_u2);have hsc0 : z'.SameCycle u2 0:=(_o zc hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
   rw [← _p hsc0,_a1 zc hnz,
     (_v zc u2).mpr hzc_u2,(_v zc 0).mpr hzc_0]
 exact ⟨hxyz',htr',hfx',hfy',hfz',hoL_x'_u2,hoL_x'_yu2,hnx'_u2_yu2,
   hy'_u2,hoL_y'_u2,hny'_0_u2,hy'_0,hy'_1,hoL_y'_0,
   hsc_x'_u2_1,hsc_x'_yu2_0,hz'_0,hz'_u2,hoL_z'_0⟩

private def _aR (d f₁ f₂ s w₀ : ℕ) (b_rem c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
   fullCycleType y=w₀ ::ₘ b_rem∧fullCycleType z=c ∧
   oL y u=w₀ ∧ oL x u=f₁ ∧ oL x (y u)=f₂ ∧ ¬ x.SameCycle u (y u)

private lemma _as {d₁ d₂ f₁ f₂ s w₀ w_T k_T : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk : (w_T::ₘb₂_rem).card+c₂.card - 1=k_T)
   (h1 : _aR d₁ f₁ f₂ s w₀ b₁_rem c₁)
   (h2 : _x d₂ (w_T::ₘb₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x=f₁ ::ₘ (f₂ + k_T)::ₘMultiset.replicate (s+(d₂ - k_T)) 1 ∧
     fullCycleType y=(w₀ + w_T)::ₘ(b₁_rem+b₂_rem) ∧
     fullCycleType z=c₁ + c₂ ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,_,hxyu₁,_⟩;rcases h2 with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩;rw [hk] at hgoL₂ hfx₂
 have hw_mem : w_T ∈ fullCycleType y₂ := by rw [hfy₂];exact mem_cons_self _ _
 rcases _n hw_mem with ⟨v₂0,hv₂0⟩;rcases hyf₂ v₂0 with ⟨v₂,hyv₂_sc,hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w_T:=by rw [← _p hyv₂_sc,hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂)=k_T:=by rw [← _p hxv₂_sc,hgoL₂]
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ v₂));let x':=_e x₁ x₂ * swap j₁ j₂;let y':=_e y₁ y₂ * swap i₁ i₂;let z':=_e z₁ z₂;have hxyz' : x' * y' * z'=1:=_az hxyz₁ hxyz₂ u₁ v₂;have htr' : Transitive x' y' z':=_am hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂;have hnot_y : ¬ (_e y₁ y₂).SameCycle i₁ i₂ := _l y₁ y₂ u₁ v₂;have hnot_x : ¬ (_e x₁ x₂).SameCycle j₁ j₂ := _l x₁ x₂ (y₁ u₁) (y₂ v₂)
 have hfy' : fullCycleType y'=(w₀ + w_T)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_r (_e y₁ y₂) hnot_y;rw [_G,_Q,_a3,hfy₁,hfy₂,hyu₁,hyv₂] at h;have hp : ({w₀,w_T} : Multiset ℕ)={w₀}+{w_T}:=rfl;rw [hp] at h
   have hc : fullCycleType y'+({w₀}+{w_T})=((w₀ + w_T)::ₘ(b₁_rem+b₂_rem))+({w₀}+{w_T}):=by
     rw [h];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_e z₁ z₂ from rfl,_G,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=f₁ ::ₘ (f₂ + k_T)::ₘMultiset.replicate (s+(d₂ - k_T)) 1:=by
   have h:=_r (_e x₁ x₂) hnot_x;rw [_G,_Q,_a3,hfx₁,hfx₂,hxyu₁,hxv₂] at h;have hp : ({f₂,k_T} : Multiset ℕ)={f₂}+{k_T}:=rfl;rw [hp] at h
   have hc : fullCycleType x'+({f₂}+{k_T}) =
       (f₁ ::ₘ (f₂ + k_T)::ₘMultiset.replicate (s+(d₂ - k_T)) 1)+({f₂}+{k_T}):=by
     rw [h,replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel hc
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _bq {d₁ d₂ w₁ v₂ k₁ k₂ : ℕ}
   {b₁ b₂ c₁ c₂ : Multiset ℕ}
   (hk₁ : (w₁ ::ₘ b₁).card+c₁.card - 1=k₁)
   (hk₂ : (v₂ ::ₘ c₂).card+b₂.card - 1=k₂)
   (hT₁ : _x d₁ (w₁ ::ₘ b₁) c₁)
   (hT₂ : _x d₂ (v₂ ::ₘ c₂) b₂) :
   ∃ x y z : Perm (Fin (2+d₁ + d₂)),
     fullCycleType x=(k₁ + 1)::ₘ(k₂ + 1)::ₘMultiset.replicate ((d₁ - k₁)+(d₂ - k₂)) 1 ∧
     fullCycleType y=(w₁ + 2)::ₘ(b₁ + b₂) ∧
     fullCycleType z=(v₂ + 2)::ₘ(c₁ + c₂) ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _b9 with ⟨x0,y0,z0,hxyz0,htr0,hx0,hy0,hz0,hfx0,hfy0,hfz0,hoL_y0_0,_,_,hoL_z0_1⟩;rcases hT₁ with ⟨x₁,y₁,z₁,g₁,hxyz₁,htr₁,hgoL₁,hfx₁,hfy₁,hfz₁,hyf₁,_⟩;rw [hk₁] at hgoL₁ hfx₁
 have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁];exact mem_cons_self _ _
 rcases _n hw₁_mem with ⟨v₁0,hv₁0⟩;rcases hyf₁ v₁0 with ⟨v₁,hyv₁_sc,hxv₁_sc⟩
 have hyv₁ : oL y₁ v₁ = w₁ := by rw [← _p hyv₁_sc,hv₁0]
 have hxv₁ : oL x₁ (y₁ v₁)=k₁ := by rw [← _p hxv₁_sc,hgoL₁]

 let i₁ : Fin (2+d₁):=finSumFinEquiv (Sum.inl (0 : Fin 2));let i₂ : Fin (2+d₁):=finSumFinEquiv (Sum.inr v₁);let j₁ : Fin (2+d₁):=finSumFinEquiv (Sum.inl (y0 0));let j₂ : Fin (2+d₁):=finSumFinEquiv (Sum.inr (y₁ v₁));let xm:=_e x0 x₁ * swap j₁ j₂;let ym:=_e y0 y₁ * swap i₁ i₂;let zm:=_e z0 z₁;have hxyzm : xm * ym * zm=1:=_az hxyz0 hxyz₁ 0 v₁;have htrm : Transitive xm ym zm:=_am hxyz0 hxyz₁ htr0 htr₁ 0 v₁;have hnot_ym : ¬ (_e y0 y₁).SameCycle i₁ i₂ := _l y0 y₁ 0 v₁;have hnot_xm : ¬ (_e x0 x₁).SameCycle j₁ j₂ := _l x0 x₁ (y0 0) (y₁ v₁)
 have hoL_x0_0 : oL x0 0=1:=(_v x0 0).mpr (by simp [hx0])
 have hoL_x0_1 : oL x0 1=1:=(_v x0 1).mpr (by simp [hx0])
 have hy0_0 : y0 0=1:=by simp [hy0]
 have hfxm : fullCycleType xm=(k₁ + 1)::ₘ1::ₘMultiset.replicate (d₁ - k₁) 1:=by
   have h:=_r (_e x0 x₁) hnot_xm;rw [_G,_Q,_a3,hfx0,hfx₁,hy0_0,hoL_x0_1,hxv₁] at h;have hp1 : ({1,k₁} : Multiset ℕ)={1}+{k₁}:=rfl;have hp2 : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hp1,hp2] at h
   have hc : fullCycleType xm+({1}+{k₁}) =
       ((k₁ + 1)::ₘ1::ₘMultiset.replicate (d₁ - k₁) 1)+({1}+{k₁}):=by
     rw [h,show 1+k₁ = k₁ + 1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfym : fullCycleType ym=(w₁ + 2)::ₘb₁ := by
   have h:=_r (_e y0 y₁) hnot_ym;rw [_G,_Q,_a3,hfy0,hfy₁,hoL_y0_0,hyv₁] at h;have hp : ({2,w₁} : Multiset ℕ)={2}+{w₁}:=rfl;rw [hp] at h
   have hc : fullCycleType ym+({2}+{w₁})=((w₁ + 2)::ₘb₁)+({2}+{w₁}):=by
     rw [h,show 2+w₁ = w₁ + 2 by omega];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfzm : fullCycleType zm=2::ₘc₁ := by
   rw [show zm=_e z0 z₁ from rfl,_G,hfz0,hfz₁];simp only [← singleton_add]

 let u_m : Fin (2+d₁):=finSumFinEquiv (Sum.inl (1 : Fin 2))
 have hzm_inv_u : zm⁻¹ u_m=finSumFinEquiv (Sum.inl (0 : Fin 2)):=by
   have h1 : zm (finSumFinEquiv (Sum.inl (0 : Fin 2)))=u_m:=by
     change _e z0 z₁ (finSumFinEquiv (Sum.inl 0))=finSumFinEquiv (Sum.inl 1);rw [_an];simp [hz0]
   exact (Perm.inv_eq_iff_eq).mpr h1.symm
 have hoL_zm_u : oL zm⁻¹ u_m=2:=by rw [_bH,_Q,hoL_z0_1]
 have hnxm_0 : oL xm⁻¹ (zm⁻¹ u_m)=1:=by
   rw [hzm_inv_u,_bH]
   have h1 : ¬ (_e x0 x₁).SameCycle j₁ (finSumFinEquiv (Sum.inl 0)):=by
     rw [_O,hy0_0]
     intro hsc;exact absurd (hsc.eq_of_left (by simp [hx0] : x0 1=1)) (by decide)
   have h2 : ¬ (_e x0 x₁).SameCycle j₂ (finSumFinEquiv (Sum.inl 0)):=fun h =>
     _l x0 x₁ 0 (y₁ v₁) h.symm
   rw [_a0 (_e x0 x₁) h1 h2,_Q,hoL_x0_0]
 have h_edge_m : _aR (2+d₁) (k₁ + 1) 1 (d₁ - k₁) 2 c₁ ((w₁ + 2)::ₘb₁):=by
   refine ⟨xm⁻¹,zm⁻¹,ym⁻¹,u_m,_bc hxyzm,_bn htrm,
     by rw [_E,hfxm],by rw [_E,hfzm],
     by rw [_E,hfym],hoL_zm_u,?_,hnxm_0,?_⟩
   · rw [_bH]
     have hu_j1 : u_m=j₁ := by simp [u_m,j₁,hy0_0]
     rw [hu_j1,_a1 (_e x0 x₁) hnot_xm,_Q,_a3,
       hy0_0,hoL_x0_1,hxv₁,add_comm]
   · rw [hzm_inv_u,_a4]
     have hu_j1 : u_m=j₁ := by simp [u_m,j₁,hy0_0]
     rw [hu_j1];intro hsc;rcases (_o (_e x0 x₁) hnot_xm _).mp hsc with h | h
     · rw [_O,hy0_0] at h
       exact absurd (h.eq_of_left (by simp [hx0] : x0 1=1)) (by decide)
     · exact _l x0 x₁ 0 (y₁ v₁) h.symm
 have hres:=_as hk₂ h_edge_m hT₂;rcases _br hres with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show 1+k₂ = k₂ + 1 by omega]
 · rw [hfy];simp only [← singleton_add];abel
 · rw [hfz,show 2+v₂ = v₂ + 2 by omega]

private lemma _be {d₁ d₂ w₁ w₂ k₁ k₂ : ℕ}
   {b₁ b₂ c₁ c₂ : Multiset ℕ}
   (hk₁ : (w₁ ::ₘ b₁).card+c₁.card - 1=k₁)
   (hk₂ : (w₂ ::ₘ b₂).card+c₂.card - 1=k₂)
   (hT₁ : _x d₁ (w₁ ::ₘ b₁) c₁)
   (hT₂ : _x d₂ (w₂ ::ₘ b₂) c₂) :
   ∃ x y z : Perm (Fin (4+d₁ + d₂)),
     fullCycleType x=(k₁ + 2)::ₘ(k₂ + 2)::ₘMultiset.replicate ((d₁ - k₁)+(d₂ - k₂)) 1 ∧
     fullCycleType y=(w₁ + 2)::ₘ(w₂ + 2)::ₘ(b₁ + b₂) ∧
     fullCycleType z=2::ₘ2::ₘ(c₁ + c₂) ∧
     x * y * z=1∧Transitive x y z:=by

 rcases _b9 with ⟨x0,y0,z0,hxyz0,htr0,hx0,hy0,_,hfx0,hfy0,hfz0,hoL_y0_0,_,_,_⟩
 have hnx0 : ¬ x0.SameCycle 0 (y0 0):=by
   rw [show y0 0=1 by simp [hy0]]
   intro h;exact absurd (h.eq_of_left (by simp [hx0] : x0 0=0)) (by decide)
 let u2 : Fin 4:=(0 : Fin 2).succ.succ;let yu2 : Fin 4:=(y0 0).succ.succ;let x2 : Perm (Fin 4):=swap u2 1 * _u (_u x0) * swap yu2 0;let y2 : Perm (Fin 4):=_u (_u y0) * swap 0 1;let z2 : Perm (Fin 4):=(swap u2 1 * _u (_u z0) * swap u2 1) * swap u2 0
 rcases _bG hxyz0 htr0 (0 : Fin 2) hnx0 with
   ⟨hxyz2,htr2,hfx2,hfy2,hfz2,hoL_x2_u2,hoL_x2_yu2,hnx2_u2_yu2,
    hy2_u2,hoL_y2_u2,hny2_0_u2,hy2_0,_,hoL_y2_0,hsc_x2_u2_1,_,_,_,_⟩
 have hoL_x0_0 : oL x0 0=1:=(_v x0 0).mpr (by simp [hx0])
 have hoL_x0_y0 : oL x0 (y0 0)=1:=(_v x0 (y0 0)).mpr (by simp [hx0])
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
 rcases _n hw₁_mem with ⟨v₁0,hv₁0⟩;rcases hyf₁ v₁0 with ⟨v₁,hyv₁_sc,hxv₁_sc⟩
 have hyv₁ : oL y₁ v₁ = w₁ := by rw [← _p hyv₁_sc,hv₁0]
 have hxv₁ : oL x₁ (y₁ v₁)=k₁ := by rw [← _p hxv₁_sc,hgoL₁]
 let i₁ : Fin (4+d₁):=finSumFinEquiv (Sum.inl (0 : Fin 4));let i₂ : Fin (4+d₁):=finSumFinEquiv (Sum.inr v₁);let j₁ : Fin (4+d₁):=finSumFinEquiv (Sum.inl (y2 0));let j₂ : Fin (4+d₁):=finSumFinEquiv (Sum.inr (y₁ v₁));let xm:=_e x2 x₁ * swap j₁ j₂;let ym:=_e y2 y₁ * swap i₁ i₂;let zm:=_e z2 z₁;have hxyzm : xm * ym * zm=1:=_az hxyz2 hxyz₁ 0 v₁;have htrm : Transitive xm ym zm:=_am hxyz2 hxyz₁ htr2 htr₁ 0 v₁;have hnot_ym : ¬ (_e y2 y₁).SameCycle i₁ i₂ := _l y2 y₁ 0 v₁;have hnot_xm : ¬ (_e x2 x₁).SameCycle j₁ j₂ := _l x2 x₁ (y2 0) (y₁ v₁)
 have hoL_x2_1 : oL x2 (y2 0)=2:=by
   rw [hy2_0,← _p hsc_x2_u2_1,hoL_x2_u2,hoL_x0_0]
 have hfxm : fullCycleType xm=(k₁ + 2)::ₘ2::ₘMultiset.replicate (d₁ - k₁) 1:=by
   have h:=_r (_e x2 x₁) hnot_xm;rw [_G,_Q,_a3,hfx2_eq,hfx₁,hoL_x2_1,hxv₁] at h;have hp : ({2,k₁} : Multiset ℕ)={2}+{k₁}:=rfl;rw [hp] at h
   have hc : fullCycleType xm+({2}+{k₁}) =
       ((k₁ + 2)::ₘ2::ₘMultiset.replicate (d₁ - k₁) 1)+({2}+{k₁}):=by
     rw [h,show 2+k₁ = k₁ + 2 by omega];simp only [replicate_zero,← singleton_add];abel
   exact add_right_cancel hc
 have hfym : fullCycleType ym=2::ₘ(w₁ + 2)::ₘb₁ := by
   have h:=_r (_e y2 y₁) hnot_ym;rw [_G,_Q,_a3,hfy2_eq,hfy₁,hoL_y2_0,hyv₁] at h;have hp : ({2,w₁} : Multiset ℕ)={2}+{w₁}:=rfl;rw [hp] at h
   have hc : fullCycleType ym+({2}+{w₁})=(2::ₘ(w₁ + 2)::ₘb₁)+({2}+{w₁}):=by
     rw [h,show 2+w₁ = w₁ + 2 by omega];simp only [← singleton_add];abel
   exact add_right_cancel hc
 have hfzm : fullCycleType zm=2::ₘ2::ₘc₁ := by
   rw [show zm=_e z2 z₁ from rfl,_G,hfz2_eq,hfz₁];simp only [← singleton_add];abel

 let u_m : Fin (4+d₁):=finSumFinEquiv (Sum.inl u2)
 have hny_u2 : ¬ (_e y2 y₁).SameCycle i₁ u_m:=by
   rw [_O];exact hny2_0_u2
 have hny_u2_2 : ¬ (_e y2 y₁).SameCycle i₂ u_m:=fun h =>
   _l y2 y₁ u2 v₁ h.symm
 have hym_u2 : ym u_m=finSumFinEquiv (Sum.inl yu2):=by
   have hne1 : u_m≠ i₁ := fun h => hny_u2 (h ▸ SameCycle.refl _ _);have hne2 : u_m≠ i₂ := fun h => hny_u2_2 (h ▸ SameCycle.refl _ _);change _e y2 y₁ (swap i₁ i₂ u_m)=finSumFinEquiv (Sum.inl yu2);rw [swap_apply_of_ne_of_ne hne1 hne2,_an,hy2_u2]
 have hnx_yu2_1 : ¬ (_e x2 x₁).SameCycle j₁ (ym u_m):=by
   rw [hym_u2,_O,hy2_0];exact fun h => hnx2_u2_yu2 (hsc_x2_u2_1.trans h)
 have hnx_yu2_2 : ¬ (_e x2 x₁).SameCycle j₂ (ym u_m):=by
   rw [hym_u2];exact fun h => _l x2 x₁ yu2 (y₁ v₁) h.symm
 have h_edge_m : _aR (4+d₁) (k₁ + 2) 2 (d₁ - k₁) 2 ((w₁ + 2)::ₘb₁) (2::ₘ2::ₘc₁):=by
   refine ⟨xm,ym,zm,u_m,hxyzm,htrm,hfxm,hfym,hfzm,?_,?_,?_,?_⟩
   · rw [_a0 (_e y2 y₁) hny_u2 hny_u2_2,_Q,hoL_y2_u2,hoL_y0_0]
   · have hsc : xm.SameCycle j₁ u_m :=
       (_o (_e x2 x₁) hnot_xm u_m).mpr
         (Or.inl ((_O x2 x₁ (y2 0) u2).mpr (by rw [hy2_0];exact hsc_x2_u2_1.symm)))
     rw [← _p hsc,_a1 (_e x2 x₁) hnot_xm,
       _Q,_a3,hoL_x2_1,hxv₁];omega
   · rw [_a0 (_e x2 x₁) hnx_yu2_1 hnx_yu2_2,hym_u2,
       _Q,hoL_x2_yu2,hoL_x0_y0]
   · intro hsc
     have hsc1 : xm.SameCycle j₁ u_m :=
       (_o (_e x2 x₁) hnot_xm u_m).mpr
         (Or.inl ((_O x2 x₁ (y2 0) u2).mpr (by rw [hy2_0];exact hsc_x2_u2_1.symm)))
     rcases (_o (_e x2 x₁) hnot_xm (ym u_m)).mp (hsc1.trans hsc) with h | h
     · exact hnx_yu2_1 h
     · exact hnx_yu2_2 h
 rcases _as hk₂ h_edge_m hT₂ with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩;refine ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show 2+k₂ = k₂ + 2 by omega]
 · rw [hfy,show 2+w₂ = w₂ + 2 by omega];simp only [← singleton_add];abel
 · rw [hfz];simp only [← singleton_add];abel

private lemma _aU {m : Multiset ℕ} (hgcd : m.gcd=1) :
   ∃ w ∈ m,¬ 2 ∣ w:=by
 by_contra h
 push Not at h;have hdvd : 2 ∣ m.gcd:=dvd_gcd.mpr h;rw [hgcd] at hdvd;omega

private lemma _bt {d : ℕ} {a : Multiset ℕ}
   (ha : Branch d a) (ha5 : 5≤ a.card) (hr2 : (a.filter (2≤ ·)).card=2) (h2a : 2 ∉ a) :
   ∃ p q s : ℕ,
     3≤ p∧p≤ q∧3≤ s∧a.card=s+2∧p+q+s=d ∧
     a=p::ₘq::ₘMultiset.replicate s 1:=by
 have hpart:=filter_add_not (2≤ ·) a
 have h1s : a.filter (fun n => ¬ 2≤ n)=Multiset.replicate (a.filter (fun n => ¬ 2≤ n)).card 1 :=
   _aH (fun x hx => by
     rw [Multiset.mem_filter] at hx
     have:=ha.1 x hx.1;omega)
 have hge2_card : (a.filter (2≤ ·)).card=2:=hr2;rcases Multiset.card_eq_two.mp hge2_card with ⟨p0,q0,hpair⟩
 have hp0_mem : p0 ∈ a.filter (2≤ ·):=by rw [hpair];exact mem_cons_self _ _
 have hq0_mem : q0 ∈ a.filter (2≤ ·):=by rw [hpair];exact mem_cons_of_mem (Multiset.mem_singleton_self _)
 rw [Multiset.mem_filter] at hp0_mem hq0_mem
 have hp0_ge3 : 3≤ p0:=by
   have : p0≠ 2:=fun h => h2a (h ▸ hp0_mem.1);omega
 have hq0_ge3 : 3≤ q0:=by
   have : q0≠ 2:=fun h => h2a (h ▸ hq0_mem.1);omega
 set s:=(a.filter (fun n => ¬ 2≤ n)).card
 have ha_eq0 : a=p0::ₘq0::ₘMultiset.replicate s 1:=by
   rw [← hpart,hpair,h1s];simp only [Multiset.insert_eq_cons,← singleton_add];abel
 have hcard : a.card=s+2:=by
   have:=congrArg Multiset.card ha_eq0;simp at this;omega
 have hsum : p0+q0+s=d:=by
   have:=congrArg Multiset.sum ha_eq0;simp [ha.2.1] at this;omega
 by_cases hle : p0≤ q0
 · exact ⟨p0,q0,s,hp0_ge3,hle,by omega,hcard,hsum,ha_eq0⟩
 · exact ⟨q0,p0,s,hq0_ge3,by omega,by omega,hcard,by omega,
     by rw [ha_eq0,Multiset.cons_swap]⟩

private lemma _w {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) (hgcd : m.gcd=1) :
   2 * m.card+1≤ m.sum:=by
 rcases _aU hgcd with ⟨w,hwm,hw_odd⟩
 have hw3 : 3≤ w:=by have:=hm2 w hwm;omega
 have herase : w::ₘm.erase w=m:=cons_erase hwm
 have hge2 : 2 * (m.erase w).card≤ (m.erase w).sum :=
   _a (fun x hx => hm2 x (mem_of_mem_erase hx))
 have hc : (m.erase w).card+1=m.card:=by
   have:=congrArg Multiset.card herase;simp at this;omega
 have hs : w+(m.erase w).sum=m.sum:=by
   have:=congrArg Multiset.sum herase;simp at this;exact this
 clear * - hw3 hge2 hc hs;omega

private lemma _F {d p q s w v : ℕ} {b c b₁ c₁ : Multiset ℕ}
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
 have hT1 : _x d₁ ((w - 2)::ₘb₁) c₁ := by
   apply _al (((w - 2)::ₘb₁).card+c₁.card) rfl (by simp) hc1_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · clear * - hw3;omega
     · have:=hb1_ge2 x hx';omega
   · intro y hy;have:=hc1_ge2 y hy;omega
   · simp only [sum_cons];clear * - hbal;omega
   · rfl
   · have hgcd : (((w - 2)::ₘb₁)+c₁).gcd=1:=by
       rcases hgcd1 with rfl | h2b | h2c
       · exact _Z (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       · exact _t
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw_odd hw3;omega)
           (mem_add.mpr (Or.inl (mem_cons_of_mem h2b)))
       · exact _t
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw_odd hw3;omega)
           (mem_add.mpr (Or.inr h2c))
     rw [hgcd];simp only [card_cons];clear * - hd1_ge hp_eq hp3;omega
 have hT2 : _x d₂ ((v - 2)::ₘc₂) b₂ := by
   apply _al (((v - 2)::ₘc₂).card+b₂.card) rfl (by simp) hb2_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · clear * - hv3;omega
     · have:=hc2_ge2 x hx';omega
   · intro y hy;have:=hb2_ge2 y hy;omega
   · simp only [sum_cons];clear * - hd2_eq;omega
   · rfl
   · have hgcd : (((v - 2)::ₘc₂)+b₂).gcd=1:=by
       rcases hgcd2 with rfl | h2b | h2c
       · exact _Z (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       · exact _t
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hv_odd hv3;omega)
           (mem_add.mpr (Or.inr h2b))
       · exact _t
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hv_odd hv3;omega)
           (mem_add.mpr (Or.inl (mem_cons_of_mem h2c)))
     rw [hgcd];simp only [card_cons];clear * - hd2_ge hb2_card hc2_card hcard hp_eq hq3;omega
 have hk1 : ((w - 2)::ₘb₁).card+c₁.card - 1=p - 1:=by
   simp only [card_cons];clear * - hp_eq hp3;omega
 have hk2 : ((v - 2)::ₘc₂).card+b₂.card - 1=q - 1:=by
   simp only [card_cons];clear * - hb2_card hc2_card hcard hp_eq hq3;omega
 rcases _bq hk1 hk2 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 refine _b7 (show 2+d₁ + d₂ = d by clear * - hb2_sum hbal hw3;omega)
   ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show p - 1+1=p by clear * - hp3;omega,
     show q - 1+1=q by clear * - hq3;omega,
     show (d₁ - (p - 1))+(d₂ - (q - 1))=s by clear * - hd1_ge hd2_ge hb2_sum hbal hw3 hd hp3 hq3;omega]
 · rw [hfy,← hb_eq,show w - 2+2=w by clear * - hw3;omega]
   simp only [← singleton_add];abel
 · rw [hfz,← hc_eq,show v - 2+2=v by clear * - hv3;omega]
   simp only [← singleton_add];abel

private lemma _ag {d p q s w₁ w₂ : ℕ} {b c b₁ c₁ : Multiset ℕ}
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
 have hT1 : _x d₁ ((w₁ - 2)::ₘb₁) c₁ := by
   apply _al (((w₁ - 2)::ₘb₁).card+c₁.card) rfl (by simp) hc1_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · clear * - hw1_3;omega
     · have:=hb1_ge2 x hx';omega
   · intro y hy;have:=hc1_ge2 y hy;omega
   · simp only [sum_cons];clear * - hbal;omega
   · rfl
   · have hgcd : (((w₁ - 2)::ₘb₁)+c₁).gcd=1:=by
       rcases hgcd1 with rfl | h2b | h2c
       · exact _Z (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       · exact _t
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw1_odd hw1_3;omega)
           (mem_add.mpr (Or.inl (mem_cons_of_mem h2b)))
       · exact _t
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw1_odd hw1_3;omega)
           (mem_add.mpr (Or.inr h2c))
     rw [hgcd];simp only [card_cons];clear * - hd1_ge hp_eq hp4;omega
 have hT2 : _x d₂ ((w₂ - 2)::ₘb₂) c₂ := by
   apply _al (((w₂ - 2)::ₘb₂).card+c₂.card) rfl (by simp) hc2_ne
   · intro x hx;rcases mem_cons.mp hx with rfl | hx'
     · clear * - hw2_3;omega
     · have:=hb2_ge2 x hx';omega
   · intro y hy;have:=hc2_ge2 y hy;omega
   · simp only [sum_cons];clear * - hd2_eq;omega
   · rfl
   · have hgcd : (((w₂ - 2)::ₘb₂)+c₂).gcd=1:=by
       rcases hgcd2 with rfl | h2b | h2c
       · exact _Z (mem_add.mpr (Or.inl (mem_cons_self _ _)))
       · exact _t
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw2_odd hw2_3;omega)
           (mem_add.mpr (Or.inl (mem_cons_of_mem h2b)))
       · exact _t
           (mem_add.mpr (Or.inl (mem_cons_self _ _))) (by clear * - hw2_odd hw2_3;omega)
           (mem_add.mpr (Or.inr h2c))
     rw [hgcd];simp only [card_cons];clear * - hd2_ge hb2_card hc2_card hcard hp_eq hq4;omega
 have hk1 : ((w₁ - 2)::ₘb₁).card+c₁.card - 1=p - 2:=by
   simp only [card_cons];clear * - hp_eq hp4;omega
 have hk2 : ((w₂ - 2)::ₘb₂).card+c₂.card - 1=q - 2:=by
   simp only [card_cons];clear * - hb2_card hc2_card hcard hp_eq hq4;omega
 rcases _be hk1 hk2 hT1 hT2 with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
 refine _b7 (show 4+d₁ + d₂ = d by clear * - hc2_sum;omega)
   ⟨x,y,z,?_,?_,?_,hxyz,htr⟩
 · rw [hfx,show p - 2+2=p by clear * - hp4;omega,
     show q - 2+2=q by clear * - hq4;omega,
     show (d₁ - (p - 2))+(d₂ - (q - 2))=s by clear * - hd1_ge hd2_ge hc2_sum hd hp4 hq4;omega]
 · rw [hfy,← hb_eq,show w₁ - 2+2=w₁ by clear * - hw1_3;omega,
     show w₂ - 2+2=w₂ by clear * - hw2_3;omega]
   simp only [← singleton_add];abel
 · rw [hfz,← hc_eq];simp only [← singleton_add];abel

private lemma _ab (s : Multiset ℕ) :
   (s.map (fun x => ({x} : Multiset ℕ))).join=s:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih => simp [ih]

private lemma _a7 {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) (hgcd : m.gcd=1) :
   ∃ u : ℕ,¬ 2 ∣ u∧3≤ u∧u ∈ m ∧ ∀ x ∈ m,x % 2=1→ u≤ x:=by
 let od:=m.filter (fun n => n % 2=1)
 have hod_ne : od≠ 0:=by
   intro h0
   have h2dvd : ∀ x ∈ m,2 ∣ x:=fun x hx => by
     by_contra hnd
     have hm_od : x ∈ od:=Multiset.mem_filter.mpr ⟨hx,by omega⟩
     rw [h0] at hm_od;simp at hm_od
   have h2g : 2 ∣ m.gcd:=dvd_gcd.mpr h2dvd;rw [hgcd] at h2g;omega
 rcases _J hod_ne with ⟨u,hu,hmin⟩;rcases Multiset.mem_filter.mp hu with ⟨hum,hu1⟩
 exact ⟨u,by omega,by have:=hm2 u hum;omega,hum,fun x hx hx1 => hmin x (Multiset.mem_filter.mpr ⟨hx,hx1⟩)⟩

private lemma _aE {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) (hgcd : m.gcd=1) :
   ∃ u : ℕ,¬ 2 ∣ u∧3≤ u∧u ∈ m ∧ ∀ x ∈ m,x % 2=1→ x≤ u:=by
 let od:=m.filter (fun n => n % 2=1)
 have hod_ne : od≠ 0:=by
   intro h0
   have h2dvd : ∀ x ∈ m,2 ∣ x:=fun x hx => by
     by_contra hnd
     have hm_od : x ∈ od:=Multiset.mem_filter.mpr ⟨hx,by omega⟩
     rw [h0] at hm_od;simp at hm_od
   have h2g : 2 ∣ m.gcd:=dvd_gcd.mpr h2dvd;rw [hgcd] at h2g;omega
 rcases _a5 hod_ne with ⟨u,hu,hmax⟩;rcases Multiset.mem_filter.mp hu with ⟨hum,hu1⟩
 exact ⟨u,by omega,by have:=hm2 u hum;omega,hum,fun x hx hx1 => hmax x (Multiset.mem_filter.mpr ⟨hx,hx1⟩)⟩

private lemma _ai {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x)
   (h2 : 2≤ (m.filter (fun n => n % 2=1)).card) :
   ∃ u₁ u₂ : ℕ,¬ 2 ∣ u₁ ∧ 3≤ u₁ ∧ ¬ 2 ∣ u₂ ∧ 3≤ u₂ ∧ u₁ ≤ u₂ ∧
     u₁ ::ₘ u₂ ::ₘ 0≤ m ∧
     (∀ x ∈ m,x % 2=1→ u₁ ≤ x) ∧
     (∀ x ∈ m,x % 2=1→ x≤ u₂):=by
 let od:=m.filter (fun n => n % 2=1)
 have hne1 : od≠ 0:=Multiset.card_pos.mp (by dsimp only [od];clear * - h2;omega)
 rcases _J hne1 with ⟨u₁,hu1,hmin1⟩;let od1:=od.erase u₁
 have hne2 : od1≠ 0:=by
   apply Multiset.card_pos.mp;dsimp only [od1];rw [Multiset.card_erase_of_mem hu1,Nat.pred_eq_sub_one];dsimp only [od];clear * - h2;omega
 rcases _a5 hne2 with ⟨u₂,hu2,hmax2⟩;have hu2_od : u₂ ∈ od:=mem_of_mem_erase hu2
 have hle : u₁ ::ₘ u₂ ::ₘ 0≤ od:=by
   have h1:=cons_le_cons u₁ (singleton_le.mpr hu2)
   rwa [cons_erase hu1] at h1
 rcases Multiset.mem_filter.mp hu1 with ⟨hu1m,hu1o⟩;rcases Multiset.mem_filter.mp hu2_od with ⟨hu2m,hu2o⟩;have h12 : u₁ ≤ u₂ := hmin1 u₂ hu2_od
 refine ⟨u₁,u₂,by omega,by have:=hm2 u₁ hu1m;omega,by omega,by have:=hm2 u₂ hu2m;omega,
   h12,le_trans hle (filter_le _ m),
   fun x hx hx1 => hmin1 x (Multiset.mem_filter.mpr ⟨hx,hx1⟩),
   fun x hx hx1 => ?_⟩
 by_cases hxu : x=u₁
 · subst hxu;exact h12
 · have hmem : x ∈ od1:=(mem_erase_of_ne hxu).mpr (Multiset.mem_filter.mpr ⟨hx,hx1⟩);exact hmax2 x hmem

private lemma _aj {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x)
   (h2 : 2≤ (m.filter (fun n => n % 2=1)).card) :
   ∃ u₁ u₂ : ℕ,¬ 2 ∣ u₁ ∧ 3≤ u₁ ∧ ¬ 2 ∣ u₂ ∧ 3≤ u₂ ∧ u₁ ≤ u₂ ∧
     u₁ ::ₘ u₂ ::ₘ 0≤ m∧(∀ x ∈ m,x % 2=1→ u₁ ≤ x)∧(2≤ m.count 3→ u₂ = 3):=by
 let od:=m.filter (fun n => n % 2=1)
 have hne1 : od≠ 0:=Multiset.card_pos.mp (by dsimp only [od];clear * - h2;omega)
 rcases _J hne1 with ⟨u₁,hu1,hmin1⟩;let od1:=od.erase u₁
 have hne2 : od1≠ 0:=by
   apply Multiset.card_pos.mp;dsimp only [od1];rw [Multiset.card_erase_of_mem hu1,Nat.pred_eq_sub_one];dsimp only [od];clear * - h2;omega
 rcases _J hne2 with ⟨u₂,hu2,hmin2⟩;have hu2_od : u₂ ∈ od:=mem_of_mem_erase hu2
 have hle : u₁ ::ₘ u₂ ::ₘ 0≤ od:=by
   have h1:=cons_le_cons u₁ (singleton_le.mpr hu2)
   rwa [cons_erase hu1] at h1
 rcases Multiset.mem_filter.mp hu1 with ⟨hu1m,hu1o⟩;rcases Multiset.mem_filter.mp hu2_od with ⟨hu2m,hu2o⟩
 refine ⟨u₁,u₂,by omega,by have:=hm2 u₁ hu1m;omega,by omega,by have:=hm2 u₂ hu2m;omega,
   hmin1 u₂ hu2_od,le_trans hle (filter_le _ m),
   fun x hx hx1 => hmin1 x (Multiset.mem_filter.mpr ⟨hx,hx1⟩),?_⟩
 intro h3
 have h3_od : 2≤ od.count 3:=by
   dsimp only [od];rw [count_filter_of_pos (by decide)];exact h3
 have h3_od1 : 3 ∈ od1:=by
   rw [← count_pos];dsimp only [od1]
   by_cases h : 3=u₁
   · subst h;rw [Multiset.count_erase_self];omega
   · rw [Multiset.count_erase_of_ne h];omega
 have hu2_le3:=hmin2 3 h3_od1;have hu2_ge3:=hm2 u₂ hu2m;omega

private lemma _aa {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x)
   (h3 : 3≤ (m.filter (fun n => n % 2=1)).card) :
   ∃ u₁ u₂ u₃ : ℕ,¬ 2 ∣ u₁ ∧ 3≤ u₁ ∧ ¬ 2 ∣ u₂ ∧ 3≤ u₂ ∧ ¬ 2 ∣ u₃ ∧ 3≤ u₃ ∧
     u₁ ≤ u₂ ∧ u₂ ≤ u₃ ∧ u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ m ∧
     (∀ x ∈ m,x % 2=1→ u₁ ≤ x)∧(∀ x ∈ m,x % 2=1→ x≤ u₃):=by
 let od:=m.filter (fun n => n % 2=1)
 have hne1 : od≠ 0:=Multiset.card_pos.mp (by dsimp only [od];clear * - h3;omega)
 rcases _J hne1 with ⟨u₁,hu1,hmin1⟩;let od1:=od.erase u₁
 have hod1_c : 2≤ od1.card:=by
   dsimp only [od1];rw [Multiset.card_erase_of_mem hu1,Nat.pred_eq_sub_one];dsimp only [od];clear * - h3;omega
 have hod1_ne : od1≠ 0:=Multiset.card_pos.mp (by clear * - hod1_c;omega)
 rcases _J hod1_ne with ⟨u₂,hu2,hmin2⟩;let od2:=od1.erase u₂
 have hod2_ne : od2≠ 0:=by
   apply Multiset.card_pos.mp;dsimp only [od2];rw [Multiset.card_erase_of_mem hu2,Nat.pred_eq_sub_one];clear * - hod1_c;omega
 rcases _a5 hod2_ne with ⟨u₃,hu3,hmax3⟩;have hu2_od : u₂ ∈ od:=mem_of_mem_erase hu2;have hu3_od1 : u₃ ∈ od1:=mem_of_mem_erase hu3;have hu3_od : u₃ ∈ od:=mem_of_mem_erase hu3_od1
 have hle : u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ od:=by
   have h1:=cons_le_cons u₂ (singleton_le.mpr hu3);rw [cons_erase hu2] at h1;have h2:=cons_le_cons u₁ h1
   rwa [cons_erase hu1] at h2
 rcases Multiset.mem_filter.mp hu1 with ⟨hu1m,hu1o⟩;rcases Multiset.mem_filter.mp hu2_od with ⟨hu2m,hu2o⟩;rcases Multiset.mem_filter.mp hu3_od with ⟨hu3m,hu3o⟩;have h12 : u₁ ≤ u₂ := hmin1 u₂ hu2_od;have h23 : u₂ ≤ u₃ := hmin2 u₃ hu3_od1
 refine ⟨u₁,u₂,u₃,by omega,by have:=hm2 u₁ hu1m;omega,
   by omega,by have:=hm2 u₂ hu2m;omega,by omega,by have:=hm2 u₃ hu3m;omega,
   h12,h23,le_trans hle (filter_le _ m),
   fun x hx hx1 => hmin1 x (Multiset.mem_filter.mpr ⟨hx,hx1⟩),
   fun x hx hx1 => ?_⟩
 by_cases hx1e : x=u₁
 · subst hx1e;exact le_trans h12 h23
 · by_cases hx2e : x=u₂
   · subst hx2e;exact h23
   · have hmem1 : x ∈ od1:=(mem_erase_of_ne hx1e).mpr (Multiset.mem_filter.mpr ⟨hx,hx1⟩);have hmem2 : x ∈ od2:=(mem_erase_of_ne hx2e).mpr hmem1;exact hmax3 x hmem2

private lemma _R {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) :
   m.count 2+m.count 3+m.count 4+(m.filter (5≤ ·)).card=m.card ∧
   2 * m.count 2+3 * m.count 3+4 * m.count 4+5 * (m.filter (5≤ ·)).card +
     ((m.filter (5≤ ·)).map (· - 5)).sum=m.sum:=by
 have hsp2 : m.filter (· ≠ 2)+Multiset.replicate (m.count 2) 2=m:=_b 2
 have hm3_c3 : (m.filter (· ≠ 2)).count 3=m.count 3:=count_filter_of_pos (by decide)
 have hsp3 : (m.filter (· ≠ 2)).filter (· ≠ 3)+Multiset.replicate (m.count 3) 3=m.filter (· ≠ 2):=by
   rw [← hm3_c3];exact _b 3
 have hm4_c4 : ((m.filter (· ≠ 2)).filter (· ≠ 3)).count 4=m.count 4:=by
   rw [count_filter_of_pos (by decide),count_filter_of_pos (by decide)]
 have hsp4 : ((m.filter (· ≠ 2)).filter (· ≠ 3)).filter (· ≠ 4)+Multiset.replicate (m.count 4) 4 =
     (m.filter (· ≠ 2)).filter (· ≠ 3):=by
   rw [← hm4_c4];exact _b 4
 have hm5_eq : ((m.filter (· ≠ 2)).filter (· ≠ 3)).filter (· ≠ 4)=m.filter (5≤ ·):=by
   rw [Multiset.ext];intro x;simp only [count_filter]
   by_cases hxm : x ∈ m
   · have h2:=hm2 x hxm
     by_cases h5 : 5≤ x
     · have hne2 : x≠ 2:=by omega
       have hne3 : x≠ 3:=by omega
       have hne4 : x≠ 4:=by omega
       simp [h5,hne2,hne3,hne4]
     · have hnot : ¬ (x≠ 4∧x≠ 3∧x≠ 2):=by omega
       by_cases h4 : x=4
       · simp [h4]
       · by_cases h3 : x=3
         · simp [h3]
         · have h2e : x=2:=by omega
           simp [h2e]
   · have hc0 : m.count x=0:=count_eq_zero.mpr hxm;simp [hc0]
 rw [hm5_eq] at hsp4;have hc2:=congrArg Multiset.card hsp2;have hc3:=congrArg Multiset.card hsp3;have hc4:=congrArg Multiset.card hsp4;have hs2:=congrArg Multiset.sum hsp2;have hs3:=congrArg Multiset.sum hsp3;have hs4:=congrArg Multiset.sum hsp4;simp only [card_add,card_replicate] at hc2 hc3 hc4;simp only [sum_add,sum_replicate,smul_eq_mul] at hs2 hs3 hs4
 have hm5_sum : ((m.filter (5≤ ·)).map (· - 5)).sum+5 * (m.filter (5≤ ·)).card=(m.filter (5≤ ·)).sum:=by
   have hge : ∀ x ∈ m.filter (5≤ ·),5≤ x:=fun x hx => (Multiset.mem_filter.mp hx).2;generalize m.filter (5≤ ·)=s at hge ⊢
   induction s using Multiset.induction_on with
   | empty => simp
   | cons a t ih =>
     have ha:=hge a (mem_cons_self _ _);have ht:=ih (fun y hy => hge y (mem_cons_of_mem hy));simp only [map_cons,sum_cons,card_cons] at ht ⊢;omega
 exact ⟨by omega,by omega⟩

private lemma _Y (m : Multiset ℕ) :
   (m.filter (fun n => n % 2=1)).card % 2=m.sum % 2:=by
 induction m using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases ha : a % 2=1
   · rw [filter_cons_of_pos (p:=fun n => n % 2=1) t ha,card_cons,sum_cons];omega
   · rw [Multiset.filter_cons_of_neg (p:=fun n => n % 2=1) t ha,sum_cons];omega

private lemma _aw {m : Multiset ℕ} :
   (m.filter (5≤ ·)).card≤ m.count 5+((m.filter (5≤ ·)).map (· - 5)).sum:=by
 have hsp : (m.filter (5≤ ·)).filter (· ≠ 5)+Multiset.replicate ((m.filter (5≤ ·)).count 5) 5 =
     m.filter (5≤ ·):=_b 5
 have hc5 : (m.filter (5≤ ·)).count 5=m.count 5:=count_filter_of_pos (by decide)
 rw [hc5] at hsp;have hcard:=congrArg Multiset.card hsp;simp only [card_add,card_replicate] at hcard
 have hle : ((m.filter (5≤ ·)).filter (· ≠ 5)).card≤ ((m.filter (5≤ ·)).map (· - 5)).sum:=by
   have hadd:=congrArg (fun s => (s.map (· - 5)).sum) hsp;simp only [Multiset.map_add,sum_add] at hadd
   have h1 : ∀ s : Multiset ℕ,(∀ x ∈ s,6≤ x)→ s.card≤ (s.map (· - 5)).sum:=fun s hs => by
     induction s using Multiset.induction_on with
     | empty => simp
     | cons a t ih =>
       have ha:=hs a (mem_cons_self _ _);have ht:=ih (fun y hy => hs y (mem_cons_of_mem hy));simp only [card_cons,map_cons,sum_cons];omega
   have h2:=h1 ((m.filter (5≤ ·)).filter (· ≠ 5)) (fun x hx => by
     rcases Multiset.mem_filter.mp hx with ⟨h5,hne⟩
     have:=(Multiset.mem_filter.mp h5).2;omega)
   omega
 omega

private lemma _aT {d p q s u v K3 K4 K5 LX : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu_odd : ¬ 2 ∣ u) (hu3 : 3≤ u) (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hb_res : u::ₘ(Multiset.replicate K3 3+Multiset.replicate K4 4+Multiset.replicate K5 5)≤ b.filter (· ≠ 2))
   (hv_mem : v ∈ c)
   (hUX_ge : LX≤ 4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX)
   (hUY_ge : 4≤ 4 * c.count 2 - 4 - (K3+2 * K4+3 * K5))
   (hX₀ : LX+(u - 2)≤ 2 * (p - 1))
   (hcov : ∀ X : ℕ,LX≤ X→ X≤ 4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX →
     ∃ kb k3 k4 k5 : ℕ,kb≤ b.count 2∧k3≤ K3∧k4≤ K4∧k5≤ K5 ∧
       4 * kb+5 * k3+6 * k4+7 * k5=X)
   (hsupB :
     let UX:=4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX;let MB:=UX - LX+1;let b_left:=b.filter (· ≠ 2) - (u::ₘ(Multiset.replicate K3 3+Multiset.replicate K4 4+Multiset.replicate K5 5));let b_drop:=b_left.filter (fun x => ¬ x+2≤ MB)
     (2 * (p - 1) - (u - 2))+((c.filter (· ≠ 2)).erase v).sum - 2 * ((c.filter (· ≠ 2)).erase v).card ≤
       UX+(b_left.sum+2 * b_left.card) - (b_drop.sum+2 * b_drop.card))
   (hsupC :
     let UY:=4 * c.count 2 - 4 - (K3+2 * K4+3 * K5);let MC:=UY - 3;let b_left:=b.filter (· ≠ 2) - (u::ₘ(Multiset.replicate K3 3+Multiset.replicate K4 4+Multiset.replicate K5 5));let c_left:=(c.filter (· ≠ 2)).erase v;let c_drop:=c_left.filter (fun y => ¬ y+2≤ MC)
     (2 * (p - 1)+(u - 2))+(b_left.sum - 2 * b_left.card) ≤
       UY+(c_left.sum+2 * c_left.card) - (c_drop.sum+2 * c_drop.card)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by clear * - hv3;omega⟩
 let resB:=u::ₘ(Multiset.replicate K3 3+Multiset.replicate K4 4+Multiset.replicate K5 5);let b_left:=b_n2 - resB;let c_left:=c_n2.erase v;have hb_left_eq : b_left+resB=b_n2:=tsub_add_cancel_of_le hb_res;have hc_left_eq : v::ₘc_left=c_n2:=cons_erase hv_cn2;let UX:=4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX;let UY:=4 * c.count 2 - 4 - (K3+2 * K4+3 * K5);let MB:=UX - LX+1;let MC:=UY - 3;let b_keep:=b_left.filter (fun x => x+2≤ MB);let b_drop:=b_left.filter (fun x => ¬ x+2≤ MB);let c_keep:=c_left.filter (fun y => y+2≤ MC);let c_drop:=c_left.filter (fun y => ¬ y+2≤ MC);have hbk_sp : b_keep+b_drop=b_left:=filter_add_not _ b_left;have hck_sp : c_keep+c_drop=c_left:=filter_add_not _ c_left
 have hb_ge3 : ∀ x ∈ b_left,3≤ x:=fun x hx => by
   have h1:=mem_of_le (sub_le_self _ _) hx;rcases Multiset.mem_filter.mp h1 with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hc_ge3 : ∀ y ∈ c_left,3≤ y:=fun y hy => by
   have h1:=mem_of_mem_erase hy;rcases Multiset.mem_filter.mp h1 with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 let mB : Multiset (Multiset ℕ):=b_keep.map (fun x => {x});let mC : Multiset (Multiset ℕ):=c_keep.map (fun y => {y});let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;have hB_join : mB.join=b_keep:=_ab b_keep;have hC_join : mC.join=c_keep:=_ab c_keep
 have hB_w : (mB.map wF).sum=b_keep.sum+2 * b_keep.card:=by rw [_g,hB_join]
 have hC_w : (mC.map wF).sum=c_keep.sum+2 * c_keep.card:=by rw [_g,hC_join]
 have hB_d : (mB.map dF).sum+2 * b_keep.card=b_keep.sum:=by
   rw [← hB_join];exact _f mB (fun t ht => by
     rcases mem_map.mp ht with ⟨x,hx,rfl⟩
     have:=hb_ge3 x (Multiset.mem_filter.mp hx).1;simp;omega)
 have hC_d : (mC.map dF).sum+2 * c_keep.card=c_keep.sum:=by
   rw [← hC_join];exact _f mC (fun t ht => by
     rcases mem_map.mp ht with ⟨y,hy,rfl⟩
     have:=hc_ge3 y (Multiset.mem_filter.mp hy).1;simp;omega)
 have h2_bd : 2 * b_drop.card≤ b_drop.sum :=
   _a (fun x hx => by have:=hb_ge3 x (Multiset.mem_filter.mp hx).1;omega)
 have h2_cd : 2 * c_drop.card≤ c_drop.sum :=
   _a (fun y hy => by have:=hc_ge3 y (Multiset.mem_filter.mp hy).1;omega)
 have h2_bk : 2 * b_keep.card≤ b_keep.sum :=
   _a (fun x hx => by have:=hb_ge3 x (Multiset.mem_filter.mp hx).1;omega)
 have h2_ck : 2 * c_keep.card≤ c_keep.sum :=
   _a (fun y hy => by have:=hc_ge3 y (Multiset.mem_filter.mp hy).1;omega)
 have hbk_c : b_keep.card+b_drop.card=b_left.card:=by
   have:=congrArg Multiset.card hbk_sp;simp only [card_add] at this;exact this
 have hbk_s : b_keep.sum+b_drop.sum=b_left.sum:=by
   have:=congrArg Multiset.sum hbk_sp;simp only [sum_add] at this;exact this
 have hck_c : c_keep.card+c_drop.card=c_left.card:=by
   have:=congrArg Multiset.card hck_sp;simp only [card_add] at this;exact this
 have hck_s : c_keep.sum+c_drop.sum=c_left.sum:=by
   have:=congrArg Multiset.sum hck_sp;simp only [sum_add] at this;exact this
 let X₀ := 2 * (p - 1) - (u - 2);let Y₀ := 2 * (p - 1)+(u - 2);have hsupB_ : X₀ + c_left.sum - 2 * c_left.card≤ UX+(b_left.sum+2 * b_left.card) - (b_drop.sum+2 * b_drop.card):=hsupB;have hsupC_ : Y₀ + (b_left.sum - 2 * b_left.card)≤ UY+(c_left.sum+2 * c_left.card) - (c_drop.sum+2 * c_drop.card):=hsupC
 have hsupB' : X₀ + (mC.map dF).sum≤ UX+(mB.map wF).sum:=by
   clear * - hsupB_ hB_w hC_d hbk_c hbk_s hck_c hck_s h2_cd h2_ck;omega
 have hsupC' : Y₀ + (mB.map dF).sum≤ UY+(mC.map wF).sum:=by
   clear * - hsupC_ hC_w hB_d hbk_c hbk_s hck_c hck_s h2_bd h2_bk;omega
 rcases _au mB mC wF dF wF dF X₀ Y₀ LX UX 4 UY hUX_ge hUY_ge
     (by dsimp only [X₀];clear * - hX₀;omega)
     (by dsimp only [Y₀];clear * - hp5 hu3;omega)
     (fun t ht => by
       rcases mem_map.mp ht with ⟨x,hx,rfl⟩
       have h:=(Multiset.mem_filter.mp hx).2;dsimp only [wF,MB] at h ⊢;simp;clear * - h;omega)
     (fun t ht => by
       rcases mem_map.mp ht with ⟨y,hy,rfl⟩
       have h:=(Multiset.mem_filter.mp hy).2;dsimp only [wF,MC] at h ⊢;simp;clear * - h hUY_ge;omega)
     hsupB' hsupC' with ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_join_le : S.join≤ b_left:=le_trans (hB_join ▸ _q hS_le) (filter_le _ _);have hSc_join_le : Sc.join≤ c_left:=le_trans (hC_join ▸ _q hSc_le) (filter_le _ _)
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => by
   rcases mem_map.mp (mem_of_le hS_le ht) with ⟨x,hx,rfl⟩;have:=hb_ge3 x (Multiset.mem_filter.mp hx).1;simp;omega
 have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => by
   rcases mem_map.mp (mem_of_le hSc_le ht) with ⟨y,hy,rfl⟩;have:=hc_ge3 y (Multiset.mem_filter.mp hy).1;simp;omega
 have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 1):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu3;omega
 rcases hcov X (by dsimp only [X];clear * - hLX;omega) (by dsimp only [X];clear * - hUX hLX;omega) with
   ⟨kb,k3,k4,k5,hkb,hk3,hk4,hk5,hXeq⟩
 let kc:=(Y+k3+2 * k4+3 * k5) / 4
 have h4Y : 4 * kc=Y+k3+2 * k4+3 * k5:=by
   dsimp only [kc];clear * - hXY_eq hXeq;omega
 have hkc_b : 1≤ kc∧kc≤ c.count 2 - 1:=by
   dsimp only [UY] at hUY hUY_ge;clear * - h4Y hLY hUY hk3 hk4 hk5 hUY_ge;omega
 let b₁ := S.join+Multiset.replicate k3 3+Multiset.replicate k4 4+Multiset.replicate k5 5+Multiset.replicate kb 2;let c₁ := Sc.join+Multiset.replicate kc 2
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hc_ge3 2 (mem_of_le hSc_join_le h);omega)
 have hb_sub : u::ₘb₁ ≤ b:=by
   have hrep_le : Multiset.replicate k3 3+Multiset.replicate k4 4+Multiset.replicate k5 5 ≤
       Multiset.replicate K3 3+Multiset.replicate K4 4+Multiset.replicate K5 5 :=
     add_le_add (add_le_add ((replicate_le_replicate 3).mpr hk3) ((replicate_le_replicate 4).mpr hk4))
       ((replicate_le_replicate 5).mpr hk5)
   have h1 : S.join+(u::ₘ(Multiset.replicate k3 3+Multiset.replicate k4 4+Multiset.replicate k5 5))≤ b_n2:=by
     rw [← hb_left_eq];exact add_le_add hS_join_le (cons_le_cons u hrep_le)
   have h2:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb);rw [hsp_b] at h2
   have heq : u::ₘb₁ = (S.join+(u::ₘ(Multiset.replicate k3 3+Multiset.replicate k4 4+Multiset.replicate k5 5))) +
       Multiset.replicate kb 2:=by dsimp only [b₁];simp only [← singleton_add];abel
   rwa [heq]
 have hc_sub : v::ₘc₁ ≤ c:=by
   have h1 : v::ₘSc.join≤ c_n2:=by rw [← hc_left_eq];exact cons_le_cons v hSc_join_le
   have h2:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
   rw [hsp_c] at h2;dsimp only [c₁];simpa [cons_add] using h2
 have h2_c1 : 2 ∈ c₁ := mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
 have h2_c2 : 2 ∈ c - (v::ₘc₁):=by
   rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega)]
   dsimp only [c₁];rw [count_add,hSc_no2,count_replicate_self];clear * - hkc_b;omega
 exact _F (by clear * - hp5;omega) (by clear * - hq5;omega) hd hcard hbsum hcsum hb2 hc2
   hu_odd hu3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
   (by dsimp only [b₁,c₁];simp only [card_add,card_replicate]
       clear * - hXY_eq hXeq h4Y hp5;omega)
   (by dsimp only [b₁,c₁];simp only [sum_add,sum_replicate,smul_eq_mul]
       dsimp only [X,Y,X₀,Y₀] at hLX hLY hXeq h4Y
       clear * - hLX hLY hX₀ hSw hSd hScw hScd hXeq h4Y hp5 hu3;omega)
   (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

private lemma _aL {B2 K3 X : ℕ} (hB2 : 4≤ B2) (hK3 : 3≤ K3)
   (hlo : 12≤ X) (hhi : X≤ 4 * B2+5 * K3 - 12) :
   ∃ kb k3 k4 k5 : ℕ,kb≤ B2∧k3≤ K3∧k4≤ 0∧k5≤ 0∧4 * kb+5 * k3+6 * k4+7 * k5=X:=by
 let r:=X % 4
 by_cases h1 : X≤ 4 * B2+5 * r
 · exact ⟨(X - 5 * r) / 4,r,0,0,by omega,by omega,le_rfl,le_rfl,by omega⟩
 · let t:=(X - 4 * B2 - 5 * r+16) / 20
   exact ⟨(X - 5 * (r+4 * t)) / 4,r+4 * t,0,0,by omega,by omega,le_rfl,le_rfl,by omega⟩

private lemma _ay {B2 K3 K4 X : ℕ}
   (hcfg : (3≤ B2∧1≤ K3∧1≤ K4)∨(2≤ B2∧1≤ K3∧2≤ K4))
   (hlo : 8≤ X) (hhi : X≤ 4 * B2+5 * K3+6 * K4 - 8) :
   ∃ kb k3 k4 k5 : ℕ,kb≤ B2∧k3≤ K3∧k4≤ K4∧k5≤ 0∧4 * kb+5 * k3+6 * k4+7 * k5=X:=by

 suffices hbase : ∀ (b2 k3 k4 x : ℕ),
     ((3≤ b2∧1≤ k3∧1≤ k4)∨(2≤ b2∧1≤ k3∧2≤ k4)) →
     8≤ x→ x≤ 4 * b2+5 * k3+6 * k4 - 8 →
     ∃ a b c : ℕ,a≤ b2∧b≤ k3∧c≤ k4∧4 * a+5 * b+6 * c=x by
   rcases hbase B2 K3 K4 X hcfg hlo hhi with ⟨a,b,c,ha,hb,hc,heq⟩
   exact ⟨a,b,c,0,ha,hb,hc,le_rfl,by omega⟩
 intro b2 k3
 induction k3 with
 | zero => intro _ _ hc;rcases hc with ⟨_,h1,_⟩ | ⟨_,h1,_⟩ <;> omega
 | succ k3' ih3 =>
   intro k4
   induction k4 with
   | zero => intro _ hc;rcases hc with ⟨_,_,h1⟩ | ⟨_,_,h1⟩ <;> omega
   | succ k4' ih4 =>
     intro x hc hlo' hhi'
     by_cases hk3_2 : 2≤ k3'+1
     · have hc' : (3≤ b2∧1≤ k3'∧1≤ k4'+1)∨(2≤ b2∧1≤ k3'∧2≤ k4'+1):=by
         rcases hc with ⟨h1,_,h3⟩ | ⟨h1,_,h3⟩
         · exact Or.inl ⟨h1,by omega,h3⟩
         · exact Or.inr ⟨h1,by omega,h3⟩
       by_cases hx_hi : 4 * b2+5 * k3'+6 * (k4'+1) - 8 < x
       · rcases ih3 (k4'+1) (x - 5) hc' (by omega) (by omega) with ⟨a,b,c,ha,hb,hc0,heq⟩
         exact ⟨a,b+1,c,ha,by omega,hc0,by omega⟩
       · rcases ih3 (k4'+1) x hc' hlo' (by omega) with ⟨a,b,c,ha,hb,hc0,heq⟩
         exact ⟨a,b,c,ha,by omega,hc0,heq⟩
     · have hk3_eq : k3'=0:=by omega
       subst hk3_eq
       by_cases hk4_extra : (3≤ b2∧2≤ k4'+1)∨(2≤ b2∧3≤ k4'+1)
       · have hc' : (3≤ b2∧1≤ 1∧1≤ k4')∨(2≤ b2∧1≤ 1∧2≤ k4'):=by
           rcases hk4_extra with ⟨h1,h2⟩ | ⟨h1,h2⟩
           · exact Or.inl ⟨h1,le_rfl,by omega⟩
           · exact Or.inr ⟨h1,le_rfl,by omega⟩
         by_cases hx_hi : 4 * b2+5 * 1+6 * k4' - 8 < x
         · rcases ih4 (x - 6) hc' (by omega) (by omega) with ⟨a,b,c,ha,hb,hc0,heq⟩
           exact ⟨a,b,c+1,ha,hb,by omega,by omega⟩
         · rcases ih4 x hc' hlo' (by omega) with ⟨a,b,c,ha,hb,hc0,heq⟩
           exact ⟨a,b,c,ha,hb,by omega,heq⟩
       ·
         rcases hc with ⟨hb3,_,_⟩ | ⟨hb2,_,hk42⟩
         · have hk4_eq : k4'=0:=by omega
           subst hk4_eq
           have hmod : x % 4=0∨x % 4=1∨x % 4=2∨x % 4=3:=by omega
           rcases hmod with h0 | h1 | h2 | h3
           · exact ⟨x / 4,0,0,by omega,by omega,by omega,by omega⟩
           · exact ⟨(x - 5) / 4,1,0,by omega,by omega,by omega,by omega⟩
           · exact ⟨(x - 6) / 4,0,1,by omega,by omega,by omega,by omega⟩
           · exact ⟨(x - 11) / 4,1,1,by omega,by omega,by omega,by omega⟩
         · have hb2_eq : b2=2:=by omega
           have hk4_eq : k4'=1:=by omega
           subst hb2_eq;subst hk4_eq
           have hx_cases : x=8∨x=9∨x=10∨x=11∨x=12∨x=13∨x=14∨x=15∨x=16∨x=17:=by omega
           rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
           · exact ⟨2,0,0,by decide,by decide,by decide,by decide⟩
           · exact ⟨1,1,0,by decide,by decide,by decide,by decide⟩
           · exact ⟨1,0,1,by decide,by decide,by decide,by decide⟩
           · exact ⟨0,1,1,by decide,by decide,by decide,by decide⟩
           · exact ⟨0,0,2,by decide,by decide,by decide,by decide⟩
           · exact ⟨2,1,0,by decide,by decide,by decide,by decide⟩
           · exact ⟨2,0,1,by decide,by decide,by decide,by decide⟩
           · exact ⟨1,1,1,by decide,by decide,by decide,by decide⟩
           · exact ⟨1,0,2,by decide,by decide,by decide,by decide⟩
           · exact ⟨0,1,2,by decide,by decide,by decide,by decide⟩

private lemma _bB {B2 K3 K4 X : ℕ} (hB2 : 1≤ B2) (hK3 : 3≤ K3) (hK4 : 3≤ K4) (hK4_4 : K4≤ 4)
   (hlo : 14≤ X) (hhi : X≤ 4 * 1+5 * 3+6 * K4 - 14) :
   ∃ kb k3 k4 k5 : ℕ,kb≤ B2∧k3≤ K3∧k4≤ K4∧k5≤ 0∧4 * kb+5 * k3+6 * k4+7 * k5=X:=by
 have h1 : K4=3∨K4=4:=by omega
 rcases h1 with rfl | rfl
 · have hx : X=14∨X=15∨X=16∨X=17∨X=18∨X=19∨X=20∨X=21∨X=22∨X=23:=by omega
   rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ⟨1,2,0,0,hB2,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨0,3,0,0,by omega,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨0,2,1,0,by omega,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨0,1,2,0,by omega,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨0,0,3,0,by omega,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨1,3,0,0,hB2,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨1,2,1,0,hB2,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨1,1,2,0,hB2,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨1,0,3,0,hB2,by omega,by omega,le_rfl,by decide⟩
   · exact ⟨0,1,3,0,by omega,by omega,by omega,le_rfl,by decide⟩
 · by_cases hx23 : X≤ 23
   · have hx : X=14∨X=15∨X=16∨X=17∨X=18∨X=19∨X=20∨X=21∨X=22∨X=23:=by omega
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     · exact ⟨1,2,0,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨0,3,0,0,by omega,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨0,2,1,0,by omega,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨0,1,2,0,by omega,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨0,0,3,0,by omega,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨1,3,0,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨1,2,1,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨1,1,2,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨1,0,3,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨0,1,3,0,by omega,by omega,by omega,le_rfl,by decide⟩
   · have hx : X=24∨X=25∨X=26∨X=27∨X=28∨X=29:=by omega
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
     · exact ⟨0,0,4,0,by omega,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨1,3,1,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨1,2,2,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨1,1,3,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨1,0,4,0,hB2,by omega,by omega,le_rfl,by decide⟩
     · exact ⟨0,1,4,0,by omega,by omega,by omega,le_rfl,by decide⟩

private lemma _bC {B2 X : ℕ} (hB2 : 4≤ B2) (hlo : 12≤ X) (hhi : X≤ 4 * B2+14) :
   ∃ kb k3 k4 k5 : ℕ,kb≤ B2∧k3≤ 0∧k4≤ 2∧k5≤ 2∧4 * kb+5 * k3+6 * k4+7 * k5=X:=by
 have hmod : X % 4=0∨X % 4=1∨X % 4=2∨X % 4=3:=by omega
 rcases hmod with h0 | h1 | h2 | h3
 · by_cases hx : X≤ 4 * B2
   · exact ⟨X / 4,0,0,0,by omega,le_rfl,by omega,by omega,by omega⟩
   · exact ⟨(X - 12) / 4,0,2,0,by omega,le_rfl,by omega,by omega,by omega⟩
 · by_cases hx : X≤ 4 * B2+13
   · exact ⟨(X - 13) / 4,0,1,1,by omega,le_rfl,by omega,by omega,by omega⟩
   · exact ⟨(X - 21) / 4,0,1,2,by omega,le_rfl,by omega,by omega,by omega⟩
 · by_cases hx : X≤ 4 * B2+6
   · exact ⟨(X - 6) / 4,0,1,0,by omega,le_rfl,by omega,by omega,by omega⟩
   · exact ⟨(X - 14) / 4,0,0,2,by omega,le_rfl,by omega,by omega,by omega⟩
 · by_cases hx : X≤ 4 * B2+7
   · exact ⟨(X - 7) / 4,0,0,1,by omega,le_rfl,by omega,by omega,by omega⟩
   · exact ⟨(X - 19) / 4,0,2,1,by omega,le_rfl,by omega,by omega,by omega⟩

private lemma _bi {B2 K3 K5 X : ℕ}
   (hcfg : (3≤ B2∧K3=3∧K5=1)∨(4≤ B2∧K3=1∧K5=2))
   (hlo : 12≤ X) (hhi : X≤ 4 * B2+5 * K3+7 * K5 - 12) :
   ∃ kb k3 k4 k5 : ℕ,kb≤ B2∧k3≤ K3∧k4≤ 0∧k5≤ K5∧4 * kb+5 * k3+6 * k4+7 * k5=X:=by
 have hmod : X % 4=0∨X % 4=1∨X % 4=2∨X % 4=3:=by omega
 rcases hcfg with ⟨hB3,rfl,rfl⟩ | ⟨hB4,rfl,rfl⟩
 · rcases hmod with h0 | h1 | h2 | h3
   · by_cases hx : X≤ 4 * B2
     · exact ⟨X / 4,0,0,0,by omega,by omega,le_rfl,by omega,by omega⟩
     · exact ⟨(X - 12) / 4,1,0,1,by omega,by omega,le_rfl,by omega,by omega⟩
   · by_cases hx : X≤ 4 * B2+5
     · exact ⟨(X - 5) / 4,1,0,0,by omega,by omega,le_rfl,by omega,by omega⟩
     · exact ⟨(X - 17) / 4,2,0,1,by omega,by omega,le_rfl,by omega,by omega⟩
   · by_cases hx : X≤ 4 * B2+10
     · exact ⟨(X - 10) / 4,2,0,0,by omega,by omega,le_rfl,by omega,by omega⟩
     · exact ⟨(X - 22) / 4,3,0,1,by omega,by omega,le_rfl,by omega,by omega⟩
   · by_cases hx : X≤ 4 * B2+7
     · exact ⟨(X - 7) / 4,0,0,1,by omega,by omega,le_rfl,by omega,by omega⟩
     · exact ⟨(X - 15) / 4,3,0,0,by omega,by omega,le_rfl,by omega,by omega⟩
 · rcases hmod with h0 | h1 | h2 | h3
   · by_cases hx : X≤ 4 * B2
     · exact ⟨X / 4,0,0,0,by omega,by omega,le_rfl,by omega,by omega⟩
     · exact ⟨(X - 12) / 4,1,0,1,by omega,by omega,le_rfl,by omega,by omega⟩
   · exact ⟨(X - 5) / 4,1,0,0,by omega,by omega,le_rfl,by omega,by omega⟩
   · exact ⟨(X - 14) / 4,0,0,2,by omega,by omega,le_rfl,by omega,by omega⟩
   · by_cases hx : X≤ 4 * B2+7
     · exact ⟨(X - 7) / 4,0,0,1,by omega,by omega,le_rfl,by omega,by omega⟩
     · exact ⟨(X - 19) / 4,1,0,2,by omega,by omega,le_rfl,by omega,by omega⟩

private lemma _b0 {m : Multiset ℕ} {x : ℕ}
   (hm3 : ∀ z ∈ m,3≤ z) (hx : x ∈ m) :
   x+m.card≤ 3+(m.sum - 2 * m.card):=by
 have hce:=cons_erase hx;have hc:=congrArg Multiset.card hce;simp only [card_cons] at hc;have hs:=congrArg Multiset.sum hce;simp only [sum_cons] at hs
 have hrem : 3 * (m.erase x).card≤ (m.erase x).sum :=
   _a (fun z hz => hm3 z (mem_of_mem_erase hz))
 have hx3:=hm3 x hx;clear * - hc hs hrem hx3;omega

private def _h (m : Multiset ℕ) (M : ℕ) : ℕ :=
 let mEv:=m.filter (fun x => x % 2=0∧x+2≤ M);let mOd:=m.filter (fun x => x % 2=1∧2 * x+4≤ M)
 (mEv.sum+2 * mEv.card) +
   max (5 * (mOd.card - mOd.card % 2))
       (mOd.sum+2 * mOd.card - if mOd.card % 2=1 then M / 2 else 0)

private lemma _k (m : Multiset ℕ) (M : ℕ) (hm3 : ∀ x ∈ m,3≤ x) :
   ∃ C : Multiset (Multiset ℕ),C.join≤ m ∧
     _h m M≤ C.join.sum+2 * C.join.card ∧
     (∀ t ∈ C,1≤ t.card∧t.card≤ 2∧2 ∣ t.sum∧t.sum+2 * t.card≤ M ∧ ∀ x ∈ t,3≤ x):=by
 let keepPred : ℕ → Prop:=fun x => (x % 2=0∧x+2≤ M)∨(x % 2=1∧2 * x+4≤ M);let mEv:=m.filter (fun x => x % 2=0∧x+2≤ M);let mOd:=m.filter (fun x => x % 2=1∧2 * x+4≤ M);let mKeep:=m.filter keepPred;let mDrop:=m.filter (fun x => ¬ keepPred x)
 have hkeep_eq : mEv+mOd=mKeep:=by
   rw [Multiset.ext];intro x;simp only [mEv,mOd,mKeep,keepPred,count_add,count_filter]
   by_cases h1 : x % 2=0∧x+2≤ M
   · simp [h1]
   · by_cases h2 : x % 2=1∧2 * x+4≤ M
     · simp [h2]
     · simp [h1,h2]
 have hsplit : mKeep+mDrop=m:=filter_add_not keepPred m;rcases _bz mOd with ⟨P,hP_le,hP_rem,hP_c2⟩;let Ce:=mEv.map (fun x => ({x} : Multiset ℕ));have hCe_join : Ce.join=mEv:=_ab mEv
 have hPj_card_even : 2 ∣ P.join.card:=by
   have hsum : P.join.card=(P.map Multiset.card).sum:=Multiset.card_join P
   have h2 : P.map Multiset.card=Multiset.replicate P.card 2:=by
     rw [Multiset.map_congr rfl hP_c2,Multiset.map_const']
   rw [hsum,h2,sum_replicate,smul_eq_mul];exact ⟨P.card,mul_comm _ _⟩
 have hsub_eq : P.join+(mOd - P.join)=mOd:=add_tsub_cancel_of_le hP_le;have hsub_c:=congrArg Multiset.card hsub_eq;simp only [card_add] at hsub_c;have hsub_s:=congrArg Multiset.sum hsub_eq;simp only [sum_add] at hsub_s
 have hrem_mod : (mOd - P.join).card=mOd.card % 2:=by
   rcases hPj_card_even with ⟨k,hk⟩;clear * - hsub_c hP_rem hk;omega
 have hPj_3 : 3 * P.join.card≤ P.join.sum :=
   _a (fun x hx => hm3 x (Multiset.mem_filter.mp (mem_of_le hP_le hx)).1)
 have hPj_lb1 : 5 * (mOd.card - mOd.card % 2)≤ P.join.sum+2 * P.join.card:=by
   clear * - hsub_c hrem_mod hPj_3;omega
 have hPj_lb2 : mOd.sum+2 * mOd.card - (if mOd.card % 2=1 then M / 2 else 0)≤ P.join.sum+2 * P.join.card:=by
   by_cases hodd : mOd.card % 2=1
   · simp only [if_pos hodd]
     have h1 : (mOd - P.join).card=1:=by rw [hrem_mod,hodd]
     rcases card_eq_one.mp h1 with ⟨x0,hx0⟩
     have hx0_mOd : x0 ∈ mOd:=mem_of_le (sub_le_self _ _) (by rw [hx0];simp)
     have hx0_2 : 2 * x0+4≤ M:=(Multiset.mem_filter.mp hx0_mOd).2.2
     have hrem_s : (mOd - P.join).sum=x0:=by rw [hx0];simp
     clear * - hsub_c hsub_s h1 hrem_s hx0_2;omega
   · simp only [if_neg hodd]
     have h0 : (mOd - P.join).card=0:=by clear * - hrem_mod hodd;omega
     have hrem0 : mOd - P.join=0:=Multiset.card_eq_zero.mp h0;rw [hrem0,sum_zero,add_zero] at hsub_s;rw [h0,add_zero] at hsub_c;clear * - hsub_c hsub_s;omega
 refine ⟨Ce+P,?_,?_,?_⟩
 · rw [Multiset.join_add,hCe_join,← hsplit,← hkeep_eq];exact le_trans (add_le_add le_rfl hP_le) (Multiset.le_add_right _ _)
 · rw [Multiset.join_add,hCe_join,sum_add,card_add]
   have hmax : max (5 * (mOd.card - mOd.card % 2))
       (mOd.sum+2 * mOd.card - if mOd.card % 2=1 then M / 2 else 0)≤ P.join.sum+2 * P.join.card :=
     max_le hPj_lb1 hPj_lb2
   dsimp only [_h]
   change (mEv.sum+2 * mEv.card) +
     max (5 * (mOd.card - mOd.card % 2)) (mOd.sum+2 * mOd.card - if mOd.card % 2=1 then M / 2 else 0)≤ _
   clear * - hmax;omega
 · intro t ht;rcases mem_add.mp ht with htE | htP
   · rcases mem_map.mp htE with ⟨x,hx,rfl⟩;rcases Multiset.mem_filter.mp hx with ⟨hxm,hxev,hxle⟩
     refine ⟨by simp,by simp,by simp;omega,by simp;omega,fun y hy => ?_⟩
     rw [Multiset.mem_singleton.mp hy];exact hm3 x hxm
   · have hc2 : t.card=2:=hP_c2 t htP;rcases Multiset.card_eq_two.mp hc2 with ⟨a,b,rfl⟩
     have hab_le : ({a,b} : Multiset ℕ)≤ mOd :=
       le_trans (by
         have h:=cons_erase htP
         rw [← h,join_cons];exact Multiset.le_add_right _ _) hP_le
     have ha_od : a ∈ mOd:=mem_of_le hab_le (by simp)
     have hb_od : b ∈ mOd:=mem_of_le hab_le (by simp)
     rcases Multiset.mem_filter.mp ha_od with ⟨ham,ha1,haM⟩;rcases Multiset.mem_filter.mp hb_od with ⟨hbm,hb1,hbM⟩
     refine ⟨by simp,by simp,by simp;omega,by simp;omega,fun y hy => ?_⟩
     simp at hy;rcases hy with rfl | rfl
     · exact hm3 _ ham
     · exact hm3 _ hbm

private lemma _a9 {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c)
   (_hb2_ge4 : 4≤ b.count 2) (hc2_ge4 : 4≤ c.count 2)
   (hX₀ : u₁ ≤ 2 * p - 4+v) (hY₀ : 4+v≤ 2 * p - 8+u₁)
   (hsupB :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=(c.filter (· ≠ 2)).erase v
     (2 * p - 4+v - u₁)+(c_rem.sum - 2 * c_rem.card) ≤
       4 * b.count 2+_h b_rem (4 * b.count 2+1))
   (hsupC :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=(c.filter (· ≠ 2)).erase v
     (2 * p - 8+u₁ - v)+(b_rem.sum - 2 * b_rem.card) ≤
       (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 15)) :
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
 let MB:=4 * b.count 2+1;let MC:=4 * c.count 2 - 15;rcases _k b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hlbB,hmB_prop⟩;rcases _k c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hlbC,hmC_prop⟩;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 4+v - u₁;let Y₀ := 2 * p - 8+u₁ - v
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hmB_w : (mB.map wF).sum=mB.join.sum+2 * mB.join.card:=_g mB;have hmC_w : (mC.map wF).sum=mC.join.sum+2 * mC.join.card:=_g mC
 have hmB_d : (mB.map dF).sum≤ b_rem.sum - 2 * b_rem.card:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hreq:=tsub_add_cancel_of_le hmB_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   clear * - hdB hc hs h2r;omega
 have hmC_d : (mC.map dF).sum≤ c_rem.sum - 2 * c_rem.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hreq:=tsub_add_cancel_of_le hmC_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   clear * - hdC hc hs h2r;omega
 rcases _au mB mC wF dF wF dF X₀ Y₀ 0 (4 * b.count 2) 4 (4 * c.count 2 - 12)
     (Nat.zero_le _) (by clear * - hc2_ge4;omega)
     (Nat.zero_le _) (by dsimp only [Y₀];clear * - hY₀ hp5;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge4;omega)
     (by dsimp only [X₀,MB,b_rem,c_rem,b_n2,c_n2] at hmB_w hlbB hmC_d hsupB ⊢;clear * - hmB_w hlbB hmC_d hsupB;omega)
     (by dsimp only [Y₀,MC,b_rem,c_rem,b_n2,c_n2] at hmC_w hlbC hmB_d hsupC ⊢;clear * - hmC_w hlbC hmB_d hsupC;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_s S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_s Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 3):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hp5 hu1_3 hv3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hv_odd hu1_3 hv3 hp5;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_q hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_q hSc_le) hmC_le
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 by_cases hX4 : X % 4=0
 · let kb:=X / 4;let kc:=Y / 4
   have hkb_b : kb≤ b.count 2:=by dsimp only [kb,X];clear * - hLX hUX hX4;omega
   have hkc_b : 1≤ kc∧kc+3≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hX4 hXY_eq hc2_ge4 hp5;omega
   have hb_sub : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate kb 2)≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₂ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb_b);rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : 2::ₘ2::ₘ(v::ₘ(Sc.join+Multiset.replicate kc 2))≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc+2≤ c.count 2 by clear * - hkc_b;omega))
     rw [hsplit_c] at h3
     have heq : 2::ₘ2::ₘ(v::ₘ(Sc.join+Multiset.replicate kc 2))=(v::ₘSc.join)+Multiset.replicate (kc+2) 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have h2_c1 : 2 ∈ v::ₘ(Sc.join+Multiset.replicate kc 2) :=
     mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩)))
   have h2_c2 : 2 ∈ c - (2::ₘ2::ₘ(v::ₘ(Sc.join+Multiset.replicate kc 2))):=by
     rw [← count_pos,count_sub,count_cons_self,count_cons_self,
       count_cons_of_ne (by clear * - hv3;omega),count_add,hSc_no2,count_replicate_self]
     clear * - hkc_b;omega
   exact _ag (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hu2_odd hu2_3 hb_sub hc_sub (by simp)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX4 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX4 ⊢
         clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hv3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))
 · have hX2 : X % 4=2:=by rcases hX_even with ⟨k,hk⟩;clear * - hk hX4;omega
   let kb:=(X - 2) / 4;let kc:=(Y+6) / 4
   have hkb_b : kb≤ b.count 2:=by dsimp only [kb,X];clear * - hLX hUX hX2;omega
   have hkc_b : 2≤ kc∧kc+1≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hX2 hXY_eq hc2_ge4 hp5;omega
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have hb_sub : u₂ ::ₘ (u₁ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₂ ::ₘ u₁ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₂ ::ₘ u₁ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb_b);rw [hsplit_b] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
     rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
       count_add,hSc_no2,count_replicate_self];clear * - hkc_b;omega
   exact _N (_F (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
     hv_odd hv3 hu2_odd hu2_3 hc_sub hb_sub (by simp)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX2 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX2 ⊢
         clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hv3 hp5;omega)
     (Or.inr (Or.inl h2_c1)) (Or.inr (Or.inl h2_c2)))

private lemma _aQ {d p q s u₁ u₂ u₃ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hu3_odd : ¬ 2 ∣ u₃) (hu3_3 : 3≤ u₃)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu123_sub : u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0≤ b) (hv_mem : v ∈ c)
   (_hb2_ge4 : 4≤ b.count 2) (hc2_ge5 : 5≤ c.count 2)
   (hX₀ : u₁ + u₂ ≤ 2 * p - 4)
   (hsupB :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0);let c_rem:=(c.filter (· ≠ 2)).erase v
     (2 * p - 4 - u₁ - u₂)+(c_rem.sum - 2 * c_rem.card) ≤
       4 * b.count 2+_h b_rem (4 * b.count 2+1))
   (hsupC :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0);let c_rem:=(c.filter (· ≠ 2)).erase v
     (2 * p - 8+u₁ + u₂)+(b_rem.sum - 2 * b_rem.card) ≤
       (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 17)) :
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
 let MB:=4 * b.count 2+1;let MC:=4 * c.count 2 - 17;rcases _k b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hlbB,hmB_prop⟩;rcases _k c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hlbC,hmC_prop⟩;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 4 - u₁ - u₂;let Y₀ := 2 * p - 8+u₁ + u₂
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hmB_w : (mB.map wF).sum=mB.join.sum+2 * mB.join.card:=_g mB;have hmC_w : (mC.map wF).sum=mC.join.sum+2 * mC.join.card:=_g mC
 have hmB_d : (mB.map dF).sum≤ b_rem.sum - 2 * b_rem.card:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hreq:=tsub_add_cancel_of_le hmB_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   clear * - hdB hc hs h2r;omega
 have hmC_d : (mC.map dF).sum≤ c_rem.sum - 2 * c_rem.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hreq:=tsub_add_cancel_of_le hmC_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   clear * - hdC hc hs h2r;omega
 rcases _au mB mC wF dF wF dF X₀ Y₀ 0 (4 * b.count 2) 6 (4 * c.count 2 - 12)
     (Nat.zero_le _) (by clear * - hc2_ge5;omega)
     (Nat.zero_le _) (by dsimp only [Y₀];clear * - hp5 hu1_3 hu2_3;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge5;omega)
     (by dsimp only [X₀,MB,b_rem,c_rem,b_n2,c_n2] at hmB_w hlbB hmC_d hsupB ⊢;clear * - hmB_w hlbB hmC_d hsupB;omega)
     (by dsimp only [Y₀,MC,b_rem,c_rem,b_n2,c_n2] at hmC_w hlbC hmB_d hsupC ⊢;clear * - hmC_w hlbC hmB_d hsupC;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_s S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_s Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 3):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu1_3 hu2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp5;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_q hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_q hSc_le) hmC_le
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 by_cases hX4 : X % 4=0
 · let kb:=X / 4;let kc:=Y / 4
   have hkb_b : kb≤ b.count 2:=by dsimp only [kb,X];clear * - hLX hUX hX4;omega
   have hkc_b : 2≤ kc∧kc+3≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hX4 hXY_eq hc2_ge5 hp5;omega
   have hb_sub : u₁ ::ₘ u₃ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₃ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₃ ::ₘ u₂ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0):=by
         simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb_b);rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : 2::ₘ2::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : Sc.join≤ c_n2:=le_trans hSc_join_le (erase_le v c_n2)
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc+2≤ c.count 2 by clear * - hkc_b;omega))
     rw [hsplit_c] at h3
     have heq : 2::ₘ2::ₘ(Sc.join+Multiset.replicate kc 2)=Sc.join+Multiset.replicate (kc+2) 2:=by
       simp only [replicate_succ,← singleton_add];abel
     rwa [heq]
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_c2 : 2 ∈ c - (2::ₘ2::ₘ(Sc.join+Multiset.replicate kc 2)):=by
     rw [← count_pos,count_sub,count_cons_self,count_cons_self,
       count_add,hSc_no2,count_replicate_self];clear * - hkc_b;omega
   exact _ag (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hu3_odd hu3_3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX4 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX4 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))
 · have hX2 : X % 4=2:=by rcases hX_even with ⟨k,hk⟩;clear * - hk hX4;omega
   let kb:=(X+2) / 4;let kc:=(Y+2) / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2:=by dsimp only [kb,X];clear * - hLX hUX hX2;omega
   have hkc_b : 2≤ kc∧kc+1≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hX2 hXY_eq hc2_ge5 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0));rw [hbrem_eq] at h
       have heq : S.join+(u₁ ::ₘ u₂ ::ₘ u₃ ::ₘ 0)=u₃ ::ₘ (u₁ ::ₘ u₂ ::ₘ S.join):=by
         simp only [← singleton_add];abel
       rw [heq] at h;exact le_trans (le_cons_self _ _) h
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb_b.2);rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
     rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
       count_add,hSc_no2,count_replicate_self];clear * - hkc_b;omega
   exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX2 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX2 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

private lemma _aN {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c) (h4b : 4 ∈ b)
   (hb2_ge4 : 4≤ b.count 2) (hc2_ge4 : 4≤ c.count 2)
   (hX₀ : 6+u₁ + u₂ ≤ 2 * p - 2)
   (hsupB :
     let b_rem:=(b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ 0)).erase 4;let c_rem:=(c.filter (· ≠ 2)).erase v
     (2 * p - 2 - u₁ - u₂)+(c_rem.sum - 2 * c_rem.card) ≤
       4 * b.count 2+_h b_rem (4 * b.count 2 - 5))
   (hsupC :
     let b_rem:=(b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ 0)).erase 4;let c_rem:=(c.filter (· ≠ 2)).erase v
     (2 * p - 6+u₁ + u₂)+(b_rem.sum - 2 * b_rem.card) ≤
       (4 * c.count 2 - 6)+_h c_rem (4 * c.count 2 - 9)) :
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
 let MB:=4 * b.count 2 - 5;let MC:=4 * c.count 2 - 9;rcases _k b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hlbB,hmB_prop⟩;rcases _k c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hlbC,hmC_prop⟩;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 2 - u₁ - u₂;let Y₀ := 2 * p - 6+u₁ + u₂
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hmB_w : (mB.map wF).sum=mB.join.sum+2 * mB.join.card:=_g mB;have hmC_w : (mC.map wF).sum=mC.join.sum+2 * mC.join.card:=_g mC
 have hmB_d : (mB.map dF).sum≤ b_rem.sum - 2 * b_rem.card:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hreq:=tsub_add_cancel_of_le hmB_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   clear * - hdB hc hs h2r;omega
 have hmC_d : (mC.map dF).sum≤ c_rem.sum - 2 * c_rem.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hreq:=tsub_add_cancel_of_le hmC_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   clear * - hdC hc hs h2r;omega
 rcases _au mB mC wF dF wF dF X₀ Y₀ 6 (4 * b.count 2) 4 (4 * c.count 2 - 6)
     (by clear * - hb2_ge4;omega) (by clear * - hc2_ge4;omega)
     (by dsimp only [X₀];clear * - hX₀ hp5;omega) (by dsimp only [Y₀];clear * - hp5 hu1_3 hu2_3;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this hb2_ge4;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge4;omega)
     (by dsimp only [X₀,MB,b_rem,c_rem,b_n2,c_n2] at hmB_w hlbB hmC_d hsupB ⊢;clear * - hmB_w hlbB hmC_d hsupB;omega)
     (by dsimp only [Y₀,MC,b_rem,c_rem,b_n2,c_n2] at hmC_w hlbC hmB_d hsupC ⊢;clear * - hmC_w hlbC hmB_d hsupC;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_s S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_s Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu1_3 hu2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp5;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_q hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_q hSc_le) hmC_le
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 by_cases hX4 : X % 4=0
 · let kb:=X / 4;let kc:=Y / 4
   have hkb_b : kb≤ b.count 2:=by dsimp only [kb,X];clear * - hLX hUX hX4;omega
   have hkc_b : 1≤ kc∧kc+1≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hX4 hXY_eq hc2_ge4 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (4::ₘu₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : S.join+(4::ₘu₁ ::ₘ u₂ ::ₘ 0)=4::ₘ(u₁ ::ₘ u₂ ::ₘ S.join):=by simp only [← singleton_add];abel
       rw [heq] at h;exact le_trans (le_cons_self _ _) h
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb_b);rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
     rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
       count_add,hSc_no2,count_replicate_self];clear * - hkc_b;omega
   exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX4 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX4 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))
 · have hX2 : X % 4=2:=by rcases hX_even with ⟨k,hk⟩;clear * - hk hX4;omega
   let kb:=(X - 6) / 4;let kc:=(Y+2) / 4
   have hkb_b : kb≤ b.count 2:=by dsimp only [kb,X];clear * - hLX hUX hX2;omega
   have hkc_b : 2≤ kc∧kc+1≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hX2 hXY_eq hc2_ge4 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ 4::ₘ(S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ 4::ₘS.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (4::ₘu₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₂ ::ₘ 4::ₘS.join=S.join+(4::ₘu₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb_b);rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
     rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
       count_add,hSc_no2,count_replicate_self];clear * - hkc_b;omega
   exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hLX hXY_eq hX2 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX2 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

private lemma _aO {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp5 : 5≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c) (h4c : 4 ∈ c)
   (hb2_ge4 : 4≤ b.count 2) (hc2_ge4 : 4≤ c.count 2)
   (hX₀ : u₁ + u₂ ≤ 2 * p - 2)
   (hsupB :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=((c.filter (· ≠ 2)).erase v).erase 4
     (2 * p - 2 - u₁ - u₂)+(c_rem.sum - 2 * c_rem.card) ≤
       (4 * b.count 2 - 2)+_h b_rem (4 * b.count 2 - 1))
   (hsupC :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=((c.filter (· ≠ 2)).erase v).erase 4
     (2 * p - 6+u₁ + u₂)+(b_rem.sum - 2 * b_rem.card) ≤
       (4 * c.count 2 - 4)+_h c_rem (4 * c.count 2 - 13)) :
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
 have h4_cn2 : 4 ∈ c_n2.erase v:=by
   rw [← count_pos,Multiset.count_erase_of_ne (by clear * - hv_odd;omega),
     count_filter_of_pos (p:=(· ≠ 2)) (by decide)]
   exact count_pos.mpr h4c
 let b_rem:=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=(c_n2.erase v).erase 4;have hbrem_eq : b_rem+(u₁ ::ₘ u₂ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu12_bn2
 have hcrem_eq : v::ₘ4::ₘc_rem=c_n2:=by
   rw [cons_erase h4_cn2,cons_erase hv_cn2]
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self b_n2 _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   have h1 : y ∈ c_n2:=mem_of_mem_erase (mem_of_mem_erase hy);rcases Multiset.mem_filter.mp h1 with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 let MB:=4 * b.count 2 - 1;let MC:=4 * c.count 2 - 13;rcases _k b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hlbB,hmB_prop⟩;rcases _k c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hlbC,hmC_prop⟩;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 2 - u₁ - u₂;let Y₀ := 2 * p - 6+u₁ + u₂
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hmB_w : (mB.map wF).sum=mB.join.sum+2 * mB.join.card:=_g mB;have hmC_w : (mC.map wF).sum=mC.join.sum+2 * mC.join.card:=_g mC
 have hmB_d : (mB.map dF).sum≤ b_rem.sum - 2 * b_rem.card:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hreq:=tsub_add_cancel_of_le hmB_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   clear * - hdB hc hs h2r;omega
 have hmC_d : (mC.map dF).sum≤ c_rem.sum - 2 * c_rem.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hreq:=tsub_add_cancel_of_le hmC_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   clear * - hdC hc hs h2r;omega
 rcases _au mB mC wF dF wF dF X₀ Y₀ 0 (4 * b.count 2 - 2) 10 (4 * c.count 2 - 4)
     (Nat.zero_le _) (by clear * - hc2_ge4;omega)
     (Nat.zero_le _) (by dsimp only [Y₀];clear * - hp5 hu1_3 hu2_3;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this hb2_ge4;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge4;omega)
     (by dsimp only [X₀,MB,b_rem,c_rem,b_n2,c_n2] at hmB_w hlbB hmC_d hsupB ⊢;clear * - hmB_w hlbB hmC_d hsupB;omega)
     (by dsimp only [Y₀,MC,b_rem,c_rem,b_n2,c_n2] at hmC_w hlbC hmB_d hsupC ⊢;clear * - hmC_w hlbC hmB_d hsupC;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_s S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_s Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu1_3 hu2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp5;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_q hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_q hSc_le) hmC_le
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 by_cases hX4 : X % 4=0
 · let kb:=X / 4;let kc:=Y / 4
   have hkb_b : kb≤ b.count 2:=by dsimp only [kb,X];clear * - hLX hUX hX4;omega
   have hkc_b : 3≤ kc∧kc+1≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hX4 hXY_eq hc2_ge4 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₂ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb_b);rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
     have h1 : v::ₘSc.join≤ c_n2:=by
       rw [← hcrem_eq];exact cons_le_cons v (le_trans hSc_join_le (le_cons_self _ _))
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
     mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
   have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
     rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
       count_add,hSc_no2,count_replicate_self];clear * - hkc_b;omega
   exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hXY_eq hX4 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX4 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))
 · have hX2 : X % 4=2:=by rcases hX_even with ⟨k,hk⟩;clear * - hk hX4;omega
   let kb:=(X+2) / 4;let kc:=(Y - 6) / 4
   have hkb_b : 1≤ kb∧kb≤ b.count 2:=by dsimp only [kb,X];clear * - hLX hUX hX2 hb2_ge4;omega
   have hkc_b : 1≤ kc∧kc+2≤ c.count 2:=by dsimp only [kc,Y];clear * - hLY hUY hX2 hXY_eq hc2_ge4 hp5;omega
   have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate kb 2))≤ b:=by
     have h1 : u₁ ::ₘ u₂ ::ₘ S.join≤ b_n2:=by
       have h:=add_le_add hS_join_le (le_refl (u₁ ::ₘ u₂ ::ₘ 0));rw [hbrem_eq] at h
       have heq : u₁ ::ₘ u₂ ::ₘ S.join=S.join+(u₁ ::ₘ u₂ ::ₘ 0):=by simp only [← singleton_add];abel
       rwa [heq]
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb_b.2);rw [hsplit_b] at h3;simpa [cons_add] using h3
   have hc_sub : v::ₘ(4::ₘ(Sc.join+Multiset.replicate kc 2))≤ c:=by
     have h1 : v::ₘ4::ₘSc.join≤ c_n2:=by
       rw [← hcrem_eq];exact cons_le_cons v (cons_le_cons 4 hSc_join_le)
     have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
     rw [hsplit_c] at h3;simpa [cons_add] using h3
   have h2_c1 : 2 ∈ 4::ₘ(Sc.join+Multiset.replicate kc 2) :=
     mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩)))
   have h2_c2 : 2 ∈ c - (v::ₘ(4::ₘ(Sc.join+Multiset.replicate kc 2))):=by
     rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
       count_cons_of_ne (by decide),count_add,hSc_no2,count_replicate_self]
     clear * - hkc_b;omega
   exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (by simp)
     (by simp only [card_add,card_cons,card_replicate];dsimp only [kb,kc];clear * - hLY hXY_eq hX2 hp5;omega)
     (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
         dsimp only [kb,kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hX2 ⊢
         clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hu2_3 hp5;omega)
     (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

private lemma _bb {b2 X : ℕ} (hb2 : 2≤ b2) (hXev : 2 ∣ X) (hlo : 4≤ X) (hhi : X≤ 4 * b2+20) :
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

private lemma _b4 {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
   (hp6 : 6≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3≤ u₂)
   (hv_odd : ¬ 2 ∣ v) (hv3 : 3≤ v)
   (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0≤ b) (hv_mem : v ∈ c)
   (hb2_ge2 : 2≤ b.count 2) (hb4_ge4 : 4≤ b.count 4) (hc2_ge5 : 5≤ c.count 2)
   (hX₀ : 4+u₁ + u₂ ≤ 2 * p - 2)
   (hsupB :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4);let c_rem:=(c.filter (· ≠ 2)).erase v
     (2 * p - 2 - u₁ - u₂)+(c_rem.sum - 2 * c_rem.card) ≤
       (4 * b.count 2+20)+_h b_rem (4 * b.count 2+17))
   (hsupC :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4);let c_rem:=(c.filter (· ≠ 2)).erase v
     (2 * p - 6+u₁ + u₂)+(b_rem.sum - 2 * b_rem.card) ≤
       (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 15)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsplit_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsplit_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hres_le : u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4≤ b_n2:=by
   rw [le_iff_count];intro x;have h1:=le_iff_count.mp (filter_le_filter (· ≠ 2) hu12_sub) x
   by_cases hx4 : x=4
   · subst hx4
     rw [count_cons_of_ne (by clear * - hu1_odd;omega : (4 : ℕ)≠ u₁),
       count_cons_of_ne (by clear * - hu2_odd;omega : (4 : ℕ)≠ u₂),count_replicate_self]
     dsimp only [b_n2];rw [count_filter_of_pos (by decide)];exact hb4_ge4
   · simp only [count_cons,count_replicate,if_neg (Ne.symm hx4)]
     rw [filter_cons_of_pos _ (by clear * - hu1_3;omega),
       filter_cons_of_pos _ (by clear * - hu2_3;omega),filter_zero] at h1
     simpa [count_cons,Multiset.count_singleton] using h1
 have hv_cn2 : v ∈ c_n2:=Multiset.mem_filter.mpr ⟨hv_mem,by clear * - hv3;omega⟩
 let b_rem:=b_n2 - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4);let c_rem:=c_n2.erase v;have hbrem_eq : b_rem+(u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)=b_n2:=tsub_add_cancel_of_le hres_le;have hcrem_eq : v::ₘc_rem=c_n2:=cons_erase hv_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self b_n2 _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 let MB:=4 * b.count 2+17;let MC:=4 * c.count 2 - 15;rcases _k b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hlbB,hmB_prop⟩;rcases _k c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hlbC,hmC_prop⟩;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 2 - u₁ - u₂;let Y₀ := 2 * p - 6+u₁ + u₂
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hmB_w : (mB.map wF).sum=mB.join.sum+2 * mB.join.card:=_g mB;have hmC_w : (mC.map wF).sum=mC.join.sum+2 * mC.join.card:=_g mC
 have hmB_d : (mB.map dF).sum≤ b_rem.sum - 2 * b_rem.card:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hreq:=tsub_add_cancel_of_le hmB_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   clear * - hdB hc hs h2r;omega
 have hmC_d : (mC.map dF).sum≤ c_rem.sum - 2 * c_rem.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hreq:=tsub_add_cancel_of_le hmC_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   clear * - hdC hc hs h2r;omega
 rcases _au mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2+20) 4 (4 * c.count 2 - 12)
     (by omega) (by clear * - hc2_ge5;omega)
     (by dsimp only [X₀];clear * - hX₀ hp6;omega) (by dsimp only [Y₀];clear * - hp6 hu1_3 hu2_3;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge5;omega)
     (by dsimp only [X₀,MB,b_rem,c_rem,b_n2,c_n2] at hmB_w hlbB hmC_d hsupB ⊢;clear * - hmB_w hlbB hmC_d hsupB;omega)
     (by dsimp only [Y₀,MC,b_rem,c_rem,b_n2,c_n2] at hmC_w hlbC hmB_d hsupC ⊢;clear * - hmC_w hlbC hmB_d hsupC;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_s S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_s Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hSw hSd hScw hScd hp6 hu1_3 hu2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp6;omega
 rcases _bb hb2_ge2 hX_even (by dsimp only [X];clear * - hLX;omega)
     (by dsimp only [X];clear * - hUX hLX;omega) with ⟨kb,k4,hkb,hk4,hXeq⟩
 let kc:=(Y+2 * k4) / 4
 have hkc_b : 1≤ kc∧kc+1≤ c.count 2:=by
   dsimp only [kc,Y];clear * - hLY hUY hXeq hXY_eq hk4 hc2_ge5 hp6;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_q hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_q hSc_le) hmC_le
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate k4 4+Multiset.replicate kb 2))≤ b:=by
   have h1 : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate k4 4)≤ b_n2:=by
     have h:=add_le_add hS_join_le (cons_le_cons u₁ (cons_le_cons u₂ ((replicate_le_replicate 4).mpr hk4)));rw [hbrem_eq] at h
     have heq : u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate k4 4)=S.join+(u₁ ::ₘ u₂ ::ₘ Multiset.replicate k4 4):=by
       simp only [← singleton_add];abel
     rwa [heq]
   have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb);rw [hsplit_b] at h3
   have heq : u₁ ::ₘ (u₂ ::ₘ (S.join+Multiset.replicate k4 4+Multiset.replicate kb 2)) =
       (u₁ ::ₘ u₂ ::ₘ (S.join+Multiset.replicate k4 4))+Multiset.replicate kb 2:=by
     simp only [← singleton_add];abel
   rwa [heq]
 have hc_sub : v::ₘ(Sc.join+Multiset.replicate kc 2)≤ c:=by
   have h1 : v::ₘSc.join≤ c_n2:=by rw [← hcrem_eq];exact cons_le_cons v hSc_join_le
   have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
   rw [hsplit_c] at h3;simpa [cons_add] using h3
 have h2_c1 : 2 ∈ Sc.join+Multiset.replicate kc 2 :=
   mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩))
 have h2_c2 : 2 ∈ c - (v::ₘ(Sc.join+Multiset.replicate kc 2)):=by
   rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv3;omega),
     count_add,hSc_no2,count_replicate_self];clear * - hkc_b;omega
 exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (_d h2_c1)
   (by simp only [card_add,card_cons,card_replicate];dsimp only [kc];clear * - hXY_eq hXeq hp6;omega)
   (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
       dsimp only [kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hXeq ⊢
       clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hXeq hu1_3 hu2_3 hp6;omega)
   (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

private lemma _b5 {d p q s u₁ v₁ v₂ : ℕ} {b c : Multiset ℕ}
   (hp6 : 6≤ p) (hq5 : 5≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3≤ u₁)
   (hv1_odd : ¬ 2 ∣ v₁) (hv1_3 : 3≤ v₁)
   (hv2_odd : ¬ 2 ∣ v₂) (hv2_3 : 3≤ v₂)
   (hu1_mem : u₁ ∈ b) (hv12_sub : v₁ ::ₘ v₂ ::ₘ 0≤ c)
   (hb2_ge2 : 2≤ b.count 2) (hb4_ge4 : 4≤ b.count 4) (hc2_ge5 : 5≤ c.count 2)
   (hX₀ : 4+u₁ ≤ 2 * p - 2+v₂) (hY₀ : 4+v₂ ≤ 2 * p - 6+u₁)
   (hsupB :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ Multiset.replicate 4 4);let c_rem:=c.filter (· ≠ 2) - (v₁ ::ₘ v₂ ::ₘ 0)
     (2 * p - 2+v₂ - u₁)+(c_rem.sum - 2 * c_rem.card) ≤
       (4 * b.count 2+20)+_h b_rem (4 * b.count 2+17))
   (hsupC :
     let b_rem:=b.filter (· ≠ 2) - (u₁ ::ₘ Multiset.replicate 4 4);let c_rem:=c.filter (· ≠ 2) - (v₁ ::ₘ v₂ ::ₘ 0)
     (2 * p - 6+u₁ - v₂)+(b_rem.sum - 2 * b_rem.card) ≤
       (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 15)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsplit_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsplit_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hres_le : u₁ ::ₘ Multiset.replicate 4 4≤ b_n2:=by
   rw [le_iff_count];intro x
   by_cases hx4 : x=4
   · subst hx4
     rw [count_cons_of_ne (by clear * - hu1_odd;omega : (4 : ℕ)≠ u₁),count_replicate_self]
     dsimp only [b_n2];rw [count_filter_of_pos (by decide)];exact hb4_ge4
   · simp only [count_cons,count_replicate,if_neg (Ne.symm hx4)]
     by_cases hxu : x=u₁
     · subst hxu;simp only [↓reduceIte,zero_add]
       exact Nat.succ_le_of_lt (count_pos.mpr (Multiset.mem_filter.mpr ⟨hu1_mem,by clear * - hu1_3;omega⟩))
     · simp [hxu]
 have hv12_cn2 : v₁ ::ₘ v₂ ::ₘ 0≤ c_n2:=by
   have h1:=filter_le_filter (· ≠ 2) hv12_sub
   rw [filter_cons_of_pos _ (by clear * - hv1_3;omega),
     filter_cons_of_pos _ (by clear * - hv2_3;omega),filter_zero] at h1
   exact h1
 let b_rem:=b_n2 - (u₁ ::ₘ Multiset.replicate 4 4);let c_rem:=c_n2 - (v₁ ::ₘ v₂ ::ₘ 0);have hbrem_eq : b_rem+(u₁ ::ₘ Multiset.replicate 4 4)=b_n2:=tsub_add_cancel_of_le hres_le;have hcrem_eq : c_rem+(v₁ ::ₘ v₂ ::ₘ 0)=c_n2:=tsub_add_cancel_of_le hv12_cn2
 have hbrem_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self b_n2 _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcrem_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self c_n2 _) hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 let MB:=4 * b.count 2+17;let MC:=4 * c.count 2 - 15;rcases _k b_rem MB hbrem_ge3 with ⟨mB,hmB_le,hlbB,hmB_prop⟩;rcases _k c_rem MC hcrem_ge3 with ⟨mC,hmC_le,hlbC,hmC_prop⟩;let wF : Multiset ℕ → ℕ := fun t => t.sum+2 * t.card;let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card;let X₀ := 2 * p - 2+v₂ - u₁;let Y₀ := 2 * p - 6+u₁ - v₂
 have hmB_ge2t : ∀ t ∈ mB,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun x hx => by have:=(hmB_prop t ht).2.2.2.2 x hx;omega)
 have hmC_ge2t : ∀ t ∈ mC,2 * t.card≤ t.sum:=fun t ht =>
   _a (fun y hy => by have:=(hmC_prop t ht).2.2.2.2 y hy;omega)
 have hmB_w : (mB.map wF).sum=mB.join.sum+2 * mB.join.card:=_g mB;have hmC_w : (mC.map wF).sum=mC.join.sum+2 * mC.join.card:=_g mC
 have hmB_d : (mB.map dF).sum≤ b_rem.sum - 2 * b_rem.card:=by
   have hdB : (mB.map dF).sum+2 * mB.join.card=mB.join.sum:=_f mB hmB_ge2t;have hreq:=tsub_add_cancel_of_le hmB_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (b_rem - mB.join).card≤ (b_rem - mB.join).sum :=
     _a (fun x hx => by have:=hbrem_ge3 x (mem_of_le (sub_le_self _ _) hx);omega)
   clear * - hdB hc hs h2r;omega
 have hmC_d : (mC.map dF).sum≤ c_rem.sum - 2 * c_rem.card:=by
   have hdC : (mC.map dF).sum+2 * mC.join.card=mC.join.sum:=_f mC hmC_ge2t;have hreq:=tsub_add_cancel_of_le hmC_le;have hc:=congrArg Multiset.card hreq;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hreq;simp only [sum_add] at hs
   have h2r : 2 * (c_rem - mC.join).card≤ (c_rem - mC.join).sum :=
     _a (fun y hy => by have:=hcrem_ge3 y (mem_of_le (sub_le_self _ _) hy);omega)
   clear * - hdC hc hs h2r;omega
 rcases _au mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2+20) 4 (4 * c.count 2 - 12)
     (by omega) (by clear * - hc2_ge5;omega)
     (by dsimp only [X₀];clear * - hX₀ hp6;omega) (by dsimp only [Y₀];clear * - hY₀ hp6;omega)
     (fun t ht => by have:=(hmB_prop t ht).2.2.2.1;dsimp only [wF,MB] at this ⊢;clear * - this;omega)
     (fun t ht => by have:=(hmC_prop t ht).2.2.2.1;dsimp only [wF,MC] at this ⊢;clear * - this hc2_ge5;omega)
     (by dsimp only [X₀,MB,b_rem,c_rem,b_n2,c_n2] at hmB_w hlbB hmC_d hsupB ⊢;clear * - hmB_w hlbB hmC_d hsupB;omega)
     (by dsimp only [Y₀,MC,b_rem,c_rem,b_n2,c_n2] at hmC_w hlbC hmB_d hsupC ⊢;clear * - hmC_w hlbC hmB_d hsupC;omega) with
   ⟨S,Sc,hS_le,hSc_le,hLX,hUX,hLY,hUY⟩
 have hS_ge2t : ∀ t ∈ S,2 * t.card≤ t.sum:=fun t ht => hmB_ge2t t (mem_of_le hS_le ht);have hSc_ge2t : ∀ t ∈ Sc,2 * t.card≤ t.sum:=fun t ht => hmC_ge2t t (mem_of_le hSc_le ht);have hSw : (S.map wF).sum=S.join.sum+2 * S.join.card:=_g S;have hSd : (S.map dF).sum+2 * S.join.card=S.join.sum:=_f S hS_ge2t;have hScw : (Sc.map wF).sum=Sc.join.sum+2 * Sc.join.card:=_g Sc;have hScd : (Sc.map dF).sum+2 * Sc.join.card=Sc.join.sum:=_f Sc hSc_ge2t;have hS_ev : 2 ∣ S.join.sum:=_s S (fun t ht => (hmB_prop t (mem_of_le hS_le ht)).2.2.1);have hSc_ev : 2 ∣ Sc.join.sum:=_s Sc (fun t ht => (hmC_prop t (mem_of_le hSc_le ht)).2.2.1);let X:=X₀ + (Sc.map dF).sum - (S.map wF).sum;let Y:=Y₀ + (S.map dF).sum - (Sc.map wF).sum
 have hXY_eq : X+Y+4 * (S.join.card+Sc.join.card)=4 * (p - 2):=by
   dsimp only [X,Y,X₀,Y₀];clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hp6 hu1_3 hv2_3;omega
 have hX_even : 2 ∣ X:=by
   rcases hS_ev with ⟨ks,hks⟩;rcases hSc_ev with ⟨ksc,hksc⟩;dsimp only [X,X₀];clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hv2_odd hu1_3 hv2_3 hp6;omega
 rcases _bb hb2_ge2 hX_even (by dsimp only [X];clear * - hLX;omega)
     (by dsimp only [X];clear * - hUX hLX;omega) with ⟨kb,k4,hkb,hk4,hXeq⟩
 let kc:=(Y+2 * k4) / 4
 have hkc_b : 1≤ kc∧kc+1≤ c.count 2:=by
   dsimp only [kc,Y];clear * - hLY hUY hXeq hXY_eq hk4 hc2_ge5 hp6;omega
 have hS_join_le : S.join≤ b_rem:=le_trans (_q hS_le) hmB_le;have hSc_join_le : Sc.join≤ c_rem:=le_trans (_q hSc_le) hmC_le
 have hSc_no2 : Sc.join.count 2=0:=count_eq_zero.mpr (fun h => by
   have:=hcrem_ge3 2 (mem_of_le hSc_join_le h);omega)
 have hb_sub : u₁ ::ₘ (S.join+Multiset.replicate k4 4+Multiset.replicate kb 2)≤ b:=by
   have h1 : u₁ ::ₘ (S.join+Multiset.replicate k4 4)≤ b_n2:=by
     have h:=add_le_add hS_join_le (cons_le_cons u₁ ((replicate_le_replicate 4).mpr hk4));rw [hbrem_eq] at h
     have heq : u₁ ::ₘ (S.join+Multiset.replicate k4 4)=S.join+(u₁ ::ₘ Multiset.replicate k4 4):=by
       simp only [← singleton_add];abel
     rwa [heq]
   have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr hkb);rw [hsplit_b] at h3
   have heq : u₁ ::ₘ (S.join+Multiset.replicate k4 4+Multiset.replicate kb 2) =
       (u₁ ::ₘ (S.join+Multiset.replicate k4 4))+Multiset.replicate kb 2:=by
     simp only [← singleton_add];abel
   rwa [heq]
 have hc_sub : v₁ ::ₘ (v₂ ::ₘ (Sc.join+Multiset.replicate kc 2))≤ c:=by
   have h1 : v₁ ::ₘ v₂ ::ₘ Sc.join≤ c_n2:=by
     have h:=add_le_add hSc_join_le (le_refl (v₁ ::ₘ v₂ ::ₘ 0));rw [hcrem_eq] at h
     have heq : v₁ ::ₘ v₂ ::ₘ Sc.join=Sc.join+(v₁ ::ₘ v₂ ::ₘ 0):=by simp only [← singleton_add];abel
     rwa [heq]
   have h3:=add_le_add h1 ((replicate_le_replicate 2).mpr (show kc≤ c.count 2 by clear * - hkc_b;omega))
   rw [hsplit_c] at h3;simpa [cons_add] using h3
 have h2_c1 : 2 ∈ v₂ ::ₘ (Sc.join+Multiset.replicate kc 2) :=
   mem_cons_of_mem (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - hkc_b;omega,rfl⟩)))
 have h2_c2 : 2 ∈ c - (v₁ ::ₘ (v₂ ::ₘ (Sc.join+Multiset.replicate kc 2))):=by
   rw [← count_pos,count_sub,count_cons_of_ne (by clear * - hv1_3;omega),
     count_cons_of_ne (by clear * - hv2_3;omega),count_add,hSc_no2,count_replicate_self]
   clear * - hkc_b;omega
 exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   hu1_odd hu1_3 hv1_odd hv1_3 hb_sub hc_sub (by simp)
   (by simp only [card_add,card_cons,card_replicate];dsimp only [kc];clear * - hXY_eq hXeq hp6;omega)
   (by simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul]
       dsimp only [kc,X,Y,X₀,Y₀] at hLX hLY hXY_eq hXeq ⊢
       clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hXY_eq hXeq hu1_3 hv2_3 hp6;omega)
   (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

private lemma _ae {m : Multiset ℕ} (n2 n3 n4 : ℕ)
   (h2 : n2≤ m.count 2) (h3 : n3≤ m.count 3) (h4 : n4≤ m.count 4) :
   Multiset.replicate n2 2+Multiset.replicate n3 3+Multiset.replicate n4 4≤ m:=by
 rw [le_iff_count];intro x;simp only [count_add,count_replicate]
 by_cases hx2 : x=2
 · subst hx2;simp;omega
 · by_cases hx3 : x=3
   · subst hx3;simp;omega
   · by_cases hx4 : x=4
     · subst hx4;simp;omega
     · simp [Ne.symm hx2,Ne.symm hx3,Ne.symm hx4]

private lemma _bD {d q s : ℕ} {b c : Multiset ℕ}
   (hq5 : 5≤ q) (hd : 8+q+s=d)
   (hcard : b.card+c.card=8+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb3_3 : 3≤ b.count 3) (hb4_1 : 1≤ b.count 4) (hc2_6 : 6≤ c.count 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=8::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_sub : 3::ₘ3::ₘ({3,4} : Multiset ℕ)≤ b:=by
   have h:=_ae 0 3 1 (Nat.zero_le _) hb3_3 hb4_1
   have heq : 3::ₘ3::ₘ({3,4} : Multiset ℕ)=Multiset.replicate 0 2+Multiset.replicate 3 3+Multiset.replicate 1 4:=by decide
   rwa [heq]
 have hc_sub : 2::ₘ2::ₘ({2,2,2,2} : Multiset ℕ)≤ c:=by
   have h:=(le_count_iff_replicate_le).mp hc2_6;simpa [replicate_succ] using h
 exact _ag (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
   (Or.inl rfl) (Or.inl rfl)

private lemma _bw {d p q s : ℕ} {b c : Multiset ℕ}
   (hs9 : 9≤ s) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (_hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb2_1 : b.count 2=1) (hb3_3 : b.count 3=3) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEc_pos : 2 * c.card+1≤ d:=hcsum ▸ _w hc2 hcgcd
 have hc5_eq0 : (c.filter (5≤ ·)).card=0→ ((c.filter (5≤ ·)).map (· - 5)).sum=0:=fun h => by
   rw [Multiset.card_eq_zero.mp h];simp
 have hc3_1 : 1≤ c.count 3:=by
   by_cases hc5 : (c.filter (5≤ ·)).card=0
   · have h0:=hc5_eq0 hc5;clear * - hb_dec hc_dec hd hcard hB_lo hEc_pos h2c_le hb2_1 hb3_3 hc5 h0;omega
   · clear * - hb_dec hc_dec hd hcard hB_lo hEc_pos h2c_le hb2_1 hb3_3 hc5;omega
 have hb4_ge : s - 2≤ b.count 4:=by clear * - hb_dec hc_dec hd hcard hB_lo hEc_pos h2c_le hb2_1 hb3_3;omega
 have hc2_ge : 2 * s≤ c.count 2:=by clear * - hb_dec hc_dec hd hcard hB_lo hEc_pos h2c_le hb2_1 hb3_3;omega
 have h2p_le : 2 * p≤ 3 * s+3:=by clear * - hb_dec hc_dec hd hcard hB_lo hpq hEc_pos h2c_le hb2_1 hb3_3;omega
 have hmod3 : p % 3=1∨p % 3=0∨p % 3=2:=by omega
 rcases hmod3 with h1 | h0 | h2
 · let k4:=(2 * p - 8) / 6;let kc:=p - 2 - k4
   have hb_sub : 3::ₘ(Multiset.replicate 1 3+Multiset.replicate k4 4)≤ b:=by
     have h:=_ae (m:=b) 0 2 k4 (Nat.zero_le _) (by omega) (by dsimp only [k4];clear * - h2p_le hb4_ge hs9 hp8;omega)
     have heq : 3::ₘ(Multiset.replicate 1 3+Multiset.replicate k4 4) =
         Multiset.replicate 0 2+Multiset.replicate 2 3+Multiset.replicate k4 4:=by
       simp only [replicate_succ,replicate_zero,zero_add,← singleton_add];abel
     rwa [heq]
   have hc_sub : 3::ₘMultiset.replicate kc 2≤ c:=by
     have h:=_ae (m:=c) kc 1 0 (by dsimp only [kc,k4];clear * - h2p_le hc2_ge hs9 hp8;omega) hc3_1 (Nat.zero_le _)
     have heq : 3::ₘMultiset.replicate kc 2=Multiset.replicate kc 2+Multiset.replicate 1 3+Multiset.replicate 0 4:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   have hkc_pos : 1≤ kc:=by dsimp only [kc,k4];clear * - hp8 h1;omega
   exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub
     (Multiset.card_pos.mp (by simp;omega))
     (by simp only [card_add,card_replicate];dsimp only [kc,k4];clear * - hp8 h1;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul];dsimp only [kc,k4];clear * - hp8 h1;omega)
     (Or.inl rfl) (Or.inl rfl)
 · let k4:=(2 * p - 12) / 6;let kc:=p - 3 - k4
   have hb_sub : 3::ₘ(Multiset.replicate 1 2+Multiset.replicate 1 3+Multiset.replicate k4 4)≤ b:=by
     have h:=_ae (m:=b) 1 2 k4 (by omega) (by omega) (by dsimp only [k4];clear * - h2p_le hb4_ge hs9 hp8;omega)
     have heq : 3::ₘ(Multiset.replicate 1 2+Multiset.replicate 1 3+Multiset.replicate k4 4) =
         Multiset.replicate 1 2+Multiset.replicate 2 3+Multiset.replicate k4 4:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   have hc_sub : 3::ₘMultiset.replicate kc 2≤ c:=by
     have h:=_ae (m:=c) kc 1 0 (by dsimp only [kc,k4];clear * - h2p_le hc2_ge hs9 hp8;omega) hc3_1 (Nat.zero_le _)
     have heq : 3::ₘMultiset.replicate kc 2=Multiset.replicate kc 2+Multiset.replicate 1 3+Multiset.replicate 0 4:=by
       simp only [replicate_succ,replicate_zero,add_zero,← singleton_add];abel
     rwa [heq]
   have hkc_pos : 1≤ kc:=by dsimp only [kc,k4];clear * - hp8 h0;omega
   exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub
     (Multiset.card_pos.mp (by simp;omega))
     (by simp only [card_add,card_replicate];dsimp only [kc,k4];clear * - hp8 h0;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul];dsimp only [kc,k4];clear * - hp8 h0;omega)
     (Or.inl rfl) (Or.inl rfl)
 · let k4:=(2 * p - 10) / 6;let kc:=p - 3 - k4
   have hb_sub : 3::ₘ3::ₘ(Multiset.replicate 1 3+Multiset.replicate k4 4)≤ b:=by
     have h:=_ae (m:=b) 0 3 k4 (Nat.zero_le _) (by omega) (by dsimp only [k4];clear * - h2p_le hb4_ge hs9 hp8;omega)
     have heq : 3::ₘ3::ₘ(Multiset.replicate 1 3+Multiset.replicate k4 4) =
         Multiset.replicate 0 2+Multiset.replicate 3 3+Multiset.replicate k4 4:=by
       simp only [replicate_succ,replicate_zero,zero_add,← singleton_add];abel
     rwa [heq]
   have hc_sub : 2::ₘ2::ₘMultiset.replicate kc 2≤ c:=by
     have h:=(le_count_iff_replicate_le).mp (show kc+2≤ c.count 2 by dsimp only [kc,k4];clear * - h2p_le hc2_ge hs9 hp8;omega)
     simpa [replicate_succ] using h
   have hkc_pos : 1≤ kc:=by dsimp only [kc,k4];clear * - hp8 h2;omega
   exact _ag (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub
     (Multiset.card_pos.mp (by simp;omega))
     (by simp only [card_add,card_replicate];dsimp only [kc,k4];clear * - hp8 h2;omega)
     (by simp only [sum_add,sum_replicate,smul_eq_mul];dsimp only [kc,k4];clear * - hp8 h2;omega)
     (Or.inl rfl) (Or.inl rfl)

private lemma _bj {d q s : ℕ} {b c : Multiset ℕ}
   (hq5 : 5≤ q) (hd : 8+q+s=d)
   (hcard : b.card+c.card=8+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb2_1 : 1≤ b.count 2) (hb3_2 : 2≤ b.count 3) (hb5_1 : 1≤ b.count 5) (hc2_6 : 6≤ c.count 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=8::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_sub : 3::ₘ3::ₘ({2,5} : Multiset ℕ)≤ b:=by
   rw [le_iff_count];intro x
   by_cases hx2 : x=2
   · subst hx2;have : Multiset.count 2 (3::ₘ3::ₘ({2,5} : Multiset ℕ))=1:=by decide
     rw [this];exact hb2_1
   · by_cases hx3 : x=3
     · subst hx3;have : Multiset.count 3 (3::ₘ3::ₘ({2,5} : Multiset ℕ))=2:=by decide
       rw [this];exact hb3_2
     · by_cases hx5 : x=5
       · subst hx5;have : Multiset.count 5 (3::ₘ3::ₘ({2,5} : Multiset ℕ))=1:=by decide
         rw [this];exact hb5_1
       · simp [hx2,hx3,hx5]
 have hc_sub : 2::ₘ2::ₘ({2,2,2,2} : Multiset ℕ)≤ c:=by
   have h:=(le_count_iff_replicate_le).mp hc2_6;simpa [replicate_succ] using h
 exact _ag (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
   (Or.inl rfl) (Or.inl rfl)

private lemma _aW {m : Multiset ℕ} {M K : ℕ}
   (hm3 : ∀ x ∈ m,3≤ x) (hKM : K+3≤ M) :
   let md:=m.filter (fun x => ¬ x+2≤ M)
   K * md.card+m.card≤ (m.sum - 2 * m.card)+md.card ∧
   md.card≤ m.card ∧
   5 * (m.card - md.card)≤ (m.sum+2 * m.card) - (md.sum+2 * md.card) ∧
   (md.card=0→ (m.sum+2 * m.card) - (md.sum+2 * md.card)=m.sum+2 * m.card) ∧
   (5+(m.sum - 2 * m.card)≤ M+m.card→ md.card=0):=by
 intro md;have hsp : m.filter (fun x => x+2≤ M)+md=m:=filter_add_not _ m;have hc:=congrArg Multiset.card hsp;simp only [card_add] at hc;have hs:=congrArg Multiset.sum hsp;simp only [sum_add] at hs
 have hkeep3 : 3 * (m.filter (fun x => x+2≤ M)).card≤ (m.filter (fun x => x+2≤ M)).sum :=
   _a (fun x hx => hm3 x (Multiset.mem_filter.mp hx).1)
 have hmdK : (K+2) * md.card≤ md.sum :=
   _a (fun x hx => by have:=(Multiset.mem_filter.mp hx).2;clear * - this hKM;omega)
 have h2m : 2 * m.card≤ m.sum:=_a (fun x hx => by have:=hm3 x hx;omega)
 have hK2 : K * md.card+2 * md.card=(K+2) * md.card:=by rw [Nat.add_mul]
 refine ⟨by clear * - hc hs hkeep3 hmdK hK2 h2m;omega,
   card_le_card (filter_le _ _),by clear * - hc hs hkeep3;omega,?_,?_⟩
 · intro h0;have hm0 : md=0:=Multiset.card_eq_zero.mp h0;rw [hm0];simp
 · intro hmax
   have hm0 : md=0:=filter_eq_nil.mpr (fun x hx => by
     have hle:=_b0 hm3 hx;omega)
   rw [hm0];simp

private lemma _i {m : Multiset ℕ} {M K : ℕ}
   (hm3 : ∀ x ∈ m,3≤ x) (_hK : 1≤ K) (hKM : 2 * K+6≤ M) :
   ∃ k : ℕ,K * k+m.card≤ (m.sum - 2 * m.card)+k∧k≤ m.card ∧
     5 * (m.card - 1 - k)≤ _h m M ∧
     (k=0→ (m.sum+2 * m.card) - M / 2≤ _h m M):=by
 let keepPred : ℕ → Prop:=fun x => (x % 2=0∧x+2≤ M)∨(x % 2=1∧2 * x+4≤ M);let mEv:=m.filter (fun x => x % 2=0∧x+2≤ M);let mOd:=m.filter (fun x => x % 2=1∧2 * x+4≤ M);let mKeep:=m.filter keepPred;let mDrop:=m.filter (fun x => ¬ keepPred x)
 have hkeep_eq : mEv+mOd=mKeep:=by
   rw [Multiset.ext];intro x;simp only [mEv,mOd,mKeep,keepPred,count_add,count_filter]
   by_cases h1 : x % 2=0∧x+2≤ M
   · simp [h1]
   · by_cases h2 : x % 2=1∧2 * x+4≤ M
     · simp [h2]
     · simp [h1,h2]
 have hsplit : mKeep+mDrop=m:=filter_add_not keepPred m;have hcK:=congrArg Multiset.card hkeep_eq;simp only [card_add] at hcK;have hsK:=congrArg Multiset.sum hkeep_eq;simp only [sum_add] at hsK;have hcS:=congrArg Multiset.card hsplit;simp only [card_add] at hcS;have hsS:=congrArg Multiset.sum hsplit;simp only [sum_add] at hsS;have h3Ev : 3 * mEv.card≤ mEv.sum:=_a (fun x hx => hm3 x (Multiset.mem_filter.mp hx).1);have h3K : 3 * mKeep.card≤ mKeep.sum:=_a (fun x hx => hm3 x (Multiset.mem_filter.mp hx).1)
 have hDK : (K+2) * mDrop.card≤ mDrop.sum:=_a (fun x hx => by
   have hnot:=(Multiset.mem_filter.mp hx).2;dsimp only [keepPred] at hnot;clear * - hnot hKM;omega)
 have h2m : 2 * m.card≤ m.sum:=_a (fun x hx => by have:=hm3 x hx;omega)
 have hK2 : K * mDrop.card+2 * mDrop.card=(K+2) * mDrop.card:=by rw [Nat.add_mul]
 refine ⟨mDrop.card,by clear * - hcS hsS h3K hDK hK2 h2m;omega,by clear * - hcS;omega,?_,?_⟩
 · have h1 : 5 * (mOd.card - mOd.card % 2) ≤
       max (5 * (mOd.card - mOd.card % 2)) (mOd.sum+2 * mOd.card - if mOd.card % 2=1 then M / 2 else 0) :=
     le_max_left _ _
   dsimp only [_h]
   change _≤ (mEv.sum+2 * mEv.card) +
     max (5 * (mOd.card - mOd.card % 2)) (mOd.sum+2 * mOd.card - if mOd.card % 2=1 then M / 2 else 0)
   clear * - h1 h3Ev hcK hcS;omega
 · intro hk0;have hD0 : mDrop=0:=Multiset.card_eq_zero.mp hk0;rw [hD0,card_zero,add_zero] at hcS;rw [hD0,sum_zero,add_zero] at hsS
   have h2 : mOd.sum+2 * mOd.card - (if mOd.card % 2=1 then M / 2 else 0) ≤
       max (5 * (mOd.card - mOd.card % 2)) (mOd.sum+2 * mOd.card - if mOd.card % 2=1 then M / 2 else 0) :=
     le_max_right _ _
   dsimp only [_h]
   change _≤ (mEv.sum+2 * mEv.card) +
     max (5 * (mOd.card - mOd.card % 2)) (mOd.sum+2 * mOd.card - if mOd.card % 2=1 then M / 2 else 0)
   by_cases hodd : mOd.card % 2=1
   · simp only [if_pos hodd] at h2 ⊢;clear * - h2 hcK hsK hcS hsS;omega
   · simp only [if_neg hodd] at h2 ⊢;clear * - h2 hcK hsK hcS hsS;omega

private lemma _X {m : Multiset ℕ} {M K : ℕ}
   (hm3 : ∀ x ∈ m,3≤ x) (hno_odd : (m.filter (fun x => x % 2=1)).card=0) (hKM : K+3≤ M) :
   ∃ k : ℕ,K * k+2 * m.card≤ (m.sum - 2 * m.card)+2 * k∧k≤ m.card ∧
     6 * (m.card - k)≤ _h m M ∧
     (k=0→ m.sum+2 * m.card≤ _h m M):=by
 have hall_ev : ∀ x ∈ m,x % 2=0:=fun x hx => by
   by_contra hodd
   have hmem : x ∈ m.filter (fun y => y % 2=1):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
   have hpos : 1≤ (m.filter (fun y => y % 2=1)).card:=Multiset.card_pos.mpr (_d hmem);omega
 let mEv:=m.filter (fun x => x % 2=0∧x+2≤ M);let mDrop:=m.filter (fun x => ¬ (x % 2=0∧x+2≤ M));have hsplit : mEv+mDrop=m:=filter_add_not _ m;have hcS:=congrArg Multiset.card hsplit;simp only [card_add] at hcS;have hsS:=congrArg Multiset.sum hsplit;simp only [sum_add] at hsS
 have h4Ev : 4 * mEv.card≤ mEv.sum:=_a (fun x hx => by
   have hxm:=(Multiset.mem_filter.mp hx).1;have:=hm3 x hxm;have:=hall_ev x hxm;omega)
 have hDK : (K+2) * mDrop.card≤ mDrop.sum:=_a (fun x hx => by
   rcases Multiset.mem_filter.mp hx with ⟨hxm,hnot⟩
   have hev:=hall_ev x hxm;clear * - hev hnot hKM;omega)
 have h2m : 2 * m.card≤ m.sum:=_a (fun x hx => by have:=hm3 x hx;omega)
 have hK2 : K * mDrop.card+2 * mDrop.card=(K+2) * mDrop.card:=by rw [Nat.add_mul]
 refine ⟨mDrop.card,by clear * - hcS hsS h4Ev hDK hK2 h2m;omega,by clear * - hcS;omega,?_,?_⟩
 · dsimp only [_h];change _≤ (mEv.sum+2 * mEv.card)+_;clear * - h4Ev hcS;omega
 · intro hk0;have hD0 : mDrop=0:=Multiset.card_eq_zero.mp hk0;rw [hD0,card_zero,add_zero] at hcS;rw [hD0,sum_zero,add_zero] at hsS;dsimp only [_h];change _≤ (mEv.sum+2 * mEv.card)+_;clear * - hcS hsS;omega

private lemma _bd {m : Multiset ℕ} {M x : ℕ}
   (hx : x ∈ m) (hev : x % 2=0) (hle : x+2≤ M) :
   x+2≤ _h m M:=by
 let mEv:=m.filter (fun y => y % 2=0∧y+2≤ M);have hxEv : x ∈ mEv:=Multiset.mem_filter.mpr ⟨hx,hev,hle⟩;have hce:=cons_erase hxEv;have hc:=congrArg Multiset.card hce;simp only [card_cons] at hc;have hs:=congrArg Multiset.sum hce;simp only [sum_cons] at hs;dsimp only [_h];change _≤ (mEv.sum+2 * mEv.card)+_;clear * - hc hs;omega

private lemma _b1 {b : Multiset ℕ} {u K3 K4 K5 : ℕ}
   (hu3 : 3≤ u) (hu_b : u ∈ b)
   (h3 : K3+(if u=3 then 1 else 0)≤ b.count 3)
   (h4 : K4+(if u=4 then 1 else 0)≤ b.count 4)
   (h5 : K5+(if u=5 then 1 else 0)≤ b.count 5) :
   u::ₘ(Multiset.replicate K3 3+Multiset.replicate K4 4+Multiset.replicate K5 5)≤ b.filter (· ≠ 2):=by
 rw [le_iff_count];intro x;simp only [count_cons,count_add,count_replicate,count_filter]
 by_cases hx2 : x=2
 · subst hx2;have h2u : 2≠ u:=by omega
   simp [h2u]
 · simp only [if_pos hx2]
   by_cases hx3 : x=3
   · subst hx3;by_cases hu : u=3
     · subst hu;simp at h3 ⊢;omega
     · simp [hu,Ne.symm hu] at h3 ⊢;exact h3
   · by_cases hx4 : x=4
     · subst hx4;by_cases hu : u=4
       · subst hu;simp at h4 ⊢;omega
       · simp [hu,Ne.symm hu] at h4 ⊢;exact h4
     · by_cases hx5 : x=5
       · subst hx5;by_cases hu : u=5
         · subst hu;simp at h5 ⊢;omega
         · simp [hu,Ne.symm hu] at h5 ⊢;exact h5
       · by_cases hxu : x=u
         · subst hxu;simp [Ne.symm hx3,Ne.symm hx4,Ne.symm hx5];exact count_pos.mpr hu_b
         · simp [Ne.symm hx3,Ne.symm hx4,Ne.symm hx5,hxu]

private lemma _aX {d p q s : ℕ} {b c : Multiset ℕ}
   (hs9 : 9≤ s) (hs29 : s≤ 29) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (hb2_2 : 2≤ b.count 2) (hb2_5 : b.count 2≤ 5) (_hb3_4 : b.count 3≤ 4) (hb4_4 : 4≤ b.count 4) (hc2_8 : 8≤ c.count 2)
   (h2b2_cap : 2 * b.count 2+8 < 2 * p+(d - 2 * c.card)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hC_lo : s+2≤ c.card:=by omega
 have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEb_pos : 2 * b.card+1≤ d:=hbsum ▸ _w hb2 hbgcd;have hEc_pos : 2 * c.card+1≤ d:=hcsum ▸ _w hc2 hcgcd
 have hEc_le : d - 2 * c.card≤ s:=by clear * - hd hcard hBC h2b_le h2c_le;omega
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hbn_c : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsp_b;simp only [card_add,card_replicate] at this;exact this
 have hbn_s : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsp_b;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hcn_c : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsp_c;simp only [card_add,card_replicate] at this;exact this
 have hcn_s : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsp_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 by_cases hob2 : 2≤ (b.filter (fun n => n % 2=1)).card
 · rcases _aj hb2 hob2 with ⟨u₁,u₂,hu1o,hu13,hu2o,hu23,hu12_le,hu12_sub,hu1_min,hu2_min⟩;rcases _aE hc2 hcgcd with ⟨vl,hvlo,hvl3,hvl_c,_⟩
   have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4≤ b_n2:=by
     rw [le_iff_count];intro x;have h1:=le_iff_count.mp (filter_le_filter (· ≠ 2) hu12_sub) x
     by_cases hx4 : x=4
     · subst hx4
       rw [count_cons_of_ne (by clear * - hu1o;omega : (4 : ℕ)≠ u₁),
         count_cons_of_ne (by clear * - hu2o;omega : (4 : ℕ)≠ u₂),count_replicate_self]
       dsimp only [b_n2];rw [count_filter_of_pos (by decide)];exact hb4_4
     · simp only [count_cons,count_replicate,if_neg (Ne.symm hx4),zero_add]
       rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h1
       simpa [count_cons,Multiset.count_singleton] using h1
   let b_rem:=b_n2 - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4);let c_rem:=c_n2.erase vl;have hbrem_eq : b_rem+(u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)=b_n2:=tsub_add_cancel_of_le hu12_bn2
   have hcrem_eq : vl::ₘc_rem=c_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hvl_c,by omega⟩)
   have hbr_c : b_rem.card+6=b_n2.card:=by
     have:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_replicate] at this;omega
   have hbr_s : b_rem.sum+u₁ + u₂ + 16=b_n2.sum:=by
     have:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul] at this;omega
   have hcr_c : c_rem.card+1=c_n2.card:=by
     have:=congrArg Multiset.card hcrem_eq;simp only [card_cons] at this;omega
   have hcr_s : c_rem.sum+vl=c_n2.sum:=by
     have:=congrArg Multiset.sum hcrem_eq;simp only [sum_cons] at this;omega
   have hbr_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
     rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
   have hcr_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
     rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
   have h3br : 3 * b_rem.card≤ b_rem.sum:=_a hbr_ge3;have h3cr : 3 * c_rem.card≤ c_rem.sum:=_a hcr_ge3
   have hX₀ : 4+u₁ + u₂ ≤ 2 * p - 2:=by
     by_contra hlt
     have hu2_ge7 : 7≤ u₂ := by clear * - hlt hp8 hu12_le hu2o;omega
     have hbr_ge4 : ∀ x ∈ b_rem,4≤ x:=fun x hx => by
       have hx3:=hbr_ge3 x hx
       by_contra hxlt
       have hx_eq3 : x=3:=by clear * - hx3 hxlt;omega
       have h3_b : 3 ∈ b:=hx_eq3 ▸ (Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx)).1
       have hu1_eq3 : u₁ = 3:=by have:=hu1_min 3 h3_b (by decide);clear * - this hu13;omega
       have h3_cnt : 2≤ b.count 3:=by
         have hle : b_rem+(u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)≤ b:=hbrem_eq.symm ▸ filter_le _ _;have hc:=le_iff_count.mp hle 3;have hx3_rem : 1≤ b_rem.count 3:=count_pos.mpr (hx_eq3 ▸ hx);rw [count_add,count_cons,if_pos hu1_eq3.symm] at hc;clear * - hc hx3_rem;omega
       have hu2_eq3:=hu2_min h3_cnt;clear * - hu2_eq3 hu2_ge7;omega
     have h4br : 4 * b_rem.card≤ b_rem.sum:=_a hbr_ge4;clear * - hlt h4br hbr_c hbr_s hbn_c hbn_s h2b_le h2c_le hd hcard hB_lo h2b2_cap hu1o hu2o hp8;omega
   rcases _i hbr_ge3 (M:=4 * b.count 2+17) (K:=9) (by decide) (by clear * - hb2_2;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
   have heb_ec : (d - 2 * b.card)+(d - 2 * c.card)=2 * s:=by clear * - hd hcard h2b_le h2c_le;omega
   have h2p_ub : 2 * p≤ b.card+c.card:=by clear * - hcard hpq;omega
   have hBC_e : 2 * b.card+(d - 2 * b.card)=2 * c.card+(d - 2 * c.card):=by clear * - h2b_le h2c_le;omega
   have h2pec : 2 * p+(d - 2 * c.card)≤ 2 * b.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
   have h2peb : 2 * p+(d - 2 * b.card)≤ 2 * c.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
   have heb_ge_s : s≤ d - 2 * b.card:=by clear * - hBC hBC_e heb_ec;omega
   have heb_ub : d - 2 * b.card+1≤ 2 * s:=by clear * - hEc_pos h2c_le heb_ec;omega
   have hC_ec : 2 * s+2≤ c.card+(d - 2 * c.card):=by clear * - hB_lo hBC_e heb_ec;omega
   have hLHS_B : (2 * p - 2 - u₁ - u₂)+(c_rem.sum - 2 * c_rem.card)+vl+u₁ + u₂ ≤ 2 * b.card+s:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - h2pec hX₀ hcr_c hcr_s hcn_c hcn_s h3cr h2c_le hp8 hu13 hu23 hvl3;omega
   have hLHS_C : (2 * p - 6+u₁ + u₂)+(b_rem.sum - 2 * b_rem.card)+10≤ 2 * c.card+s:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - h2peb hbr_c hbr_s hbn_c hbn_s h3br h2b_le hp8 hu13 hu23;omega
   have hec_ub10 : (d - 2 * c.card)+10≤ 2 * s:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - hbr_c hbr_s hbn_c hbn_s h3br h2b_le heb_ec hu13 hu23;omega
   have hB_eq : b_rem.card+6+b.count 2=b.card:=by clear * - hbr_c hbn_c;omega
   have hC_eq : c_rem.card+1+c.count 2=c.card:=by clear * - hcr_c hcn_c;omega
   have hEbr_eq : (b_rem.sum - 2 * b_rem.card)+u₁ + u₂ + 4=d - 2 * b.card:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - hbr_c hbr_s hbn_c hbn_s h3br h2b_le hu13 hu23;omega
   have hEcr_le : (c_rem.sum - 2 * c_rem.card)+1≤ d - 2 * c.card:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - hcr_c hcr_s hcn_c hcn_s h3cr h2c_le hvl3;omega
   have hsupC_ob2 : (2 * p - 6+u₁ + u₂)+(b_rem.sum - 2 * b_rem.card) ≤
       (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 15):=by
     by_cases hc10 : 10≤ c.count 2
     · rcases _i hcr_ge3 (M:=4 * c.count 2 - 15) (K:=9) (by decide) (by clear * - hc10;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
       clear_value b_rem c_rem b_n2 c_n2
       by_cases hk0 : kC=0
       · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc10;omega
       · clear * - hKC hCle hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc10;omega
     · by_cases hc9 : c.count 2=9
       · rcases _i hcr_ge3 (M:=4 * c.count 2 - 15) (K:=7) (by decide) (by clear * - hc9;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kC=0
         · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc9;omega
         · clear * - hKC hCle hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc9;omega
       · have hc8 : c.count 2=8:=by clear * - hc2_8 hc10 hc9;omega
         rcases _i hcr_ge3 (M:=4 * c.count 2 - 15) (K:=5) (by decide) (by clear * - hc8;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kC=0
         · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc8;omega
         · clear * - hKC hCle hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc8;omega
   exact _b4 (by clear * - hp8;omega) (by clear * - hp8 hpq;omega) hd hcard hbsum hcsum hb2 hc2
     hu1o hu13 hu2o hu23 hvlo hvl3 hu12_sub hvl_c hb2_2 hb4_4 (by clear * - hc2_8;omega) hX₀
     (by rw [show b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)=b_rem from rfl,show (c.filter (· ≠ 2)).erase vl=c_rem from rfl]
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kB=0
         · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS_B hB_eq hEbr_eq h3br heb_ge_s heb_ub hB_lo hs9 hs29 hb2_2 hb2_5 hu13 hu23 hvl3;omega
         · clear * - hKB hBle hBlb1 hk0 hLHS_B hB_eq hEbr_eq h3br heb_ge_s heb_ub hB_lo hs9 hs29 hb2_2 hb2_5 hu13 hu23 hvl3;omega)
     (by rw [show b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)=b_rem from rfl,show (c.filter (· ≠ 2)).erase vl=c_rem from rfl]
         exact hsupC_ob2)
 · rcases _a7 hb2 hbgcd with ⟨u₁,hu1o,hu13,hu1_b,_⟩
   have hob1 : (b.filter (fun n => n % 2=1)).card=1:=by
     have hpos : 1≤ (b.filter (fun n => n % 2=1)).card :=
       Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hu1_b,by omega⟩))
     omega
   have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
     rcases _a7 hc2 hcgcd with ⟨v0,hv0o,_,hv0_c,_⟩
     have hpos : 1≤ (c.filter (fun n => n % 2=1)).card :=
       Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv0_c,by omega⟩))
     by_contra hlt;exact hnot_o11 ⟨hob1,by omega⟩
   rcases _ai hc2 hoc2 with ⟨v₂,v₁,hv2o,hv23,hv1o,hv13,hv21,hv21_sub,_,_⟩
   have hv12_sub : v₁ ::ₘ v₂ ::ₘ 0≤ c:=by
     have heq : v₁ ::ₘ v₂ ::ₘ 0=v₂ ::ₘ v₁ ::ₘ 0:=Multiset.cons_swap v₁ v₂ 0
     rwa [heq]
   have hu14_bn2 : u₁ ::ₘ Multiset.replicate 4 4≤ b_n2:=by
     rw [le_iff_count];intro x
     by_cases hx4 : x=4
     · subst hx4
       rw [count_cons_of_ne (by clear * - hu1o;omega : (4 : ℕ)≠ u₁),count_replicate_self]
       dsimp only [b_n2];rw [count_filter_of_pos (by decide)];exact hb4_4
     · simp only [count_cons,count_replicate,if_neg (Ne.symm hx4),zero_add]
       by_cases hxu : x=u₁
       · subst hxu;simp
         exact Nat.succ_le_of_lt (count_pos.mpr (Multiset.mem_filter.mpr ⟨hu1_b,by omega⟩))
       · simp [hxu]
   have hv12_cn2 : v₁ ::ₘ v₂ ::ₘ 0≤ c_n2:=by
     have h1:=filter_le_filter (· ≠ 2) hv12_sub
     rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h1
     exact h1
   let b_rem:=b_n2 - (u₁ ::ₘ Multiset.replicate 4 4);let c_rem:=c_n2 - (v₁ ::ₘ v₂ ::ₘ 0);have hbrem_eq : b_rem+(u₁ ::ₘ Multiset.replicate 4 4)=b_n2:=tsub_add_cancel_of_le hu14_bn2;have hcrem_eq : c_rem+(v₁ ::ₘ v₂ ::ₘ 0)=c_n2:=tsub_add_cancel_of_le hv12_cn2
   have hbr_c : b_rem.card+5=b_n2.card:=by
     have:=congrArg Multiset.card hbrem_eq;simp only [card_add,card_cons,card_replicate] at this;omega
   have hbr_s : b_rem.sum+u₁ + 16=b_n2.sum:=by
     have:=congrArg Multiset.sum hbrem_eq;simp only [sum_add,sum_cons,sum_replicate,smul_eq_mul] at this;omega
   have hcr_c : c_rem.card+2=c_n2.card:=by
     have:=congrArg Multiset.card hcrem_eq;simp only [card_add,card_cons,card_zero] at this;omega
   have hcr_s : c_rem.sum+v₁ + v₂ = c_n2.sum:=by
     have:=congrArg Multiset.sum hcrem_eq;simp only [sum_add,sum_cons,sum_zero] at this;omega
   have hbr_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
     rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
   have hcr_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
     rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
   have h2cr : 2 * c_rem.card≤ c_rem.sum:=_a (fun y hy => by have:=hcr_ge3 y hy;omega)
   have hbr_no_odd : (b_rem.filter (fun x => x % 2=1)).card=0:=by
     have h1:=congrArg (fun m => (m.filter (fun x => x % 2=1)).card) hbrem_eq
     rw [filter_add,card_add,
       filter_cons_of_pos (p:=fun x => x % 2=1) (Multiset.replicate 4 4) (by omega),card_cons] at h1
     have h4f : ((Multiset.replicate 4 4).filter (fun x => x % 2=1)).card=0:=by decide
     rw [h4f] at h1
     have h2 : (b_n2.filter (fun x => x % 2=1)).card=(b.filter (fun x => x % 2=1)).card:=by
       conv_rhs => rw [← hsp_b]
       rw [filter_add,card_add]
       have hf2 : (Multiset.replicate (b.count 2) 2).filter (fun x => x % 2=1)=0 :=
         filter_eq_nil.mpr (fun x hx => by rw [(mem_replicate.mp hx).2];decide)
       rw [hf2];simp
     omega
   have h4br : 4 * b_rem.card≤ b_rem.sum:=_a (fun x hx => by
     have hx3:=hbr_ge3 x hx
     by_contra hlt
     have hx3e : x=3:=by omega
     have hmem : x ∈ b_rem.filter (fun z => z % 2=1):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
     have hpos : 1≤ (b_rem.filter (fun z => z % 2=1)).card:=Multiset.card_pos.mpr (_d hmem)
     omega)
   have h3cr : 3 * c_rem.card≤ c_rem.sum:=_a hcr_ge3
   rcases _X hbr_ge3 hbr_no_odd (M:=4 * b.count 2+17) (K:=22) (by clear * - hb2_2;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
   rcases _i hcr_ge3 (M:=4 * c.count 2 - 15) (K:=5) (by decide) (by clear * - hc2_8;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
   have heb_ec : (d - 2 * b.card)+(d - 2 * c.card)=2 * s:=by clear * - hd hcard h2b_le h2c_le;omega
   have h2p_ub : 2 * p≤ b.card+c.card:=by clear * - hcard hpq;omega
   have hBC_e : 2 * b.card+(d - 2 * b.card)=2 * c.card+(d - 2 * c.card):=by clear * - h2b_le h2c_le;omega
   have h2pec : 2 * p+(d - 2 * c.card)≤ 2 * b.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
   have h2peb : 2 * p+(d - 2 * b.card)≤ 2 * c.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
   have heb_ge_s : s≤ d - 2 * b.card:=by clear * - hBC hBC_e heb_ec;omega
   have hB_eq : b_rem.card+5+b.count 2=b.card:=by clear * - hbr_c hbn_c;omega
   have hC_eq : c_rem.card+2+c.count 2=c.card:=by clear * - hcr_c hcn_c;omega
   have hEbr_eq : (b_rem.sum - 2 * b_rem.card)+u₁ + 6=d - 2 * b.card:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - hbr_c hbr_s hbn_c hbn_s h4br h2b_le hu13;omega
   have hEcr_eq : (c_rem.sum - 2 * c_rem.card)+v₁ + v₂ = (d - 2 * c.card)+4:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - hcr_c hcr_s hcn_c hcn_s h3cr h2c_le hv13 hv23;omega
   have hec_u1 : (d - 2 * c.card)+u₁ ≤ 10:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - hB_eq hEbr_eq h4br heb_ec hB_lo hb2_5;omega
   have hec_ge2 : 2≤ d - 2 * c.card:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - hEcr_eq hv13 hv23;omega
   have heb_ub2 : d - 2 * b.card+2≤ 2 * s:=by clear * - hec_ge2 heb_ec;omega
   have hC_ec : 2 * s+2≤ c.card+(d - 2 * c.card):=by clear * - hB_lo hBC_e heb_ec;omega
   have hX₀_oc2 : 4+u₁ ≤ 2 * p - 2+v₂ := by clear * - hec_u1 hec_ge2 hp8 hv23;omega
   have hY₀_oc2 : 4+v₂ ≤ 2 * p - 6+u₁ := by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - hEcr_eq hec_u1 hv21 hp8 hu13;omega
   have hLHS_B : (2 * p - 2+v₂ - u₁)+(c_rem.sum - 2 * c_rem.card)+u₁ + 1≤ 2 * b.card+s:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - h2pec hX₀_oc2 hEcr_eq hp8 hu13 hv13 hv23;omega
   have hLHS_C : (2 * p - 6+u₁ - v₂)+(b_rem.sum - 2 * b_rem.card)+15≤ 2 * c.card+s:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - h2peb hY₀_oc2 hEbr_eq hp8 hu13 hv23;omega
   exact _b5 (by clear * - hp8;omega) (by clear * - hp8 hpq;omega) hd hcard hbsum hcsum hb2 hc2
     hu1o hu13 hv1o hv13 hv2o hv23 hu1_b hv12_sub hb2_2 hb4_4 (by clear * - hc2_8;omega)
     hX₀_oc2 hY₀_oc2
     (by rw [show b.filter (· ≠ 2) - (u₁ ::ₘ Multiset.replicate 4 4)=b_rem from rfl,show c.filter (· ≠ 2) - (v₁ ::ₘ v₂ ::ₘ 0)=c_rem from rfl]
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kB=0
         · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS_B hB_eq hEbr_eq h4br heb_ge_s heb_ub2 hB_lo hs9 hs29 hb2_2 hb2_5 hu13;omega
         · clear * - hKB hBle hBlb1 hk0 hLHS_B hB_eq hEbr_eq h4br heb_ge_s heb_ub2 hB_lo hs9 hs29 hb2_2 hb2_5 hu13;omega)
     (by rw [show b.filter (· ≠ 2) - (u₁ ::ₘ Multiset.replicate 4 4)=b_rem from rfl,show c.filter (· ≠ 2) - (v₁ ::ₘ v₂ ::ₘ 0)=c_rem from rfl]
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kC=0
         · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hC_eq hEcr_eq h3cr hEc_le hec_u1 hec_ge2 hC_lo hC_ec hs9 hs29 hc2_8 hu13 hv13 hv23;omega
         · clear * - hKC hCle hClb1 hk0 hLHS_C hC_eq hEcr_eq h3cr hEc_le hec_u1 hec_ge2 hC_lo hC_ec hs9 hs29 hc2_8 hu13 hv13 hv23;omega)

private lemma _D {d p q s u K3 K4 K5 LX KB KC : ℕ} {b c : Multiset ℕ}
   (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hu_odd : ¬ 2 ∣ u) (hu3 : 3≤ u) (hu_b : u ∈ b)
   (h3 : K3+(if u=3 then 1 else 0)≤ b.count 3)
   (h4 : K4+(if u=4 then 1 else 0)≤ b.count 4)
   (h5 : K5+(if u=5 then 1 else 0)≤ b.count 5)
   (hUX_ge : LX≤ 4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX)
   (hUY_ge : 4≤ 4 * c.count 2 - 4 - (K3+2 * K4+3 * K5))
   (hX₀ : LX+(u - 2)≤ 2 * (p - 1))
   (hKB : KB+3≤ (4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX) - LX+1)
   (hKC : KC+3≤ (4 * c.count 2 - 4 - (K3+2 * K4+3 * K5)) - 3)
   (hcov : ∀ X : ℕ,LX≤ X→ X≤ 4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX →
     ∃ kb k3 k4 k5 : ℕ,kb≤ b.count 2∧k3≤ K3∧k4≤ K4∧k5≤ K5 ∧
       4 * kb+5 * k3+6 * k4+7 * k5=X)
   (hsupB_lin : ∀ eb ec Eb_l lB kB : ℕ,
     eb+2 * b.card=d→ ec+2 * c.card=d→ eb+ec=2 * s →
     Eb_l+u+K3+2 * K4+3 * K5=eb+2 →
     lB+b.count 2+1+K3+K4+K5=b.card →
     KB * kB+lB≤ Eb_l+kB→ kB≤ lB →
     (kB=0→ 2 * b.card+s+LX≤ u+1+4 * b.count 2+5 * K3+6 * K4+7 * K5+Eb_l+4 * lB) ∧
     (1≤ kB→ 2 * b.card+s+LX+5 * kB≤ u+1+4 * b.count 2+5 * K3+6 * K4+7 * K5+5 * lB))
   (hsupC_lin : ∀ eb ec lC kC : ℕ,
     eb+2 * b.card=d→ ec+2 * c.card=d→ eb+ec=2 * s →
     lC+c.count 2+1=c.card →
     KC * kC+lC+1≤ ec+kC→ kC≤ lC →
     2 * c.card+s+2+5 * kC≤ 4 * c.count 2+5 * lC) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _aE hc2 hcgcd with ⟨vl,hvlo,hvl3,hvl_c,_⟩;let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2;have hres:=_b1 hu3 hu_b h3 h4 h5;let resB:=u::ₘ(Multiset.replicate K3 3+Multiset.replicate K4 4+Multiset.replicate K5 5);let b_left:=b_n2 - resB;let c_left:=c_n2.erase vl;have hbl_eq : b_left+resB=b_n2:=tsub_add_cancel_of_le hres
 have hcl_eq : vl::ₘc_left=c_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hvl_c,by omega⟩)
 have hbn_c : b_n2.card+b.count 2=b.card:=by
   have:=congrArg Multiset.card hsp_b;simp only [card_add,card_replicate] at this;exact this
 have hbn_s : b_n2.sum+2 * b.count 2=d:=by
   have:=congrArg Multiset.sum hsp_b;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
 have hcn_c : c_n2.card+c.count 2=c.card:=by
   have:=congrArg Multiset.card hsp_c;simp only [card_add,card_replicate] at this;exact this
 have hcn_s : c_n2.sum+2 * c.count 2=d:=by
   have:=congrArg Multiset.sum hsp_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
 have hbl_c : b_left.card+1+K3+K4+K5=b_n2.card:=by
   have:=congrArg Multiset.card hbl_eq;simp only [resB,card_add,card_cons,card_replicate] at this;omega
 have hbl_s : b_left.sum+u+3 * K3+4 * K4+5 * K5=b_n2.sum:=by
   have:=congrArg Multiset.sum hbl_eq;simp only [resB,sum_add,sum_cons,sum_replicate,smul_eq_mul] at this;omega
 have hcl_c : c_left.card+1=c_n2.card:=by
   have:=congrArg Multiset.card hcl_eq;simp only [card_cons] at this;omega
 have hcl_s : c_left.sum+vl=c_n2.sum:=by
   have:=congrArg Multiset.sum hcl_eq;simp only [sum_cons] at this;omega
 have hbl_ge3 : ∀ x ∈ b_left,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcl_ge3 : ∀ y ∈ c_left,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2
 have h2bl : 2 * b_left.card≤ b_left.sum:=_a (fun x hx => by have:=hbl_ge3 x hx;omega)
 have h2cl : 2 * c_left.card≤ c_left.sum:=_a (fun y hy => by have:=hcl_ge3 y hy;omega)
 have ⟨hKB',hBd_le,hBkeep,hB0,_⟩:=_aW hbl_ge3 hKB;have ⟨hKC',hCd_le,hCkeep,_,_⟩:=_aW hcl_ge3 hKC;have heb_eq : (d - 2 * b.card)+2 * b.card=d:=Nat.sub_add_cancel h2b_le;have hec_eq : (d - 2 * c.card)+2 * c.card=d:=Nat.sub_add_cancel h2c_le
 have heb_ec : (d - 2 * b.card)+(d - 2 * c.card)=2 * s:=by clear * - hd hcard h2b_le h2c_le;omega
 have hBC_e : 2 * b.card+(d - 2 * b.card)=2 * c.card+(d - 2 * c.card):=by clear * - h2b_le h2c_le;omega
 have h2p_ub : 2 * p≤ b.card+c.card:=by clear * - hcard hpq;omega
 have h2pec : 2 * p+(d - 2 * c.card)≤ 2 * b.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 have h2peb : 2 * p+(d - 2 * b.card)≤ 2 * c.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 have hEbl_eq : (b_left.sum - 2 * b_left.card)+u+K3+2 * K4+3 * K5=(d - 2 * b.card)+2:=by
   clear * - hbl_c hbl_s hbn_c hbn_s h2b_le h2bl hu3;omega
 have hlB_eq : b_left.card+b.count 2+1+K3+K4+K5=b.card:=by clear * - hbl_c hbn_c;omega
 have hlC_eq : c_left.card+c.count 2+1=c.card:=by clear * - hcl_c hcn_c;omega
 have hbd_le_s : (b_left.filter (fun x => ¬ x+2≤ (4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX) - LX+1)).sum≤ b_left.sum :=
   _S (filter_le _ _)
 have hcd_le_s : (c_left.filter (fun y => ¬ y+2≤ (4 * c.count 2 - 4 - (K3+2 * K4+3 * K5)) - 3)).sum≤ c_left.sum :=
   _S (filter_le _ _)
 have hc_le : c_left.sum - 2 * c_left.card+1≤ d - 2 * c.card:=by
   clear * - hcl_c hcl_s hcn_c hcn_s h2c_le h2cl hvl3;omega
 exact _aT (K3:=K3) (K4:=K4) (K5:=K5) (LX:=LX) (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   hu_odd hu3 hvlo hvl3 hres hvl_c hUX_ge hUY_ge hX₀ hcov
   (by dsimp only
       rw [show b.filter (· ≠ 2) - resB=b_left from rfl,show (c.filter (· ≠ 2)).erase vl=c_left from rfl]
       conv_rhs => rw [Nat.add_sub_assoc (by clear * - hbd_le_s hBd_le;omega)]
       have hstep:=hsupB_lin (d - 2 * b.card) (d - 2 * c.card) (b_left.sum - 2 * b_left.card) b_left.card
         (b_left.filter (fun x => ¬ x+2≤ (4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX) - LX+1)).card
         heb_eq hec_eq heb_ec hEbl_eq hlB_eq hKB' hBd_le
       clear_value b_left c_left resB b_n2 c_n2
       by_cases hk0 : (b_left.filter (fun x => ¬ x+2≤ (4 * b.count 2+5 * K3+6 * K4+7 * K5 - LX) - LX+1)).card=0
       · rw [hB0 hk0];have h1:=hstep.1 hk0;clear * - h1 h2pec hp8 hUX_ge hX₀ hc_le h2bl hu3;omega
       · refine le_trans ?_ (Nat.add_le_add_left hBkeep _)
         have h1:=hstep.2 (by omega)
         clear * - h1 h2pec hp8 hUX_ge hX₀ hBd_le hc_le hu3;omega)
   (by dsimp only
       rw [show b.filter (· ≠ 2) - resB=b_left from rfl,show (c.filter (· ≠ 2)).erase vl=c_left from rfl]
       conv_rhs => rw [Nat.add_sub_assoc (by clear * - hcd_le_s hCd_le;omega)]
       refine le_trans ?_ (Nat.add_le_add_left hCkeep _)
       have h1:=hsupC_lin (d - 2 * b.card) (d - 2 * c.card) c_left.card
         (c_left.filter (fun y => ¬ y+2≤ (4 * c.count 2 - 4 - (K3+2 * K4+3 * K5)) - 3)).card
         heb_eq hec_eq heb_ec hlC_eq (by clear * - hKC' hc_le;omega) hCd_le
       clear_value b_left c_left resB b_n2 c_n2
       clear * - h1 h2peb hEbl_eq hp8 hUY_ge hCd_le hu3;omega)

private lemma _bE {d p q s : ℕ} {b c : Multiset ℕ}
   (hs9 : 9≤ s) (hs29 : s≤ 29) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb2_pos : 1≤ b.count 2) (_hc2_ge3 : 3≤ c.count 2)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (hb3_4 : b.count 3≤ 4) (hc3_4 : c.count 3≤ 4) (hb2_4 : b.count 2≤ 4) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have hEb_pos : 2 * b.card+1≤ d:=hbsum ▸ _w hb2 hbgcd;have hEc_pos : 2 * c.card+1≤ d:=hcsum ▸ _w hc2 hcgcd
 have hC_lo : s+2≤ c.card:=by omega
 have hEc_le_s : d - 2 * c.card≤ s:=by clear * - hd hcard hBC h2b_le h2c_le;omega
 have hB_c : b.count 2+b.count 3+b.count 4+(b.filter (5≤ ·)).card=b.card:=hb_dec.1
 have hEb_eq : b.count 3+2 * b.count 4+3 * (b.filter (5≤ ·)).card+((b.filter (5≤ ·)).map (· - 5)).sum=d - 2 * b.card:=by
   clear * - hb_dec h2b_le;omega
 have hEb_ec : (d - 2 * b.card)+(d - 2 * c.card)=2 * s:=by clear * - hd hcard h2b_le h2c_le;omega
 have hEc_le_eb : d - 2 * c.card≤ d - 2 * b.card:=by clear * - hBC h2b_le h2c_le;omega
 have hEc_ge1 : 1≤ d - 2 * c.card:=by clear * - hEc_pos h2c_le;omega
 have hBC_c2 : 2 * b.card+(d - 2 * b.card)≤ 2 * c.count 2+2 * (d - 2 * c.card)+4:=by
   clear * - hc_dec hc3_4 h2b_le h2c_le;omega
 have hEb5_budget : (b.filter (5≤ ·)).card+((b.filter (5≤ ·)).map (· - 5)).sum+(d - 2 * c.card)+4 ≤
     2 * b.count 2+b.count 3:=by
   clear * - hB_c hEb_eq hEb_ec hB_lo;omega
 have hc2_ge6 : 6≤ c.count 2:=by
   clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge1 hb2_4 hb3_4;omega
 have hB_e : ∀ eb,eb+2 * b.card=d →
     3 * b.card≤ eb+3 * b.count 2+2 * b.count 3+b.count 4∧b.count 3+2 * b.count 4≤ eb :=
   fun eb heb => by clear * - hb_dec heb;omega
 have hB_e2 : ∀ eb,eb+2 * b.card=d→ 2 * b.card≤ eb+2 * b.count 2+4 :=
   fun eb heb => by clear * - hb_dec hb3_4 heb;omega
 have hC_e2 : ∀ ec,ec+2 * c.card=d→ 2 * c.card≤ ec+2 * c.count 2+4 :=
   fun ec hec => by clear * - hc_dec hc3_4 hec;omega
 have hEc_le_s' : ∀ ec,ec+2 * c.card=d→ ec≤ s :=
   fun ec hec => by clear * - hd hcard hBC h2b_le hec;omega
 have hEb_le : ∀ eb,eb+2 * b.card=d→ eb+1≤ 2 * s :=
   fun eb heb => by clear * - hd hcard hEc_pos heb;omega
 by_cases hb2_1 : b.count 2=1
 · have hb3_3 : 3≤ b.count 3:=by clear * - hEb5_budget hEc_pos h2c_le hb2_1;omega
   by_cases hb3_eq3 : b.count 3=3
   · exact _bw hs9 hp8 hpq hd hB_lo hBC hcard hbsum hcsum hcgcd hb2 hc2 hb2_1 hb3_eq3
   · have hb3_eq4 : b.count 3=4:=by clear * - hb3_3 hb3_4 hb3_eq3;omega
     have hb4_ge4 : 4≤ b.count 4:=by
       clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb2_1 hb3_eq4;omega
     have hc2_ge12 : 12≤ c.count 2:=by
       clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge1 hb2_1 hb3_eq4;omega
     by_cases hp8e : p=8
     · subst hp8e
       exact _bD (by omega) hd hcard hbsum hcsum hb2 hc2 (by omega) (by omega) (by omega)
     · have hp9 : 9≤ p:=by clear * - hp8 hp8e;omega
       exact _D (u:=3) (K3:=3) (K4:=4) (K5:=0) (LX:=14) (KB:=12) (KC:=20)
         hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - hb3_eq4;omega))
         (by simp;clear * - hb3_eq4;omega) (by simp;clear * - hb4_ge4;omega) (by simp)
         (by clear * - hb2_1;omega) (by clear * - hc2_ge12;omega) (by clear * - hp9;omega) (by clear * - hb2_1;omega) (by clear * - hc2_ge12;omega)
         (fun X hlo hhi => _bB (by clear * - hb2_1;omega) (by decide) (by decide) (by decide) hlo (by clear * - hhi hb2_1;omega))
         (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
           have hB1:=hB_e2 eb heb
           have hB2 : 12≤ eb:=by have:=(hB_e eb heb).2;clear * - this hb3_eq4 hb4_ge4;omega
           have hEb:=hEb_le eb heb
           ⟨fun _ => by clear * - hB1 hB2 hEb hEbl hlB hB_lo hs9 hs29 hb2_1;omega,
            fun _ => by clear * - hB1 hB2 hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_1;omega⟩)
         (fun _ ec lC kC _ hec _ hlC hkC hle =>
           have hC1:=hC_e2 ec hec;have hEc:=hEc_le_s' ec hec
           by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge12;omega)
 · have hb2_ge2 : 2≤ b.count 2:=by clear * - hb2_pos hb2_1;omega
   by_cases hb4_4 : 4≤ b.count 4
   · by_cases hc2_8 : 8≤ c.count 2
     · exact _aX hs9 hs29 hp8 hpq hd hB_lo hBC hcard hbsum hcsum hbgcd hcgcd hb2 hc2
         hnot_o11 hb2_ge2 (by omega) hb3_4 hb4_4 hc2_8 (by clear * - hb2_4 hp8 hEc_pos h2c_le;omega)
     · have hc2_7 : c.count 2≤ 7:=by clear * - hc2_8;omega
       have hb2_ge3 : 3≤ b.count 2:=by
         clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge1 hb2_ge2 hb3_4 hb4_4 hc2_7;omega
       have hb3_2 : 2≤ b.count 3:=by
         clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge1 hb2_4 hb3_4 hb4_4 hc2_7;omega
       exact _D (u:=3) (K3:=1) (K4:=2) (K5:=0) (LX:=8) (KB:=10) (KC:=9)
         hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - hb3_2;omega))
         (by simp;clear * - hb3_2;omega) (by simp;clear * - hb4_4;omega) (by simp)
         (by clear * - hb2_ge3;omega) (by clear * - hc2_ge6;omega) (by clear * - hp8;omega) (by clear * - hb2_ge3;omega) (by clear * - hc2_ge6;omega)
         (fun X hlo hhi => _ay (Or.inl ⟨hb2_ge3,le_rfl,by decide⟩) hlo (by clear * - hhi;omega))
         (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
           have hB1:=hB_e2 eb heb
           have hB2 : 10≤ eb:=by have:=(hB_e eb heb).2;clear * - this hb3_2 hb4_4;omega
           have hEb:=hEb_le eb heb
           ⟨fun _ => by clear * - hB1 hB2 hEb hEbl hlB hB_lo hs9 hs29 hb2_ge3 hb2_4;omega,
            fun _ => by clear * - hB1 hB2 hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_ge3 hb2_4;omega⟩)
         (fun _ ec lC kC _ hec _ hlC hkC hle =>
           have hC1:=hC_e2 ec hec;have hEc:=hEc_le_s' ec hec
           by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6 hc2_7;omega)
   ·
     have hb4_3 : b.count 4≤ 3:=by clear * - hb4_4;omega
     have hc5_ge:=_aw (m:=b)
     by_cases hb32_41 : 2≤ b.count 3∧1≤ b.count 4
     · by_cases h22 : b.count 2=2
       ·
         have hb4_2 : 2≤ b.count 4:=by
           clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge1 h22 hb3_4 hb4_3;omega
         exact _D (u:=3) (K3:=1) (K4:=2) (K5:=0) (LX:=8) (KB:=6) (KC:=8)
           hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - hb32_41;omega))
           (by simp;clear * - hb32_41;omega) (by simp;clear * - hb4_2;omega) (by simp)
           (by clear * - h22;omega) (by clear * - hc2_ge6;omega) (by clear * - hp8;omega) (by clear * - h22;omega) (by clear * - hc2_ge6;omega)
           (fun X hlo hhi => _ay (Or.inr ⟨by clear * - h22;omega,le_rfl,by decide⟩) hlo (by clear * - hhi;omega))
           (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
             have ⟨hB1,hB2⟩:=hB_e eb heb
             have hB1' : 3 * b.card≤ eb+3 * b.count 2+11:=by clear * - hB1 hb3_4 hb4_3;omega
             have hB2' : 6≤ eb:=by clear * - hB2 hb32_41 hb4_2;omega
             have hEb:=hEb_le eb heb
             ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 h22;omega,
              fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 h22;omega⟩)
           (fun _ ec lC kC _ hec _ hlC hkC hle =>
             have hC1:=hC_e2 ec hec;have hEc:=hEc_le_s' ec hec
             by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6;omega)
       · have hb2_ge3 : 3≤ b.count 2:=by clear * - hb2_ge2 h22;omega
         by_cases hb4 : b.count 2=4
         · exact _D (u:=3) (K3:=1) (K4:=1) (K5:=0) (LX:=8) (KB:=9) (KC:=8)
             hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - hb32_41;omega))
             (by simp;clear * - hb32_41;omega) (by simp;clear * - hb32_41;omega) (by simp)
             (by clear * - hb4;omega) (by clear * - hc2_ge6;omega) (by clear * - hp8;omega) (by clear * - hb4;omega) (by clear * - hc2_ge6;omega)
             (fun X hlo hhi => _ay (Or.inl ⟨hb2_ge3,le_rfl,le_rfl⟩) hlo (by clear * - hhi;omega))
             (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
               have ⟨hB1,hB2⟩:=hB_e eb heb
               have hB1' : 3 * b.card≤ eb+3 * b.count 2+11:=by clear * - hB1 hb3_4 hb4_3;omega
               have hB2' : 4≤ eb:=by clear * - hB2 hb32_41;omega
               have hEb:=hEb_le eb heb
               ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb4;omega,
                fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb4;omega⟩)
             (fun _ ec lC kC _ hec _ hlC hkC hle =>
               have hC1:=hC_e2 ec hec;have hEc:=hEc_le_s' ec hec
               by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6;omega)
         · have hb3 : b.count 2=3:=by clear * - hb2_ge3 hb2_4 hb4;omega
           exact _D (u:=3) (K3:=1) (K4:=1) (K5:=0) (LX:=8) (KB:=5) (KC:=8)
             hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - hb32_41;omega))
             (by simp;clear * - hb32_41;omega) (by simp;clear * - hb32_41;omega) (by simp)
             (by clear * - hb3;omega) (by clear * - hc2_ge6;omega) (by clear * - hp8;omega) (by clear * - hb3;omega) (by clear * - hc2_ge6;omega)
             (fun X hlo hhi => _ay (Or.inl ⟨hb2_ge3,le_rfl,le_rfl⟩) hlo (by clear * - hhi;omega))
             (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
               have ⟨hB1,hB2⟩:=hB_e eb heb
               have hB1' : 3 * b.card≤ eb+3 * b.count 2+11:=by clear * - hB1 hb3_4 hb4_3;omega
               have hB2' : 4≤ eb:=by clear * - hB2 hb32_41;omega
               have hEb:=hEb_le eb heb
               ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb3;omega,
                fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb3;omega⟩)
             (fun _ ec lC kC _ hec _ hlC hkC hle =>
               have hC1:=hC_e2 ec hec;have hEc:=hEc_le_s' ec hec
               by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6;omega)
     · by_cases hb3_1 : b.count 3≤ 1
       ·
         have hb2_eq4 : b.count 2=4:=by
           clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb2_4 hb3_1 hb4_3;omega
         have hb3_eq1 : b.count 3=1:=by
           clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb2_eq4 hb3_1 hb4_3;omega
         have hb4_ge2 : 2≤ b.count 4:=by
           clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb2_eq4 hb3_eq1 hb4_3;omega
         have hb5_2 : 2≤ b.count 5:=by
           clear * - hc5_ge hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb2_eq4 hb3_eq1 hb4_3;omega
         have hc2_ge8 : 8≤ c.count 2:=by
           clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge1 hb2_eq4 hb3_eq1 hb4_3;omega
         exact _D (u:=3) (K3:=0) (K4:=2) (K5:=2) (LX:=12) (KB:=10) (KC:=8)
           hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - hb3_eq1;omega))
           (by simp;clear * - hb3_eq1;omega) (by simp;exact hb4_ge2) (by simp;exact hb5_2)
           (by clear * - hb2_eq4;omega) (by clear * - hc2_ge8;omega) (by clear * - hp8;omega) (by clear * - hb2_eq4;omega) (by clear * - hc2_ge8;omega)
           (fun X hlo hhi => _bC (by clear * - hb2_eq4;omega) hlo (by clear * - hhi;omega))
           (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
             have ⟨hB1,hB2⟩:=hB_e eb heb
             have hB1' : 3 * b.card≤ eb+3 * b.count 2+5:=by clear * - hB1 hb3_1 hb4_3;omega
             have hB2' : 4≤ eb:=by clear * - hB2 hb4_ge2;omega
             have hEb:=hEb_le eb heb
             ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb2_eq4;omega,
              fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_eq4;omega⟩)
           (fun _ ec lC kC _ hec _ hlC hkC hle =>
             have hC1:=hC_e2 ec hec;have hEc:=hEc_le_s' ec hec
             by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge8;omega)
       ·
         have hb3_ge2 : 2≤ b.count 3:=by clear * - hb3_1;omega
         have hb4_0 : b.count 4=0:=by clear * - hb32_41 hb3_1;omega
         have hb2_ge3 : 3≤ b.count 2:=by
           clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb3_4 hb4_0;omega
         by_cases hb3_eq4 : b.count 3=4
         · by_cases hb5_1 : 1≤ b.count 5
           · exact _D (u:=3) (K3:=3) (K4:=0) (K5:=1) (LX:=12) (KB:=8) (KC:=8)
               hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - hb3_eq4;omega))
               (by simp;clear * - hb3_eq4;omega) (by simp) (by simp;clear * - hb5_1;omega)
               (by clear * - hb2_ge3;omega) (by clear * - hc2_ge6;omega) (by clear * - hp8;omega) (by clear * - hb2_ge3;omega) (by clear * - hc2_ge6;omega)
               (fun X hlo hhi => _bi (Or.inl ⟨hb2_ge3,rfl,rfl⟩) hlo (by clear * - hhi;omega))
               (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
                 have ⟨hB1,hB2⟩:=hB_e eb heb
                 have hB1' : 3 * b.card≤ eb+3 * b.count 2+8:=by clear * - hB1 hb3_eq4 hb4_0;omega
                 have hB2' : 4≤ eb:=by clear * - hB2 hb3_eq4;omega
                 have hEb:=hEb_le eb heb
                 ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb2_ge3 hb2_4;omega,
                  fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_ge3 hb2_4;omega⟩)
               (fun _ ec lC kC _ hec _ hlC hkC hle =>
                 have hC1:=hC_e2 ec hec;have hEc:=hEc_le_s' ec hec
                 by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6;omega)
           · have hb2_eq4 : b.count 2=4:=by
               clear * - hc5_ge hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb2_4 hb3_eq4 hb4_0 hb5_1;omega

             rcases _aE hc2 hcgcd with ⟨vl,hvlo,hvl3,hvl_c,_⟩;let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2;let resB:=3::ₘ(Multiset.replicate 3 3+Multiset.replicate 0 4+Multiset.replicate 0 5)
             have hres : resB≤ b_n2:=_b1 (by decide) (count_pos.mp (by omega)) (by simp;omega) (by simp) (by simp)
             let b_left:=b_n2 - resB;let c_left:=c_n2.erase vl;have hbl_eq : b_left+resB=b_n2:=tsub_add_cancel_of_le hres
             have hcl_eq : vl::ₘc_left=c_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hvl_c,by omega⟩)
             have hbn_c : b_n2.card+b.count 2=b.card:=by
               have:=congrArg Multiset.card hsp_b;simp only [card_add,card_replicate] at this;exact this
             have hbn_s : b_n2.sum+2 * b.count 2=d:=by
               have:=congrArg Multiset.sum hsp_b;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
             have hcn_c : c_n2.card+c.count 2=c.card:=by
               have:=congrArg Multiset.card hsp_c;simp only [card_add,card_replicate] at this;exact this
             have hcn_s : c_n2.sum+2 * c.count 2=d:=by
               have:=congrArg Multiset.sum hsp_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
             have hbl_c : b_left.card+4=b_n2.card:=by
               have:=congrArg Multiset.card hbl_eq;have hr : resB.card=4:=by decide
               simp only [card_add,hr] at this;exact this
             have hbl_s : b_left.sum+12=b_n2.sum:=by
               have:=congrArg Multiset.sum hbl_eq;have hr : resB.sum=12:=by decide
               simp only [sum_add,hr] at this;exact this
             have hcl_c : c_left.card+1=c_n2.card:=by
               have:=congrArg Multiset.card hcl_eq;simp only [card_cons] at this;omega
             have hcl_s : c_left.sum+vl=c_n2.sum:=by
               have:=congrArg Multiset.sum hcl_eq;simp only [sum_cons] at this;omega
             have hbl_ge6 : ∀ x ∈ b_left,6≤ x:=fun x hx => by
               have hxn2:=mem_of_le (sub_le_self _ _) hx;rcases Multiset.mem_filter.mp hxn2 with ⟨hxb,hne2⟩;have h2:=hb2 x hxb
               have hne3 : x≠ 3:=fun h3 => by
                 subst h3;have hc3:=congrArg (Multiset.count 3) hbl_eq
                 have hr3 : resB.count 3=4:=by decide
                 have hn3 : b_n2.count 3=4:=by dsimp only [b_n2];rw [count_filter_of_pos (by decide)];exact hb3_eq4
                 have hpos : 1≤ b_left.count 3:=count_pos.mpr hx;simp only [count_add,hr3,hn3] at hc3;omega
               have hne4 : x≠ 4:=fun h4 => by have:=count_pos.mpr (h4 ▸ hxb);omega
               have hne5 : x≠ 5:=fun h5 => by have:=count_pos.mpr (h5 ▸ hxb);omega
               omega
             have hcl_ge3 : ∀ y ∈ c_left,3≤ y:=fun y hy => by
               rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
             have h2cl : 2 * c_left.card≤ c_left.sum:=_a (fun y hy => by have:=hcl_ge3 y hy;omega)
             let bd:=b_left.filter (fun x => ¬ x+2≤ (4 * b.count 2+5 * 3+6 * 0+7 * 0 - 12) - 12+1);let bk:=b_left.filter (fun x => x+2≤ (4 * b.count 2+5 * 3+6 * 0+7 * 0 - 12) - 12+1);have hbd_sp : bk+bd=b_left:=filter_add_not _ b_left;have hbd_c:=congrArg Multiset.card hbd_sp;simp only [card_add] at hbd_c;have hbd_s:=congrArg Multiset.sum hbd_sp;simp only [sum_add] at hbd_s;have h6bk : 6 * bk.card≤ bk.sum:=_a (fun x hx => hbl_ge6 x (Multiset.mem_filter.mp hx).1)
             have h7bd : 7 * bd.card≤ bd.sum:=_a (fun x hx => by
               have:=(Multiset.mem_filter.mp hx).2;clear * - this hb2_eq4;omega)
             have huniq : s=9∧b.card=11∧b_left.card=3∧b_left.sum≤ 19 ∧
                 d - 2 * c.card≤ 2∧18≤ c.card∧c.card≤ 19∧16≤ c.count 2:=by
               have h6bl : 6 * b_left.card≤ b_left.sum:=_a hbl_ge6
               have hC_ec : c.card≤ c.count 2+(d - 2 * c.card):=by clear * - hc_dec h2c_le;omega
               clear_value b_left resB b_n2
               clear * - h6bl hbl_c hbl_s hbn_c hbn_s hC_ec h2b_le h2c_le hEc_pos hd hcard hB_lo hBC hs9 hb2_eq4;omega
             have ⟨hKC',hCd_le,hCkeep,_,_⟩:=_aW hcl_ge3 (M:=(4 * c.count 2 - 4 - (3+2 * 0+3 * 0)) - 3) (K:=10) (by clear * - huniq;omega)
             have hcd_le_s : (c_left.filter (fun y => ¬ y+2≤ (4 * c.count 2 - 4 - (3+2 * 0+3 * 0)) - 3)).sum≤ c_left.sum :=
               _S (filter_le _ _)
             exact _aT (K3:=3) (K4:=0) (K5:=0) (LX:=12) (by clear * - hp8;omega) (by clear * - hp8 hpq;omega) hd hcard hbsum hcsum hb2 hc2
               (by decide) (by decide) hvlo hvl3 hres hvl_c (by clear * - hb2_eq4;omega) (by clear * - huniq;omega) (by clear * - hp8;omega)
               (fun X hlo hhi => _aL (by clear * - hb2_eq4;omega) (by decide) hlo (by clear * - hhi;omega))
               (by dsimp only
                   rw [show b.filter (· ≠ 2) - resB=b_left from rfl,show (c.filter (· ≠ 2)).erase vl=c_left from rfl,
                     show b_left.filter (fun x => ¬ x+2≤ (4 * b.count 2+5 * 3+6 * 0+7 * 0 - 12) - 12+1)=bd from rfl]
                   conv_rhs => rw [Nat.add_sub_assoc (by clear * - hbd_c hbd_s;omega)]
                   clear_value bk bd b_left c_left resB b_n2 c_n2
                   clear * - huniq hbd_c hbd_s h6bk h7bd hcl_c hcl_s hcn_c hcn_s h2c_le h2cl hcard hp8 hpq hb2_eq4 hvl3;omega)
               (by dsimp only;rw [show b.filter (· ≠ 2) - resB=b_left from rfl,show (c.filter (· ≠ 2)).erase vl=c_left from rfl]
                   conv_rhs => rw [Nat.add_sub_assoc (by clear * - hcd_le_s hCd_le;omega)]
                   clear_value bk bd b_left c_left resB b_n2 c_n2
                   clear * - huniq hKC' hCd_le hCkeep hcl_c hcl_s hcn_c hcn_s h2c_le h2cl hcard hp8 hpq hvl3;omega)
         ·
           have hb3_3 : b.count 3≤ 3:=by clear * - hb3_4 hb3_eq4;omega
           have hb2_eq4 : b.count 2=4:=by
             clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb2_4 hb3_3 hb4_0;omega
           have hb5_2 : 2≤ b.count 5:=by
             clear * - hc5_ge hB_c hEb5_budget hB_lo hs9 hEc_ge1 hb2_eq4 hb3_3 hb4_0;omega
           exact _D (u:=3) (K3:=1) (K4:=0) (K5:=2) (LX:=12) (KB:=8) (KC:=7)
             hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - hb3_1;omega))
             (by simp;clear * - hb3_1;omega) (by simp) (by simp;clear * - hb5_2;omega)
             (by clear * - hb2_eq4;omega) (by clear * - hc2_ge6;omega) (by clear * - hp8;omega) (by clear * - hb2_eq4;omega) (by clear * - hc2_ge6;omega)
             (fun X hlo hhi => _bi (Or.inr ⟨by clear * - hb2_eq4;omega,rfl,rfl⟩) hlo (by clear * - hhi;omega))
             (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
               have ⟨hB1,hB2⟩:=hB_e eb heb
               have hB1' : 3 * b.card≤ eb+3 * b.count 2+6:=by clear * - hB1 hb3_3 hb4_0;omega
               have hB2' : 2≤ eb:=by clear * - hB2 hb3_ge2;omega
               have hEb:=hEb_le eb heb
               ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb2_eq4;omega,
                fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_eq4;omega⟩)
             (fun _ ec lC kC _ hec _ hlC hkC hle =>
               have hC1:=hC_e2 ec hec;have hEc:=hEc_le_s' ec hec
               by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6;omega)

private lemma _bA {d p q s v₁ : ℕ} {b c : Multiset ℕ}
   (hs9 : 9≤ s) (hs29 : s≤ 29) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hC_lo : s+2≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_1t : p < q→ ¬ ((p - 1≤ b.count 2∧p≤ c.count 2)∨(p - 1≤ c.count 2∧p≤ b.count 2)))
   (hb3_4 : b.count 3≤ 4) (hb2_5 : 5≤ b.count 2) (hc2_6 : 6≤ c.count 2)
   (hob3 : 3≤ (b.filter (fun n => n % 2=1)).card)
   (hoc1 : (c.filter (fun n => n % 2=1)).card=1)
   (hv1o : ¬ 2 ∣ v₁) (hv13 : 3≤ v₁) (hv1_c : v₁ ∈ c) (hv1_big : 2 * p - 7≤ v₁) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2
 have heb_ec : (d - 2 * b.card)+(d - 2 * c.card)=2 * s:=by clear * - hd hcard h2b_le h2c_le;omega
 have h2p_ub : 2 * p≤ b.card+c.card:=by clear * - hcard hpq;omega
 have hBC_e : 2 * b.card+(d - 2 * b.card)=2 * c.card+(d - 2 * c.card):=by clear * - h2b_le h2c_le;omega
 have h2pec : 2 * p+(d - 2 * c.card)≤ 2 * b.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 have h2peb : 2 * p+(d - 2 * b.card)≤ 2 * c.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2;let c_rem:=c_n2.erase v₁
 have hcr_eq : v₁ ::ₘ c_rem=c_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hv1_c,by omega⟩)
 have hcn_c : c_rem.card+1+c.count 2=c.card:=by
   have hA:=congrArg Multiset.card hcr_eq;have hB:=congrArg Multiset.card hsp_c;simp only [card_cons,card_add,card_replicate] at hA hB;omega
 have hcn_s : c_rem.sum+v₁ + 2 * c.count 2=d:=by
   have hA:=congrArg Multiset.sum hcr_eq;have hB:=congrArg Multiset.sum hsp_c;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,hcsum] at hA hB;omega
 have hcr_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 rcases _aa hb2 hob3 with ⟨w₁,w₂,w₃,hw1o,hw13,hw2o,hw23,hw3o,hw33,hw12,hw23_le,hw_sub,_,_⟩
 have hw_bn2 : w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0≤ b_n2:=by
   have h0:=filter_le_filter (· ≠ 2) hw_sub
   rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),
     filter_cons_of_pos _ (by omega),filter_zero] at h0
   exact h0
 let b_rem3:=b_n2 - (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0);have hbr3_eq : b_rem3+(w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hw_bn2
 have hbn3_c : b_rem3.card+3+b.count 2=b.card:=by
   have hA:=congrArg Multiset.card hbr3_eq;have hB:=congrArg Multiset.card hsp_b;simp only [card_add,card_cons,card_zero,card_replicate] at hA hB;omega
 have hbn3_s : b_rem3.sum+w₁ + w₂ + w₃ + 2 * b.count 2=d:=by
   have hA:=congrArg Multiset.sum hbr3_eq;have hB:=congrArg Multiset.sum hsp_b;simp only [sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,hbsum] at hA hB;omega
 have hbr3_ge3 : ∀ x ∈ b_rem3,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have h3br3 : 3 * b_rem3.card≤ b_rem3.sum:=_a hbr3_ge3
 have hcr_no_odd : (c_rem.filter (fun y => y % 2=1)).card=0:=by
   have h1:=congrArg (fun m => (m.filter (fun y => y % 2=1)).card) hcr_eq
   rw [filter_cons_of_pos (p:=fun y => y % 2=1) c_rem (by omega),card_cons] at h1
   have h2 : (c_n2.filter (fun y => y % 2=1)).card=(c.filter (fun y => y % 2=1)).card:=by
     conv_rhs => rw [← hsp_c]
     rw [filter_add,card_add]
     have hf2 : (Multiset.replicate (c.count 2) 2).filter (fun y => y % 2=1)=0 :=
       filter_eq_nil.mpr (fun y hy => by rw [(mem_replicate.mp hy).2];decide)
     rw [hf2];simp
   omega
 have h4cr : 4 * c_rem.card≤ c_rem.sum:=_a (fun y hy => by
   have hy3:=hcr_ge3 y hy
   by_contra hlt
   have hy3e : y=3:=by omega
   have hmem : y ∈ c_rem.filter (fun z => z % 2=1):=Multiset.mem_filter.mpr ⟨hy,by omega⟩
   have hpos : 1≤ (c_rem.filter (fun z => z % 2=1)).card:=Multiset.card_pos.mpr (_d hmem)
   omega)
 have hX0_wb : w₁ + w₂ ≤ 2 * p - 4:=by
   by_contra hlt
   have hw12_big : 2 * p - 2≤ w₁ + w₂ := by clear * - hlt hw1o hw2o hp8;omega
   have hpltq : p < q:=by
     clear_value b_rem3 c_rem b_n2 c_n2
     clear * - hw12_big hw12 hw23_le hv1_big hbn3_c hbn3_s h3br3 hcn_c hcn_s h4cr h2b_le h2c_le hd hcard hB_lo hC_lo hp8 hpq hs9;omega
   have h1t:=hnot_1t hpltq
   have h4br3_alt : 4 * b_rem3.card≤ b_rem3.sum+4:=by
     have hsp3 : b_rem3.filter (· ≠ 3)+Multiset.replicate (b_rem3.count 3) 3=b_rem3:=_b 3;have hc3:=congrArg Multiset.card hsp3;simp only [card_add,card_replicate] at hc3;have hs3:=congrArg Multiset.sum hsp3;simp only [sum_add,sum_replicate,smul_eq_mul] at hs3
     have h4f : 4 * (b_rem3.filter (· ≠ 3)).card≤ (b_rem3.filter (· ≠ 3)).sum :=
       _a (fun x hx => by
         rcases Multiset.mem_filter.mp hx with ⟨hx',hne3⟩;have:=hbr3_ge3 x hx';omega)
     have hc3_le : b_rem3.count 3≤ b.count 3 :=
       le_iff_count.mp (le_trans (sub_le_self _ _) (filter_le _ _)) 3
     clear * - hc3 hs3 h4f hc3_le hb3_4;omega
   clear_value b_rem3 c_rem b_n2 c_n2
   clear * - h1t hw12_big hw12 hw23_le hv1_big hbn3_c hbn3_s h4br3_alt hcn_c hcn_s h4cr h2b_le h2c_le hd hcard hB_lo hC_lo hp8 hpq hs9 hs29;omega
 have hEbr3_le : (b_rem3.sum - 2 * b_rem3.card)+3≤ d - 2 * b.card:=by
   clear_value b_rem3 c_rem b_n2 c_n2;clear * - hbn3_c hbn3_s h3br3 h2b_le hw13 hw23 hw33;omega
 have hEcr_le7 : (c_rem.sum - 2 * c_rem.card)+7≤ d - 2 * c.card:=by
   clear_value b_rem3 c_rem b_n2 c_n2;clear * - hcn_c hcn_s h4cr h2c_le hv1_big hp8;omega
 have heb_ub7 : d - 2 * b.card+7≤ 2 * s:=by clear * - hEcr_le7 heb_ec;omega
 have hec_ub3 : d - 2 * c.card+3≤ 2 * s:=by clear * - hEbr3_le heb_ec;omega
 have hLHS_B3 : (2 * p - 4 - w₁ - w₂)+(c_rem.sum - 2 * c_rem.card)+17≤ 2 * b.card+s:=by
   clear_value b_rem3 c_rem b_n2 c_n2;clear * - h2pec hX0_wb hcn_c hcn_s h4cr h2c_le hv1_big hp8 hw13 hw23;omega
 have hLHS_C3 : (2 * p - 8+w₁ + w₂)+(b_rem3.sum - 2 * b_rem3.card)+5≤ 2 * c.card+s:=by
   clear_value b_rem3 c_rem b_n2 c_n2;clear * - h2peb hbn3_c hbn3_s h3br3 h2b_le hp8 hw13 hw23 hw33;omega
 rcases _i hbr3_ge3 (M:=4 * b.count 2+1) (K:=7) (by decide) (by clear * - hb2_5;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
 have hsupC_wb : (2 * p - 8+w₁ + w₂)+(b_rem3.sum - 2 * b_rem3.card) ≤
     (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 17):=by
   by_cases hc8 : 8≤ c.count 2
   · rcases _X hcr_ge3 hcr_no_odd (M:=4 * c.count 2 - 17) (K:=12) (by clear * - hc8;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
     clear_value b_rem3 c_rem b_n2 c_n2
     by_cases hk0 : kC=0
     · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C3 hcn_c hEcr_le7 h4cr hec_ub3 hC_lo hs9 hs29 hc8;omega
     · clear * - hKC hCle hClb1 hk0 hLHS_C3 hcn_c hEcr_le7 h4cr hec_ub3 hC_lo hs9 hs29 hc8;omega
   · by_cases hc7 : c.count 2=7
     · rcases _X hcr_ge3 hcr_no_odd (M:=4 * c.count 2 - 17) (K:=8) (by clear * - hc7;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
       clear_value b_rem3 c_rem b_n2 c_n2
       by_cases hk0 : kC=0
       · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C3 hcn_c hEcr_le7 h4cr hec_ub3 hC_lo hs9 hs29 hc7;omega
       · clear * - hKC hCle hClb1 hk0 hLHS_C3 hcn_c hEcr_le7 h4cr hec_ub3 hC_lo hs9 hs29 hc7;omega
     · have hc6 : c.count 2=6:=by clear * - hc2_6 hc8 hc7;omega
       rcases _X hcr_ge3 hcr_no_odd (M:=4 * c.count 2 - 17) (K:=4) (by clear * - hc6;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
       clear_value b_rem3 c_rem b_n2 c_n2
       by_cases hk0 : kC=0
       · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C3 hcn_c hEcr_le7 h4cr hec_ub3 hC_lo hs9 hs29 hc6;omega
       · clear * - hKC hCle hClb1 hk0 hLHS_C3 hcn_c hEcr_le7 h4cr hec_ub3 hC_lo hs9 hs29 hc6;omega
 exact _aQ (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
   hw1o hw13 hw2o hw23 hw3o hw33 hv1o hv13 hw_sub hv1_c (by omega) (by omega) hX0_wb
   (by dsimp only
       rw [show b.filter (· ≠ 2) - (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0)=b_rem3 from rfl,show (c.filter (· ≠ 2)).erase v₁ = c_rem from rfl]
       clear_value b_rem3 c_rem b_n2 c_n2
       by_cases hk0 : kB=0
       · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS_B3 hbn3_c hEbr3_le h3br3 heb_ub7 hB_lo hs9 hs29 hb2_5;omega
       · clear * - hKB hBle hBlb1 hk0 hLHS_B3 hbn3_c hEbr3_le h3br3 heb_ub7 hB_lo hs9 hs29 hb2_5;omega)
   (by dsimp only
       rw [show b.filter (· ≠ 2) - (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0)=b_rem3 from rfl,show (c.filter (· ≠ 2)).erase v₁ = c_rem from rfl]
       exact hsupC_wb)

private lemma _av {d p q s : ℕ} {b c : Multiset ℕ}
   (hs9 : 9≤ s) (hs29 : s≤ 29) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hC_lo : s+2≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (_hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_1t : p < q→ ¬ ((p - 1≤ b.count 2∧p≤ c.count 2)∨(p - 1≤ c.count 2∧p≤ b.count 2)))
   (hb3_4 : b.count 3≤ 4) (_hc3_4 : c.count 3≤ 4)
   (hb2_5 : 5≤ b.count 2) (_hc2_5 : 5≤ c.count 2)
   (hob2 : 2≤ (b.filter (fun n => n % 2=1)).card)
   (hside : (9≤ c.count 2∧(b.card≤ c.card∨(s≤ 16∧b.count 2≤ 8))) ∨
            ((c.filter (fun n => n % 2=1)).card=1∧6≤ c.count 2)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2
 have hpar : (b.filter (fun n => n % 2=1)).card % 2=(c.filter (fun n => n % 2=1)).card % 2:=by
   rw [_Y,_Y,hbsum,hcsum]
 rcases _ai hb2 hob2 with ⟨u₁,u₂,hu1o,hu13,hu2o,hu23,hu12_le,hu12_sub,hu1_min,_⟩;rcases _a7 hc2 hcgcd with ⟨v₁,hv1o,hv13,hv1_c,hv1_min⟩;let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
 have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0≤ b_n2:=by
   have h0:=filter_le_filter (· ≠ 2) hu12_sub
   rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h0
   exact h0
 let b_rem:=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=c_n2.erase v₁;have hbr_eq : b_rem+(u₁ ::ₘ u₂ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu12_bn2
 have hcr_eq : v₁ ::ₘ c_rem=c_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hv1_c,by omega⟩)
 have hbn_c : b_rem.card+2+b.count 2=b.card:=by
   have hA:=congrArg Multiset.card hbr_eq;have hB:=congrArg Multiset.card hsp_b;simp only [card_add,card_cons,card_zero,card_replicate] at hA hB;omega
 have hbn_s : b_rem.sum+u₁ + u₂ + 2 * b.count 2=d:=by
   have hA:=congrArg Multiset.sum hbr_eq;have hB:=congrArg Multiset.sum hsp_b;simp only [sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,hbsum] at hA hB;omega
 have hcn_c : c_rem.card+1+c.count 2=c.card:=by
   have hA:=congrArg Multiset.card hcr_eq;have hB:=congrArg Multiset.card hsp_c;simp only [card_cons,card_add,card_replicate] at hA hB;omega
 have hcn_s : c_rem.sum+v₁ + 2 * c.count 2=d:=by
   have hA:=congrArg Multiset.sum hcr_eq;have hB:=congrArg Multiset.sum hsp_c;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,hcsum] at hA hB;omega
 have hbr_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;omega
 have hcr_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;omega
 have h3br : 3 * b_rem.card≤ b_rem.sum:=_a hbr_ge3;have h3cr : 3 * c_rem.card≤ c_rem.sum:=_a hcr_ge3;have hEc_pos : 2 * c.card+1≤ d:=hcsum ▸ _w hc2 hcgcd
 have heb_ec : (d - 2 * b.card)+(d - 2 * c.card)=2 * s:=by clear * - hd hcard h2b_le h2c_le;omega
 have h2p_ub : 2 * p≤ b.card+c.card:=by clear * - hcard hpq;omega
 have hBC_e : 2 * b.card+(d - 2 * b.card)=2 * c.card+(d - 2 * c.card):=by clear * - h2b_le h2c_le;omega
 have h2pec : 2 * p+(d - 2 * c.card)≤ 2 * b.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 have h2peb : 2 * p+(d - 2 * b.card)≤ 2 * c.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 have hX_ok : u₁ ≤ 2 * p - 4+v₁ := by
   by_contra hlt
   have hu1_big : 2 * p+1≤ u₁ := by clear * - hlt hv13 hu1o;omega
   have hbr_ge4 : ∀ x ∈ b_rem,4≤ x:=fun x hx => by
     have hx3:=hbr_ge3 x hx
     by_contra h3lt
     have hx3e : x=3:=by clear * - hx3 h3lt;omega
     have hxb : x ∈ b:=(Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx)).1
     have:=hu1_min x hxb (by clear * - hx3e;omega)
     clear * - this hu1_big hp8 hx3e;omega
   have h4br : 4 * b_rem.card≤ b_rem.sum:=_a hbr_ge4
   have hpltq : p < q:=by clear * - hlt hu1_big hu12_le h4br hbn_c hbn_s h2b_le h2c_le hd hcard hB_lo hC_lo hp8 hpq hs9;omega
   have h1t:=hnot_1t hpltq
   have hC_ec : c.card≤ c.count 2+(d - 2 * c.card):=by clear * - hc_dec h2c_le;omega
   rcases hside with ⟨hc2_9,hBC | ⟨hs16,_⟩⟩ | ⟨hoc1,hc2_6⟩
   · clear * - h1t hlt hu1_big hu12_le h4br hbn_c hbn_s hC_ec h2b_le h2c_le hEc_pos hd hcard hB_lo hC_lo hBC hp8 hpq hs9 hs29 hc2_9;omega
   · clear * - h1t hlt hu1_big hu12_le h4br hbn_c hbn_s hC_ec h2b_le h2c_le hEc_pos hd hcard hB_lo hC_lo hp8 hpq hs9 hs16 hc2_9;omega
   · have hob3 : 3≤ (b.filter (fun n => n % 2=1)).card:=by clear * - hob2 hpar hoc1;omega
     rcases _aa hb2 hob3 with ⟨w₁,w₂,w₃,hw1o,hw13,_,hw23,_,hw33,hw12,hw23_le,hw_sub,_,_⟩
     have hw1_ge : u₁ ≤ w₁ := hu1_min w₁ (mem_of_le hw_sub (by simp)) (by clear * - hw1o;omega)
     have hw_bn2 : w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0≤ b_n2:=by
       have h0:=filter_le_filter (· ≠ 2) hw_sub
       rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),
         filter_cons_of_pos _ (by omega),filter_zero] at h0
       exact h0
     have hwb_eq : (b_n2 - (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0))+(w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hw_bn2;have hwc:=congrArg Multiset.card hwb_eq;simp only [card_add,card_cons,card_zero] at hwc;have hws:=congrArg Multiset.sum hwb_eq;simp only [sum_add,sum_cons,sum_zero] at hws
     have h4w : 4 * (b_n2 - (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0)).card≤ (b_n2 - (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0)).sum :=
       _a (fun x hx => by
         rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx) with ⟨hxb,hne2⟩;have hx2:=hb2 x hxb
         by_contra h3lt;have hx3e : x=3:=by clear * - hx2 hne2 h3lt;omega
         have:=hu1_min x hxb (by clear * - hx3e;omega)
         clear * - this hu1_big hp8 hx3e;omega)
     have hbn_c0 : b_n2.card+b.count 2=b.card:=by
       have:=congrArg Multiset.card hsp_b;simp only [card_add,card_replicate] at this;exact this
     have hbn_s0 : b_n2.sum+2 * b.count 2=d:=by
       have:=congrArg Multiset.sum hsp_b;simp only [sum_add,sum_replicate,smul_eq_mul,hbsum] at this;omega
     clear * - h1t hu1_big hw1_ge hw12 hw23_le hwc hws h4w hbn_c0 hbn_s0 hC_ec h2b_le h2c_le hEc_pos hd hcard hB_lo hC_lo hp8 hpq hs9 hs29 hc2_6;omega
 by_cases hY_ok : 4+v₁ ≤ 2 * p - 8+u₁
 · have hEbr_le : (b_rem.sum - 2 * b_rem.card)+2≤ d - 2 * b.card:=by
     clear_value b_rem c_rem b_n2 c_n2;clear * - hbn_c hbn_s h3br h2b_le hu13 hu23;omega
   have hEcr_le : (c_rem.sum - 2 * c_rem.card)+1≤ d - 2 * c.card:=by
     clear_value b_rem c_rem b_n2 c_n2;clear * - hcn_c hcn_s h3cr h2c_le hv13;omega
   have heb_ub : d - 2 * b.card+1≤ 2 * s:=by clear * - hEc_pos h2c_le heb_ec;omega
   have hec_ub : d - 2 * c.card+2≤ 2 * s:=by clear * - hEbr_le heb_ec;omega
   have hLHS_B : (2 * p - 4+v₁ - u₁)+(c_rem.sum - 2 * c_rem.card)+5≤ 2 * b.card+s:=by
     clear_value b_rem c_rem b_n2 c_n2;clear * - h2pec hX_ok hcn_c hcn_s h3cr h2c_le hp8 hu13 hv13;omega
   have hLHS_C : (2 * p - 8+u₁ - v₁)+(b_rem.sum - 2 * b_rem.card)+10≤ 2 * c.card+s:=by
     clear_value b_rem c_rem b_n2 c_n2;clear * - h2peb hY_ok hbn_c hbn_s h3br h2b_le hp8 hu13 hu23 hv13;omega
   have hsupB : (2 * p - 4+v₁ - u₁)+(c_rem.sum - 2 * c_rem.card)≤ 4 * b.count 2+_h b_rem (4 * b.count 2+1):=by
     by_cases hb7 : 7≤ b.count 2
     · rcases _i hbr_ge3 (M:=4 * b.count 2+1) (K:=11) (by decide) (by clear * - hb7;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
       clear_value b_rem c_rem b_n2 c_n2
       by_cases hk0 : kB=0
       · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS_B hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs29 hb7;omega
       · clear * - hKB hBle hBlb1 hk0 hLHS_B hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs29 hb7;omega
     · by_cases hb6 : b.count 2=6
       · rcases _i hbr_ge3 (M:=4 * b.count 2+1) (K:=9) (by decide) (by clear * - hb6;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kB=0
         · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS_B hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs29 hb6;omega
         · clear * - hKB hBle hBlb1 hk0 hLHS_B hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs29 hb6;omega
       · have hb5 : b.count 2=5:=by clear * - hb2_5 hb7 hb6;omega
         rcases _i hbr_ge3 (M:=4 * b.count 2+1) (K:=7) (by decide) (by clear * - hb5;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kB=0
         · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS_B hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs29 hb5;omega
         · clear * - hKB hBle hBlb1 hk0 hLHS_B hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs29 hb5;omega
   have hsupC : (2 * p - 8+u₁ - v₁)+(b_rem.sum - 2 * b_rem.card)≤ (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 15):=by
     rcases hside with ⟨hc2_9,hBC | ⟨hs16,hb2_8⟩⟩ | ⟨hoc1,hc2_6⟩
     · have hec_s : d - 2 * c.card≤ s:=by clear * - hBC hBC_e heb_ec;omega
       by_cases hc10 : 10≤ c.count 2
       · rcases _i hcr_ge3 (M:=4 * c.count 2 - 15) (K:=9) (by decide) (by clear * - hc10;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kC=0
         · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hec_s hC_lo hs9 hs29 hc10;omega
         · clear * - hKC hCle hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hec_s hC_lo hs9 hs29 hc10;omega
       · have hc9 : c.count 2=9:=by clear * - hc2_9 hc10;omega
         rcases _i hcr_ge3 (M:=4 * c.count 2 - 15) (K:=7) (by decide) (by clear * - hc9;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kC=0
         · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hec_s hC_lo hs9 hs29 hc9;omega
         · clear * - hKC hCle hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hec_s hC_lo hs9 hs29 hc9;omega
     · have hC3ec : 2 * c.card+3 * (d - 2 * c.card)≤ 4 * s+20:=by
         have hB20 : 2 * b.card≤ (d - 2 * b.card)+20:=by clear * - hb_dec hb2_8 hb3_4 h2b_le;omega
         clear * - hB20 hBC_e heb_ec;omega
       by_cases hc10 : 10≤ c.count 2
       · rcases _i hcr_ge3 (M:=4 * c.count 2 - 15) (K:=9) (by decide) (by clear * - hc10;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kC=0
         · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hec_ub hC3ec hC_lo hs9 hs16 hc10;omega
         · clear * - hKC hCle hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hec_ub hC3ec hC_lo hs9 hs16 hc10;omega
       · have hc9 : c.count 2=9:=by clear * - hc2_9 hc10;omega
         rcases _i hcr_ge3 (M:=4 * c.count 2 - 15) (K:=7) (by decide) (by clear * - hc9;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kC=0
         · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hec_ub hC3ec hC_lo hs9 hs16 hc9;omega
         · clear * - hKC hCle hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hec_ub hC3ec hC_lo hs9 hs16 hc9;omega
     · have hcr_no_odd : (c_rem.filter (fun y => y % 2=1)).card=0:=by
         have h1:=congrArg (fun m => (m.filter (fun y => y % 2=1)).card) hcr_eq
         rw [filter_cons_of_pos (p:=fun y => y % 2=1) c_rem (by omega),card_cons] at h1
         have h2 : (c_n2.filter (fun y => y % 2=1)).card=(c.filter (fun y => y % 2=1)).card:=by
           conv_rhs => rw [← hsp_c]
           rw [filter_add,card_add]
           have hf2 : (Multiset.replicate (c.count 2) 2).filter (fun y => y % 2=1)=0 :=
             filter_eq_nil.mpr (fun y hy => by rw [(mem_replicate.mp hy).2];decide)
           rw [hf2];simp
         omega
       have h4cr : 4 * c_rem.card≤ c_rem.sum:=_a (fun y hy => by
         have hy3:=hcr_ge3 y hy;by_contra hlt;have hy3e : y=3:=by omega
         have hpos : 1≤ (c_rem.filter (fun z => z % 2=1)).card :=
           Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hy,by omega⟩));omega)
       by_cases hc8 : 8≤ c.count 2
       · rcases _X hcr_ge3 hcr_no_odd (M:=4 * c.count 2 - 15) (K:=14) (by clear * - hc8;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
         clear_value b_rem c_rem b_n2 c_n2
         by_cases hk0 : kC=0
         · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hcn_c hEcr_le h4cr hec_ub hC_lo hs9 hs29 hc8;omega
         · clear * - hKC hCle hClb1 hk0 hLHS_C hcn_c hEcr_le h4cr hec_ub hC_lo hs9 hs29 hc8;omega
       · by_cases hc7 : c.count 2=7
         · rcases _X hcr_ge3 hcr_no_odd (M:=4 * c.count 2 - 15) (K:=10) (by clear * - hc7;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
           clear_value b_rem c_rem b_n2 c_n2
           by_cases hk0 : kC=0
           · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hcn_c hEcr_le h4cr hec_ub hC_lo hs9 hs29 hc7;omega
           · clear * - hKC hCle hClb1 hk0 hLHS_C hcn_c hEcr_le h4cr hec_ub hC_lo hs9 hs29 hc7;omega
         · have hc6 : c.count 2=6:=by clear * - hc2_6 hc8 hc7;omega
           rcases _X hcr_ge3 hcr_no_odd (M:=4 * c.count 2 - 15) (K:=6) (by clear * - hc6;omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
           clear_value b_rem c_rem b_n2 c_n2
           by_cases hk0 : kC=0
           · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hcn_c hEcr_le h4cr hec_ub hC_lo hs9 hs29 hc6;omega
           · clear * - hKC hCle hClb1 hk0 hLHS_C hcn_c hEcr_le h4cr hec_ub hC_lo hs9 hs29 hc6;omega
   exact _a9 (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
     hu1o hu13 hu2o hu23 hv1o hv13 hu12_sub hv1_c (by omega) (by omega) hX_ok hY_ok
     (by dsimp only;exact hsupB) (by dsimp only;exact hsupC)
 ·
   have hv1_big : 2 * p - 7≤ v₁ := by clear * - hY_ok hu13 hv1o hp8;omega
   have hoc1 : (c.filter (fun n => n % 2=1)).card=1:=by
     rcases hside with ⟨hc2_9,hBC | ⟨hs16,_⟩⟩ | ⟨hoc1,_⟩
     · by_contra hne
       have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
         have hpos : 1≤ (c.filter (fun n => n % 2=1)).card :=
           Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv1_c,by omega⟩))
         omega
       rcases _aj hc2 hoc2 with ⟨w₁,w₂,hw1o,hw13,_,hw23,hw12,hw_sub,_,_⟩
       have hw1_ge : v₁ ≤ w₁ := hv1_min w₁ (mem_of_le hw_sub (by simp)) (by clear * - hw1o;omega)
       have hw_cn2 : w₁ ::ₘ w₂ ::ₘ 0≤ c_n2:=by
         have h0:=filter_le_filter (· ≠ 2) hw_sub
         rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h0
         exact h0
       have hwc_eq : (c_n2 - (w₁ ::ₘ w₂ ::ₘ 0))+(w₁ ::ₘ w₂ ::ₘ 0)=c_n2:=tsub_add_cancel_of_le hw_cn2;have hwc_c:=congrArg Multiset.card hwc_eq;simp only [card_add,card_cons,card_zero] at hwc_c;have hwc_s:=congrArg Multiset.sum hwc_eq;simp only [sum_add,sum_cons,sum_zero] at hwc_s
       have h4wc : 4 * (c_n2 - (w₁ ::ₘ w₂ ::ₘ 0)).card≤ (c_n2 - (w₁ ::ₘ w₂ ::ₘ 0)).sum :=
         _a (fun y hy => by
           have hy_cn2:=mem_of_le (sub_le_self _ _) hy;rcases Multiset.mem_filter.mp hy_cn2 with ⟨hyc,hne2⟩;have hy2:=hc2 y hyc
           by_contra h3lt
           have hy3e : y=3:=by omega
           have:=hv1_min y hyc (by omega)
           clear * - this hv1_big hp8 hy3e;omega)
       have hcn_c0 : c_n2.card+c.count 2=c.card:=by
         have:=congrArg Multiset.card hsp_c;simp only [card_add,card_replicate] at this;exact this
       have hcn_s0 : c_n2.sum+2 * c.count 2=d:=by
         have:=congrArg Multiset.sum hsp_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
       have heb_b3 : 2 * b.card - 2 * b.count 2 - 4≤ d - 2 * b.card:=by clear * - hb_dec h2b_le hb3_4;omega
       have hpltq : p < q:=by clear * - hv1_big hw1_ge hw12 hwc_c hwc_s h4wc hcn_c0 hcn_s0 h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9;omega
       have h1t:=hnot_1t hpltq;clear * - h1t hv1_big hw1_ge hw12 hwc_c hwc_s h4wc hcn_c0 hcn_s0 heb_b3 h2b_le h2c_le hd hcard hB_lo hC_lo hBC hp8 hpq hs9 hs29 hc2_9;omega
     · by_contra hne
       have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
         have hpos : 1≤ (c.filter (fun n => n % 2=1)).card :=
           Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv1_c,by omega⟩))
         omega
       rcases _aj hc2 hoc2 with ⟨w₁,w₂,hw1o,hw13,_,hw23,hw12,hw_sub,_,_⟩
       have hw1_ge : v₁ ≤ w₁ := hv1_min w₁ (mem_of_le hw_sub (by simp)) (by clear * - hw1o;omega)
       have hw_cn2 : w₁ ::ₘ w₂ ::ₘ 0≤ c_n2:=by
         have h0:=filter_le_filter (· ≠ 2) hw_sub
         rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h0
         exact h0
       have hwc_eq : (c_n2 - (w₁ ::ₘ w₂ ::ₘ 0))+(w₁ ::ₘ w₂ ::ₘ 0)=c_n2:=tsub_add_cancel_of_le hw_cn2;have hwc_c:=congrArg Multiset.card hwc_eq;simp only [card_add,card_cons,card_zero] at hwc_c;have hwc_s:=congrArg Multiset.sum hwc_eq;simp only [sum_add,sum_cons,sum_zero] at hwc_s
       have h4wc : 4 * (c_n2 - (w₁ ::ₘ w₂ ::ₘ 0)).card≤ (c_n2 - (w₁ ::ₘ w₂ ::ₘ 0)).sum :=
         _a (fun y hy => by
           have hy_cn2:=mem_of_le (sub_le_self _ _) hy;rcases Multiset.mem_filter.mp hy_cn2 with ⟨hyc,hne2⟩;have hy2:=hc2 y hyc
           by_contra h3lt
           have hy3e : y=3:=by omega
           have:=hv1_min y hyc (by omega)
           clear * - this hv1_big hp8 hy3e;omega)
       have hcn_c0 : c_n2.card+c.count 2=c.card:=by
         have:=congrArg Multiset.card hsp_c;simp only [card_add,card_replicate] at this;exact this
       have hcn_s0 : c_n2.sum+2 * c.count 2=d:=by
         have:=congrArg Multiset.sum hsp_c;simp only [sum_add,sum_replicate,smul_eq_mul,hcsum] at this;omega
       have heb_b3 : 2 * b.card - 2 * b.count 2 - 4≤ d - 2 * b.card:=by clear * - hb_dec h2b_le hb3_4;omega
       have hpltq : p < q:=by clear * - hv1_big hw1_ge hw12 hwc_c hwc_s h4wc hcn_c0 hcn_s0 h2b_le h2c_le hd hcard hB_lo hC_lo hp8 hpq hs9 hs16;omega
       have h1t:=hnot_1t hpltq;clear * - h1t hv1_big hw1_ge hw12 hwc_c hwc_s h4wc hcn_c0 hcn_s0 heb_b3 h2b_le h2c_le hd hcard hB_lo hC_lo hp8 hpq hs9 hs16 hc2_9;omega
     · exact hoc1
   have hc2_6 : 6≤ c.count 2:=by rcases hside with ⟨h9,_⟩ | ⟨_,h6⟩ <;> omega
   have hob3 : 3≤ (b.filter (fun n => n % 2=1)).card:=by clear * - hob2 hpar hoc1;omega
   exact _bA hs9 hs29 hp8 hpq hd hB_lo hC_lo hcard hbsum hcsum hb2 hc2
     hnot_1t hb3_4 hb2_5 hc2_6 hob3 hoc1 hv1o hv13 hv1_c hv1_big

private lemma _bk {d p q s : ℕ} {b c : Multiset ℕ}
   (hs9 : 9≤ s) (hs29 : s≤ 29) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (hc3_4 : c.count 3≤ 4) (hb2_eq5 : b.count 2=5)
   (hob1 : (b.filter (fun n => n % 2=1)).card=1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2
 have hpar : (b.filter (fun n => n % 2=1)).card % 2=(c.filter (fun n => n % 2=1)).card % 2:=by
   rw [_Y,_Y,hbsum,hcsum]
 rcases _a7 hb2 hbgcd with ⟨u₁,hu1o,hu13,hu1_b,_⟩
 have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
   rcases _a7 hc2 hcgcd with ⟨v0,_,_,hv0_c,_⟩
   have hpos : 1≤ (c.filter (fun n => n % 2=1)).card :=
     Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv0_c,by omega⟩))
   by_contra hlt;exact hnot_o11 ⟨hob1,by omega⟩
 have hoc3 : 3≤ (c.filter (fun n => n % 2=1)).card:=by clear * - hoc2 hob1 hpar;omega
 let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2;let b_ev:=b_n2.erase u₁
 have hbev_eq : u₁ ::ₘ b_ev=b_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hu1_b,by omega⟩)
 have hbev_no_odd : (b_ev.filter (fun x => x % 2=1)).card=0:=by
   have h1:=congrArg (fun m => (m.filter (fun x => x % 2=1)).card) hbev_eq
   rw [filter_cons_of_pos (p:=fun x => x % 2=1) b_ev (by omega),card_cons] at h1
   have h2 : (b_n2.filter (fun x => x % 2=1)).card=(b.filter (fun x => x % 2=1)).card:=by
     conv_rhs => rw [← hsp_b]
     rw [filter_add,card_add]
     have hf2 : (Multiset.replicate (b.count 2) 2).filter (fun x => x % 2=1)=0 :=
       filter_eq_nil.mpr (fun x hx => by rw [(mem_replicate.mp hx).2];decide)
     rw [hf2];simp
   omega
 have hbev_ge4 : ∀ x ∈ b_ev,4≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hx) with ⟨hxb,hne2⟩;have hx2:=hb2 x hxb
   by_contra hlt
   have hx3 : x=3:=by omega
   have hmem : x ∈ b_ev.filter (fun z => z % 2=1):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
   have hpos : 1≤ (b_ev.filter (fun z => z % 2=1)).card:=Multiset.card_pos.mpr (_d hmem);omega
 have h4bev : 4 * b_ev.card≤ b_ev.sum:=_a hbev_ge4
 have hbev_c : b_ev.card+6=b.card:=by
   have h1:=congrArg Multiset.card hbev_eq;have h2:=congrArg Multiset.card hsp_b;simp only [card_cons,card_add,card_replicate] at h1 h2;omega
 have hbev_s : b_ev.sum+u₁ + 10=d:=by
   have h1:=congrArg Multiset.sum hbev_eq;have h2:=congrArg Multiset.sum hsp_b;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,hbsum] at h1 h2;omega
 have hec_ge3 : 3≤ d - 2 * c.card:=by
   rcases _aa hc2 hoc3 with ⟨w₁,w₂,w₃,_,hw13,_,hw23,_,hw33,_,_,hw_sub,_,_⟩;have hsub:=tsub_add_cancel_of_le hw_sub;have hc:=congrArg Multiset.card hsub;simp only [card_add,card_cons,card_zero] at hc;have hs:=congrArg Multiset.sum hsub;simp only [sum_add,sum_cons,sum_zero] at hs
   have h2r : 2 * (c - (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0)).card≤ (c - (w₁ ::ₘ w₂ ::ₘ w₃ ::ₘ 0)).sum :=
     _a (fun y hy => hc2 y (mem_of_le (sub_le_self _ _) hy))
   rw [hcsum] at hs;clear * - hc hs h2r hw13 hw23 hw33 h2c_le;omega
 by_cases hb4_4 : 4≤ b.count 4
 · have hc2_8 : 8≤ c.count 2:=by
     clear * - h4bev hbev_c hbev_s hc_dec h2b_le h2c_le hd hcard hB_lo hBC hs9 hc3_4 hu13;omega
   have hb3_le1 : b.count 3≤ 4:=by
     have h3_le : b.count 3≤ (b.filter (fun n => n % 2=1)).card:=by
       have hsub : Multiset.replicate (b.count 3) 3≤ b.filter (fun n => n % 2=1) :=
         (le_count_iff_replicate_le).mp (by rw [count_filter_of_pos (by decide)])
       have hc:=card_le_card hsub;simp only [card_replicate] at hc;exact hc
     omega
   exact _aX hs9 hs29 hp8 hpq hd hB_lo hBC hcard hbsum hcsum hbgcd hcgcd hb2 hc2
     hnot_o11 (by omega) (by omega) hb3_le1 hb4_4 hc2_8 (by clear * - hb2_eq5 hp8 hec_ge3;omega)
 ·
   have hsp4 : b_ev.filter (· ≠ 4)+Multiset.replicate (b_ev.count 4) 4=b_ev:=_b 4
   have hbev_c4 : b_ev.count 4≤ 3:=by
     have h1 : b_ev.count 4≤ b.count 4:=le_iff_count.mp (le_trans (erase_le u₁ b_n2) (filter_le _ _)) 4;clear * - h1 hb4_4;omega
   have h6f : 6 * (b_ev.filter (· ≠ 4)).card≤ (b_ev.filter (· ≠ 4)).sum:=_a (fun x hx => by
     rcases Multiset.mem_filter.mp hx with ⟨hxev,hne4⟩;have h4:=hbev_ge4 x hxev
     have hev : x % 2=0:=by
       by_contra hodd
       have hpos : 1≤ (b_ev.filter (fun z => z % 2=1)).card :=
         Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hxev,by omega⟩))
       omega
     omega)
   have hc4:=congrArg Multiset.card hsp4;simp only [card_add,card_replicate] at hc4;have hs4:=congrArg Multiset.sum hsp4;simp only [sum_add,sum_replicate,smul_eq_mul] at hs4
   have huniq : s=9∧b.card=11∧c.card=17∧d=37∧u₁ = 3∧b_ev.count 4=3 ∧
       (b_ev.filter (· ≠ 4)).card=2∧(b_ev.filter (· ≠ 4)).sum=12∧d - 2 * c.card=3:=by
     clear * - hc4 hs4 h6f hbev_c4 hbev_c hbev_s hec_ge3 h2b_le h2c_le hd hcard hB_lo hBC hs9 hu13;omega
   have hc3_3 : 3≤ c.count 3:=by
     have hcod_le : (c.filter (fun n => n % 2=1)).card≤ c.count 3+(c.filter (5≤ ·)).card:=by
       have hsub : c.filter (fun n => n % 2=1)≤ Multiset.replicate (c.count 3) 3+c.filter (5≤ ·):=by
         rw [le_iff_count];intro x;simp only [count_filter,count_add,count_replicate]
         by_cases hx : x % 2=1
         · simp only [if_pos hx]
           by_cases hx3 : x=3
           · subst hx3;simp
           · by_cases hxm : x ∈ c
             · have hx5 : 5≤ x:=by have:=hc2 x hxm;omega
               simp [hx5]
             · simp [count_eq_zero.mpr hxm]
         · simp [hx]
       have hc:=card_le_card hsub;simp only [card_add,card_replicate] at hc;exact hc
     clear * - hc_dec hcod_le hoc3 huniq;omega
   have hc2_14 : c.count 2=14:=by clear * - hc_dec huniq hc3_3;omega
   have hb4_3 : 3≤ b.count 4:=by
     have h1 : b_ev.count 4≤ b.count 4:=le_iff_count.mp (le_trans (erase_le u₁ b_n2) (filter_le _ _)) 4;clear * - h1 huniq;omega
   have hb6_1 : 6 ∈ b:=by
     have hne : b_ev.filter (· ≠ 4)≠ 0:=Multiset.card_pos.mp (by omega)
     rcases _J hne with ⟨x0,hx0,hmin⟩
     have hx0_ge6 : 6≤ x0:=by
       rcases Multiset.mem_filter.mp hx0 with ⟨hxev,hne4⟩;have h4:=hbev_ge4 x0 hxev
       have hev : x0 % 2=0:=by
         by_contra hodd
         have hpos : 1≤ (b_ev.filter (fun z => z % 2=1)).card :=
           Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hxev,by omega⟩))
         omega
       omega
     have hx0_le6 : x0≤ 6:=by
       have hce:=cons_erase hx0;have hc1:=congrArg Multiset.card hce;simp only [card_cons] at hc1;have hs1:=congrArg Multiset.sum hce;simp only [sum_cons] at hs1
       have h6r : 6 * ((b_ev.filter (· ≠ 4)).erase x0).card≤ ((b_ev.filter (· ≠ 4)).erase x0).sum :=
         _a (fun z hz => le_trans hx0_ge6 (hmin z (mem_of_mem_erase hz)))
       clear * - hc1 hs1 h6r huniq;omega
     have hx0_6 : x0=6:=by omega
     exact (Multiset.mem_filter.mp (mem_of_mem_erase (Multiset.mem_filter.mp (hx0_6 ▸ hx0)).1)).1
   by_cases hp14 : p=14
   · have hq14 : q=14:=by clear * - hp14 hcard huniq;omega
     let b₁ : Multiset ℕ := Multiset.replicate 3 2+{4}+{6};let c₁ : Multiset ℕ := Multiset.replicate 7 2+{3}
     have hb_sub : 3::ₘb₁ ≤ b:=by
       rw [le_iff_count];intro x;simp only [b₁,count_cons,count_add,count_replicate,Multiset.count_singleton]
       by_cases hx2 : x=2
       · subst hx2;simp;omega
       · by_cases hx3 : x=3
         · subst hx3;simp;exact count_pos.mpr (huniq.2.2.2.2.1 ▸ hu1_b)
         · by_cases hx4 : x=4
           · subst hx4;simp;omega
           · by_cases hx6 : x=6
             · subst hx6;simp;exact count_pos.mpr hb6_1
             · split_ifs <;> omega
     have hc_sub : 3::ₘc₁ ≤ c:=by
       rw [le_iff_count];intro x;simp only [c₁,count_cons,count_add,count_replicate,Multiset.count_singleton]
       by_cases hx2 : x=2
       · subst hx2;simp;omega
       · by_cases hx3 : x=3
         · subst hx3;simp;omega
         · split_ifs <;> omega
     have h2_c1 : 2 ∈ c₁ := by decide
     have h2_c2 : 2 ∈ c - (3::ₘc₁):=by
       rw [← count_pos,count_sub,count_cons_of_ne (by decide)]
       have hc1_2 : c₁.count 2=7:=by decide
       rw [hc1_2,hc2_14];omega
     exact _F (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
       (by decide) (by decide) (by decide) (by decide) hb_sub hc_sub (_d h2_c1)
       (by have hb1c : b₁.card=5:=(by decide);have hc1c : c₁.card=8:=(by decide);omega)
       (by have hb1s : b₁.sum=16:=(by decide);have hc1s : c₁.sum=17:=(by decide);omega)
       (Or.inl rfl) (Or.inr (Or.inr h2_c2))
   · have hp13 : p≤ 13:=by clear * - hp14 hcard hpq huniq;omega
     have h33_c : 3::ₘ3::ₘ0≤ c:=by
       have heq : (3::ₘ3::ₘ0 : Multiset ℕ)=Multiset.replicate 2 3:=by decide
       rw [heq,← le_count_iff_replicate_le];omega
     have h4_b : 4 ∈ b:=count_pos.mp (by omega)
     have h3_b : 3 ∈ b:=huniq.2.2.2.2.1 ▸ hu1_b
     have hcr_c : (c.filter (· ≠ 2) - (3::ₘ3::ₘ0)).card=1:=by
       have hle : 3::ₘ3::ₘ0≤ c_n2:=by
         have h0:=filter_le_filter (· ≠ 2) h33_c
         rw [filter_cons_of_pos _ (by decide),filter_cons_of_pos _ (by decide),filter_zero] at h0;exact h0
       have heq:=tsub_add_cancel_of_le hle;have h1:=congrArg Multiset.card heq;have h2:=congrArg Multiset.card hsp_c;simp only [card_add,card_cons,card_zero,card_replicate] at h1 h2;dsimp only [c_n2] at h1 h2;clear * - h1 h2 huniq hc2_14;omega
     have hcr_s : (c.filter (· ≠ 2) - (3::ₘ3::ₘ0)).sum=3:=by
       have hle : 3::ₘ3::ₘ0≤ c_n2:=by
         have h0:=filter_le_filter (· ≠ 2) h33_c
         rw [filter_cons_of_pos _ (by decide),filter_cons_of_pos _ (by decide),filter_zero] at h0;exact h0
       have heq:=tsub_add_cancel_of_le hle;have h1:=congrArg Multiset.sum heq;have h2:=congrArg Multiset.sum hsp_c;simp only [sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,hcsum] at h1 h2;dsimp only [c_n2] at h1 h2;clear * - h1 h2 huniq hc2_14;omega
     let b_rem4:=((b.filter (· ≠ 2)).erase 3).erase 4
     have hbr4_ge4 : 2≤ b_rem4.count 4:=by
       dsimp only [b_rem4]
       rw [Multiset.count_erase_self,Multiset.count_erase_of_ne (by decide),count_filter_of_pos (by decide)];omega
     have hbr4_w : 12≤ _h b_rem4 (4 * b.count 2 - 13):=by
       let mEv:=b_rem4.filter (fun x => x % 2=0∧x+2≤ 4 * b.count 2 - 13)
       have h4_mEv : 2≤ mEv.count 4:=by
         dsimp only [mEv];rw [count_filter_of_pos (by clear * - hb2_eq5;omega)];exact hbr4_ge4
       have hsub : Multiset.replicate 2 4≤ mEv:=(le_count_iff_replicate_le).mp h4_mEv;have hc:=card_le_card hsub;simp only [card_replicate] at hc;have hs:=_S hsub;simp only [sum_replicate,smul_eq_mul] at hs;dsimp only [_h];change _≤ (mEv.sum+2 * mEv.card)+_;clear * - hc hs;omega
     have hbr4_s : b_rem4.sum - 2 * b_rem4.card=12:=by
       have h3_bn2 : 3 ∈ b_n2:=Multiset.mem_filter.mpr ⟨h3_b,by decide⟩
       have h4_e3 : 4 ∈ b_n2.erase 3:=(mem_erase_of_ne (by decide)).mpr (Multiset.mem_filter.mpr ⟨h4_b,by decide⟩)
       have he1:=cons_erase h3_bn2;have he2:=cons_erase h4_e3;have hc1:=congrArg Multiset.card he1;have hc2':=congrArg Multiset.card he2;have hc3':=congrArg Multiset.card hsp_b;have hs1:=congrArg Multiset.sum he1;have hs2':=congrArg Multiset.sum he2;have hs3':=congrArg Multiset.sum hsp_b;simp only [card_cons,card_add,card_replicate] at hc1 hc2' hc3';simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,hbsum] at hs1 hs2' hs3';dsimp only [b_rem4,b_n2] at hc1 hc2' hc3' hs1 hs2' hs3' ⊢;clear * - hc1 hc2' hc3' hs1 hs2' hs3' huniq hb2_eq5;omega
     exact _N (_aO (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
       (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h33_c h3_b h4_b
       (by omega) (by omega) (by omega)
       (by dsimp only;dsimp only [b_rem4] at hbr4_s;clear * - hbr4_s huniq hp8 hp13 hc2_14;omega)
       (by dsimp only;change _≤ _+_h b_rem4 (4 * b.count 2 - 13)
           clear * - hcr_c hcr_s hbr4_w huniq hp8 hp13 hb2_eq5;omega))

private lemma _aA {d p q s : ℕ} {b' c' : Multiset ℕ}
   (_hs9 : 9≤ s) (_hs16 : s≤ 16) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hcd' : b'.card+c'.card=p+q) (hbs' : b'.sum=d) (hcs' : c'.sum=d) (hcg' : c'.gcd=1)
   (hb2' : ∀ x ∈ b',2≤ x) (hc2' : ∀ y ∈ c',2≤ y)
   (hb6' : 6≤ b'.count 2) (hb8' : b'.count 2≤ 8) (hc6' : 6≤ c'.count 2) (_hc8' : c'.count 2≤ 8)
   (hb34' : b'.count 3≤ 4) (hc34' : c'.count 3≤ 4)
   (hb3' : 3≤ b'.count 3) (h5' : 5 ∈ b') (hp9' : 9≤ p)
   (hBl' : s+2≤ b'.card) (hCl' : s+2≤ c'.card) :
   ∃ x y z : Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b'∧fullCycleType z=c'∧x * y * z=1∧Transitive x y z:=by
 have hbd':=_R hb2';rw [hbs'] at hbd';have hcd2':=_R hc2';rw [hcs'] at hcd2'
 have hB_e' : ∀ eb,eb+2 * b'.card=d→ 2 * b'.card≤ eb+2 * b'.count 2+4 :=
   fun eb heb => by clear * - hbd' hb34' heb;omega
 have hC_e' : ∀ ec,ec+2 * c'.card=d→ 2 * c'.card≤ ec+2 * c'.count 2+4 :=
   fun ec hec => by clear * - hcd2' hc34' hec;omega
 have h5p' : 1≤ (b'.filter (5≤ ·)).card :=
   Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨h5',le_rfl⟩))
 have hB_eb6 : ∀ eb,eb+2 * b'.card=d→ 6≤ eb :=
   fun eb heb => by clear * - hbd' hb3' h5p' heb;omega
 have hEc_pos' : 2 * c'.card+1≤ d:=hcs' ▸ _w hc2' hcg'
 exact _D (u:=5) (K3:=3) (K4:=0) (K5:=0) (LX:=12) (KB:=13) (KC:=11)
   hp8 hpq hd hcd' hbs' hcs' hcg' hb2' hc2' (by decide) (by decide) h5'
   (by simp;clear * - hb3';omega) (by simp) (by simp;exact count_pos.mpr h5')
   (by clear * - hb6';omega) (by clear * - hc6';omega) (by clear * - hp9';omega) (by clear * - hb6';omega) (by clear * - hc6';omega)
   (fun X hlo hhi => _aL (by clear * - hb6';omega) (by decide) hlo (by clear * - hhi;omega))
   (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
     have hB1:=hB_e' eb heb;have hB6:=hB_eb6 eb heb
     have hEb : eb+1≤ 2 * s:=by clear * - hd hcd' hEc_pos' heb;omega
     ⟨fun _ => by clear * - hB1 hB6 hEb hEbl hlB hBl' hb6' hb8';omega,
      fun _ => by clear * - hB1 hB6 hEb hEbl hlB hkB hle hBl' hb6' hb8';omega⟩)
   (fun eb ec lC kC heb hec hsum2 hlC hkC hle =>
     have hC1:=hC_e' ec hec
     have hEc : ec+6≤ 2 * s:=by have:=hB_eb6 eb heb;clear * - this hsum2;omega
     by clear * - hC1 hEc hlC hkC hle hCl' hc6';omega)

private lemma _aG {d p q s : ℕ} {b' c' : Multiset ℕ}
   (hs9 : 9≤ s) (hs10' : s≤ 10) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hBl' : s+2≤ b'.card) (hcd' : b'.card+c'.card=p+q)
   (hbs' : b'.sum=d) (hcs' : c'.sum=d) (hcg' : c'.gcd=1)
   (hb2' : ∀ x ∈ b',2≤ x) (hc2' : ∀ y ∈ c',2≤ y)
   (hob2' : 2≤ (b'.filter (fun n => n % 2=1)).card)
   (hBC' : b'.card=c'.card) (hb7' : b'.count 2=7) (hc7' : c'.count 2=7) (h4' : 4 ∈ b')
   (hnh3' : ¬ (2≤ b'.count 3∧1≤ b'.count 4)) :
   ∃ x y z : Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b'∧fullCycleType z=c'∧x * y * z=1∧Transitive x y z:=by
 have h2b' : 2 * b'.card≤ d:=hbs' ▸ _a hb2';have h2c' : 2 * c'.card≤ d:=hcs' ▸ _a hc2';rcases _aj hb2' hob2' with ⟨u₁,u₂,hu1o,hu13,hu2o,hu23,_,hu12_sub,hu1_min,_⟩;rcases _aE hc2' hcg' with ⟨vl,hvlo,hvl3,hvl_c,_⟩
 have hb3_1 : b'.count 3≤ 1:=by
   have h4pos : 1≤ b'.count 4:=count_pos.mpr h4';omega
 let b_n2:=b'.filter (· ≠ 2);let c_n2:=c'.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b'.count 2) 2=b':=_b 2;have hsp_c : c_n2+Multiset.replicate (c'.count 2) 2=c':=_b 2
 have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0≤ b_n2:=by
   have h0:=filter_le_filter (· ≠ 2) hu12_sub
   rw [filter_cons_of_pos _ (by omega),filter_cons_of_pos _ (by omega),filter_zero] at h0;exact h0
 have h4_sub : 4 ∈ b_n2 - (u₁ ::ₘ u₂ ::ₘ 0):=by
   rw [← count_pos,count_sub,count_cons_of_ne (by omega : (4 : ℕ)≠ u₁),
     count_cons_of_ne (by omega : (4 : ℕ)≠ u₂),Multiset.count_zero,tsub_zero]
   dsimp only [b_n2];rw [count_filter_of_pos (by decide)];exact count_pos.mpr h4'
 let b_rem:=(b_n2 - (u₁ ::ₘ u₂ ::ₘ 0)).erase 4;let c_rem:=c_n2.erase vl;have hbr1_eq : (b_n2 - (u₁ ::ₘ u₂ ::ₘ 0))+(u₁ ::ₘ u₂ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu12_bn2;have hbr2_eq : 4::ₘb_rem=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0):=cons_erase h4_sub
 have hcr_eq : vl::ₘc_rem=c_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hvl_c,by omega⟩)
 have hbn_c : b_rem.card+3+b'.count 2=b'.card:=by
   have hA:=congrArg Multiset.card hbr1_eq;have hA2:=congrArg Multiset.card hbr2_eq;have hB:=congrArg Multiset.card hsp_b;simp only [card_add,card_cons,card_zero,card_replicate] at hA hA2 hB;omega
 have hbn_s : b_rem.sum+u₁ + u₂ + 4+2 * b'.count 2=d:=by
   have hA:=congrArg Multiset.sum hbr1_eq;have hA2:=congrArg Multiset.sum hbr2_eq;have hB:=congrArg Multiset.sum hsp_b;simp only [sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,hbs'] at hA hA2 hB;omega
 have hcn_c : c_rem.card+1+c'.count 2=c'.card:=by
   have hA:=congrArg Multiset.card hcr_eq;have hB:=congrArg Multiset.card hsp_c;simp only [card_cons,card_add,card_replicate] at hA hB;omega
 have hcn_s : c_rem.sum+vl+2 * c'.count 2=d:=by
   have hA:=congrArg Multiset.sum hcr_eq;have hB:=congrArg Multiset.sum hsp_c;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,hcs'] at hA hB;omega
 have hbr_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
   rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) (mem_of_mem_erase hx)) with ⟨hxb,hne⟩;have:=hb2' x hxb;omega
 have hcr_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
   rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2' y hyc;omega
 have h3br : 3 * b_rem.card≤ b_rem.sum:=_a hbr_ge3;have h3cr : 3 * c_rem.card≤ c_rem.sum:=_a hcr_ge3
 have h4br : 4 * b_rem.card≤ b_rem.sum:=_a (fun x hx => by
   have hx3:=hbr_ge3 x hx
   by_contra hlt
   have hx3e : x=3:=by clear * - hx3 hlt;omega
   have h3_b : 3 ∈ b':=hx3e ▸ (Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) (mem_of_mem_erase hx))).1
   have hu1_eq3 : u₁ = 3:=by have:=hu1_min 3 h3_b (by decide);clear * - this hu13;omega
   have hle : (4::ₘb_rem)+(u₁ ::ₘ u₂ ::ₘ 0)≤ b':=by rw [hbr2_eq,hbr1_eq];exact filter_le _ _
   have hc3:=le_iff_count.mp hle 3;have hrem3 : 1≤ b_rem.count 3:=count_pos.mpr (hx3e ▸ hx);simp only [count_add,count_cons,Multiset.count_zero] at hc3
   rw [if_neg (by decide : (3 : ℕ)≠ 4),if_pos hu1_eq3.symm] at hc3
   clear * - hc3 hrem3 hb3_1;omega)
 have hX0 : 6+u₁ + u₂ ≤ 2 * p - 2:=by
   have hu12_ub : u₁ + u₂ ≤ 9:=by
     clear_value b_rem c_rem b_n2 c_n2
     clear * - h4br hbn_c hbn_s h2b' h2c' hd hcd' hBl' hBC' hs9 hs10' hb7';omega
   have hu12_8 : u₁ + u₂ ≤ 8:=by clear * - hu12_ub hu1o hu2o;omega
   clear * - hu12_8 hp8;omega
 have heb_s : d - 2 * b'.card=s∧d - 2 * c'.card=s:=by clear * - hd hcd' hBC' h2b' h2c';omega
 have h2p_B : 2 * p≤ 2 * b'.card:=by clear * - hcd' hBC' hpq;omega
 have hEbr_le : (b_rem.sum - 2 * b_rem.card)+4≤ s:=by
   clear_value b_rem c_rem b_n2 c_n2;clear * - hbn_c hbn_s h3br heb_s h2b' hu13 hu23;omega
 have hEcr_le : (c_rem.sum - 2 * c_rem.card)+1≤ s:=by
   clear_value b_rem c_rem b_n2 c_n2;clear * - hcn_c hcn_s h3cr heb_s h2c' hvl3;omega
 have hLHS_B : (2 * p - 2 - u₁ - u₂)+(c_rem.sum - 2 * c_rem.card)+9≤ 2 * b'.card+s:=by
   clear_value b_rem c_rem b_n2 c_n2;clear * - h2p_B hX0 hcn_c hcn_s h3cr heb_s h2c' hp8 hu13 hu23 hvl3;omega
 have hLHS_C : (2 * p - 6+u₁ + u₂)+(b_rem.sum - 2 * b_rem.card)+4≤ 2 * c'.card+s:=by
   clear_value b_rem c_rem b_n2 c_n2;clear * - h2p_B hBC' hbn_c hbn_s h3br heb_s h2b' hp8 hu13 hu23;omega
 rcases _i hbr_ge3 (M:=4 * b'.count 2 - 5) (K:=8) (by decide) (by omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
 rcases _i hcr_ge3 (M:=4 * c'.count 2 - 9) (K:=6) (by decide) (by omega) with ⟨kC,hKC,hCle,hClb1,hClb2⟩
 exact _aN (by omega) (by omega) hd hcd' hbs' hcs' hb2' hc2'
   hu1o hu13 hu2o hu23 hvlo hvl3 hu12_sub hvl_c h4' (by omega) (by omega) hX0
   (by dsimp only;rw [show (b'.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ 0)).erase 4=b_rem from rfl,show (c'.filter (· ≠ 2)).erase vl=c_rem from rfl]
       clear_value b_rem c_rem b_n2 c_n2
       by_cases hk0 : kB=0
       · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS_B hbn_c hEbr_le h3br hBl' hs9 hs10' hb7';omega
       · clear * - hKB hBle hBlb1 hk0 hLHS_B hbn_c hEbr_le h3br hBl' hs9 hs10' hb7';omega)
   (by dsimp only;rw [show (b'.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ 0)).erase 4=b_rem from rfl,show (c'.filter (· ≠ 2)).erase vl=c_rem from rfl]
       clear_value b_rem c_rem b_n2 c_n2
       by_cases hk0 : kC=0
       · have h2:=hClb2 hk0;clear * - h2 hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hBl' hBC' hs9 hs10' hc7';omega
       · clear * - hKC hCle hClb1 hk0 hLHS_C hcn_c hEcr_le h3cr hBl' hBC' hs9 hs10' hc7';omega)

private lemma _aF {d p q s u₁ u₂ v₁ : ℕ} {b c b_rem c_rem : Multiset ℕ}
   (hs9 : 9≤ s) (hs16 : s≤ 16) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hcard : b.card+c.card=p+q)
   (h2b_le : 2 * b.card≤ d) (h2c_le : 2 * c.card≤ d) (hEc_pos : 2 * c.card+1≤ d)
   (hb2_5 : 5≤ b.count 2) (hu13 : 3≤ u₁) (hu23 : 3≤ u₂) (_hv13 : 3≤ v₁)
   (h12 : u₁ ≤ 2 * p - 4+v₁)
   (hbn_c : b_rem.card+2+b.count 2=b.card) (hbn_s : b_rem.sum+u₁ + u₂ + 2 * b.count 2=d)
   (hcn_c : c_rem.card+1+c.count 2=c.card) (hcn_s : c_rem.sum+v₁ + 2 * c.count 2=d)
   (hbr_ge3 : ∀ x ∈ b_rem,3≤ x) (hcr_ge3 : ∀ y ∈ c_rem,3≤ y) :
   (2 * p - 4+v₁ - u₁)+(c_rem.sum - 2 * c_rem.card)≤ 4 * b.count 2+_h b_rem (4 * b.count 2+1):=by
 have h3br : 3 * b_rem.card≤ b_rem.sum:=_a hbr_ge3;have h3cr : 3 * c_rem.card≤ c_rem.sum:=_a hcr_ge3
 have heb_ec : (d - 2 * b.card)+(d - 2 * c.card)=2 * s:=by clear * - hd hcard h2b_le h2c_le;omega
 have h2p_ub : 2 * p≤ b.card+c.card:=by clear * - hcard hpq;omega
 have hBC_e : 2 * b.card+(d - 2 * b.card)=2 * c.card+(d - 2 * c.card):=by clear * - h2b_le h2c_le;omega
 have h2pec : 2 * p+(d - 2 * c.card)≤ 2 * b.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 have hEbr_le : (b_rem.sum - 2 * b_rem.card)+2≤ d - 2 * b.card:=by
   clear * - hbn_c hbn_s h3br h2b_le hu13 hu23;omega
 have heb_ub : d - 2 * b.card+1≤ 2 * s:=by clear * - hEc_pos h2c_le heb_ec;omega
 have hLHS : (2 * p - 4+v₁ - u₁)+(c_rem.sum - 2 * c_rem.card)+5≤ 2 * b.card+s:=by
   clear * - h2pec h12 hcn_c hcn_s h3cr h2c_le hp8 hu13;omega
 by_cases hb7 : 7≤ b.count 2
 · rcases _i hbr_ge3 (M:=4 * b.count 2+1) (K:=11) (by decide) (by clear * - hb7;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
   by_cases hk0 : kB=0
   · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs16 hb7;omega
   · clear * - hKB hBle hBlb1 hk0 hLHS hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs16 hb7;omega
 · by_cases hb6 : b.count 2=6
   · rcases _i hbr_ge3 (M:=4 * b.count 2+1) (K:=9) (by decide) (by clear * - hb6;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
     by_cases hk0 : kB=0
     · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs16 hb6;omega
     · clear * - hKB hBle hBlb1 hk0 hLHS hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs16 hb6;omega
   · have hb5 : b.count 2=5:=by clear * - hb2_5 hb7 hb6;omega
     rcases _i hbr_ge3 (M:=4 * b.count 2+1) (K:=7) (by decide) (by clear * - hb5;omega) with ⟨kB,hKB,hBle,hBlb1,hBlb2⟩
     by_cases hk0 : kB=0
     · have h2:=hBlb2 hk0;clear * - h2 hBlb1 hk0 hLHS hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs16 hb5;omega
     · clear * - hKB hBle hBlb1 hk0 hLHS hbn_c hEbr_le h3br heb_ub hB_lo hs9 hs16 hb5;omega

private lemma _ar {m : Multiset ℕ} (hm2 : ∀ x ∈ m,2≤ x) :
   (m.filter (fun n => n % 2=1)).card≤ m.count 3+(m.filter (5≤ ·)).card:=by
 have hsub : m.filter (fun n => n % 2=1)≤ Multiset.replicate (m.count 3) 3+m.filter (5≤ ·):=by
   rw [le_iff_count];intro x;simp only [count_filter,count_add,count_replicate]
   by_cases hx : x % 2=1
   · simp only [if_pos hx]
     by_cases hx3 : x=3
     · subst hx3;simp
     · by_cases hxm : x ∈ m
       · have hx5 : 5≤ x:=by have:=hm2 x hxm;omega
         simp [hx5]
       · simp [count_eq_zero.mpr hxm]
   · simp [hx]
 have hc:=card_le_card hsub;simp only [card_add,card_replicate] at hc;exact hc

private lemma _b6 {m : Multiset ℕ} {v : ℕ}
   (hmC : m.card=11) (hmS : m.sum=31) (hm2 : m.count 2=7) (hm4 : m.count 4=0)
   (hm_ge2 : ∀ x ∈ m,2≤ x) (hm_o2 : 2≤ (m.filter (fun n => n % 2=1)).card) (hvo : ¬ 2 ∣ v) :
   8≤ _h ((m.filter (· ≠ 2)).erase v) (4 * m.count 2 - 15):=by
 have hodd_m : (m.filter (fun n => n % 2=1)).card % 2=1:=by
   rw [_Y,hmS]
 have hm_o3 : 3≤ (m.filter (fun n => n % 2=1)).card:=by omega
 have hmn2_c : (m.filter (· ≠ 2)).card=4:=by
   have hsp:=_b (m:=m) 2;have hc:=congrArg Multiset.card hsp;simp only [card_add,card_replicate] at hc;omega
 have hmn2_s : (m.filter (· ≠ 2)).sum=17:=by
   have hsp:=_b (m:=m) 2;have hs:=congrArg Multiset.sum hsp;simp only [sum_add,sum_replicate,smul_eq_mul] at hs;omega
 have hmod_eq : (m.filter (· ≠ 2)).filter (fun n => n % 2=1)=m.filter (fun n => n % 2=1):=by
   rw [Multiset.ext];intro x;simp only [count_filter]
   by_cases h1 : x % 2=1
   · have h2 : x≠ 2:=by omega
     simp [h1,h2]
   · simp [h1]
 have hsp_ev:=filter_add_not (fun n => n % 2=1) (m.filter (· ≠ 2));rw [hmod_eq] at hsp_ev;have hcev:=congrArg Multiset.card hsp_ev;simp only [card_add] at hcev;have hsev:=congrArg Multiset.sum hsp_ev;simp only [sum_add] at hsev
 have hnev_card : ((m.filter (· ≠ 2)).filter (fun n => ¬ n % 2=1)).card=1:=by
   have hle4 : (m.filter (fun n => n % 2=1)).card≤ 4:=by clear * - hcev hmn2_c;omega
   clear * - hodd_m hm_o3 hle4 hcev hmn2_c;omega
 rcases card_eq_one.mp hnev_card with ⟨y0,hy0⟩
 have hy0_mem : y0 ∈ (m.filter (· ≠ 2)).filter (fun n => ¬ n % 2=1):=by rw [hy0];simp
 rcases Multiset.mem_filter.mp hy0_mem with ⟨hy0_n2,hy0_ev⟩;rcases Multiset.mem_filter.mp hy0_n2 with ⟨hy0_m,hy0_ne2⟩
 have hy0_ge6 : 6≤ y0:=by
   have h2:=hm_ge2 y0 hy0_m
   have hne4 : y0≠ 4:=fun h => by have:=count_pos.mpr (h ▸ hy0_m);omega
   clear * - h2 hy0_ne2 hne4 hy0_ev;omega
 have hy0_le8 : y0≤ 8:=by
   have h3od : 3 * (m.filter (fun n => n % 2=1)).card≤ (m.filter (fun n => n % 2=1)).sum :=
     _a (fun z hz => by
       rcases Multiset.mem_filter.mp hz with ⟨hzm,hz1⟩;have:=hm_ge2 z hzm;omega)
   have hy0_s : ((m.filter (· ≠ 2)).filter (fun n => ¬ n % 2=1)).sum=y0:=by rw [hy0];simp
   clear * - hsev h3od hm_o3 hy0_s hmn2_s;omega
 have hy0_er : y0 ∈ (m.filter (· ≠ 2)).erase v :=
   (mem_erase_of_ne (by clear * - hy0_ev hvo;omega)).mpr hy0_n2
 have hlb:=_bd (M:=4 * m.count 2 - 15) hy0_er (by clear * - hy0_ev;omega) (by clear * - hy0_le8 hm2;omega)
 clear * - hlb hy0_ge6;omega

private lemma _b8 {d p q s u₁ u₂ v₁ v₂ : ℕ} {b c b_rem c_rem c_rem' b_rem' : Multiset ℕ}
   (hs9 : 9≤ s) (hs16 : s≤ 16) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hC_lo : s+2≤ c.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb3_4 : b.count 3≤ 4) (hc3_4 : c.count 3≤ 4)
   (hb2_5 : 5≤ b.count 2) (hb2_8 : b.count 2≤ 8) (hc2_5 : 5≤ c.count 2) (hc2_8 : c.count 2≤ 8)
   (hob2 : 2≤ (b.filter (fun n => n % 2=1)).card) (hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card)
   (hnh1 : ¬ (b.count 3=4∧6≤ c.count 2)) (hnh2 : ¬ (c.count 3=4∧6≤ b.count 2))
   (hnh3 : ¬ (2≤ b.count 3∧1≤ b.count 4)) (hnh4 : ¬ (2≤ c.count 3∧1≤ c.count 4))
   (hfb : ¬ (3≤ b.count 3∧5 ∈ b∧6≤ b.count 2∧6≤ c.count 2))
   (hfc : ¬ (3≤ c.count 3∧5 ∈ c∧6≤ c.count 2∧6≤ b.count 2))
   (ht4b : ¬ (s≤ 10∧b.card=c.card∧b.count 2=7∧c.count 2=7∧4 ∈ b))
   (ht4c : ¬ (s≤ 10∧b.card=c.card∧b.count 2=7∧c.count 2=7∧4 ∈ c))
   (hu1o : ¬ 2 ∣ u₁) (hu13 : 3≤ u₁) (hu2o : ¬ 2 ∣ u₂) (hu23 : 3≤ u₂) (hu2_max : ∀ x ∈ b,x % 2=1→ x≤ u₂)
   (hv1o : ¬ 2 ∣ v₁) (hv13 : 3≤ v₁) (hv2o : ¬ 2 ∣ v₂) (hv23 : 3≤ v₂) (hv2_max : ∀ y ∈ c,y % 2=1→ y≤ v₂)
   (hcr_def : c_rem=(c.filter (· ≠ 2)).erase v₁) (hbr'_def : b_rem'=(b.filter (· ≠ 2)).erase u₁)
   (hbn_c : b_rem.card+2+b.count 2=b.card) (hbn_s : b_rem.sum+u₁ + u₂ + 2 * b.count 2=d)
   (hcn_c : c_rem.card+1+c.count 2=c.card) (hcn_s : c_rem.sum+v₁ + 2 * c.count 2=d)
   (hcn'_c : c_rem'.card+2+c.count 2=c.card) (hcn'_s : c_rem'.sum+v₁ + v₂ + 2 * c.count 2=d)
   (hbn'_c : b_rem'.card+1+b.count 2=b.card) (hbn'_s : b_rem'.sum+u₁ + 2 * b.count 2=d)
   (hbr_ge3 : ∀ x ∈ b_rem,3≤ x) (hcr_ge3 : ∀ y ∈ c_rem,3≤ y)
   (hcr'_ge3 : ∀ y ∈ c_rem',3≤ y) (hbr'_ge3 : ∀ x ∈ b_rem',3≤ x)
   (h12_bc : u₁ ≤ 2 * p - 4+v₁ ∧ 4+v₁ ≤ 2 * p - 8+u₁)
   (h12_cb : v₁ ≤ 2 * p - 4+u₁ ∧ 4+u₁ ≤ 2 * p - 8+v₁)
   (hC_bc : ¬ ((2 * p - 8+u₁ - v₁)+(b_rem.sum - 2 * b_rem.card)≤ (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 15)))
   (hC_cb : ¬ ((2 * p - 8+v₁ - u₁)+(c_rem'.sum - 2 * c_rem'.card)≤ (4 * b.count 2 - 12)+_h b_rem' (4 * b.count 2 - 15))) :
   False:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2;have h3br : 3 * b_rem.card≤ b_rem.sum:=_a hbr_ge3;have h3cr : 3 * c_rem.card≤ c_rem.sum:=_a hcr_ge3;have h3cr' : 3 * c_rem'.card≤ c_rem'.sum:=_a hcr'_ge3;have h3br' : 3 * b_rem'.card≤ b_rem'.sum:=_a hbr'_ge3
 have heb_ec : (d - 2 * b.card)+(d - 2 * c.card)=2 * s:=by clear * - hd hcard h2b_le h2c_le;omega
 have h2p_ub : 2 * p≤ b.card+c.card:=by clear * - hcard hpq;omega
 have hBC_e : 2 * b.card+(d - 2 * b.card)=2 * c.card+(d - 2 * c.card):=by clear * - h2b_le h2c_le;omega
 have h2pec : 2 * p+(d - 2 * c.card)≤ 2 * b.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 have h2peb : 2 * p+(d - 2 * b.card)≤ 2 * c.card+s:=by clear * - h2p_ub hBC_e heb_ec;omega
 have hwC_bound : ∀ K : ℕ,1≤ K→ 2 * K+6≤ 4 * c.count 2 - 15 →
     ∃ kC,K * kC+c_rem.card≤ (c_rem.sum - 2 * c_rem.card)+kC∧kC≤ c_rem.card ∧
       5 * (c_rem.card - 1 - kC)≤ _h c_rem (4 * c.count 2 - 15) ∧
       (kC=0→ (c_rem.sum+2 * c_rem.card) - (4 * c.count 2 - 15) / 2≤ _h c_rem (4 * c.count 2 - 15)) :=
   fun K hK hKM => _i hcr_ge3 hK hKM
 have hwB_bound : ∀ K : ℕ,1≤ K→ 2 * K+6≤ 4 * b.count 2 - 15 →
     ∃ kB',K * kB'+b_rem'.card≤ (b_rem'.sum - 2 * b_rem'.card)+kB'∧kB'≤ b_rem'.card ∧
       5 * (b_rem'.card - 1 - kB')≤ _h b_rem' (4 * b.count 2 - 15) ∧
       (kB'=0→ (b_rem'.sum+2 * b_rem'.card) - (4 * b.count 2 - 15) / 2≤ _h b_rem' (4 * b.count 2 - 15)) :=
   fun K hK hKM => _i hbr'_ge3 hK hKM
 have hnot_s12 : s≤ 11∧b.card=c.card∧6≤ b.count 2∧6≤ c.count 2:=by
   have hminB : 2 * b.card≤ (d - 2 * b.card)+2 * b.count 2+1 ∨
       3 * b.card≤ (d - 2 * b.card)+3 * b.count 2+2 * b.count 3:=by
     by_cases h : 2≤ b.count 3
     · have h40 : b.count 4=0:=by clear * - hnh3 h;omega
       exact Or.inr (by clear * - hb_dec h2b_le h40;omega)
     · exact Or.inl (by clear * - hb_dec h2b_le h;omega)
   have hminC : 2 * c.card≤ (d - 2 * c.card)+2 * c.count 2+1 ∨
       3 * c.card≤ (d - 2 * c.card)+3 * c.count 2+2 * c.count 3:=by
     by_cases h : 2≤ c.count 3
     · have h40 : c.count 4=0:=by clear * - hnh4 h;omega
       exact Or.inr (by clear * - hc_dec h2c_le h40;omega)
     · exact Or.inl (by clear * - hc_dec h2c_le h;omega)
   have hEcr_le : (c_rem.sum - 2 * c_rem.card)+1≤ d - 2 * c.card:=by
     clear * - hcn_c hcn_s h3cr h2c_le hv13;omega
   by_cases hc8 : c.count 2=8
   · have hb3_3 : b.count 3≤ 3:=by clear * - hnh1 hb3_4 hc8;omega
     rcases hwC_bound 5 (by decide) (by clear * - hc8;omega) with ⟨kC,hkC,hlC,hwC,_⟩
     have hC_fail : (4 * c.count 2 - 12)+5 * (c_rem.card - 1 - kC)+10 < 2 * c.card+s:=by
       clear * - hC_bc hwC h2peb h12_bc hbn_c hbn_s h3br h2b_le hp8 hu13 hu23 hv13;omega
     have hkC' : 4 * kC+c_rem.card+1≤ d - 2 * c.card:=by clear * - hkC hEcr_le;omega
     have hec_le_s : d - 2 * c.card≤ s:=by clear * - heb_ec hBC_e hBC;omega
     have hs9_C11 : s=9∧c.card=11:=by
       clear * - hkC' hlC hC_fail hcn_c hec_le_s hC_lo hs9 hs16 hc8;omega
     have hB11_eb9 : b.card=11∧d - 2 * b.card=9:=by
       clear * - hs9_C11 hB_lo hBC heb_ec hBC_e;omega
     rcases hminB with hB | hB <;>
       (clear * - hB hs9_C11 hB11_eb9 hb3_3 hc8;omega)
   · have hc7 : c.count 2≤ 7:=by clear * - hc2_8 hc8;omega
     by_cases hc6 : 6≤ c.count 2
     · have hb3_3 : b.count 3≤ 3:=by clear * - hnh1 hb3_4 hc6;omega
       by_cases hb6 : 6≤ b.count 2
       · have hc3_3 : c.count 3≤ 3:=by clear * - hnh2 hc3_4 hb6;omega
         rcases hminB with hB | hB <;> rcases hminC with hC | hC <;>
           (clear * - hB hC heb_ec hBC_e hB_lo hBC hs9 hs16 hb6 hb2_8 hc6 hc7 hb3_3 hc3_3;omega)
       · have hb5 : b.count 2=5:=by clear * - hb2_5 hb6;omega
         rcases hminB with hB | hB <;> rcases hminC with hC | hC <;>
           (clear * - hB hC heb_ec hBC_e hB_lo hBC hs9 hs16 hb5 hc6 hc7 hb3_3 hc3_4;omega)
     · have hc5 : c.count 2=5:=by clear * - hc2_5 hc6;omega
       by_cases hb6 : 6≤ b.count 2
       · have hc3_3 : c.count 3≤ 3:=by clear * - hnh2 hc3_4 hb6;omega
         rcases hminB with hB | hB <;> rcases hminC with hC | hC <;>
           (clear * - hB hC heb_ec hBC_e hB_lo hBC hs9 hs16 hb6 hb2_8 hc5 hb3_4 hc3_3;omega)
       · have hb5 : b.count 2=5:=by clear * - hb2_5 hb6;omega
         rcases hminB with hB | hB <;> rcases hminC with hC | hC <;>
           (clear * - hB hC heb_ec hBC_e hB_lo hBC hs9 hs16 hb5 hc5 hb3_4 hc3_4;omega)
 have hbo_le : 2≤ b.count 3+(b.filter (5≤ ·)).card:=le_trans hob2 (_ar hb2);have hco_le : 2≤ c.count 3+(c.filter (5≤ ·)).card:=le_trans hoc2 (_ar hc2)
 have hno_b6 : b.count 2≠ 6:=fun hb6 => by
   have hc5_b:=_aw (m:=b)
   have heb_s : d - 2 * b.card=s:=by clear * - heb_ec hBC_e hnot_s12;omega
   have hb3_3 : b.count 3≤ 3:=by clear * - hnh1 hb3_4 hnot_s12;omega
   by_cases h32 : 2≤ b.count 3
   · have h40 : b.count 4=0:=by clear * - hnh3 h32;omega
     have h3b : 3≤ b.count 3:=by clear * - hb_dec h2b_le heb_s hnot_s12 hB_lo hs9 hb6 h40 hb3_3;omega
     have h5b : 1≤ b.count 5:=by clear * - hc5_b hb_dec h2b_le heb_s hnot_s12 hB_lo hs9 hb6 h40 h3b hb3_3;omega
     exact hfb ⟨h3b,count_pos.mp h5b,by clear * - hb6;omega,hnot_s12.2.2.2⟩
   · clear * - hb_dec h2b_le heb_s hnot_s12 hB_lo hs9 hb6 h32 hbo_le;omega
 have hno_c6 : c.count 2≠ 6:=fun hc6 => by
   have hc5_c:=_aw (m:=c)
   have hec_s : d - 2 * c.card=s:=by clear * - heb_ec hBC_e hnot_s12;omega
   have hc3_3 : c.count 3≤ 3:=by clear * - hnh2 hc3_4 hnot_s12;omega
   by_cases h32 : 2≤ c.count 3
   · have h40 : c.count 4=0:=by clear * - hnh4 h32;omega
     have h3c : 3≤ c.count 3:=by clear * - hc_dec h2c_le hec_s hnot_s12 hC_lo hs9 hc6 h40 hc3_3;omega
     have h5c : 1≤ c.count 5:=by clear * - hc5_c hc_dec h2c_le hec_s hnot_s12 hC_lo hs9 hc6 h40 h3c hc3_3;omega
     exact hfc ⟨h3c,count_pos.mp h5c,by clear * - hc6;omega,hnot_s12.2.2.1⟩
   · clear * - hc_dec h2c_le hec_s hnot_s12 hC_lo hs9 hc6 h32 hco_le;omega
 have hb2_78 : 7≤ b.count 2:=by clear * - hnot_s12 hno_b6;omega
 have hc2_78 : 7≤ c.count 2:=by clear * - hnot_s12 hno_c6;omega
 have hs9_B11 : s=9∧b.card=11∧c.card=11:=by
   have heb_s : d - 2 * b.card=s:=by clear * - heb_ec hBC_e hnot_s12;omega
   have hb3_3 : b.count 3≤ 3:=by clear * - hnh1 hb3_4 hc2_78;omega
   by_contra hne
   have hb7 : b.count 2=7:=by
     by_contra hnb7;have hb8 : b.count 2=8:=by clear * - hb2_78 hb2_8 hnb7;omega
     rcases hwB_bound 5 (by decide) (by clear * - hb8;omega) with ⟨kB',hkB',hlB',hwB',_⟩
     have hEbr'_le : (b_rem'.sum - 2 * b_rem'.card)+1≤ s:=by
       clear * - hbn'_c hbn'_s h3br' heb_s h2b_le hu13;omega
     have hB_fail : (4 * b.count 2 - 12)+5 * (b_rem'.card - 1 - kB')+10 < 2 * b.card+s:=by
       clear * - hC_cb hwB' h2pec h12_cb hcn'_c hcn'_s h3cr' h2c_le hp8 hv13 hv23 hu13;omega
     clear * - hB_fail hkB' hlB' hEbr'_le hbn'_c hB_lo hnot_s12 hs9 hb8 hne;omega
   have hB12 : 12≤ b.card:=by clear * - hne hB_lo hnot_s12 hs9;omega
   have hc5_b:=_aw (m:=b)
   by_cases h32 : 2≤ b.count 3
   · have h40 : b.count 4=0:=by clear * - hnh3 h32;omega
     have h3b : 3≤ b.count 3:=by clear * - hb_dec h2b_le heb_s hnot_s12 hB_lo hB12 hs9 hb7 h40 hb3_3;omega
     have h5b : 1≤ b.count 5:=by clear * - hc5_b hb_dec h2b_le heb_s hnot_s12 hB_lo hB12 hs9 hb7 h40 h3b hb3_3;omega
     exact hfb ⟨h3b,count_pos.mp h5b,by clear * - hb7;omega,by clear * - hc2_78;omega⟩
   · have hs10 : s≤ 10:=by clear * - hb_dec h2b_le heb_s hnot_s12 hB_lo hB12 hs9 hb7 h32 hbo_le;omega
     have h4pos : 1≤ b.count 4:=by clear * - hb_dec h2b_le heb_s hnot_s12 hB_lo hB12 hs9 hb7 h32;omega
     have hc7 : c.count 2=7:=by
       by_contra hne2;have hc8 : c.count 2=8:=by clear * - hc2_78 hc2_8 hne2;omega
       rcases hwC_bound 5 (by decide) (by clear * - hc8;omega) with ⟨kC,hkC,hlC,hwC,_⟩
       have hEcr_le : (c_rem.sum - 2 * c_rem.card)+1≤ s:=by
         clear * - hcn_c hcn_s h3cr heb_ec hBC_e hnot_s12 h2c_le hv13;omega
       have hC_fail : (4 * c.count 2 - 12)+5 * (c_rem.card - 1 - kC)+10 < 2 * c.card+s:=by
         clear * - hC_bc hwC h2peb h12_bc hbn_c hbn_s h3br h2b_le hp8 hu13 hu23 hv13;omega
       clear * - hC_fail hkC hlC hEcr_le hcn_c hB_lo hB12 hnot_s12 hs9 hs10 hc8;omega
     exact ht4b ⟨hs10,hnot_s12.2.1,hb7,hc7,count_pos.mp h4pos⟩
 have hd31 : d=31:=by clear * - hs9_B11 hd hcard;omega
 have h2p22 : 2 * p≤ 22:=by clear * - hs9_B11 hcard hpq;omega
 have hbr_e : (b_rem.sum - 2 * b_rem.card)+u₁ + u₂ = 13:=by
   clear * - hbn_c hbn_s h3br hd31 hs9_B11;omega
 have hcr'_e : (c_rem'.sum - 2 * c_rem'.card)+v₁ + v₂ = 13:=by
   clear * - hcn'_c hcn'_s h3cr' hd31 hs9_B11;omega
 have h4_nb : b.count 4=0:=by
   by_contra h4p
   by_cases h : b.count 2=7∧c.count 2=7
   · exact ht4b ⟨by clear * - hs9_B11;omega,hnot_s12.2.1,h.1,h.2,count_pos.mp (by clear * - h4p;omega)⟩
   · have h4_le_b : 4 ∈ b:=count_pos.mp (by clear * - h4p;omega)
     have hb7_or_c8 : b.count 2=8∨c.count 2=8:=by clear * - hb2_78 hb2_8 hc2_78 hc2_8 h;omega
     rcases hb7_or_c8 with hb8 | hc8
     · have hodd_b : (b.filter (fun n => n % 2=1)).card % 2=1:=by
         rw [_Y,hbsum,hd31]
       have h3_odd : 3≤ (b.filter (fun n => n % 2=1)).card:=by clear * - hob2 hodd_b;omega
       have hsub : 4::ₘb.filter (fun n => n % 2=1)≤ b.filter (· ≠ 2):=by
         rw [le_iff_count];intro x;simp only [count_cons,count_filter]
         by_cases hx4 : x=4
         · subst hx4;simp;exact count_pos.mpr h4_le_b
         · by_cases hx1 : x % 2=1
           · have hx2 : x≠ 2:=by clear * - hx1;omega
             simp [hx4,hx1,hx2]
           · simp [hx4,hx1]
       have hc:=card_le_card hsub;simp only [card_cons] at hc
       have hbn0 : (b.filter (· ≠ 2)).card+b.count 2=b.card:=by
         have:=congrArg Multiset.card (_b (m:=b) 2);simp only [card_add,card_replicate] at this;exact this
       clear * - hc h3_odd hbn0 hb8 hs9_B11;omega
     · have hu2_eq3 : u₂ = 3:=by
         clear * - hC_bc h12_bc hbr_e h2p22 hc8 hp8 hu13 hu23 hv13 hu2o;omega
       have h3_b : 3≤ b.count 3:=by
         have hodd_b : (b.filter (fun n => n % 2=1)).card % 2=1:=by
           rw [_Y,hbsum,hd31]
         have h3_odd : 3≤ (b.filter (fun n => n % 2=1)).card:=by clear * - hob2 hodd_b;omega
         have hle : b.filter (fun n => n % 2=1)≤ Multiset.replicate (b.count 3) 3:=by
           rw [le_iff_count];intro x;simp only [count_filter,count_replicate]
           by_cases hx1 : x % 2=1
           · simp only [if_pos hx1]
             by_cases hxm : x ∈ b
             · have hle3:=hu2_max x hxm hx1;have hx2:=hb2 x hxm
               have hx3 : x=3:=by clear * - hle3 hx2 hx1 hu2_eq3;omega
               simp [hx3]
             · simp [count_eq_zero.mpr hxm]
           · simp [hx1]
         have hc:=card_le_card hle;simp only [card_replicate] at hc;clear * - hc h3_odd;omega
       exact hnh3 ⟨by clear * - h3_b;omega,by clear * - h4p;omega⟩
 by_cases hc7 : c.count 2=7
 · by_cases hc4_0 : c.count 4=0
   · have h8:=_b6 hs9_B11.2.2 (by clear * - hcsum hd31;omega) hc7 hc4_0 hc2 hoc2 hv1o
     rw [← hcr_def] at h8;clear * - hC_bc h12_bc h8 hbr_e h2p22 hc7 hp8 hu13 hu23 hv13;omega
   · have hb8 : b.count 2=8:=by
       by_contra hnb8;exact ht4c ⟨by clear * - hs9_B11;omega,hnot_s12.2.1,by clear * - hb2_78 hb2_8 hnb8;omega,hc7,count_pos.mp (by clear * - hc4_0;omega)⟩
     have hv2_eq3 : v₂ = 3:=by
       clear * - hC_cb h12_cb hcr'_e h2p22 hb8 hp8 hv13 hv23 hu13 hv2o;omega
     have hodd_c : (c.filter (fun n => n % 2=1)).card % 2=1:=by
       rw [_Y,hcsum,hd31]
     have h3_odd : 3≤ (c.filter (fun n => n % 2=1)).card:=by clear * - hoc2 hodd_c;omega
     have h3_c : 3≤ c.count 3:=by
       have hle : c.filter (fun n => n % 2=1)≤ Multiset.replicate (c.count 3) 3:=by
         rw [le_iff_count];intro x;simp only [count_filter,count_replicate]
         by_cases hx1 : x % 2=1
         · simp only [if_pos hx1]
           by_cases hxm : x ∈ c
           · have hle3:=hv2_max x hxm hx1;have hx2:=hc2 x hxm
             have hx3 : x=3:=by clear * - hle3 hx2 hx1 hv2_eq3;omega
             simp [hx3]
           · simp [count_eq_zero.mpr hxm]
         · simp [hx1]
       have hc:=card_le_card hle;simp only [card_replicate] at hc;clear * - hc h3_odd;omega
     exact hnh4 ⟨by clear * - h3_c;omega,by clear * - hc4_0;omega⟩
 · have hc8 : c.count 2=8:=by clear * - hc2_78 hc2_8 hc7;omega
   have hu2_eq3 : u₂ = 3:=by
     clear * - hC_bc h12_bc hbr_e h2p22 hc8 hp8 hu13 hu23 hv13 hu2o;omega
   have hb7 : b.count 2=7:=by
     by_contra hnb7;have hb8 : b.count 2=8:=by clear * - hb2_78 hb2_8 hnb7;omega
     have hodd_b : (b.filter (fun n => n % 2=1)).card % 2=1:=by
       rw [_Y,hbsum,hd31]
     have h3_odd : 3≤ (b.filter (fun n => n % 2=1)).card:=by clear * - hob2 hodd_b;omega
     have h3_b : 3≤ b.count 3:=by
       have hle : b.filter (fun n => n % 2=1)≤ Multiset.replicate (b.count 3) 3:=by
         rw [le_iff_count];intro x;simp only [count_filter,count_replicate]
         by_cases hx1 : x % 2=1
         · simp only [if_pos hx1]
           by_cases hxm : x ∈ b
           · have hle3:=hu2_max x hxm hx1;have hx2:=hb2 x hxm
             have hx3 : x=3:=by clear * - hle3 hx2 hx1 hu2_eq3;omega
             simp [hx3]
           · simp [count_eq_zero.mpr hxm]
         · simp [hx1]
       have hc:=card_le_card hle;simp only [card_replicate] at hc;clear * - hc h3_odd;omega
     have h5p0 : (b.filter (5≤ ·)).card=0:=by clear * - hb_dec h3_b hb8 hs9_B11;omega
     have h5s0 : ((b.filter (5≤ ·)).map (· - 5)).sum=0:=by
       rw [Multiset.card_eq_zero.mp h5p0,Multiset.map_zero,sum_zero]
     clear * - hb_dec h5p0 h5s0 h3_b hb8 hs9_B11 hd31;omega
   have h8:=_b6 hs9_B11.2.1 (by clear * - hbsum hd31;omega) hb7 h4_nb hb2 hob2 hu1o
   rw [← hbr'_def] at h8;clear * - hC_cb h12_cb h8 hcr'_e h2p22 hb7 hp8 hv13 hv23 hu13;omega

private lemma _bl {d p q s : ℕ} {b c : Multiset ℕ}
   (hs9 : 9≤ s) (_hs29 : s≤ 29) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hb3_4 : b.count 3≤ 4) (hc3_4 : c.count 3≤ 4)
   (hb2_5 : 5≤ b.count 2) (hb2_8 : b.count 2≤ 8) (hc2_5 : 5≤ c.count 2) (hc2_8 : c.count 2≤ 8)
   (hob2 : 2≤ (b.filter (fun n => n % 2=1)).card) (hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card)
   (hnh1 : ¬ (b.count 3=4∧6≤ c.count 2)) (hnh2 : ¬ (c.count 3=4∧6≤ b.count 2))
   (hnh3 : ¬ (2≤ b.count 3∧1≤ b.count 4)) (hnh4 : ¬ (2≤ c.count 3∧1≤ c.count 4))
   (hnp8b : ¬ (p=8∧2≤ b.count 3∧1≤ b.count 5∧6≤ c.count 2))
   (hnp8c : ¬ (p=8∧2≤ c.count 3∧1≤ c.count 5∧6≤ b.count 2)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2
 have hC_lo : s+2≤ c.card:=by clear * - hB_lo hBC;omega
 have hs16 : s≤ 16:=by clear * - hb_dec hc_dec hd hcard hB_lo hBC h2b_le h2c_le hb2_8 hc2_8 hb3_4 hc3_4;omega
 by_cases hfb : 3≤ b.count 3∧5 ∈ b∧6≤ b.count 2∧6≤ c.count 2
 · have hp9 : 9≤ p:=by
     by_contra hlt;exact hnp8b ⟨by clear * - hp8 hlt;omega,by clear * - hfb;omega,count_pos.mpr hfb.2.1,hfb.2.2.2⟩
   exact _aA hs9 hs16 hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2
     hfb.2.2.1 hb2_8 hfb.2.2.2 hc2_8 hb3_4 hc3_4 hfb.1 hfb.2.1 hp9 hB_lo hC_lo
 · by_cases hfc : 3≤ c.count 3∧5 ∈ c∧6≤ c.count 2∧6≤ b.count 2
   · have hp9 : 9≤ p:=by
       by_contra hlt;exact hnp8c ⟨by clear * - hp8 hlt;omega,by clear * - hfc;omega,count_pos.mpr hfc.2.1,hfc.2.2.2⟩
     exact _N (_aA hs9 hs16 hp8 hpq hd (by clear * - hcard;omega) hcsum hbsum hbgcd hc2 hb2
       hfc.2.2.1 hc2_8 hfc.2.2.2 hb2_8 hc3_4 hb3_4 hfc.1 hfc.2.1 hp9 hC_lo hB_lo)
   · by_cases ht4b : s≤ 10∧b.card=c.card∧b.count 2=7∧c.count 2=7∧4 ∈ b
     · exact _aG hs9 ht4b.1 hp8 hpq hd hB_lo hcard hbsum hcsum hcgcd hb2 hc2
         hob2 ht4b.2.1 ht4b.2.2.1 ht4b.2.2.2.1 ht4b.2.2.2.2 hnh3
     · by_cases ht4c : s≤ 10∧b.card=c.card∧b.count 2=7∧c.count 2=7∧4 ∈ c
       · exact _N (_aG hs9 ht4c.1 hp8 hpq hd hC_lo (by clear * - hcard;omega) hcsum hbsum hbgcd hc2 hb2
           hoc2 ht4c.2.1.symm ht4c.2.2.2.1 ht4c.2.2.1 ht4c.2.2.2.2 hnh4)
       · rcases _ai hb2 hob2 with ⟨u₁,u₂,hu1o,hu13,hu2o,hu23,hu12_le,hu12_sub,hu1_min,hu2_max⟩;rcases _ai hc2 hoc2 with ⟨v₁,v₂,hv1o,hv13,hv2o,hv23,hv12_le,hv12_sub,hv1_min,hv2_max⟩
         have hv1_c : v₁ ∈ c:=mem_of_le hv12_sub (by simp)
         have hu1_b : u₁ ∈ b:=mem_of_le hu12_sub (by simp)
         let b_n2:=b.filter (· ≠ 2);let c_n2:=c.filter (· ≠ 2);have hsp_b : b_n2+Multiset.replicate (b.count 2) 2=b:=_b 2;have hsp_c : c_n2+Multiset.replicate (c.count 2) 2=c:=_b 2
         have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0≤ b_n2:=by
           have h0:=filter_le_filter (· ≠ 2) hu12_sub
           rw [filter_cons_of_pos _ (by clear * - hu13;omega),filter_cons_of_pos _ (by clear * - hu23;omega),filter_zero] at h0;exact h0
         have hv12_cn2 : v₁ ::ₘ v₂ ::ₘ 0≤ c_n2:=by
           have h0:=filter_le_filter (· ≠ 2) hv12_sub
           rw [filter_cons_of_pos _ (by clear * - hv13;omega),filter_cons_of_pos _ (by clear * - hv23;omega),filter_zero] at h0;exact h0
         let b_rem:=b_n2 - (u₁ ::ₘ u₂ ::ₘ 0);let c_rem:=c_n2.erase v₁;let c_rem':=c_n2 - (v₁ ::ₘ v₂ ::ₘ 0);let b_rem':=b_n2.erase u₁;have hbr_eq : b_rem+(u₁ ::ₘ u₂ ::ₘ 0)=b_n2:=tsub_add_cancel_of_le hu12_bn2
         have hcr_eq : v₁ ::ₘ c_rem=c_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hv1_c,by clear * - hv13;omega⟩)
         have hcr'_eq : c_rem'+(v₁ ::ₘ v₂ ::ₘ 0)=c_n2:=tsub_add_cancel_of_le hv12_cn2
         have hbr'_eq : u₁ ::ₘ b_rem'=b_n2:=cons_erase (Multiset.mem_filter.mpr ⟨hu1_b,by clear * - hu13;omega⟩)
         have hbn_c : b_rem.card+2+b.count 2=b.card:=by
           have hA:=congrArg Multiset.card hbr_eq;have hB:=congrArg Multiset.card hsp_b;simp only [card_add,card_cons,card_zero,card_replicate] at hA hB;clear * - hA hB;omega
         have hbn_s : b_rem.sum+u₁ + u₂ + 2 * b.count 2=d:=by
           have hA:=congrArg Multiset.sum hbr_eq;have hB:=congrArg Multiset.sum hsp_b;simp only [sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,hbsum] at hA hB;clear * - hA hB;omega
         have hcn_c : c_rem.card+1+c.count 2=c.card:=by
           have hA:=congrArg Multiset.card hcr_eq;have hB:=congrArg Multiset.card hsp_c;simp only [card_cons,card_add,card_replicate] at hA hB;clear * - hA hB;omega
         have hcn_s : c_rem.sum+v₁ + 2 * c.count 2=d:=by
           have hA:=congrArg Multiset.sum hcr_eq;have hB:=congrArg Multiset.sum hsp_c;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,hcsum] at hA hB;clear * - hA hB;omega
         have hcn'_c : c_rem'.card+2+c.count 2=c.card:=by
           have hA:=congrArg Multiset.card hcr'_eq;have hB:=congrArg Multiset.card hsp_c;simp only [card_add,card_cons,card_zero,card_replicate] at hA hB;clear * - hA hB;omega
         have hcn'_s : c_rem'.sum+v₁ + v₂ + 2 * c.count 2=d:=by
           have hA:=congrArg Multiset.sum hcr'_eq;have hB:=congrArg Multiset.sum hsp_c;simp only [sum_add,sum_cons,sum_zero,sum_replicate,smul_eq_mul,hcsum] at hA hB;clear * - hA hB;omega
         have hbn'_c : b_rem'.card+1+b.count 2=b.card:=by
           have hA:=congrArg Multiset.card hbr'_eq;have hB:=congrArg Multiset.card hsp_b;simp only [card_cons,card_add,card_replicate] at hA hB;clear * - hA hB;omega
         have hbn'_s : b_rem'.sum+u₁ + 2 * b.count 2=d:=by
           have hA:=congrArg Multiset.sum hbr'_eq;have hB:=congrArg Multiset.sum hsp_b;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,hbsum] at hA hB;clear * - hA hB;omega
         have hbr_ge3 : ∀ x ∈ b_rem,3≤ x:=fun x hx => by
           rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;clear * - this hne;omega
         have hcr_ge3 : ∀ y ∈ c_rem,3≤ y:=fun y hy => by
           rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;clear * - this hne;omega
         have hcr'_ge3 : ∀ y ∈ c_rem',3≤ y:=fun y hy => by
           rcases Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hy) with ⟨hyc,hne⟩;have:=hc2 y hyc;clear * - this hne;omega
         have hbr'_ge3 : ∀ x ∈ b_rem',3≤ x:=fun x hx => by
           rcases Multiset.mem_filter.mp (mem_of_mem_erase hx) with ⟨hxb,hne⟩;have:=hb2 x hxb;clear * - this hne;omega
         have hEc_pos : 2 * c.card+1≤ d:=hcsum ▸ _w hc2 hcgcd;have hEb_pos : 2 * b.card+1≤ d:=hbsum ▸ _w hb2 hbgcd
         have h12_bc : u₁ ≤ 2 * p - 4+v₁ ∧ 4+v₁ ≤ 2 * p - 8+u₁ := by
           refine ⟨?_,?_⟩
           · by_contra hlt
             have hu1_big : 2 * p+1≤ u₁ := by clear * - hlt hv13 hu1o;omega
             have h4br : 4 * b_rem.card≤ b_rem.sum:=_a (fun x hx => by
               have hx3:=hbr_ge3 x hx;by_contra h3lt;have hx3e : x=3:=by clear * - hx3 h3lt;omega
               have:=hu1_min x (Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx)).1 (by clear * - hx3e;omega)
               clear * - this hu1_big hp8 hx3e;omega)
             clear_value b_rem c_rem c_rem' b_rem' b_n2 c_n2
             clear * - hu1_big hu12_le h4br hbn_c hbn_s h2b_le h2c_le hEc_pos hd hcard hB_lo hBC hp8 hpq hs9 hs16 hb2_8;omega
           · by_contra hlt
             have hv1_big : 2 * p - 7≤ v₁ := by clear * - hlt hu13 hv1o hp8;omega
             have h4cr' : 4 * c_rem'.card≤ c_rem'.sum:=_a (fun y hy => by
               have hy3:=hcr'_ge3 y hy;by_contra h3lt;have hy3e : y=3:=by clear * - hy3 h3lt;omega
               have:=hv1_min y (Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hy)).1 (by clear * - hy3e;omega)
               clear * - this hv1_big hp8 hy3e;omega)
             have hB_eb : 2 * b.card≤ (d - 2 * b.card)+2 * b.count 2+4:=by clear * - hb_dec hb3_4 h2b_le;omega
             clear_value b_rem c_rem c_rem' b_rem' b_n2 c_n2
             clear * - hv1_big hv12_le h4cr' hcn'_c hcn'_s hB_eb h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs16 hb2_8 hc2_8;omega
         have h12_cb : v₁ ≤ 2 * p - 4+u₁ ∧ 4+u₁ ≤ 2 * p - 8+v₁ := by
           refine ⟨?_,?_⟩
           · by_contra hlt
             have hv1_big : 2 * p+1≤ v₁ := by clear * - hlt hu13 hv1o;omega
             have h4cr' : 4 * c_rem'.card≤ c_rem'.sum:=_a (fun y hy => by
               have hy3:=hcr'_ge3 y hy;by_contra h3lt;have hy3e : y=3:=by clear * - hy3 h3lt;omega
               have:=hv1_min y (Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hy)).1 (by clear * - hy3e;omega)
               clear * - this hv1_big hp8 hy3e;omega)
             clear_value b_rem c_rem c_rem' b_rem' b_n2 c_n2
             clear * - hv1_big hv12_le h4cr' hcn'_c hcn'_s h2b_le h2c_le hEb_pos hd hcard hB_lo hBC hp8 hpq hs9 hs16 hc2_8;omega
           · by_contra hlt
             have hu1_big : 2 * p - 7≤ u₁ := by clear * - hlt hv13 hu1o hp8;omega
             have h4br : 4 * b_rem.card≤ b_rem.sum:=_a (fun x hx => by
               have hx3:=hbr_ge3 x hx;by_contra h3lt;have hx3e : x=3:=by clear * - hx3 h3lt;omega
               have:=hu1_min x (Multiset.mem_filter.mp (mem_of_le (sub_le_self _ _) hx)).1 (by clear * - hx3e;omega)
               clear * - this hu1_big hp8 hx3e;omega)
             have hC_ec : 2 * c.card≤ (d - 2 * c.card)+2 * c.count 2+4:=by clear * - hc_dec hc3_4 h2c_le;omega
             clear_value b_rem c_rem c_rem' b_rem' b_n2 c_n2
             clear * - hu1_big hu12_le h4br hbn_c hbn_s hC_ec h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs16 hb2_8 hc2_8;omega
         have hsupB_bc : (2 * p - 4+v₁ - u₁)+(c_rem.sum - 2 * c_rem.card)≤ 4 * b.count 2+_h b_rem (4 * b.count 2+1) :=
           _aF hs9 hs16 hp8 hpq hd hB_lo hcard h2b_le h2c_le hEc_pos hb2_5 hu13 hu23 hv13 h12_bc.1
             hbn_c hbn_s hcn_c hcn_s hbr_ge3 hcr_ge3
         have hsupB_cb : (2 * p - 4+u₁ - v₁)+(b_rem'.sum - 2 * b_rem'.card)≤ 4 * c.count 2+_h c_rem' (4 * c.count 2+1) :=
           _aF hs9 hs16 hp8 hpq hd hC_lo (by clear * - hcard;omega) h2c_le h2b_le hEb_pos hc2_5 hv13 hv23 hu13 h12_cb.1
             hcn'_c hcn'_s hbn'_c hbn'_s hcr'_ge3 hbr'_ge3
         by_cases hC_bc : (2 * p - 8+u₁ - v₁)+(b_rem.sum - 2 * b_rem.card)≤ (4 * c.count 2 - 12)+_h c_rem (4 * c.count 2 - 15)
         · exact _a9 (by clear * - hp8;omega) (by clear * - hp8 hpq;omega) hd hcard hbsum hcsum hb2 hc2
             hu1o hu13 hu2o hu23 hv1o hv13 hu12_sub hv1_c (by clear * - hb2_5;omega) (by clear * - hc2_5;omega) h12_bc.1 h12_bc.2
             (by dsimp only;exact hsupB_bc) (by dsimp only;exact hC_bc)
         · by_cases hC_cb : (2 * p - 8+v₁ - u₁)+(c_rem'.sum - 2 * c_rem'.card)≤ (4 * b.count 2 - 12)+_h b_rem' (4 * b.count 2 - 15)
           · exact _N (_a9 (by clear * - hp8;omega) (by clear * - hp8 hpq;omega) hd (by clear * - hcard;omega) hcsum hbsum hc2 hb2
               hv1o hv13 hv2o hv23 hu1o hu13 hv12_sub hu1_b (by clear * - hc2_5;omega) (by clear * - hb2_5;omega) h12_cb.1 h12_cb.2
               (by dsimp only;exact hsupB_cb) (by dsimp only;exact hC_cb))
           · exact False.elim (_b8 hs9 hs16 hp8 hpq hd hB_lo hC_lo hBC hcard hbsum hcsum hb2 hc2
               hb3_4 hc3_4 hb2_5 hb2_8 hc2_5 hc2_8 hob2 hoc2 hnh1 hnh2 hnh3 hnh4 hfb hfc ht4b ht4c
               hu1o hu13 hu2o hu23 hu2_max hv1o hv13 hv2o hv23 hv2_max rfl rfl
               hbn_c hbn_s hcn_c hcn_s hcn'_c hcn'_s hbn'_c hbn'_s hbr_ge3 hcr_ge3 hcr'_ge3 hbr'_ge3
               h12_bc h12_cb hC_bc hC_cb)

private lemma _by {d p q s : ℕ} {b c : Multiset ℕ}
   (hs9 : 9≤ s) (hs29 : s≤ 29) (hp8 : 8≤ p) (hpq : p≤ q) (hd : p+q+s=d)
   (hB_lo : s+2≤ b.card) (hBC : b.card≤ c.card)
   (hcard : b.card+c.card=p+q)
   (hbsum : b.sum=d) (hcsum : c.sum=d)
   (hbgcd : b.gcd=1) (hcgcd : c.gcd=1)
   (hb2 : ∀ x ∈ b,2≤ x) (hc2 : ∀ y ∈ c,2≤ y)
   (hnot_o11 : ¬ ((b.filter (fun n => n % 2=1)).card=1∧(c.filter (fun n => n % 2=1)).card=1))
   (hnot_1t : p < q→ ¬ ((p - 1≤ b.count 2∧p≤ c.count 2)∨(p - 1≤ c.count 2∧p≤ b.count 2)))
   (hb3_4 : b.count 3≤ 4) (hc3_4 : c.count 3≤ 4)
   (hb2_5 : 5≤ b.count 2) (hc2_5 : 5≤ c.count 2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_dec:=_R hb2;rw [hbsum] at hb_dec;have hc_dec:=_R hc2;rw [hcsum] at hc_dec;have h2b_le : 2 * b.card≤ d:=hbsum ▸ _a hb2;have h2c_le : 2 * c.card≤ d:=hcsum ▸ _a hc2
 have hC_lo : s+2≤ c.card:=by omega
 have hEc_le_s : d - 2 * c.card≤ s:=by clear * - hd hcard hBC h2b_le h2c_le;omega
 have hnot_1t_swap : p < q→ ¬ ((p - 1≤ c.count 2∧p≤ b.count 2)∨(p - 1≤ b.count 2∧p≤ c.count 2)) :=
   fun hlt h => hnot_1t hlt (Or.symm h)
 have hEc_pos : 2 * c.card+1≤ d:=hcsum ▸ _w hc2 hcgcd
 have hEc_le_s' : ∀ ec,ec+2 * c.card=d→ ec≤ s :=
   fun ec hec => by clear * - hd hcard hBC h2b_le hec;omega
 have hEb_le : ∀ eb,eb+2 * b.card=d→ eb+1≤ 2 * s :=
   fun eb heb => by clear * - hd hcard hEc_pos heb;omega
 have hB_e : ∀ eb,eb+2 * b.card=d→ 2 * b.card≤ eb+2 * b.count 2+4∧b.count 3+2 * b.count 4≤ eb :=
   fun eb heb => by clear * - hb_dec hb3_4 heb;omega
 have hC_e : ∀ ec,ec+2 * c.card=d→ 2 * c.card≤ ec+2 * c.count 2+4∧c.count 3+2 * c.count 4≤ ec :=
   fun ec hec => by clear * - hc_dec hc3_4 hec;omega

 by_cases h1 : b.count 3=4∧6≤ c.count 2
 · by_cases hb6 : 6≤ b.count 2
   · exact _D (u:=3) (K3:=3) (K4:=0) (K5:=0) (LX:=12) (KB:=13) (KC:=11)
       hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - h1;omega))
       (by simp;clear * - h1;omega) (by simp) (by simp)
       (by clear * - hb6;omega) (by clear * - h1;omega) (by clear * - hp8;omega) (by clear * - hb6;omega) (by clear * - h1;omega)
       (fun X hlo hhi => _aL (by clear * - hb6;omega) (by decide) hlo (by clear * - hhi;omega))
       (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
         have ⟨hB1,hB2⟩:=hB_e eb heb
         have hB2' : 4≤ eb:=by clear * - hB2 h1;omega
         have hEb:=hEb_le eb heb
         ⟨fun _ => by clear * - hB1 hB2' hEb hEbl hlB hB_lo hs9 hs29 hb6;omega,
          fun _ => by clear * - hB1 hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb6;omega⟩)
       (fun _ ec lC kC _ hec _ hlC hkC hle =>
         have hC1:=(hC_e ec hec).1;have hEc:=hEc_le_s' ec hec
         by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 h1;omega)
   · have hb5 : b.count 2=5:=by clear * - hb2_5 hb6;omega
     exact _D (u:=3) (K3:=3) (K4:=0) (K5:=0) (LX:=12) (KB:=9) (KC:=11)
       hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - h1;omega))
       (by simp;clear * - h1;omega) (by simp) (by simp)
       (by clear * - hb5;omega) (by clear * - h1;omega) (by clear * - hp8;omega) (by clear * - hb5;omega) (by clear * - h1;omega)
       (fun X hlo hhi => _aL (by clear * - hb5;omega) (by decide) hlo (by clear * - hhi;omega))
       (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
         have ⟨hB1,hB2⟩:=hB_e eb heb
         have hB2' : 4≤ eb:=by clear * - hB2 h1;omega
         have hEb:=hEb_le eb heb
         ⟨fun _ => by clear * - hB1 hB2' hEb hEbl hlB hB_lo hs9 hs29 hb5;omega,
          fun _ => by clear * - hB1 hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb5;omega⟩)
       (fun _ ec lC kC _ hec _ hlC hkC hle =>
         have hC1:=(hC_e ec hec).1;have hEc:=hEc_le_s' ec hec
         by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 h1;omega)

 · by_cases h2 : c.count 3=4∧6≤ b.count 2
   · exact _N (_D (u:=3) (K3:=3) (K4:=0) (K5:=0) (LX:=12) (KB:=9) (KC:=11)
       hp8 hpq hd (by clear * - hcard;omega) hcsum hbsum hbgcd hc2 hb2 (by decide) (by decide) (count_pos.mp (by clear * - h2;omega))
       (by simp;clear * - h2;omega) (by simp) (by simp)
       (by clear * - hc2_5;omega) (by clear * - h2;omega) (by clear * - hp8;omega) (by clear * - hc2_5;omega) (by clear * - h2;omega)
       (fun X hlo hhi => _aL (by clear * - hc2_5;omega) (by decide) hlo (by clear * - hhi;omega))
       (fun ec _ Ec_l lC kC hec _ _ hEcl hlC hkC hle =>
         have ⟨hC1,hC2⟩:=hC_e ec hec
         have hC2' : 4≤ ec:=by clear * - hC2 h2;omega
         have hEc:=hEc_le_s' ec hec
         ⟨fun _ => by clear * - hC1 hC2' hEc hEcl hlC hC_lo hs9 hs29 hc2_5;omega,
          fun _ => by clear * - hC1 hC2' hEc hEcl hlC hkC hle hC_lo hs9 hs29 hc2_5;omega⟩)
       (fun ec eb lB kB hec heb hsum2 hlB hkB hle =>
         have hB1:=(hB_e eb heb).1
         have hEb : eb+4≤ 2 * s:=by have hC2:=(hC_e ec hec).2;clear * - hC2 h2 hsum2;omega
         by clear * - hB1 hEb hlB hkB hle hB_lo hs9 hs29 h2;omega))

   · by_cases h3 : 2≤ b.count 3∧1≤ b.count 4
     · exact _D (u:=3) (K3:=1) (K4:=1) (K5:=0) (LX:=8) (KB:=12) (KC:=6)
         hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (count_pos.mp (by clear * - h3;omega))
         (by simp;clear * - h3;omega) (by simp;clear * - h3;omega) (by simp)
         (by clear * - hb2_5;omega) (by clear * - hc2_5;omega) (by clear * - hp8;omega) (by clear * - hb2_5;omega) (by clear * - hc2_5;omega)
         (fun X hlo hhi => _ay (Or.inl ⟨by clear * - hb2_5;omega,le_rfl,le_rfl⟩) hlo (by clear * - hhi;omega))
         (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
           have ⟨hB1,hB2⟩:=hB_e eb heb
           have hB2' : 4≤ eb:=by clear * - hB2 h3;omega
           have hEb:=hEb_le eb heb
           ⟨fun _ => by clear * - hB1 hB2' hEb hEbl hlB hB_lo hs9 hs29 hb2_5;omega,
            fun _ => by clear * - hB1 hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_5;omega⟩)
         (fun _ ec lC kC _ hec _ hlC hkC hle =>
           have hC1:=(hC_e ec hec).1;have hEc:=hEc_le_s' ec hec
           by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_5;omega)

     · by_cases h4 : 2≤ c.count 3∧1≤ c.count 4
       · have hcall4 : ∀ KC : ℕ,KC+3≤ 4 * b.count 2 - 10 →
             (∀ ec eb lB kB,ec+2 * c.card=d→ eb+2 * b.card=d→ ec+eb=2 * s →
               lB+b.count 2+1=b.card →
               KC * kB+lB+1≤ eb+kB→ kB≤ lB →
               2 * b.card+s+2+5 * kB≤ 4 * b.count 2+5 * lB) →
             ∃ x y z : Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
               fullCycleType y=b∧fullCycleType z=c∧x * y * z=1∧Transitive x y z :=
           fun KC hKC hB => _N (_D (u:=3) (K3:=1) (K4:=1) (K5:=0) (LX:=8) (KB:=12) (KC:=KC)
             hp8 hpq hd (by clear * - hcard;omega) hcsum hbsum hbgcd hc2 hb2 (by decide) (by decide) (count_pos.mp (by clear * - h4;omega))
             (by simp;clear * - h4;omega) (by simp;clear * - h4;omega) (by simp)
             (by clear * - hc2_5;omega) (by clear * - hb2_5;omega) (by clear * - hp8;omega) (by clear * - hc2_5;omega) hKC
             (fun X hlo hhi => _ay (Or.inl ⟨by clear * - hc2_5;omega,le_rfl,le_rfl⟩) hlo (by clear * - hhi;omega))
             (fun ec _ Ec_l lC kC hec _ _ hEcl hlC hkC hle =>
               have ⟨hC1,hC2⟩:=hC_e ec hec
               have hC2' : 4≤ ec:=by clear * - hC2 h4;omega
               have hEc:=hEc_le_s' ec hec
               ⟨fun _ => by clear * - hC1 hC2' hEc hEcl hlC hC_lo hs9 hs29 hc2_5;omega,
                fun _ => by clear * - hC1 hC2' hEc hEcl hlC hkC hle hC_lo hs9 hs29 hc2_5;omega⟩)
             hB)
         by_cases hb8 : 8≤ b.count 2
         · exact hcall4 18 (by clear * - hb8;omega) (fun ec eb lB kB hec heb hsum2 hlB hkB hle =>
             have hB1:=(hB_e eb heb).1
             have hEb : eb+4≤ 2 * s:=by have hC2:=(hC_e ec hec).2;clear * - hC2 h4 hsum2;omega
             by clear * - hB1 hEb hlB hkB hle hB_lo hs9 hs29 hb8;omega)
         · by_cases hb7 : b.count 2=7
           · exact hcall4 14 (by clear * - hb7;omega) (fun ec eb lB kB hec heb hsum2 hlB hkB hle =>
               have hB1:=(hB_e eb heb).1
               have hEb : eb+4≤ 2 * s:=by have hC2:=(hC_e ec hec).2;clear * - hC2 h4 hsum2;omega
               by clear * - hB1 hEb hlB hkB hle hB_lo hs9 hs29 hb7;omega)
           · by_cases hb6 : b.count 2=6
             · exact hcall4 10 (by clear * - hb6;omega) (fun ec eb lB kB hec heb hsum2 hlB hkB hle =>
                 have hB1:=(hB_e eb heb).1
                 have hEb : eb+4≤ 2 * s:=by have hC2:=(hC_e ec hec).2;clear * - hC2 h4 hsum2;omega
                 by clear * - hB1 hEb hlB hkB hle hB_lo hs9 hs29 hb6;omega)
             · have hb5 : b.count 2=5:=by clear * - hb2_5 hb8 hb7 hb6;omega
               exact hcall4 6 (by clear * - hb5;omega) (fun ec eb lB kB hec heb hsum2 hlB hkB hle =>
                 have hB1:=(hB_e eb heb).1
                 have hEb : eb+4≤ 2 * s:=by have hC2:=(hC_e ec hec).2;clear * - hC2 h4 hsum2;omega
                 by clear * - hB1 hEb hlB hkB hle hB_lo hs9 hs29 hb5;omega)

       · by_cases hp8_b : p=8∧2≤ b.count 3∧1≤ b.count 5∧6≤ c.count 2
         · rcases hp8_b with ⟨rfl,hb3_2,hb5_1,hc2_6⟩
           exact _bj (by omega) hd hcard hbsum hcsum hb2 hc2 (by omega) hb3_2 hb5_1 hc2_6
         · by_cases hp8_c : p=8∧2≤ c.count 3∧1≤ c.count 5∧6≤ b.count 2
           · rcases hp8_c with ⟨rfl,hc3_2,hc5_1,hb2_6⟩
             exact _N (_bj (by omega) hd (by omega) hcsum hbsum hc2 hb2 (by omega) hc3_2 hc5_1 hb2_6)
           ·
             by_cases hob2 : 2≤ (b.filter (fun n => n % 2=1)).card
             · by_cases hc2_9 : 9≤ c.count 2
               · exact _av hs9 hs29 hp8 hpq hd hB_lo hC_lo hcard hbsum hcsum hbgcd hcgcd hb2 hc2
                   hnot_1t hb3_4 hc3_4 hb2_5 hc2_5 hob2 (Or.inl ⟨hc2_9,Or.inl hBC⟩)
               · by_cases hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card
                 · by_cases hb2_9 : 9≤ b.count 2
                   · have hs16 : s≤ 16:=by clear * - hc_dec hd hcard hB_lo hBC h2b_le h2c_le hc2_9 hc3_4;omega
                     exact _N (_av hs9 hs29 hp8 hpq hd hC_lo hB_lo (by omega) hcsum hbsum hcgcd hbgcd hc2 hb2
                       hnot_1t_swap hc3_4 hb3_4 hc2_5 hb2_5 hoc2 (Or.inl ⟨hb2_9,Or.inr ⟨hs16,by clear * - hc2_9;omega⟩⟩))
                   · exact _bl hs9 hs29 hp8 hpq hd hB_lo hBC hcard hbsum hcsum hbgcd hcgcd hb2 hc2
                       hb3_4 hc3_4 hb2_5 (by clear * - hb2_9;omega) hc2_5 (by clear * - hc2_9;omega) hob2 hoc2 h1 h2 h3 h4 hp8_b hp8_c
                 ·
                   rcases _a7 hc2 hcgcd with ⟨v0,hv0o,hv03,hv0_c,_⟩
                   have hoc1 : (c.filter (fun n => n % 2=1)).card=1:=by
                     have hpos : 1≤ (c.filter (fun n => n % 2=1)).card :=
                       Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv0_c,by clear * - hv0o;omega⟩))
                     clear * - hoc2 hpos;omega
                   have hc2_6 : 6≤ c.count 2:=by
                     by_contra hlt
                     have hc5 : c.count 2=5:=by clear * - hc2_5 hlt;omega
                     let c_ev:=(c.filter (· ≠ 2)).erase v0
                     have hcev_eq : v0::ₘc_ev=c.filter (· ≠ 2):=cons_erase (Multiset.mem_filter.mpr ⟨hv0_c,by clear * - hv03;omega⟩)
                     have hsp_c : c.filter (· ≠ 2)+Multiset.replicate (c.count 2) 2=c:=_b 2
                     have hcev_no_odd : (c_ev.filter (fun y => y % 2=1)).card=0:=by
                       have h1:=congrArg (fun m => (m.filter (fun y => y % 2=1)).card) hcev_eq
                       rw [filter_cons_of_pos (p:=fun y => y % 2=1) c_ev (by clear * - hv0o;omega),card_cons] at h1
                       have h2 : ((c.filter (· ≠ 2)).filter (fun y => y % 2=1)).card=(c.filter (fun y => y % 2=1)).card:=by
                         conv_rhs => rw [← hsp_c]
                         rw [filter_add,card_add]
                         have hf2 : (Multiset.replicate (c.count 2) 2).filter (fun y => y % 2=1)=0 :=
                           filter_eq_nil.mpr (fun y hy => by rw [(mem_replicate.mp hy).2];decide)
                         rw [hf2];simp
                       clear * - h1 h2 hoc1;omega
                     have h4cev : 4 * c_ev.card≤ c_ev.sum:=_a (fun y hy => by
                       rcases Multiset.mem_filter.mp (mem_of_mem_erase hy) with ⟨hyc,hne2⟩
                       have hy2:=hc2 y hyc;by_contra h3lt;have hy3 : y=3:=by clear * - hy2 hne2 h3lt;omega
                       have hpos : 1≤ (c_ev.filter (fun z => z % 2=1)).card :=
                         Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hy,by clear * - hy3;omega⟩))
                       clear * - hpos hcev_no_odd;omega)
                     have hc1:=congrArg Multiset.card hcev_eq;have hc2':=congrArg Multiset.card hsp_c;have hs1:=congrArg Multiset.sum hcev_eq;have hs2':=congrArg Multiset.sum hsp_c;simp only [card_cons,card_add,card_replicate] at hc1 hc2';simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,hcsum] at hs1 hs2'
                     clear_value c_ev
                     clear * - h4cev hc1 hc2' hs1 hs2' hEc_le_s hC_lo hc5 hs9 hv03;omega
                   exact _av hs9 hs29 hp8 hpq hd hB_lo hC_lo hcard hbsum hcsum hbgcd hcgcd hb2 hc2
                     hnot_1t hb3_4 hc3_4 hb2_5 hc2_5 hob2 (Or.inr ⟨hoc1,hc2_6⟩)
             ·
               rcases _a7 hb2 hbgcd with ⟨u0,hu0o,_,hu0_b,_⟩
               have hob1 : (b.filter (fun n => n % 2=1)).card=1:=by
                 have hpos : 1≤ (b.filter (fun n => n % 2=1)).card :=
                   Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hu0_b,by clear * - hu0o;omega⟩))
                 clear * - hob2 hpos;omega
               have hoc2 : 2≤ (c.filter (fun n => n % 2=1)).card:=by
                 rcases _a7 hc2 hcgcd with ⟨v0,hv0o,_,hv0_c,_⟩
                 have hpos : 1≤ (c.filter (fun n => n % 2=1)).card :=
                   Multiset.card_pos.mpr (_d (Multiset.mem_filter.mpr ⟨hv0_c,by clear * - hv0o;omega⟩))
                 by_contra hlt;exact hnot_o11 ⟨hob1,by clear * - hpos hlt;omega⟩
               by_cases hb2_6 : 6≤ b.count 2
               · exact _N (_av hs9 hs29 hp8 hpq hd hC_lo hB_lo (by clear * - hcard;omega) hcsum hbsum hcgcd hbgcd hc2 hb2
                   hnot_1t_swap hc3_4 hb3_4 hc2_5 hb2_5 hoc2 (Or.inr ⟨hob1,hb2_6⟩))
               · exact _bk hs9 hs29 hp8 hpq hd hB_lo hBC hcard hbsum hcsum hbgcd hcgcd hb2 hc2
                   hnot_o11 hc3_4 (by clear * - hb2_5 hb2_6;omega) hob1

private lemma h2_r1_h2_r1_h3_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3:=by
 intro d hd10 a b c ha hb hc ha11 ha31 hab hbc hsum hc6 hr2 h2a hno1 h2b hc2_3 hb2_or_c2 hge4 hnot_o11 hp8_all hnot1t hb3_4 hc3_4 _ _ _ _
 have ha_ge5 : 5≤ a.card:=by omega
 rcases _bt ha ha_ge5 hr2 h2a with ⟨p,q,s,hp3,hpq,hs3,hacard,hpqs,ha_eq⟩
 have hs29 : s≤ 29:=by omega
 have hb2 : ∀ x ∈ b,2≤ x:=fun x hx => by
   have hpos:=hb.1 x hx;have hne1 : x≠ 1:=fun h => hno1.1 (h ▸ hx);omega
 have hc2 : ∀ y ∈ c,2≤ y:=fun y hy => by
   have hpos:=hc.1 y hy;have hne1 : y≠ 1:=fun h => hno1.2 (h ▸ hy);omega
 have hB_lo : s+2≤ b.card:=by omega
 have hcard : b.card+c.card=p+q:=by omega
 have hb2_pos : 1≤ b.count 2:=count_pos.mpr h2b
 have hnot_1t : p < q→ ¬ ((p - 1≤ b.count 2∧p≤ c.count 2)∨(p - 1≤ c.count 2∧p≤ b.count 2)) :=
   fun hlt => hnot1t p q (by rw [hacard,ha_eq];simp) hlt
 have hb2_c2 : b.count 2≤ 2 * s+5∨c.count 2≤ 2 * s+5:=by
   rw [hacard] at hb2_or_c2;simpa using hb2_or_c2
 rw [ha_eq]
 have hs9 : 9≤ s:=by omega
 have hp8 : 8≤ p:=hp8_all p q (by rw [hacard,ha_eq];simp) hpq
 by_cases hb2_5 : 5≤ b.count 2
 · have hc2_5 : 5≤ c.count 2:=by
     have hc_dec:=_R hc2;rw [hc.2.1] at hc_dec;have h2b:=hb.2.1 ▸ _a hb2;have h2c:=hc.2.1 ▸ _a hc2
     have hC_e : 2 * c.card≤ (d - 2 * c.card)+2 * c.count 2+4:=by clear * - hc_dec hc3_4 h2c;omega
     have hec_s : d - 2 * c.card≤ s:=by clear * - hpqs hcard hbc h2b h2c;omega
     clear * - hC_e hec_s hB_lo hbc hs9;omega
   exact _by hs9 hs29 hp8 hpq hpqs hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
     hnot_o11 hnot_1t hb3_4 hc3_4 hb2_5 hc2_5
 · exact _bE hs9 hs29 hp8 hpq hpqs hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
     hb2_pos hc2_3 hnot_o11 hb3_4 hc3_4 (by omega)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 :=
 OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3.h2_r1_h2_r1_h3_main
